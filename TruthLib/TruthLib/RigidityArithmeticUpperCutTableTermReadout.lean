import TruthLib.RigidityArithmeticUpperCutTableWitness
import TruthLib.RigidityArithmeticUpperRelativeOldCongruence
import TruthLib.PAAxiomValidity

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem cutTable_term_PA (a : M) {t : M} (ht : IsSemiterm L 0 t) :
    Provable (𝗣𝗔 : ArithmeticTheory) (definesCode ℒₒᵣ (tableDomain (cutInterpretationTable a))
      (varEqual ℒₒᵣ L (cutInterpretationTable a) t)) :=
  cutTable_term_value 𝗣𝗔 a (fun _ hp => TruthLib.PAAxiomValidity.pa_axiom_sentence hp) ht

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

noncomputable def cutTableTermGraph (a : M) (t : Term M L) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  varEqualT (cutInterpretationTable_typed a) t

/- A closed (zero bound-variable) Cut term may contain free parameter names.
Its translated graph denotes one actual least equality representative in the
relative Henkin structure. No correctness hypothesis on mixed proofs occurs. -/
include ax hU hA h0 in
theorem cutTableTermGraph_unique (a : M) (t : Term M L) :
    ∃! x : Dh, Hh ((cutTableTermGraph a t).subst ![Semiterm.fvar x.val] : Formula M ℒₒᵣ).val := by
  let d := (cutInterpretationTable_typed a).domT
  let A := cutTableTermGraph a t
  let body := definesElementBody d A
  have hd : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ definesElement d A := by
    apply tprovable_iff_provable.mpr
    rw [definesElement_val]
    exact cutTable_term_PA a t.isSemiterm
  have hbody : IsSemiformula ℒₒᵣ 1 body.val := Semiformula.isSemiformula_one body
  have he : Hh (^∃ body.val) := relative_accepts_PA U ax ι hι ind oracle hU hA h0 hd
  obtain ⟨u,hu⟩ := (relativeHenkinSet_exs_fvar_iff U ι hι ind oracle hU hA h0
    (old_semiformula hbody)).mp he
  rw [old_substs1 hbody (by simp),←Semiformula.val_subst_fvar] at hu
  change Hh ((definesElementBody d A).subst ![Semiterm.fvar u]).val at hu
  rw [definesElementBody_subst_fvar] at hu
  have hall : Hh (∀¹ (uniqueAt d A u)).val :=
    relative_old_mp U ι hι ind oracle hU hA h0 hu <|
      relative_accepts_PA U ax ι hι ind oracle hU hA h0 Entailment.and₂
  have hj (j : M) : Hh (d.subst ![Semiterm.fvar j] : Formula M ℒₒᵣ).val := by
    apply relative_accepts_PA U ax ι hι ind oracle hU hA h0
    have eqd : d = (⊤ : Bootstrapping.Semiformula M ℒₒᵣ 1) := by
      ext
      change tableDomain (cutInterpretationTable a) = ^⊤
      rw [tableDomain,cutInterpretationTable_domain]
      rfl
    rw [eqd]
    simp
  have hg (j : M) : Hh (A.subst ![Semiterm.fvar j] : Formula M ℒₒᵣ).val ↔ RelativeEq U ι hι ind oracle j u := by
    let F : Formula M ℒₒᵣ := A.subst ![Semiterm.fvar j]
    let E : Formula M ℒₒᵣ := Semiformula.equal (Semiterm.fvar j) (Semiterm.fvar u)
    have hi : Hh (F 🡘 E).val :=
      relative_old_mp U ι hι ind oracle hU hA h0 (hj j) <|
        relative_old_mp U ι hι ind oracle hU hA h0 hall <|
          relative_accepts_PA U ax ι hι ind oracle hU hA h0
            (tprovable_unique_specialize (T := (𝗣𝗔 : ArithmeticTheory)) d A u j)
    change Hh F.val ↔ Hh E.val
    constructor
    · intro h
      apply relative_old_mp U ι hι ind oracle hU hA h0 h
      exact relative_old_mp U ι hι ind oracle hU hA h0 hi <|
        relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by cl_prover)
    · intro h
      apply relative_old_mp U ι hι ind oracle hU hA h0 h
      exact relative_old_mp U ι hι ind oracle hU hA h0 hi <|
        relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by cl_prover)
  obtain ⟨r,hr,hru⟩ := relative_exists_representative U ι hι ind oracle hU hA h0 u
  refine ⟨⟨r,hr⟩,(hg r).mpr hru,?_⟩
  intro y hy
  apply Subtype.ext
  exact relative_representative_eq U ι hι ind oracle hU hA h0 y.property hr
    (relative_eq_trans U ι hι ind oracle hU hA h0 ((hg y.val).mp hy)
      (relative_eq_symm U ι hι ind oracle hU hA h0 hru))

end TruthLib.RigidityArithmeticUpper.CutLanguage
