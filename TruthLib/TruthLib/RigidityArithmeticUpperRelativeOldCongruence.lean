import TruthLib.RigidityArithmeticUpperCutDerivation
import TruthLib.RigidityArithmeticUpperRelativeCutReadout

/-! Arithmetic equality substitution in the enriched relative model:
native arithmetic proofs, not a replacement principle postulated for
the relative Henkin predicate. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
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
local notation "Hₕ" => RelativeHenkinSet U ι hι ind oracle

noncomputable def oldTermInto {n : ℕ} (t : Bootstrapping.Semiterm M ℒₒᵣ n) :
    Bootstrapping.Semiterm M L n :=
  ⟨t.val,(old_term t.isSemiterm).1⟩

noncomputable def oldFormulaInto {n : ℕ} (p : Bootstrapping.Semiformula M ℒₒᵣ n) :
    Bootstrapping.Semiformula M L n :=
  ⟨p.val,(old_formula p.isSemiformula).1⟩

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem relative_accepts_PA {p : Formula M ℒₒᵣ} (hp : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ p) :
    Hₕ p.val := by
  apply relativeHenkinSet_of_internal_proof U ι hι ind oracle hU hA h0 (p := oldFormulaInto p)
  exact tprovable_iff_provable.mpr (old_provable (𝗣𝗔 : ArithmeticTheory) U ax (tprovable_iff_provable.mp hp))

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem relative_old_mp {p q : Formula M ℒₒᵣ} (hp : Hₕ p.val) (hd : Hₕ (p 🡒 q).val) :
    Hₕ q.val := by
  apply relativeHenkinSet_modus_ponens U ι hι ind oracle hU hA h0 hp
  change Hₕ (imp ℒₒᵣ p.val q.val) at hd
  simpa only [imp,old_formula_neg p.isSemiformula] using hd

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem relative_old_replace {p : Bootstrapping.Semiformula M ℒₒᵣ 1}
    (t u : Term M ℒₒᵣ) (he : Hₕ (t ≐ u).val) :
    Hₕ (p.subst ![t]).val → Hₕ (p.subst ![u]).val := by
  intro ht
  have h := relative_accepts_PA U ax ι hι ind oracle hU hA h0
    (Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) p t u)
  exact relative_old_mp U ι hι ind oracle hU hA h0 ht
    (relative_old_mp U ι hι ind oracle hU hA h0 he h)

private theorem subst_tail_then_head {n : ℕ}
    (φ : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (t : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (φ.subst (Bootstrapping.SemitermVec.q w)).subst ![t] = φ.subst (t :> w) := by
  rw [Bootstrapping.Semiformula.substs_q_substs_single]

private theorem subst_head_then_tail {n : ℕ}
    (φ : Bootstrapping.Semiformula M ℒₒᵣ (n+1))
    (t : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (φ.subst ((t.subst ![]) :> fun i => Bootstrapping.Semiterm.bvar i)).subst w =
      φ.subst (t :> w) := by
  rw [Bootstrapping.Semiformula.substs_substs]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    change (t.subst (![] : Bootstrapping.SemitermVec M ℒₒᵣ 0 n)).subst w = t
    rw [Bootstrapping.Semiterm.substs_substs]
    simp
  | succ i => simp

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem relative_old_subst_congr {n : ℕ} (φ : Bootstrapping.Semiformula M ℒₒᵣ n)
    (w z : Bootstrapping.SemitermVec M ℒₒᵣ n 0) (h : ∀ i, Hₕ (w i ≐ z i).val) :
    Hₕ (φ.subst w).val ↔ Hₕ (φ.subst z).val := by
  induction n with
  | zero => have e : w = z := Subsingleton.elim _ _; rw [e]
  | succ n ih =>
    let tailW : Bootstrapping.SemitermVec M ℒₒᵣ n 0 := Matrix.vecTail w
    let tailZ : Bootstrapping.SemitermVec M ℒₒᵣ n 0 := Matrix.vecTail z
    let P := φ.subst (Bootstrapping.SemitermVec.q tailW)
    have hm (a b : Term M ℒₒᵣ) (he : Hₕ (a ≐ b).val) :
        Hₕ (P.subst ![a]).val → Hₕ (P.subst ![b]).val :=
      relative_old_replace U ax ι hι ind oracle hU hA h0 a b he
    have eq₁ : Hₕ (φ.subst (w 0 :> tailW)).val ↔ Hₕ (φ.subst (z 0 :> tailW)).val := by
      rw [← subst_tail_then_head φ (w 0) tailW, ← subst_tail_then_head φ (z 0) tailW]
      refine ⟨hm _ _ (h 0),hm _ _ ?_⟩
      have hp := relative_accepts_PA U ax ι hι ind oracle hU hA h0
        (tprovable_equal_symm_imp (𝗣𝗔 : ArithmeticTheory) (w 0) (z 0))
      exact relative_old_mp U ι hι ind oracle hU hA h0 (h 0) hp
    have eq₂ : Hₕ (φ.subst (z 0 :> tailW)).val ↔ Hₕ (φ.subst (z 0 :> tailZ)).val := by
      rw [← subst_head_then_tail φ (z 0) tailW, ← subst_head_then_tail φ (z 0) tailZ]
      apply ih
      exact fun i => h i.succ
    have hw : (w 0 :> tailW) = w := Matrix.cons_head_tail w
    have hz : (z 0 :> tailZ) = z := Matrix.cons_head_tail z
    simpa only [hw,hz] using eq₁.trans eq₂

end TruthLib.RigidityArithmeticUpper.CutLanguage
