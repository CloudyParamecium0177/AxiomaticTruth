import TruthLib.RigidityArithmeticUpperSupportGuardReadout
import TruthLib.RigidityArithmeticUpperSatNativeRFN

namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin SatBlock CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def supportGuardNeg (P : Semiformula M ℒₒᵣ 1) : Semiformula M ℒₒᵣ 1 :=
  ∼ supportGuardOpen P

noncomputable def supportGuardNegGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z p k. ∃ b v q c r, !qqBvarDef b 0 ∧ !adjoinDef v b 0 ∧
    !(substsGraph ℒₒᵣ) q v p ∧ !(negGraph ℒₒᵣ) c q ∧
    !qqAndDef r k c ∧ !qqExsDef z r”

theorem supportGuardNegGraph_iff (P : Semiformula M ℒₒᵣ 1) (z : M) :
    supportGuardNegGraph.val.Eval ![z,P.val,(⌜bitDef.val⌝ : M)] Empty.elim ↔ z = (supportGuardNeg P).val := by
  have h : (fun _ : Fin 1 => (Bootstrapping.Semiterm.bvar 0 : Bootstrapping.Semiterm M ℒₒᵣ 2)) =
      ![Bootstrapping.Semiterm.bvar 0] := by
    funext i; have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
  simp [supportGuardNegGraph,supportGuardNeg,supportGuardOpen,supportGuardBody,h,
    Semiformula.imp_def,Matrix.comp_vecCons'']
  rfl


variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle



include ax hU hA h0 hDiag in
theorem supportGuardNeg_point (P : Semiformula M ℒₒᵣ 1) :
    letI := Ar
    letI := Pm
    ∀ (PD : Semiformula D ℒₒᵣ 1), point P.val = PD.val →
      point (supportGuardNeg P).val = (supportGuardNeg PD).val := by
  letI := Ar
  letI := Pm
  intro PD hePD
  have h := (supportGuardNegGraph_iff P (supportGuardNeg P).val).mpr rfl
  have hx := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag
    supportGuardNegGraph.val ![(supportGuardNeg P).val,P.val,(⌜bitDef.val⌝ : M)]).mpr h
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hx
  have he : point ∘ ![(supportGuardNeg P).val,P.val,(⌜bitDef.val⌝ : M)] =
      ![point (supportGuardNeg P).val,PD.val,(⌜bitDef.val⌝ : D)] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hePD
      | succ k =>
        have e : k = 0 := Subsingleton.elim _ _
        subst k
        change point (⌜bitDef.val⌝ : M) = (⌜bitDef.val⌝ : D)
        rw [Sentence.quote_eq_encode,Sentence.quote_eq_encode]
        generalize Encodable.encode bitDef.val = n
        induction n with
        | zero => simpa only [Nat.cast_zero] using relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag
        | succ n ih =>
          rw [Nat.cast_succ,Nat.cast_succ,relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag,ih]
  rw [he] at hx
  exact (supportGuardNegGraph_iff PD (point (supportGuardNeg P).val)).mp hx

set_option maxHeartbeats 1800000 in
theorem native_supportGuard_refute (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (P : Semiformula M ℒₒᵣ 1) {f : M}
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val)
    (hSent : ∀ p ∈ f, (ℒₒᵣ).IsSentence p)
    (hCert : ∀ p (hp : p ∈ f), T.internalize M ⊢
      P.subst ![𝕹 p] 🡒 (⟨p,(hSent p hp).1⟩ : Semiformula M ℒₒᵣ 0))
    (h : RelativeProvable T (· ∈ f) (^⊥ : M)) :
    Provable T (substNumerals (supportGuardNeg P).val ![f]) := by
  have hh : T.internalize M ⊢ supportGuard P f 🡒 (⊥ : Semiformula M ℒₒᵣ 0) :=
    tprovable_iff_provable.mpr (native_supportGuard_compact (T:=T) P hP hSent hCert h)
  have nn : T.internalize M ⊢ ∼ supportGuard P f := by
    generalize supportGuard P f = G at hh ⊢
    cl_prover [hh]
  have eq : (supportGuardNeg P).subst ![𝕹 f] = ∼ supportGuard P f := by
    simp [supportGuardNeg,supportGuardOpen_specialize]
  rw [←eq] at nn
  simpa [substNumerals,Semiformula.val_substs,Matrix.constant_eq_singleton,
    Bootstrapping.Arithmetic.val_numeral] using (tprovable_iff_provable.mp nn)


include ax hU hA h0 hDiag in
/-- Real arithmetic finite-support consistency under precisely two
remaining inputs: literal reverse-disquotation certificates on the
selected members, and accepted reflection for the one negated guard.
No mixed Cut-language axioms have been eliminated here. -/
theorem relative_supportGuard_consistent (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (P : Semiformula M ℒₒᵣ 1) (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val)
    (hRFN : uniformReflectionCode T 1 (supportGuardNeg P).val ∈ U.Δ₁Class)
    (f : D) :
    letI := Ar
    letI := Pm
    ∀ (PD : Semiformula D ℒₒᵣ 1), point P.val = PD.val →
      (ℒₒᵣ).IsSemisentence (1:D) PD.val →
      (∀ i : D, i ∈ f → S P.val 1 (ppair i.val 0)) →
      ∀ (hSent : ∀ p ∈ f, (ℒₒᵣ).IsSentence p),
        (∀ p (hp : p ∈ f), T.internalize D ⊢
          PD.subst ![𝕹 p] 🡒 (⟨p,(hSent p hp).1⟩ : Semiformula D ℒₒᵣ 0)) →
        RelativeConsistent T (· ∈ f) := by
  letI := Ar
  letI := Pm
  intro PD hePD hPD hGood hSent hCert hfalse
  have hpr := native_supportGuard_refute T PD hPD hSent hCert hfalse
  rw [←supportGuardNeg_point U ax ι hι ind oracle hU hA h0 hDiag P PD hePD] at hpr
  have hn := SatBlock.relative_nativeRFN_one U ax ι hι ind oracle hU hA h0 hDiag
    T (supportGuardNeg P) hRFN f hpr
  have hsf : IsSemiformula CutLanguage.L (1:M) (supportGuardOpen P).val :=
    old_semiformula (supportGuardOpen_closed P hP).isSemiformula
  have hnn := (relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0 hsf _).mp (by
    rw [old_formula_neg (supportGuardOpen_closed P hP).isSemiformula]
    simpa only [supportGuardNeg,Semiformula.val_neg] using hn)
  exact hnn ((supportGuardOpen_readout U ax ι hι ind oracle hU hA h0 hDiag P hP f).mpr hGood)

end TruthLib.RigidityArithmeticUpper
