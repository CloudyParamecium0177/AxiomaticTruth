import TruthLib.RigidityArithmeticUpperSatA
import TruthLib.RigidityArithmeticUpperRelativeCutTruth

/-! Reading the literal Sat_a in the actual Cut relative model. Model
argument values are quotient elements; the code for Sat_a and their
representative assignments live in the source arithmetic. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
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
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))

local notation "D" => RelativeDomain U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0

noncomputable def satFrontBody (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 4 :=
  (⌜frontGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5).subst ![𝕹 a,Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 2,Bootstrapping.Semiterm.bvar 3]

noncomputable def satReadingBody (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 4 :=
  (⟨sigmaReaderCode a,(reader_wellFormed a).1⟩ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 3,Bootstrapping.Semiterm.bvar 0]

theorem satFrontBody_val (a : M) :
    (satFrontBody a).val = subst ℒₒᵣ (frontArgs a) (⌜frontGraph.val⌝ : M) := by
  simp [satFrontBody,frontArgs,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bvar]

theorem satReadingBody_val (a : M) :
    (satReadingBody a).val = subst ℒₒᵣ (readerArgs M) (sigmaReaderCode a) := by
  simp [satReadingBody,readerArgs,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bvar]

private theorem vec4 (m v p e : M) :
    henkinFvarVec 4 (ppair m (ppair v (ppair p (ppair e 0)))) =
      matrixToVec ![(^&m : M),^&v,^&p,^&e] := by
  have eq : (4:M) = 0+1+1+1+1 := by norm_num
  rw [eq]
  simp only [henkinFvarVec_ppair,henkinFvarVec_zero]
  rfl

private theorem vec3 (v e m : M) :
    henkinFvarVec 3 (ppair v (ppair e (ppair m 0))) =
      matrixToVec ![(^&v : M),^&e,^&m] := by
  have eq : (3:M) = 0+1+1+1 := by norm_num
  rw [eq]
  simp only [henkinFvarVec_ppair,henkinFvarVec_zero]
  rfl

include ax in
theorem relative_front_readout (a : M) (v m p e : D) :
    S (satFrontBody a).val 4 (ppair m.val (ppair v.val (ppair p.val (ppair e.val 0)))) ↔
      Semiformula.Evalb (s := (N).lMap inclusion) ![point a,v,m,p,e] frontGraph.val := by
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 4 0 :=
    ![Bootstrapping.Semiterm.fvar m.val,Bootstrapping.Semiterm.fvar v.val,
      Bootstrapping.Semiterm.fvar p.val,Bootstrapping.Semiterm.fvar e.val]
  have hw : henkinFvarVec 4 (ppair m.val (ppair v.val (ppair p.val (ppair e.val 0)))) =
      matrixToVec (fun i => (w i).val) := by rw [vec4]; rfl
  have hFront : IsSemiformula ℒₒᵣ (4:M) (satFrontBody a).val := by
    simpa only [Nat.cast_ofNat] using (satFrontBody a).isSemiformula
  change H (subst CutLanguage.L _ (satFrontBody a).val) ↔ _
  rw [old_subst hFront (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),hw]
  change H ((satFrontBody a).subst w).val ↔ _
  let F : Bootstrapping.Semiformula M ℒₒᵣ 5 := ⌜frontGraph.val⌝
  let q : Bootstrapping.SemitermVec M ℒₒᵣ 5 0 :=
    ![𝕹 a,Bootstrapping.Semiterm.fvar v.val,Bootstrapping.Semiterm.fvar m.val,
      Bootstrapping.Semiterm.fvar p.val,Bootstrapping.Semiterm.fvar e.val]
  have hq : (satFrontBody a).subst w = F.subst q := by
    simp only [satFrontBody,Bootstrapping.Semiformula.substs_substs]
    congr 1
    apply funext
    simp [w,q,Fin.forall_fin_succ]
  rw [hq]
  let r : Bootstrapping.SemitermVec M ℒₒᵣ 5 0 :=
    ![Bootstrapping.Semiterm.fvar (point a).val,Bootstrapping.Semiterm.fvar v.val,
      Bootstrapping.Semiterm.fvar m.val,Bootstrapping.Semiterm.fvar p.val,Bootstrapping.Semiterm.fvar e.val]
  have hEqual : ∀ i, H (q i ≐ r i).val := by
    apply Fin.cases
    · have h := relativeTermValue_spec U ι hι ind oracle hU hA h0 (cutNumeral a)
      have he : ((𝕹 a : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (point a).val).val =
          (Bootstrapping.Semiformula.equal (cutNumeral a) (Bootstrapping.Semiterm.fvar (point a).val)).val := by
        simp [Bootstrapping.Semiformula.equal,quote_rel_def,cutNumeral]
        rfl
      change H ((𝕹 a : Term M ℒₒᵣ) ≐ Bootstrapping.Semiterm.fvar (point a).val).val
      rwa [he]
    · intro i
      have he : q i.succ = r i.succ := by simp [q,r]
      rw [he]
      exact relative_accepts_PA U ax ι hι ind oracle hU hA h0 (tprovable_equal_refl (𝗣𝗔 : ArithmeticTheory) _)
  refine (relative_old_subst_congr U ax ι hι ind oracle hU hA h0 F q r hEqual).trans ?_
  have er : (fun i : Fin 5 => Bootstrapping.Semiterm.fvar (![point a,v,m,p,e] i).val) = r := by
    apply funext
    simp [Fin.forall_fin_succ,r]
  rw [←er]
  exact (relative_cut_truth_names U ι hι ind oracle hU hA h0 frontGraph.val ![point a,v,m,p,e]).symm

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_sigmaReader_reindex (a m v p e : M) :
    S (satReadingBody a).val 4 (ppair m (ppair v (ppair p (ppair e 0)))) ↔
      S (sigmaReaderCode a) 3 (ppair v (ppair e (ppair m 0))) := by
  let z : Bootstrapping.SemitermVec M ℒₒᵣ 4 0 :=
    ![Bootstrapping.Semiterm.fvar m,Bootstrapping.Semiterm.fvar v,
      Bootstrapping.Semiterm.fvar p,Bootstrapping.Semiterm.fvar e]
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 3 0 :=
    ![Bootstrapping.Semiterm.fvar v,Bootstrapping.Semiterm.fvar e,Bootstrapping.Semiterm.fvar m]
  let F : Bootstrapping.Semiformula M ℒₒᵣ 3 := ⟨_,(reader_wellFormed a).1⟩
  have hz : henkinFvarVec 4 (ppair m (ppair v (ppair p (ppair e 0)))) =
      matrixToVec (fun i => (z i).val) := by rw [vec4]; rfl
  have hw : henkinFvarVec 3 (ppair v (ppair e (ppair m 0))) =
      matrixToVec (fun i => (w i).val) := by rw [vec3]; rfl
  have hRead : IsSemiformula ℒₒᵣ (4:M) (satReadingBody a).val := by
    simpa only [Nat.cast_ofNat] using (satReadingBody a).isSemiformula
  have hCode : IsSemiformula ℒₒᵣ (3:M) (sigmaReaderCode a) := (reader_wellFormed a).1
  unfold RelativeHenkinSatisfies
  rw [old_subst hRead (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),
    old_subst hCode (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),hz,hw]
  change H ((satReadingBody a).subst z).val ↔ H (F.subst w).val
  have he : (satReadingBody a).subst z = F.subst w := by
    simp only [satReadingBody,Bootstrapping.Semiformula.substs_substs,F]
    congr 1
    apply funext
    simp [z,w,Fin.forall_fin_succ]
  rw [he]

include ax in
theorem relative_satA_readout (a : M) (p e : D) :
    S (satCode a) 2 (ppair p.val (ppair e.val 0)) ↔
      ∃ v m : D,
        Semiformula.Evalb (s := (N).lMap inclusion) ![point a,v,m,p,e] frontGraph.val ∧
          S (sigmaReaderCode a) 3 (ppair v.val (ppair e.val (ppair m.val 0))) := by
  have hF : IsSemiformula CutLanguage.L (4:M) (satFrontBody a).val := by
    simpa only [Nat.cast_ofNat] using old_semiformula (satFrontBody a).isSemiformula
  have hR : IsSemiformula CutLanguage.L (4:M) (satReadingBody a).val := by
    simpa only [Nat.cast_ofNat] using old_semiformula (satReadingBody a).isSemiformula
  have hFour : (2:M)+1+1 = 4 := by norm_num
  have hB : IsSemiformula CutLanguage.L ((2:M)+1+1) ((satFrontBody a).val ^⋏ (satReadingBody a).val) := by
    rw [hFour]
    exact IsSemiformula.and.mpr ⟨hF,hR⟩
  have hX : IsSemiformula CutLanguage.L ((2:M)+1) (^∃ ((satFrontBody a).val ^⋏ (satReadingBody a).val)) := by
    simp [hB]
  simp only [satCode,←satFrontBody_val,←satReadingBody_val]
  rw [relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hX]
  apply exists_congr
  intro v
  rw [relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hB]
  apply exists_congr
  intro m
  rw [hFour,relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0 hF hR,
    relative_front_readout U ax ι hι ind oracle hU hA h0,
    relative_sigmaReader_reindex U ι hι ind oracle]

end TruthLib.RigidityArithmeticUpper.SatBlock
