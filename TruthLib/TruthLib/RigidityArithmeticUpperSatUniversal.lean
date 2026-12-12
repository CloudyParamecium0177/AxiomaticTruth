import TruthLib.RigidityArithmeticUpperSatCanonical

/-! The literal Σ reader at a nonbounded universal node reduces to
the exact Π-normalized child reader at its predecessor stage. This
does not identify the Π readout with the Σ readout of the child. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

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
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "Lc" => literalCutSat U ι hι ind oracle
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0

theorem piRank_le_cons_of_piFirst {v : M} (hv : v = 0 ∨ v.[0] = 1) :
    piRank v ≤ piRank (1 ∷ v) := by
  rcases hv with he | he
  · simp [he,piRank]
  · have hn : v ≠ 0 := by intro h; simp [h] at he
    simp [piRank,he,blocks_adjoin,hn]

include ax hDiag in
theorem relativeCutPoint_succ (a : M) :
    letI := Ar
    point (a+1) = point a + 1 := by
  letI := Ar
  have h := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag
    (“x y. y = x+1” : ArithmeticSemisentence 2) (![a,a+1] : Fin 2 → M)).mpr (by simp)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  simpa [Matrix.comp_vecCons''] using h

def PiPullback (a n p : M) : Prop :=
  IsSemiformula ℒₒᵣ n p ∧ piRank (π₁ (π₂ (compile n p))) ≤ a

include ax hDiag in
theorem literalCutSat_nonbounded_all_pi (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len e+1) p →
    ¬ IsBounded (^∀ p) →
    SigmaPullback (point (a+1)) (len e) (^∀ p) →
    (Lc (a+1) (^∀ p) e ↔
      ∀ x : D, PiPullback (point a) (len (x ∷ e)) p ∧
        Pr a (π₁ (π₂ (compile (len (x ∷ e)) p))) (x ∷ e)
          (π₂ (π₂ (compile (len (x ∷ e)) p)))) := by
  letI := Ar
  letI := Pm
  intro hp hnb hcut
  let v := π₁ (π₂ (compile (len e+1) p))
  let m := π₂ (π₂ (compile (len e+1) p))
  let c := canon (len e) (⟪1 ∷ v,m⟫ : D)
  have hv : View (len e+1) (π₂ (compile (len e+1) p)) := (compile_stateView hp).2.1
  have hv' : v=0 ∨ v.[0]=1 := (compile_stateView hp).2.2.2
  have hm : IsSemiformula ℒₒᵣ (len (1 ∷ v)+len e) m := by
    rw [len_adjoin,show len v+1+len e = (len e+1)+len v by ac_rfl]
    exact hv.2.2
  have hc : π₁ (compile (len e) (^∀ p)) = c := by
    rw [compile_all hp.isUFormula]
    simp [favorBounded,hnb,bindPi,prepend,c,v,m]
  have hc₀ : π₁ c = 0 ∷ (1 ∷ v) := by simp [c,canon,canonData,joinData,tags_schedule_dummy]
  have hv₁ : Bits (0 ∷ (1 ∷ v)) := by
    exact (bits_adjoin _ _).mpr ⟨Or.inl rfl,(bits_adjoin _ _).mpr ⟨Or.inr rfl,hv.1⟩⟩
  have hσ := hcut.2
  rw [hc,hc₀,relativeCutPoint_succ U ax ι hι ind oracle hU hA h0 hDiag] at hσ
  have hPi := (sigmaRank_cutoff hv₁).mp hσ
  rw [rest_cons_match,rest_of_mismatch (by simp)] at hPi
  have hpull : PiPullback (point a) (len e+1) p := by
    refine ⟨hp,?_⟩
    have hr := piRank_le_cons_of_piFirst (M := D) hv'
    rcases hr with he | hlt
    · exact he.symm ▸ hPi
    · rcases hPi with he | hPi
      · exact Or.inr (he ▸ hlt)
      · exact Or.inr (Arithmetic.lt_trans _ _ _ hlt hPi)
  unfold literalCutSat
  rw [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag]
  simp only [hcut,true_and,hc,len_adjoin,hpull]
  have h := sigmaRun_canon_pi U ax ι hι ind oracle hU hA h0 hDiag a (1 ∷ v) e m hm hv.2.1 (Or.inr (by simp))
  change (Sr (a+1) (π₁ c) e (π₂ c) ↔ Pr a (1 ∷ v) e m) at h
  rw [h]
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · have he : point (0:M) = (0:D) := by
      have h := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag
        (“x. x = 0” : ArithmeticSemisentence 1) (![0] : Fin 1 → M)).mpr (by simp)
      rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
      simpa [Matrix.comp_vecCons''] using h
    rw [he] at hPi
    have hzero : piRank (1 ∷ v) = 0 := by
      rcases hPi with hh | hh
      · exact hh
      · rcases Arithmetic.zero_le (piRank (1 ∷ v)) with he | he
        · exact (Arithmetic.lt_irrefl _ (he.symm ▸ hh)).elim
        · exact (Arithmetic.lt_irrefl _ (Arithmetic.lt_trans _ _ _ he hh)).elim
    have hbits := ((bits_adjoin _ _).mp hv₁).2
    have he := (piRank_zero_iff (M := D) hbits).mp hzero
    simp at he
  · exact piRun_all_cons U ax ι hι ind oracle hU hA h0 hDiag a v e m

end TruthLib.RigidityArithmeticUpper.SatBlock
