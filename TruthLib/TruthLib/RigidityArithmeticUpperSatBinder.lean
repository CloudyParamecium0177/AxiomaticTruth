import TruthLib.RigidityArithmeticUpperSatTargetArithmetic

/-! Removing one literal same-polarity binder from a target internal
tuple requires splitting the last slot, not the head. The source
block can have nonstandard coded length in the target. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem append_assoc (u v e : M) : append (append u v) e = append u (append v e) := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin x u ih => simp [ih]

theorem exists_block_snoc {u : M} (hu : u ≠ 0) :
    ∃ v x : M, u = append v (x ∷ 0) := by
  suffices ∀ t : M, t = 0 ∨ ∃ v x, t = append v (x ∷ 0) from (this u).resolve_left hu
  apply adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro x u ih
    apply Or.inr
    rcases ih with rfl | ⟨v,y,rfl⟩
    · exact ⟨0,x,by simp⟩
    · exact ⟨x ∷ v,y,by simp⟩

theorem exists_len_succ (k : M) (P : M → Prop) :
    (∃ t : M, len t = k+1 ∧ P t) ↔
      ∃ x v : M, len v = k ∧ P (append v (x ∷ 0)) := by
  constructor
  · rintro ⟨t,ht,hP⟩
    have hn : t ≠ 0 := by intro he; simp [he] at ht
    obtain ⟨v,x,rfl⟩ := exists_block_snoc hn
    exact ⟨x,v,by simpa [append_len] using ht,hP⟩
  · rintro ⟨x,v,hv,hP⟩
    exact ⟨append v (x ∷ 0), by simp [append_len,hv], hP⟩

theorem forall_len_succ (k : M) (P : M → Prop) :
    (∀ t : M, len t = k+1 → P t) ↔
      ∀ x v : M, len v = k → P (append v (x ∷ 0)) := by
  constructor
  · intro h x v hv
    exact h _ (by simp [append_len,hv])
  · intro h t ht
    have hn : t ≠ 0 := by intro he; simp [he] at ht
    obtain ⟨v,x,rfl⟩ := exists_block_snoc hn
    exact h x v (by simpa [append_len] using ht)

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
set_option linter.style.haveILetI false

include ax hDiag in
theorem sigmaRun_exists_cons (a : M) (v e p : D) :
    letI := Ar
    letI := Pm
    Sr (a+1) (0 ∷ v) e p ↔ ∃ x : D, Sr (a+1) v (x ∷ e) p := by
  letI := Ar
  letI := Pm
  simp only [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,run_cons,ite_true,rest_cons_match]
  rw [exists_len_succ]
  simp only [append_assoc,append_cons,append_nil]

include ax hDiag in
theorem piRun_all_cons (a : M) (v e p : D) :
    letI := Ar
    letI := Pm
    Pr (a+1) (1 ∷ v) e p ↔ ∀ x : D, Pr (a+1) v (x ∷ e) p := by
  letI := Ar
  letI := Pm
  simp only [piRun_actual U ax ι hι ind oracle hU hA h0 hDiag,run_cons,ite_true,rest_cons_match]
  rw [forall_len_succ]
  simp only [append_assoc,append_cons,append_nil]

end TruthLib.RigidityArithmeticUpper.SatBlock
