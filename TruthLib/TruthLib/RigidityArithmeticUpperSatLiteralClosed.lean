import TruthLib.RigidityArithmeticUpperSatA

/-! The actual internally long literal reader codes are not merely
arity-correct but genuinely closed in their free-name coordinate.
They are therefore usable inside the native accepted PA-induction
body in the interpreted target. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem shift_vec_nth {m k v : M} (hv : IsSemitermVec ℒₒᵣ k m v)
    (h : ∀ i < k, termShift ℒₒᵣ v.[i] = v.[i]) :
    termShiftVec ℒₒᵣ k v = v := by
  apply nth_ext' k (by simp [hv.isUTerm]) hv.lh
  intro i hi
  rw [nth_termShiftVec hv.isUTerm hi,h i hi]

private theorem childArgs_types :
    IsSemitermVec ℒₒᵣ (3:M) 6 (childArgs M) := by
  simp [childArgs]
  norm_num

theorem childArgs_shift : termShiftVec ℒₒᵣ (3:M) (childArgs M) = childArgs M := by
  apply shift_vec_nth childArgs_types
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat (show i < ((3:ℕ):M) by exact_mod_cast hi)
  have hj : j < 3 := by exact_mod_cast hi
  have hx : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hx with rfl | rfl | rfl <;> simp [childArgs]

theorem readerArgs_shift : termShiftVec ℒₒᵣ (3:M) (readerArgs M) = readerArgs M := by
  apply shift_vec_nth readerArgs_wellFormed
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat (show i < ((3:ℕ):M) by exact_mod_cast hi)
  have hj : j < 3 := by exact_mod_cast hi
  have hx : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hx with rfl | rfl | rfl <;> simp [readerArgs]

theorem frontArgs_shift (a : M) : termShiftVec ℒₒᵣ (5:M) (frontArgs a) = frontArgs a := by
  apply shift_vec_nth (frontArgs_wellFormed a)
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat (show i < ((5:ℕ):M) by exact_mod_cast hi)
  have hj : j < 5 := by exact_mod_cast hi
  have hx : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  have e₃ : (3:M) = 2+1 := by norm_num
  have e₄ : (4:M) = 3+1 := by norm_num
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [frontArgs,numeral_shift,e₃,e₄]

theorem sigmaStep_closed {c p : M} (hc : (ℒₒᵣ).IsSemisentence (6:M) c)
    (hp : (ℒₒᵣ).IsSemisentence (3:M) p) :
    (ℒₒᵣ).IsSemisentence 3 (sigmaStep c p) := by
  have hs := hp.subst childArgs_types childArgs_shift
  have he : (3:M)+1+1+1 = 6 := by norm_num
  rw [sigmaStep]
  apply Language.IsSemisentence.exs_iff.mpr
  apply Language.IsSemisentence.exs_iff.mpr
  apply Language.IsSemisentence.exs_iff.mpr
  rw [he]
  exact Language.IsSemisentence.and_iff.mpr ⟨hc,hs⟩

theorem piStep_closed {c p : M} (hc : (ℒₒᵣ).IsSemisentence (6:M) c)
    (hp : (ℒₒᵣ).IsSemisentence (3:M) p) :
    (ℒₒᵣ).IsSemisentence 3 (piStep c p) := by
  have hs := hp.subst childArgs_types childArgs_shift
  have he : (3:M)+1+1+1 = 6 := by norm_num
  rw [piStep]
  apply Language.IsSemisentence.all_iff.mpr
  apply Language.IsSemisentence.all_iff.mpr
  apply Language.IsSemisentence.all_iff.mpr
  rw [he]
  exact Language.IsSemisentence.or_iff.mpr ⟨hc,hs⟩

theorem makeReader_closed {b s p : M} (a : M)
    (hb : (ℒₒᵣ).IsSemisentence (3:M) b) (hs : (ℒₒᵣ).IsSemisentence (6:M) s)
    (hp : (ℒₒᵣ).IsSemisentence (6:M) p) :
    (ℒₒᵣ).IsSemisentence (3:M) (π₁ (makeReader b s p a)) ∧
      (ℒₒᵣ).IsSemisentence 3 (π₂ (makeReader b s p a)) := by
  induction a using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa only [makeReader_zero,pi₁_pair,pi₂_pair] using And.intro hb hb
  case succ a ih =>
    rw [makeReader_succ,pi₁_pair,pi₂_pair]
    exact ⟨sigmaStep_closed hs ih.2,piStep_closed hp ih.1⟩

theorem reader_closed (a : M) :
    (ℒₒᵣ).IsSemisentence (3:M) (sigmaReaderCode a) ∧
      (ℒₒᵣ).IsSemisentence 3 (piReaderCode a) :=
  makeReader_closed a (.quote baseReader) (.quote sigmaGuard) (.quote piGuardNeg)

theorem satCode_closed (a : M) : (ℒₒᵣ).IsSemisentence (2:M) (satCode a) := by
  have hf := (Language.IsSemisentence.quote (V := M) frontGraph.val).subst
    (frontArgs_wellFormed a) (frontArgs_shift a)
  have hs := (reader_closed a).1.subst (readerArgs_wellFormed (M := M)) readerArgs_shift
  have he : (2:M)+1+1 = 4 := by norm_num
  rw [satCode]
  apply Language.IsSemisentence.exs_iff.mpr
  apply Language.IsSemisentence.exs_iff.mpr
  rw [he]
  exact Language.IsSemisentence.and_iff.mpr ⟨hf,hs⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
