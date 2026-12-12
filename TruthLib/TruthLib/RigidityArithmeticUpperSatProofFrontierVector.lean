import TruthLib.RigidityArithmeticUpperSatProofFrontierArithmetic

/-! Actual internally coded syntactic vectors at a mixed-prefix frontier. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 620000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def FrontierVec (pos : M → M → M) (o off old used i n x : M) : Prop :=
  len x = old+n ∧ ∀ j<old+n, x.[j] = frontierSlot pos o off old used i j

variable {pos : M → M → M}

theorem FrontierVec.typed {o off old used i n x : M} (h : FrontierVec pos o off old used i n x) :
    IsSemitermVec ℒₒᵣ (old+n) (old-used) x :=
  IsSemitermVec.iff.mpr ⟨h.1,fun j hj => by
    rw [h.2 j hj]
    exact frontierSlot_typed pos _ _ _ _ _ _⟩

theorem FrontierVec.unselected {o off old used i n x y : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old used (i+1) n y)
    (hPos : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1))) < i) :
    termShiftVec ℒₒᵣ (old+n) x = y := by
  apply nth_ext' (old+n) (len_termShiftVec hx.typed.isUTerm) hy.1
  intro j hj
  rw [nth_termShiftVec hx.typed.isUTerm hj,hx.2 j hj,hy.2 j hj]
  exact frontierSlot_unselected pos hPos

theorem FrontierVec.selected {o off old used i n x y : M}
    (hx : FrontierVec pos o off old used i n x) (hy : FrontierVec pos o off old (used+1) (i+1) n y)
    (hu : used<old) (hPos : pos o (off+used)=i)
    (hOld : ∀ j, old-used ≤ j → j<old → pos o (off+(old-(j+1)))<i) :
    termSubstVec ℒₒᵣ (old+n) (frontierFreshVec (old-(used+1))) (termShiftVec ℒₒᵣ (old+n) x) = y := by
  have hX := hx.typed.termShiftVec.isUTerm
  apply nth_ext' (old+n) (len_termSubstVec hX) hy.1
  intro j hj
  rw [nth_termSubstVec hX hj,nth_termShiftVec hx.typed.isUTerm hj,hx.2 j hj,hy.2 j hj]
  exact frontierSlot_selected pos hu hPos hOld

private def FrontierEntry (pos : M → M → M) (o off old used i j y : M) : Prop :=
  (j<old-used ∧ y = ^#j) ∨
  (old-used≤j ∧ j<old ∧ y = ^&(i-(pos o (off+(old-(j+1)))+1))) ∨
  (old≤j ∧ y = ^&(i+(j-old)))

private theorem frontierEntry_iff (pos : M → M → M) (o off old used i j y : M) :
    FrontierEntry pos o off old used i j y ↔ y = frontierSlot pos o off old used i j := by
  rcases lt_or_ge j (old-used) with h | h
  · have h' := h.trans_le (Arithmetic.sub_le_self old used)
    simp [FrontierEntry,h,not_le.mpr h,not_le.mpr h',frontierSlot_pending pos h]
  · rcases lt_or_ge j old with hj | hj
    · simp [FrontierEntry,h,hj,not_lt.mpr h,not_le.mpr hj,frontierSlot_consumed pos h hj]
    · simp [FrontierEntry,h,hj,not_lt.mpr h,not_lt.mpr hj,frontierSlot_ambient pos hj]

theorem exists_frontierVec (hp : 𝚺ᴬ₁-Function₂ pos) (o off old used i n : M) :
    ∃ x, FrontierVec pos o off old used i n x := by
  let _ : 𝚺ᴬ₁-Function₂ pos := hp
  obtain ⟨x,hl,hC⟩ := sigmaOne_skolem_vec (R := FrontierEntry pos o off old used i)
    (by unfold FrontierEntry; definability) (l := old+n)
    (fun j _ => ⟨_,(frontierEntry_iff pos o off old used i j _).mpr rfl⟩)
  exact ⟨x,hl,fun j hj => (frontierEntry_iff pos o off old used i j _).mp (hC j hj)⟩

theorem frontierVec_definable (hp : 𝚺ᴬ₁-Function₂ pos) :
    𝚺ᴬ₁.Definable (fun a : Fin 7 → M => FrontierVec pos (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)) := by
  let _ : 𝚺ᴬ₁-Function₂ pos := hp
  simp only [FrontierVec,←frontierEntry_iff,FrontierEntry]
  definability

end TruthLib.RigidityArithmeticUpper.SatBlock
