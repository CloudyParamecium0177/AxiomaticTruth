import PropSnd.NumeralRule.SlotChosenBits

namespace PropSnd.NumeralRule.SlotDirectCutoff
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open scoped LO.FirstOrder.Arithmetic
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open ATPortableBounded.SlotDictionary.Frozen.Data
open PropSnd.Arithmetic Marker
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 400000

theorem outerMatrix_read (row : MacroFormula 3) (w d p : V) :
    (outerMatrix row).holds ![w,d,p] ↔
    ∃ S < w+1, ∃ B < w+1, dpairDef.holds ![w,S,B] ∧ dbitDef.holds ![d,S] ∧
      (∃ f < B, dfstIdxDef.holds ![f,d] ∧ dinsertDef.holds ![f,p,0]) ∧
        (∀ i < S, dbitDef.holds ![i,S] → ∃ K < B, row.holds ![K,i,S]) := by
  simp only [outerMatrix,MacroFormula.holds,ATPortableBounded.Term.val,
    allLt_eval,mImp_eval,call2_eval,call3_eval,push]
  rfl

theorem outerMatrix_packed (row : MacroFormula 3) (d S B p : V) :
    (outerMatrix row).holds ![⟪S,B⟫,d,p] ↔
    d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {p} ∧
      ∀ i ∈ S, ∃ K < B, row.holds ![K,i,S] := by
  have single : (insert p 0 : V) = {p} := by
    apply mem_ext
    intro z
    simp [← emptyset_def]
  rw [outerMatrix_read]
  simp [dpairDef_exact,dbitDef_exact,dfstIdxDef_exact,dinsertDef_exact,single,← le_iff_lt_succ]
  intro _
  constructor
  · rintro ⟨⟨hb,hf⟩,h⟩
    exact ⟨hf ▸ hb,hf.symm,fun i hi => h i (lt_of_mem hi) hi⟩
  · rintro ⟨hb,hf,h⟩
    exact ⟨⟨hf ▸ hb,hf.symm⟩,fun i _ hi => h i hi⟩

theorem outerMarker_read (row : MacroFormula 3) (x : V) :
    (outerMarker row).holds ![x] ↔ ∃ d < x+1, ∃ w < x+1,
      dpairDef.holds ![x,d,w] ∧ (outerMatrix row).holds ![w,d,13] := by
  simp only [outerMarker,MacroFormula.holds,ATPortableBounded.Term.val,call3_eval,
    push,dnat_val,Nat.cast_ofNat]
  rfl

theorem outerMarker_packed (row : MacroFormula 3) (d S B : V) :
    (outerMarker row).holds ![⟪d,⟪S,B⟫⟫] ↔
    d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
      ∀ i ∈ S, ∃ K < B, row.holds ![K,i,S] := by
  rw [outerMarker_read]
  simp [dpairDef_exact,outerMatrix_packed,← le_iff_lt_succ]

attribute [local irreducible] chosen Sources.leaves shell

theorem chosenMarker_iff (x : V) :
    chosenMarker.holds ![x] ↔ dictionaryHit chosen x := by
  have h : ⟪π₁ x,⟪π₁ (π₂ x),π₂ (π₂ x)⟫⟫ = x := by rw [pair_unpair,pair_unpair]
  rw [chosenMarker,MacroFormula.expand_holds,← h]
  simp only [outerMarker_packed,dictionaryHit,pi₁_pair,pi₂_pair]

#print axioms outerMatrix_read
#print axioms outerMatrix_packed
#print axioms outerMarker_read
#print axioms outerMarker_packed
#print axioms chosenMarker_iff

attribute [local irreducible] chosenMarker chosenTest

theorem chosenMarker_eval (x : V) :
    chosenTest.eval x = 1 ↔ chosenMarker.holds ![x] :=
  (chosenTest_exact x).trans (chosenMarker_iff x).symm

theorem chosenMarker_least (n j : V) :
    (BoundedCutoff.inclusive chosenTest).eval n = j+1 ↔
      j ≤ n ∧ chosenMarker.holds ![j] ∧ ∀ i < j, ¬ chosenMarker.holds ![i] := by
  simp only [chosenTest_least,chosenMarker_iff]

theorem chosenMarker_native (x : Nat) :
    Native.run chosenTest x = 1 ↔ chosenMarker.holds ![x] :=
  (chosenTest_native x).trans (chosenMarker_iff x).symm

#print axioms chosenMarker_eval
#print axioms chosenMarker_native
#print axioms chosenMarker_least
end PropSnd.NumeralRule.SlotDirectCutoff
