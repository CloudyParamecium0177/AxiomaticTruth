import TruthLib.RigidityArithmeticUpperPrefixMerge
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth

/-! Capture-aware matrix substitutions determined by a merged schedule.
At a matrix, de Bruijn binder indices run opposite to outer-to-inner
prefix ordinals. Ambient variables move beyond all merged binders.
The ordinary native substitution algorithm lifts this vector through
every bounded quantifier within the matrix. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def posBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y s. y = 0”
  adjoin := .mkSigma “y x v ih s. ∃ k, !pi₁Def k x ∧
    ((k = s ∧ y = 0) ∨ (k ≠ s ∧ y = ih+1))”

private noncomputable def posConstruction : VecRec.Construction M posBlueprint where
  nil _ := 0
  adjoin p x _ ih := if π₁ x = p 0 then 0 else ih+1
  nil_defined := .mk fun v => by simp [posBlueprint]
  adjoin_defined := .mk fun v => by
    simp [posBlueprint]
    by_cases h : π₁ (v 1) = v 4
    · simp_all
    · simp_all

/-- First outer-to-inner position of the old absolute slot, or length
if the slot does not occur. -/
noncomputable def position (o j : M) : M := posConstruction.result ![j] o

def positionGraph : 𝚺ᴬ₁.Semisentence 3 := posBlueprint.resultDef

instance position.definable : 𝚺ᴬ₁-Function₂ (position : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (position : M → M → M) via positionGraph from
    .mk fun v => by simpa [position,positionGraph,Matrix.constant_eq_singleton] using
      (posConstruction (M := M)).eval_resultDef v).to_definable

@[simp] theorem position_nil (j : M) : position 0 j = 0 := by simp [position,posConstruction]

@[simp] theorem position_adjoin (x o j : M) :
    position (x ∷ o) j = if slot x = j then 0 else position o j+1 := by
  simp [position,posConstruction,slot]

theorem position_spec (o j : M) (h : ∃ i < len o, slot o.[i] = j) :
    position o j < len o ∧ slot o.[position o j] = j := by
  induction o using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp at h
  case adjoin x o ih =>
    rw [position_adjoin]
    by_cases hx : slot x = j
    · simp [hx]
    · obtain ⟨k,hk,he⟩ := h
      rcases zero_or_succ k with rfl | ⟨k,rfl⟩
      · exact False.elim (hx (by simpa using he))
      · have hh := ih ⟨k,by simpa using hk,by simpa using he⟩
        simpa [hx] using hh

noncomputable def image (o off old i : M) : M := by
  classical
  exact if i < old then len o - (position o (off+(old-(i+1)))+1)
    else len o + (i-old)

private noncomputable def imageGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “z o off old i. ∃ l d e, !lenDef l o ∧ !subDef d old (i+1) ∧ !subDef e i old ∧
    ((i < old ∧ ∃ j, !positionGraph j o (off+d) ∧ !subDef z l (j+1)) ∨
      (old ≤ i ∧ z = l+e))”

private theorem eval_positionGraph (p o j : M) :
    positionGraph.val.Eval ![p,o,j] Empty.elim ↔ p = position o j := by
  simpa [position,positionGraph,Matrix.constant_eq_singleton] using
    (posConstruction (M := M)).eval_resultDef ![p,o,j]

private theorem eval_imageGraph (z o off old i : M) :
    imageGraph.val.Eval ![z,o,off,old,i] Empty.elim ↔ z = image o off old i := by
  simp [imageGraph,eval_positionGraph,image]
  by_cases h : i < old
  · simp [h]
  · simp [h,le_of_not_gt h]

instance image.definable :
    𝚺ᴬ₁-Function₄ (image : M → M → M → M → M) :=
  (show 𝚺ᴬ₁-Function₄ (image : M → M → M → M → M) via imageGraph from .mk fun v =>
    by
      have h : (![v 0,v 1,v 2,v 3,v 4] : Fin 5 → M) = v := by
        apply funext
        simp [Fin.forall_fin_succ]
      rw [←h]
      exact eval_imageGraph (v 0) (v 1) (v 2) (v 3) (v 4)).to_definable

private noncomputable def imageBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z o off old. z = 0”
  succ := .mkSigma “z y i o off old. ∃ j b, !imageGraph j o off old i ∧
    !qqBvarDef b j ∧ !concatDef z y b”

private noncomputable def imageConstruction : PR.Construction M imageBlueprint where
  zero _ := 0
  succ p i y := concat y (^#(image (p 0) (p 1) (p 2) i))
  zero_defined := .mk fun v => by simp [imageBlueprint]
  succ_defined := .mk fun v => by
    have he (x : M) : (FirstOrder.Semiterm.val (L := ℒₒᵣ) ((^#x : M) :> x :> v)
        Empty.elim ∘ ![#1,#5,#6,#7,#4]) = ![x,v 3,v 4,v 5,v 2] := by
      apply funext; simp [Fin.forall_fin_succ]
    simp [imageBlueprint,eval_imageGraph,he]

noncomputable def embeddingVector (o off old n : M) : M :=
  imageConstruction.result ![o,off,old] n

instance embeddingVector.definable :
    𝚺ᴬ₁-Function₄ (embeddingVector : M → M → M → M → M) := by
  let G : 𝚺ᴬ₁.Semisentence 5 := imageBlueprint.resultDef.rew
    (Rew.subst ![#0,#4,#1,#2,#3])
  refine (show 𝚺ᴬ₁-Function₄ (embeddingVector : M → M → M → M → M) via G from .mk fun v => ?_).to_definable
  have he : (fun x : Fin 3 => FirstOrder.Semiterm.val (L := ℒₒᵣ) v
      Empty.elim (![#1,#2,#3] x)) = ![v 1,v 2,v 3] := by
    apply funext; simp [Fin.forall_fin_succ]
  simp [G,embeddingVector,(imageConstruction (M := M)).result_defined_iff,he]

@[simp] theorem embeddingVector_zero (o off old : M) : embeddingVector o off old 0 = 0 := by
  simp [embeddingVector,imageConstruction]

@[simp] theorem embeddingVector_succ (o off old n : M) :
    embeddingVector o off old (n+1) =
      concat (embeddingVector o off old n) (^#(image o off old n)) := by
  simp [embeddingVector,imageConstruction]

@[simp] theorem embeddingVector_len (o off old n : M) : len (embeddingVector o off old n) = n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

theorem embeddingVector_nth (o off old n i : M) (hi : i < n) :
    (embeddingVector o off old n).[i] = ^#(image o off old i) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp at hi
  case succ n ih =>
    rw [embeddingVector_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hn | rfl
    · rw [concat_nth_lt _ _ (by simpa using hn),ih hn]
    · rw [concat_nth_len' _ _ (by simp)]

private theorem image_lt {o off old n i : M}
    (h : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) (hi : i < old+n) :
    image o off old i < len o+n := by
  unfold image
  by_cases ho : i < old
  · simp only [ho,ite_true]
    have hi' : old-(i+1) < old := by
      have he : old-(i+1)+1 = old-i := by
        simpa using (Arithmetic.sub_succ_add_succ ho (0:M))
      exact (lt_add_one _).trans_le (he.trans_le (Arithmetic.sub_le_self old i))
    have hp := (position_spec o _ (h _ hi')).1
    have ht : len o - (position o (off+(old-(i+1)))+1) + 1 = len o - position o (off+(old-(i+1))) := by
      simpa using (Arithmetic.sub_succ_add_succ hp (0:M))
    exact (lt_add_one _).trans_le (ht ▸ (Arithmetic.sub_le_self _ _).trans le_self_add)
  · simp only [ho,ite_false]
    have hn : i-old < n := (tsub_lt_iff_left (le_of_not_gt ho)).mpr hi
    simpa [add_comm] using (add_lt_add_left hn (len o))

theorem embeddingVector_wellFormed {o off old n : M}
    (h : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) :
    IsSemitermVec ℒₒᵣ (old+n) (len o+n) (embeddingVector o off old (old+n)) := by
  apply IsSemitermVec.iff.mpr ⟨by simp,?_⟩
  intro i hi
  rw [embeddingVector_nth _ _ _ _ _ hi]
  exact IsSemiterm.bvar.mpr (image_lt h hi)

theorem leftMatrix_slots (v w n : M) :
    IsSemitermVec ℒₒᵣ (len v+n) (len v+len w+n)
      (embeddingVector (schedule v w) 0 (len v) (len v+n)) := by
  rw [← schedule_len v w]
  apply embeddingVector_wellFormed
  intro i hi
  obtain ⟨t,ht,he⟩ := (schedule_covers v w).1 i hi
  exact ⟨t,ht,by simp [he]⟩

theorem rightMatrix_slots (v w n : M) :
    IsSemitermVec ℒₒᵣ (len w+n) (len v+len w+n)
      (embeddingVector (schedule v w) (len v) (len w) (len w+n)) := by
  rw [← schedule_len v w]
  apply embeddingVector_wellFormed
  intro i hi
  obtain ⟨t,ht,he⟩ := (schedule_covers v w).2 i hi
  exact ⟨t,ht,by simp [he]⟩

theorem leftMatrix_disquotation (v w n e p : M) (hp : IsSemiformula ℒₒᵣ (len v+n) p)
    (hd : IsBounded p) :
    let vec := embeddingVector (schedule v w) 0 (len v) (len v+n)
    BoundedSatisfied e (subst ℒₒᵣ vec p) ↔ BoundedSatisfied (termValVec e (len v+n) vec) p :=
  BoundedSatisfied.subst (leftMatrix_slots v w n) hp hd

theorem rightMatrix_disquotation (v w n e p : M) (hp : IsSemiformula ℒₒᵣ (len w+n) p)
    (hd : IsBounded p) :
    let vec := embeddingVector (schedule v w) (len v) (len w) (len w+n)
    BoundedSatisfied e (subst ℒₒᵣ vec p) ↔ BoundedSatisfied (termValVec e (len w+n) vec) p :=
  BoundedSatisfied.subst (rightMatrix_slots v w n) hp hd

/-- Inverse lookup of the new bound-variable index at the actual old
outer slot. The lookup is within the merged prefix, not merely below
the larger scope that includes ambient variables. -/
theorem image_bound_slot {o off old i : M}
    (h : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) (hi : i < old) :
    image o off old i < len o ∧
      slot o.[len o-(image o off old i+1)] = off+(old-(i+1)) := by
  let j := position o (off+(old-(i+1)))
  have hstep : old-(i+1)+1 = old-i := by simpa using (Arithmetic.sub_succ_add_succ hi (0:M))
  have ht : old-(i+1) < old :=
    (lt_add_one _).trans_le (hstep.trans_le (Arithmetic.sub_le_self _ _))
  obtain ⟨hj,hv⟩ := position_spec o _ (h _ ht)
  have he : image o off old i = len o-(j+1) := by simp [image,hi,j]
  have hstep' : len o-(j+1)+1 = len o-j := by
    simpa using (Arithmetic.sub_succ_add_succ hj (0:M))
  have inv : len o-(len o-j) = j := Arithmetic.sub_remove_left
    (Arithmetic.sub_spec_of_ge hj.le)
  rw [he,hstep',inv]
  exact ⟨(lt_add_one _).trans_le (hstep'.trans_le (Arithmetic.sub_le_self _ _)),hv⟩

theorem image_ambient_slot {o off old i : M} (hi : old ≤ i) :
    image o off old i = len o + (i-old) := by simp [image,not_lt_of_ge hi]

theorem embeddingVector_termVal_nth {o off old n e i : M}
    (h : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) (hi : i < old+n) :
    (termValVec e (old+n) (embeddingVector o off old (old+n))).[i] =
      e.[image o off old i] := by
  rw [nth_termValVec (embeddingVector_wellFormed h).isUTerm hi,
    embeddingVector_nth _ _ _ _ _ hi,termVal_bvar]


noncomputable def embeddingVectorGraph : 𝚺ᴬ₁.Semisentence 5 :=
  imageBlueprint.resultDef.rew (Rew.subst ![#0,#4,#1,#2,#3])

theorem embeddingVectorGraph_iff (e o off old n : M) :
    embeddingVectorGraph.val.Eval ![e,o,off,old,n] Empty.elim ↔ e = embeddingVector o off old n := by
  have he : (o :> off :> fun _ : Fin 1 => old) = (![o,off,old] : Fin 3 → M) := by
    apply funext
    simp [Fin.forall_fin_succ]
  simp [embeddingVectorGraph,embeddingVector,(imageConstruction (M := M)).result_defined_iff,
    Matrix.comp_vecCons',he]

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
