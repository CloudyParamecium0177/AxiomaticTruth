import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Basic
import PropSnd.NumeralRule.NativeAbsTermProgram

namespace PropSnd.NumeralRule.NativeVectorSubstitution
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NativeAbstraction
open scoped LO.FirstOrder.Arithmetic Classical
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def trow : Program :=
  let a := .minus k .one
  let tag := .fst a
  let r := .snd a
  let n := .fst r
  let f := .fst (.snd r)
  let v := .snd (.snd r)
  let mk := fun i q => Program.plus (.pair (.constant i) q) .one
  .condEq tag .zero (mk 0 (.plus r .one))
    (.condEq tag .one k
      (.condEq tag (.constant 2) (mk 2 (.pair n (.pair f (.call mapVecP (.pair v acc))))) .zero))

def boundShiftTermP : Program := byCode trow .arg .zero

def boundShiftTermOut (t : V) : V := boundShiftTermP.eval t

theorem boundShiftTermP_primrec : Primrec (Native.run boundShiftTermP) := Native.run_primrec _

private theorem tRow (t : V) : boundShiftTermOut t = trow.eval ⟪t,⟪tab trow t (0:V),0⟫⟫ := by
  unfold boundShiftTermOut boundShiftTermP
  rw [eval_below]
  simp

private theorem tPrev (t i : V) (h : i<t) : nth (tab trow t (0:V)) i = boundShiftTermOut i := by
  rw [tab_entry _ _ _ _ h,tRow]

theorem boundShiftTermOut_exact (t : V) (ht : IsUTerm ℒₒᵣ t) : boundShiftTermOut t = termBShift ℒₒᵣ t := by
  suffices H : ∀ b : V, ∀ t<b, IsUTerm ℒₒᵣ t → boundShiftTermOut t = termBShift ℒₒᵣ t from H (t+1) t (lt_add_one _) ht
  apply paInd
  · unfold boundShiftTermOut
    arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hlt h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with hl | rfl
    · exact ih _ hl h
    rcases h.case with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [termBShift_bvar (L:=ℒₒᵣ),tRow]
      generalize tab trow (^#z) (0:V) = H
      simp [trow,Program.k,qqBvar]
    · rw [termBShift_fvar (L:=ℒₒᵣ),tRow]
      generalize tab trow (^&z) (0:V) = H
      simp [trow,Program.k,qqFvar,show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]
    · have hx : boundShiftTermOut (^func k f v) = ^func k f (mapVec v (tab trow (^func k f v) 0)) := by
        rw [tRow]
        generalize tab trow (^func k f v) (0:V) = H
        simp [trow,Program.k,Program.acc,qqFunc,mapVec,
          show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
          show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]
      rw [hx,termBShift_func hf hv]
      congr 1
      apply nth_ext
      · rw [mapVec_len,len_termBShiftVec hv,hv.1]
      · intro i hi
        rw [mapVec_len] at hi
        have hki : i<k := hv.1.symm ▸ hi
        have hil : nth v i < ^func k f v := nth_lt_qqFunc_of_lt hi
        rw [mapVec_nth _ _ _ hi,tPrev _ _ hil,nth_termBShiftVec hv hki]
        exact ih _ hil (hv.2 _ hki)

def boundShiftVecP : Program := .call mapVecP (.pair .arg (Program.table trow .arg .zero))

def boundShiftVecOut (v : V) : V := boundShiftVecP.eval v

theorem boundShiftVecOut_exact (v k : V) (hv : IsUTermVec ℒₒᵣ k v) : boundShiftVecOut v = termBShiftVec ℒₒᵣ k v := by
  have he : boundShiftVecOut v = mapVec v (tab trow v 0) := by
    simp [boundShiftVecOut,boundShiftVecP,mapVec,Program.table,Program.tab,loop]
  rw [he]
  apply nth_ext
  · rw [mapVec_len,len_termBShiftVec hv,hv.1]
  · intro i hi
    rw [mapVec_len] at hi
    have hki : i<k := hv.1.symm ▸ hi
    rw [mapVec_nth _ _ _ hi,tPrev _ _ (nth_lt_self hi),nth_termBShiftVec hv hki]
    exact boundShiftTermOut_exact _ (hv.2 _ hki)

private def srow : Program :=
  let a := .minus k .one
  let tag := .fst a
  let r := .snd a
  let n := .fst r
  let f := .fst (.snd r)
  let v := .snd (.snd r)
  let mk := fun i q => Program.plus (.pair (.constant i) q) .one
  .condEq tag .zero (.entry par r)
    (.condEq tag .one k
      (.condEq tag (.constant 2) (mk 2 (.pair n (.pair f (.call mapVecP (.pair v acc))))) .zero))

/-- Encode actual native term substitution, with packed input ⟪w,t⟫. -/
def substTermP : Program := byCode srow (.snd .arg) (.fst .arg)
def substTermOut (w t : V) : V := substTermP.eval ⟪w,t⟫
theorem substTermP_primrec : Primrec (Native.run substTermP) := Native.run_primrec _

private theorem sRow (w t : V) : substTermOut w t = srow.eval ⟪t,⟪tab srow t w,w⟫⟫ := by
  unfold substTermOut substTermP
  rw [eval_below]
  simp

private theorem sPrev (w t i : V) (h : i<t) : nth (tab srow t w) i = substTermOut w i := by
  rw [tab_entry _ _ _ _ h,sRow]

theorem substTermOut_exact (w t : V) (ht : IsUTerm ℒₒᵣ t) :
    substTermOut w t = termSubst ℒₒᵣ w t := by
  suffices H : ∀ b : V, ∀ t<b, IsUTerm ℒₒᵣ t → substTermOut w t = termSubst ℒₒᵣ w t from H (t+1) t (lt_add_one _) ht
  apply paInd
  · unfold substTermOut; arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hlt h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with hl | rfl
    · exact ih _ hl h
    rcases h.case with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [termSubst_bvar (L:=ℒₒᵣ),sRow]
      generalize tab srow (^#z) w = H
      simp [srow,Program.k,Program.par,qqBvar]
    · rw [termSubst_fvar (L:=ℒₒᵣ),sRow]
      generalize tab srow (^&z) w = H
      simp [srow,Program.k,qqFvar,show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]
    · have hx : substTermOut w (^func k f v) = ^func k f (mapVec v (tab srow (^func k f v) w)) := by
        rw [sRow]
        generalize tab srow (^func k f v) w = H
        simp [srow,Program.k,Program.acc,qqFunc,mapVec,
          show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
          show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]
      rw [hx,termSubst_func hf hv]
      congr 1
      apply nth_ext
      · rw [mapVec_len,len_termSubstVec hv,hv.1]
      · intro i hi
        rw [mapVec_len] at hi
        have hki : i<k := hv.1.symm ▸ hi
        have hil : nth v i < ^func k f v := nth_lt_qqFunc_of_lt hi
        rw [mapVec_nth _ _ _ hi,sPrev _ _ _ hil,nth_termSubstVec hv hki]
        exact ih _ hil (hv.2 _ hki)

/-- Input is ⟪substitution vector, term vector⟫. -/
def substVecP : Program :=
  .call mapVecP (.pair (.snd .arg) (Program.table srow (.snd .arg) (.fst .arg)))
def substVecOut (w v : V) : V := substVecP.eval ⟪w,v⟫

theorem substVecOut_exact (w v k : V) (hv : IsUTermVec ℒₒᵣ k v) :
    substVecOut w v = termSubstVec ℒₒᵣ k w v := by
  have he : substVecOut w v = mapVec v (tab srow v w) := by
    simp [substVecOut,substVecP,mapVec,Program.table,Program.tab,loop]
  rw [he]
  apply nth_ext
  · rw [mapVec_len,len_termSubstVec hv,hv.1]
  · intro i hi
    rw [mapVec_len] at hi
    have hki : i<k := hv.1.symm ▸ hi
    rw [mapVec_nth _ _ _ hi,sPrev _ _ _ (nth_lt_self hi),nth_termSubstVec hv hki]
    exact substTermOut_exact _ _ (hv.2 _ hki)

def qVecP : Program := .plus (.pair (.plus (.pair .zero .zero) .one) boundShiftVecP) .one

theorem qVecP_exact {k w : V} (h : IsUTermVec ℒₒᵣ k w) :
    qVecP.eval w = qVec ℒₒᵣ w := by
  have e : boundShiftVecP.eval w = termBShiftVec ℒₒᵣ (len w) w := by
    rw [←h.1]
    exact boundShiftVecOut_exact w k h
  simp [qVecP,qVec,qqBvar,adjoin_def,e]

end
end PropSnd.NumeralRule.NativeVectorSubstitution
