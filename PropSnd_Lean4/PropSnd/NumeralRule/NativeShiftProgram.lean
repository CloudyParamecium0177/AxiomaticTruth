import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Basic
import PropSnd.NumeralRule.NativeAbsTermProgram

namespace PropSnd.NumeralRule.NativeShiftProgram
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
  .condEq tag .zero k
    (.condEq tag .one (mk 1 (.plus r .one))
      (.condEq tag (.constant 2) (mk 2 (.pair n (.pair f (.call mapVecP (.pair v acc))))) .zero))

def shiftTermP : Program := byCode trow .arg .zero

def shiftTermOut (t : V) : V := shiftTermP.eval t

theorem shiftTermP_primrec : Primrec (Native.run shiftTermP) := Native.run_primrec _

private theorem tRow (t : V) : shiftTermOut t = trow.eval ⟪t,⟪tab trow t (0:V),0⟫⟫ := by
  unfold shiftTermOut shiftTermP
  rw [eval_below]
  simp

private theorem tPrev (t i : V) (h : i<t) : nth (tab trow t (0:V)) i = shiftTermOut i := by
  rw [tab_entry _ _ _ _ h,tRow]

theorem shiftTermOut_exact (t : V) (ht : IsUTerm ℒₒᵣ t) : shiftTermOut t = termShift ℒₒᵣ t := by
  suffices H : ∀ b : V, ∀ t<b, IsUTerm ℒₒᵣ t → shiftTermOut t = termShift ℒₒᵣ t from H (t+1) t (lt_add_one _) ht
  apply paInd
  · unfold shiftTermOut
    arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t hlt h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with hl | rfl
    · exact ih _ hl h
    rcases h.case with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [termShift_bvar (L:=ℒₒᵣ),tRow]
      generalize tab trow (^#z) (0:V) = H
      simp [trow,Program.k,qqBvar]
    · rw [termShift_fvar (L:=ℒₒᵣ),tRow]
      generalize tab trow (^&z) (0:V) = H
      simp [trow,Program.k,qqFvar,show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]
    · have hx : shiftTermOut (^func k f v) = ^func k f (mapVec v (tab trow (^func k f v) 0)) := by
        rw [tRow]
        generalize tab trow (^func k f v) (0:V) = H
        simp [trow,Program.k,Program.acc,qqFunc,mapVec,
          show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
          show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]
      rw [hx,termShift_func hf hv]
      congr 1
      apply nth_ext
      · rw [mapVec_len,len_termShiftVec hv,hv.1]
      · intro i hi
        rw [mapVec_len] at hi
        have hki : i<k := hv.1.symm ▸ hi
        have hil : nth v i < ^func k f v := nth_lt_qqFunc_of_lt hi
        rw [mapVec_nth _ _ _ hi,tPrev _ _ hil,nth_termShiftVec hv hki]
        exact ih _ hil (hv.2 _ hki)

def shiftVecP : Program := .call mapVecP (.pair .arg (Program.table trow .arg .zero))

def shiftVecOut (v : V) : V := shiftVecP.eval v

theorem shiftVecOut_exact (v k : V) (hv : IsUTermVec ℒₒᵣ k v) : shiftVecOut v = termShiftVec ℒₒᵣ k v := by
  have he : shiftVecOut v = mapVec v (tab trow v 0) := by
    simp [shiftVecOut,shiftVecP,mapVec,Program.table,Program.tab,loop]
  rw [he]
  apply nth_ext
  · rw [mapVec_len,len_termShiftVec hv,hv.1]
  · intro i hi
    rw [mapVec_len] at hi
    have hki : i<k := hv.1.symm ▸ hi
    rw [mapVec_nth _ _ _ hi,tPrev _ _ (nth_lt_self hi),nth_termShiftVec hv hki]
    exact shiftTermOut_exact _ (hv.2 _ hki)

private def frow : Program :=
  let data := .minus k .one
  let i := .fst data
  let z := .snd data
  let lookup := fun p => Program.entry acc p
  let tag := fun j p => Program.plus (.pair (.constant j) p) .one
  let check := fun j p q => Program.condEq i (.constant j) p q
  let args := .pair (.fst z) (.pair (.fst (.snd z)) (.call shiftVecP (.snd (.snd z))))
  check 0 (tag 0 args) (check 1 (tag 1 args)
    (check 2 (tag 2 .zero) (check 3 (tag 3 .zero)
      (check 4 (tag 4 (.pair (lookup (.fst z)) (lookup (.snd z))))
        (check 5 (tag 5 (.pair (lookup (.fst z)) (lookup (.snd z))))
          (check 6 (tag 6 (lookup z)) (check 7 (tag 7 (lookup z)) .zero)))))))

def shiftFormulaP : Program := byCode frow .arg .zero
def shiftFormulaOut (p : V) : V := shiftFormulaP.eval p

theorem shiftFormulaP_primrec : Primrec (Native.run shiftFormulaP) := Native.run_primrec _

private theorem fRow (p : V) :
    shiftFormulaOut p = frow.eval ⟪p,⟪tab frow p (0:V),0⟫⟫ := by
  unfold shiftFormulaOut shiftFormulaP
  rw [eval_below]
  simp

private theorem fPrev (p i : V) (h : i<p) : nth (tab frow p (0:V)) i = shiftFormulaOut i := by
  rw [tab_entry _ _ _ _ h,fRow]

theorem shiftFormulaOut_exact (p : V) (hp : IsUFormula ℒₒᵣ p) :
    shiftFormulaOut p = shift ℒₒᵣ p := by
  suffices H : ∀ b : V, ∀ p<b, IsUFormula ℒₒᵣ p → shiftFormulaOut p = shift ℒₒᵣ p from H (p+1) p (lt_add_one _) hp
  apply paInd
  · unfold shiftFormulaOut
    arith_def
  · intro p h; exact (not_lt_of_ge (zero_le p) h).elim
  · intro b ih p hlt h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hlt) with hl | rfl
    · exact ih _ hl h
    rcases h.case with (⟨k,r,v,hR,hv,rfl⟩ | ⟨k,r,v,hR,hv,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · rw [shift_rel hR hv,fRow]
      generalize tab frow (^rel k r v) (0:V) = H
      simp [frow,qqRel,Program.k,show shiftVecP.eval v = termShiftVec ℒₒᵣ k v from shiftVecOut_exact v k hv]
    · rw [shift_nrel hR hv,fRow]
      generalize tab frow (^nrel k r v) (0:V) = H
      simp [frow,qqNRel,Program.k,show shiftVecP.eval v = termShiftVec ℒₒᵣ k v from shiftVecOut_exact v k hv,
        show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]
    · rw [shift_verum (L:=ℒₒᵣ),fRow]
      generalize tab frow (^⊤ : V) (0:V) = H
      simp [frow,qqVerum,Program.k,
        show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
        show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]
    · rw [shift_falsum (L:=ℒₒᵣ),fRow]
      generalize tab frow (^⊥ : V) (0:V) = H
      simp [frow,qqFalsum,Program.k,
        show (3:V)≠0 by exact_mod_cast (by decide : (3:ℕ)≠0),
        show (3:V)≠1 by exact_mod_cast (by decide : (3:ℕ)≠1)]
    · have l := (fPrev _ p (lt_K!_left p q)).trans (ih _ (lt_K!_left p q) hp)
      have r := (fPrev _ q (lt_K!_right p q)).trans (ih _ (lt_K!_right p q) hq)
      rw [shift_and hp hq,fRow]
      generalize tab frow (p ^⋏ q) (0:V) = H at l r ⊢
      simp [frow,qqAnd,Program.k,Program.acc,l,r,
        show (4:V)≠0 by exact_mod_cast (by decide : (4:ℕ)≠0),
        show (4:V)≠1 by exact_mod_cast (by decide : (4:ℕ)≠1)]
    · have l := (fPrev _ p (lt_or_left p q)).trans (ih _ (lt_or_left p q) hp)
      have r := (fPrev _ q (lt_or_right p q)).trans (ih _ (lt_or_right p q) hq)
      rw [shift_or hp hq,fRow]
      generalize tab frow (p ^⋎ q) (0:V) = H at l r ⊢
      simp [frow,qqOr,Program.k,Program.acc,l,r,
        show (5:V)≠0 by exact_mod_cast (by decide : (5:ℕ)≠0),
        show (5:V)≠1 by exact_mod_cast (by decide : (5:ℕ)≠1)]
    · have l := (fPrev _ p (lt_forall p)).trans (ih _ (lt_forall p) hp)
      rw [shift_all hp,fRow]
      generalize tab frow (^∀ p) (0:V) = H at l ⊢
      simp [frow,qqAll,Program.k,Program.acc,l,
        show (6:V)≠0 by exact_mod_cast (by decide : (6:ℕ)≠0),
        show (6:V)≠1 by exact_mod_cast (by decide : (6:ℕ)≠1)]
    · have l := (fPrev _ p (lt_exists p)).trans (ih _ (lt_exists p) hp)
      rw [shift_ex hp,fRow]
      generalize tab frow (^∃ p) (0:V) = H at l ⊢
      simp [frow,qqEx,Program.k,Program.acc,l,
        show (7:V)≠0 by exact_mod_cast (by decide : (7:ℕ)≠0),
        show (7:V)≠1 by exact_mod_cast (by decide : (7:ℕ)≠1)]

private def setRow : Program :=
  .condEq (.ins k par) par (.ins (.call shiftFormulaP k) acc) acc

private def setPrefix (s n : V) : V := (Program.recN .zero setRow).eval ⟪n,s⟫

theorem setPrefix_mem (s n y : V) :
    y∈setPrefix s n ↔ ∃ j<n, j∈s ∧ y=shiftFormulaOut j := by
  induction n using paInd
  · unfold setPrefix shiftFormulaOut
    arith_def
  case z =>
    simp only [setPrefix,eval_rec_zero,eval_zero]
    simp
  case step n ih =>
    have hr : setPrefix s (n+1) =
        if n∈s then insert (shiftFormulaOut n) (setPrefix s n) else setPrefix s n := by
      unfold setPrefix
      rw [eval_rec_succ]
      simp [setRow,Program.k,Program.acc,Program.par,shiftFormulaOut,(show insert n s=s ↔ n∈s from ⟨fun h => h ▸ mem_bitInsert_iff.mpr (.inl rfl),insert_eq_self_of_mem⟩)]
    rw [hr]
    constructor
    · intro hy
      by_cases hm : n∈s
      · rw [if_pos hm] at hy
        rcases mem_bitInsert_iff.mp hy with e | e
        · exact ⟨n,lt_add_one n,hm,e⟩
        · obtain ⟨j,hj,hjs,hEq⟩ := ih.mp e
          exact ⟨j,hj.trans (lt_add_one n),hjs,hEq⟩
      · rw [if_neg hm] at hy
        obtain ⟨j,hj,hjs,hEq⟩ := ih.mp hy
        exact ⟨j,hj.trans (lt_add_one n),hjs,hEq⟩
    · rintro ⟨j,hj,hjs,hEq⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | rfl
      · have hm := ih.mpr ⟨j,h,hjs,hEq⟩
        split
        · exact mem_bitInsert_iff.mpr (.inr hm)
        · exact hm
      · rw [if_pos hjs]
        exact mem_bitInsert_iff.mpr (.inl hEq)

def shiftSetP : Program := .call (.recN .zero setRow) (.pair .arg .arg)

theorem shiftSetP_primrec : Primrec (Native.run shiftSetP) := Native.run_primrec _

theorem shiftSetP_exact (s : V) (hs : IsFormulaSet ℒₒᵣ s) :
    shiftSetP.eval s = setShift ℒₒᵣ s := by
  have he : shiftSetP.eval s = setPrefix s s := by simp [shiftSetP,setPrefix]
  rw [he]
  apply mem_ext
  intro y
  rw [setPrefix_mem,mem_setShift_iff (L:=ℒₒᵣ)]
  constructor
  · rintro ⟨j,_,hm,rfl⟩
    exact ⟨j,hm,shiftFormulaOut_exact j (hs _ hm).isUFormula⟩
  · rintro ⟨j,hm,rfl⟩
    exact ⟨j,lt_of_mem hm,hm,(shiftFormulaOut_exact j (hs _ hm).isUFormula).symm⟩

end
end PropSnd.NumeralRule.NativeShiftProgram
