import PropSnd.NumeralRule.NativeAbsTermProgram
import PropSnd.NumeralRule.NativeBindStack

namespace PropSnd.NumeralRule.NativeOpen
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NativeAbstraction NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def termRowP : Program :=
  let u := .minus k .one
  let tag := .fst u
  let rest := .snd u
  let ar := .fst rest
  let fn := .fst (.snd rest)
  let vec := .snd (.snd rest)
  let native := fun j v => Program.plus (.pair (.constant j) v) .one
  .condEq tag .zero (.condEq rest (.fst par) (.snd par) k)
    (.condEq tag .one k
      (.condEq tag (.constant 2)
        (native 2 (.pair ar (.pair fn (.call mapVecP (.pair vec acc))))) .zero))

def openTermP : Program := byCode termRowP (.snd (.snd .arg)) (.pair (.fst .arg) (.fst (.snd .arg)))

def termOut (d x t : V) : V := openTermP.eval ⟪d,⟪x,t⟫⟫

theorem openTermP_primrec : Primrec (Native.run openTermP) := Native.run_primrec _

private theorem row_eq (d x t : V) :
    termOut d x t = termRowP.eval ⟪t,⟪tab termRowP t ⟪d,x⟫,⟪d,x⟫⟫⟫ := by
  unfold termOut openTermP
  rw [eval_below]
  simp

private theorem row_earlier (d x t i : V) (hi : i<t) :
    nth (tab termRowP t ⟪d,x⟫) i = termOut d x i := by
  rw [tab_entry _ _ _ _ hi,row_eq]

theorem termOut_bvar (d x z : V) : termOut d x (^#z) = if z=d then x else ^#z := by
  rw [row_eq]
  generalize tab termRowP (^#z) ⟪d,x⟫ = T
  simp [termRowP,qqBvar,Program.k,Program.par]

theorem termOut_fvar (d x z : V) : termOut d x (^&z) = ^&z := by
  rw [row_eq]
  generalize tab termRowP (^&z) ⟪d,x⟫ = T
  simp [termRowP,qqFvar,Program.k,Program.par,show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]

theorem termOut_func (d x k f v : V) :
    termOut d x (^func k f v) = ^func k f (mapVec v (tab termRowP (^func k f v) ⟪d,x⟫)) := by
  rw [row_eq]
  generalize tab termRowP (^func k f v) ⟪d,x⟫ = T
  simp [termRowP,qqFunc,Program.k,Program.acc,mapVec,
    show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
    show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]


theorem termOut_exact (d r w t : V) (hw : Stack d r w) (ht : IsSemiterm ℒₒᵣ (d+1) t) :
    termOut d r t = termSubst ℒₒᵣ w t := by
  suffices H : ∀ b : V, ∀ t<b, IsSemiterm ℒₒᵣ (d+1) t → termOut d r t = termSubst ℒₒᵣ w t from
    H (t+1) t (lt_add_one _) ht
  apply paInd
  · unfold termOut
    arith_def
  · intro t hl; exact (not_lt_of_ge (zero_le t) hl).elim
  · intro b ih t hl h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hl) with hlt | rfl
    · exact ih t hlt h
    rcases h.case with ⟨z,hz,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [termOut_bvar,termSubst_bvar (L:=ℒₒᵣ)]
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with h | rfl
      · rw [if_neg h.ne,hw.keep _ h]
      · rw [if_pos rfl,hw.value]
    · rw [termOut_fvar,termSubst_fvar (L:=ℒₒᵣ)]
    · rw [termOut_func,termSubst_func hf hv.isUTerm]
      congr 1
      apply nth_ext
      · rw [mapVec_len,len_termSubstVec hv.isUTerm,hv.isUTerm.1]
      · intro i hi
        rw [mapVec_len] at hi
        have hki : i<k := hv.isUTerm.1.symm ▸ hi
        have hil : nth v i < ^func k f v := nth_lt_qqFunc_of_lt hi
        rw [mapVec_nth _ _ _ hi,row_earlier _ _ _ _ hil,nth_termSubstVec hv.isUTerm hki]
        exact ih _ hil (hv.nth hki)

/-- Input layout: pair d (pair x vector). The vector itself strictly
bounds every entry, so one bounded term table covers the whole vector. -/
def openVecP : Program :=
  let v := Program.snd (.snd .arg)
  let dx := Program.pair (.fst .arg) (.fst (.snd .arg))
  let tbl := Program.table termRowP v dx
  .call mapVecP (.pair v tbl)

def vecOut (d x v : V) : V := openVecP.eval ⟪d,⟪x,v⟫⟫


theorem vecOut_exact (d r w k v : V) (hw : Stack d r w) (hv : IsSemitermVec ℒₒᵣ k (d+1) v) :
    vecOut d r v = termSubstVec ℒₒᵣ k w v := by
  have he : vecOut d r v = mapVec v (tab termRowP v ⟪d,r⟫) := by
    simp [vecOut,openVecP,mapVec,Program.table,Program.tab,loop]
  rw [he]
  apply nth_ext
  · rw [mapVec_len,len_termSubstVec hv.isUTerm,hv.isUTerm.1]
  · intro i hi
    rw [mapVec_len] at hi
    have hki : i<k := hv.isUTerm.1.symm ▸ hi
    rw [mapVec_nth _ _ _ hi,row_earlier _ _ _ _ (nth_lt_self hi),nth_termSubstVec hv.isUTerm hki]
    exact termOut_exact _ _ _ _ hw (hv.nth hki)

end
end PropSnd.NumeralRule.NativeOpen
