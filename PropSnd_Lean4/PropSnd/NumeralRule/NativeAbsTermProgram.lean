import PropSnd.NumeralRule.NativeAbstraction
import PropSnd.Arithmetic.PrimitiveRecursive

namespace PropSnd.NumeralRule.NativeAbstraction
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def mapVecP : Program :=
  loop (.length (.fst .arg)) .arg .zero (.snoc acc (.entry (.snd par) (.entry (.fst par) k)))

def mapVec (v H : V) : V := mapVecP.eval ⟪v,H⟫

private def mapPrefix (v H n : V) : V :=
  (Program.recN .zero (.snoc acc (.entry (.snd par) (.entry (.fst par) k)))).eval ⟪n,⟪v,H⟫⟫

private theorem mapPrefix_zero (v H : V) : mapPrefix v H 0 = 0 := by simp [mapPrefix]
private theorem mapPrefix_succ (v H n : V) :
    mapPrefix v H (n+1) = concat (mapPrefix v H n) (nth H (nth v n)) := by
  simp [mapPrefix,Program.eval_rec_succ,Program.k,Program.acc,Program.par]

private theorem mapPrefix_len (v H n : V) : len (mapPrefix v H n) = n := by
  induction n using paInd
  · unfold mapPrefix; arith_def
  case z => simp [mapPrefix_zero]
  case step n ih => rw [mapPrefix_succ]; simp [ih]

private theorem mapPrefix_nth (v H n : V) : ∀ i<n, nth (mapPrefix v H n) i = nth H (nth v i) := by
  induction n using paInd
  · unfold mapPrefix; arith_def
  case z => simp
  case step n ih =>
    intro i hi
    rw [mapPrefix_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · rw [concat_nth_lt _ _ (by simpa [mapPrefix_len] using h)]
      exact ih i h
    · exact concat_nth_len' _ _ (mapPrefix_len _ _ _)

theorem mapVec_len (v H : V) : len (mapVec v H)=len v := by
  have he : mapVec v H = mapPrefix v H (len v) := by simp [mapVec,mapVecP,mapPrefix,loop]
  rw [he,mapPrefix_len]

theorem mapVec_nth (v H i : V) (hi : i<len v) :
    nth (mapVec v H) i = nth H (nth v i) := by
  have he : mapVec v H = mapPrefix v H (len v) := by simp [mapVec,mapVecP,mapPrefix,loop]
  rw [he,mapPrefix_nth v H _ i hi]

private def termRowP : Program :=
  let u := .minus k .one
  let tag := .fst u
  let rest := .snd u
  let ar := .fst rest
  let fn := .fst (.snd rest)
  let vec := .snd (.snd rest)
  let native := fun j v => Program.plus (.pair (.constant j) v) .one
  .condEq tag .zero k
    (.condEq tag .one (.condEq rest (.snd par) (native 0 (.fst par)) k)
      (.condEq tag (.constant 2)
        (native 2 (.pair ar (.pair fn (.call mapVecP (.pair vec acc))))) .zero))

def absTermP : Program := byCode termRowP (.snd (.snd .arg)) (.pair (.fst .arg) (.fst (.snd .arg)))

def termOut (d x t : V) : V := absTermP.eval ⟪d,⟪x,t⟫⟫

theorem absTermP_primrec : Primrec (Native.run absTermP) := Native.run_primrec _

private theorem row_eq (d x t : V) :
    termOut d x t = termRowP.eval ⟪t,⟪tab termRowP t ⟪d,x⟫,⟪d,x⟫⟫⟫ := by
  unfold termOut absTermP
  rw [eval_below]
  simp

private theorem row_earlier (d x t i : V) (hi : i<t) :
    nth (tab termRowP t ⟪d,x⟫) i = termOut d x i := by
  rw [tab_entry _ _ _ _ hi,row_eq]

theorem termOut_bvar (d x z : V) : termOut d x (^#z) = ^#z := by
  rw [row_eq]
  generalize tab termRowP (^#z) ⟪d,x⟫ = T
  simp [termRowP,qqBvar,Program.k]

theorem termOut_fvar (d x z : V) : termOut d x (^&z) = if z=x then ^#d else ^&z := by
  rw [row_eq]
  generalize tab termRowP (^&z) ⟪d,x⟫ = T
  simp [termRowP,qqFvar,qqBvar,Program.k,Program.par,show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]

theorem termOut_func (d x k f v : V) :
    termOut d x (^func k f v) = ^func k f (mapVec v (tab termRowP (^func k f v) ⟪d,x⟫)) := by
  rw [row_eq]
  generalize tab termRowP (^func k f v) ⟪d,x⟫ = T
  simp [termRowP,qqFunc,Program.k,Program.acc,mapVec,
    show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
    show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]

theorem termOut_exact (d x t : V) (ht : IsUTerm ℒₒᵣ t) : termOut d x t = absTerm d x t := by
  suffices H : ∀ b : V, ∀ t<b, IsUTerm ℒₒᵣ t → termOut d x t = absTerm d x t from
    H (t+1) t (lt_add_one _) ht
  apply paInd
  · unfold termOut
    letI : 𝚺₁-Function₃ (absTerm : V → V → V → V) := absTerm_defined.to_definable
    arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t ht h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · exact ih t hlt h
    rcases h.case with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [termOut_bvar,absTerm_bvar]
    · rw [termOut_fvar,absTerm_fvar]
    · rw [termOut_func,absTerm_func d x hf hv]
      congr 1
      apply nth_ext
      · rw [mapVec_len,absTerms_len d x hv,hv.1.symm]
      · intro i hi
        rw [mapVec_len] at hi
        have hki : i<k := hv.1.symm ▸ hi
        have hil : nth v i < ^func k f v := nth_lt_qqFunc_of_lt hi
        rw [mapVec_nth _ _ _ hi,row_earlier _ _ _ _ hil,absTerms_nth d x hv hki]
        exact ih _ hil (hv.2 _ hki)

/-- Input layout: pair d (pair x vector). The vector itself strictly
bounds every entry, so one bounded term table covers the whole vector. -/
def absVecP : Program :=
  let v := Program.snd (.snd .arg)
  let dx := Program.pair (.fst .arg) (.fst (.snd .arg))
  let tbl := Program.table termRowP v dx
  .call mapVecP (.pair v tbl)

def vecOut (d x v : V) : V := absVecP.eval ⟪d,⟪x,v⟫⟫

theorem vecOut_exact (d x k v : V) (hv : IsUTermVec ℒₒᵣ k v) : vecOut d x v = absTerms d x k v := by
  have he : vecOut d x v = mapVec v (tab termRowP v ⟪d,x⟫) := by
    simp [vecOut,absVecP,mapVec,Program.table,Program.tab,Program.loop]
  rw [he]
  apply nth_ext
  · rw [mapVec_len,absTerms_len d x hv,hv.1]
  · intro i hi
    rw [mapVec_len] at hi
    have hki : i<k := hv.1.symm ▸ hi
    rw [mapVec_nth _ _ _ hi,row_earlier _ _ _ _ (nth_lt_self hi),absTerms_nth d x hv hki]
    exact termOut_exact _ _ _ (hv.2 _ hki)

end
end PropSnd.NumeralRule.NativeAbstraction
