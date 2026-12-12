import PropSnd.NumeralRule.NativeOpenTermProgram
import PropSnd.NumeralRule.NativeShiftProgram

namespace PropSnd.NumeralRule.NativeOpen
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def depthRow : Program :=
  let code := .fst par
  let hist := .fst (.snd par)
  let x := .snd (.snd par)
  let u := .minus code .one
  let tag := .fst u
  let data := .snd u
  let mk := fun a b => Program.plus (.pair (.constant a) b) .one
  let lookup := fun code depth => Program.entry (.entry hist code) depth
  let ar := .fst data
  let r := .fst (.snd data)
  let v := .snd (.snd data)
  let v' := Program.call openVecP (.pair k (.pair x v))
  .condEq tag .zero (mk 0 (.pair ar (.pair r v')))
    (.condEq tag .one (mk 1 (.pair ar (.pair r v')))
      (.condEq tag (.constant 2) (mk 2 .zero)
        (.condEq tag (.constant 3) (mk 3 .zero)
          (.condEq tag (.constant 4) (mk 4 (.pair (lookup (.fst data) k) (lookup (.snd data) k)))
            (.condEq tag (.constant 5) (mk 5 (.pair (lookup (.fst data) k) (lookup (.snd data) k)))
              (.condEq tag (.constant 6) (mk 6 (lookup data (.plus k .one)))
                (.condEq tag (.constant 7) (mk 7 (lookup data (.plus k .one))) .zero)))))))

private def formulaRow : Program :=
  Program.table depthRow (.plus (.fst par) .one) (.pair k (.pair acc (.snd par)))

def openFormulaP : Program :=
  let t := .snd (.snd .arg)
  let d := .fst .arg
  let x := .fst (.snd .arg)
  .entry (byCode formulaRow t (.pair (.plus t d) x)) d

def formulaOut (d x t : V) : V := openFormulaP.eval ⟪d,⟪x,t⟫⟫

theorem openFormulaP_primrec : Primrec (Native.run openFormulaP) := Native.run_primrec _

private def grid (B x t d : V) : V :=
  nth ((byCode formulaRow (.fst .arg) (.snd .arg)).eval ⟪t,⟪B,x⟫⟫) d

private theorem row_at (B x t d : V) (hd : d≤B) :
    grid B x t d = depthRow.eval ⟪d,⟪0,⟪t,⟪tab formulaRow t ⟪B,x⟫,x⟫⟫⟫⟫ := by
  unfold grid
  rw [eval_below]
  simp only [Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  change nth (formulaRow.eval ⟪t,⟪tab formulaRow t ⟪B,x⟫,⟪B,x⟫⟫⟫) d = _
  conv_lhs =>
    unfold formulaRow
    simp only [Program.table,loop,Program.eval_call,Program.eval_pair,Program.k,Program.acc,Program.par,
      Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair]
  change nth (tab depthRow (B+1) ⟪t,⟪tab formulaRow t ⟪B,x⟫,x⟫⟫) d = _
  rw [tab_entry _ _ _ _ (lt_succ_iff_le.mpr hd)]
  unfold depthRow
  simp only [Program.par,Program.k,Program.eval_condEq,Program.eval_plus,Program.eval_pair,
    Program.eval_constant,Program.eval_call,Program.eval_entry,Program.eval_minus,
    Program.eval_zero,Program.eval_one,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem prior (B x t p d : V) (hp : p<t) :
    nth (nth (tab formulaRow t ⟪B,x⟫) p) d = grid B x p d := by
  unfold grid
  rw [tab_entry _ _ _ _ hp,eval_below]
  simp

private theorem grid_rel (B x k r v d : V) (hd : d≤B) :
    grid B x (^rel k r v) d = ^rel k r (vecOut d x v) := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^rel k r v) ⟪B,x⟫ = H
  simp [depthRow,qqRel,Program.k,Program.par,vecOut]

private theorem grid_nrel (B x k r v d : V) (hd : d≤B) :
    grid B x (^nrel k r v) d = ^nrel k r (vecOut d x v) := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^nrel k r v) ⟪B,x⟫ = H
  simp [depthRow,qqNRel,Program.k,Program.par,vecOut,
    show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]

private theorem grid_verum (B x d : V) (hd : d≤B) :
    grid B x (^⊤ : V) d = ^⊤ := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^⊤ : V) ⟪B,x⟫ = H
  simp [depthRow,qqVerum,Program.k,Program.par,
    show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
    show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]

private theorem grid_falsum (B x d : V) (hd : d≤B) :
    grid B x (^⊥ : V) d = ^⊥ := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^⊥ : V) ⟪B,x⟫ = H
  simp [depthRow,qqFalsum,Program.k,Program.par,
    show (3:V)≠0 by exact_mod_cast (by decide : (3:ℕ)≠0),
    show (3:V)≠1 by exact_mod_cast (by decide : (3:ℕ)≠1)]

private theorem grid_and (B x p q d : V) (hd : d≤B) :
    grid B x (p ^⋏ q) d = grid B x p d ^⋏ grid B x q d := by
  have hp := prior B x _ p d (lt_K!_left p q)
  have hq := prior B x _ q d (lt_K!_right p q)
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (p ^⋏ q) ⟪B,x⟫ = H at hp hq ⊢
  simp [depthRow,qqAnd,Program.k,Program.par,hp,hq,
    show (4:V)≠0 by exact_mod_cast (by decide : (4:ℕ)≠0),
    show (4:V)≠1 by exact_mod_cast (by decide : (4:ℕ)≠1)]

private theorem grid_or (B x p q d : V) (hd : d≤B) :
    grid B x (p ^⋎ q) d = grid B x p d ^⋎ grid B x q d := by
  have hp := prior B x _ p d (lt_or_left p q)
  have hq := prior B x _ q d (lt_or_right p q)
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (p ^⋎ q) ⟪B,x⟫ = H at hp hq ⊢
  simp [depthRow,qqOr,Program.k,Program.par,hp,hq,
    show (5:V)≠0 by exact_mod_cast (by decide : (5:ℕ)≠0),
    show (5:V)≠1 by exact_mod_cast (by decide : (5:ℕ)≠1)]

private theorem grid_all (B x p d : V) (hd : d≤B) :
    grid B x (^∀ p) d = ^∀ (grid B x p (d+1)) := by
  have hp := prior B x _ p (d+1) (lt_forall p)
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^∀ p) ⟪B,x⟫ = H at hp ⊢
  simp [depthRow,qqAll,Program.k,Program.par,hp,
    show (6:V)≠0 by exact_mod_cast (by decide : (6:ℕ)≠0),
    show (6:V)≠1 by exact_mod_cast (by decide : (6:ℕ)≠1)]

private theorem grid_ex (B x p d : V) (hd : d≤B) :
    grid B x (^∃ p) d = ^∃ (grid B x p (d+1)) := by
  have hp := prior B x _ p (d+1) (lt_exists p)
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^∃ p) ⟪B,x⟫ = H at hp ⊢
  simp [depthRow,qqEx,Program.k,Program.par,hp,
    show (7:V)≠0 by exact_mod_cast (by decide : (7:ℕ)≠0),
    show (7:V)≠1 by exact_mod_cast (by decide : (7:ℕ)≠1)]


private theorem stack_iff (d r w : V) : Stack d r w ↔ IsSemitermVec ℒₒᵣ (d+1) d w ∧
    (∀ i<d, w.[i] = ^#i) ∧ w.[d] = r :=
  ⟨fun h => ⟨h.legal,h.keep,h.value⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

/-- Binders add one identity slot on the left. The new depth and smaller
subcode continue to fit in the original triangular validation domain. -/
theorem grid_exact (B r : V) (hr : termBShift ℒₒᵣ r = r) :
    ∀ t d w, t+d≤B → Stack d r w → IsSemiformula ℒₒᵣ (d+1) t → grid B r t d = subst ℒₒᵣ w t := by
  suffices H : ∀ b : V, ∀ t<b, ∀ d w, t+d≤B → Stack d r w → IsSemiformula ℒₒᵣ (d+1) t →
      grid B r t d = subst ℒₒᵣ w t from fun t d w => H (t+1) t (lt_add_one _) d w
  apply paInd
  · unfold grid
    simp only [stack_iff]
    arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t ht d w hbd hw h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · exact ih _ hlt d w hbd hw h
    have hdepth : d≤B := le_add_self.trans hbd
    rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp h with (⟨k,r',v,hR,hv,rfl⟩ | ⟨k,r',v,hR,hv,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · rw [grid_rel _ _ _ _ _ _ hdepth,vecOut_exact _ _ _ _ _ hw hv,substs_rel hR hv.isUTerm]
    · rw [grid_nrel _ _ _ _ _ _ hdepth,vecOut_exact _ _ _ _ _ hw hv,substs_nrel hR hv.isUTerm]
    · rw [grid_verum _ _ _ hdepth,substs_verum (L:=ℒₒᵣ)]
    · rw [grid_falsum _ _ _ hdepth,substs_falsum (L:=ℒₒᵣ)]
    · have hl := lt_K!_left p q
      have hq' := lt_K!_right p q
      rw [grid_and _ _ _ _ _ hdepth, ih p hl d w ((add_le_add_right hl.le d).trans hbd) hw hp,
        ih q hq' d w ((add_le_add_right hq'.le d).trans hbd) hw hq,substs_and hp.isUFormula hq.isUFormula]
    · have hl := lt_or_left p q
      have hq' := lt_or_right p q
      rw [grid_or _ _ _ _ _ hdepth, ih p hl d w ((add_le_add_right hl.le d).trans hbd) hw hp,
        ih q hq' d w ((add_le_add_right hq'.le d).trans hbd) hw hq,substs_or hp.isUFormula hq.isUFormula]
    · have hl := lt_forall p
      have h₁ : p+1 ≤ ^∀ p := not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hl)
      have hb : p+(d+1)≤B := by
        rw [show p+(d+1)=p+1+d by ac_rfl]
        exact (add_le_add_right h₁ d).trans hbd
      rw [grid_all _ _ _ _ hdepth,ih p hl (d+1) (qVec ℒₒᵣ w) hb (hw.qVec hr) hp,
        substs_all hp.isUFormula]
    · have hl := lt_exists p
      have h₁ : p+1 ≤ ^∃ p := not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hl)
      have hb : p+(d+1)≤B := by
        rw [show p+(d+1)=p+1+d by ac_rfl]
        exact (add_le_add_right h₁ d).trans hbd
      rw [grid_ex _ _ _ _ hdepth,ih p hl (d+1) (qVec ℒₒᵣ w) hb (hw.qVec hr) hp,
        substs_ex hp.isUFormula]

theorem formulaOut_exact (d r t w : V) (hr : termBShift ℒₒᵣ r=r)
    (hw : Stack d r w) (ht : IsSemiformula ℒₒᵣ (d+1) t) :
    formulaOut d r t = subst ℒₒᵣ w t := by
  have he : formulaOut d r t = grid (t+d) r t d := by
    simp [formulaOut,grid,openFormulaP,byCode,Program.table,loop]
  exact he.trans (grid_exact (t+d) r hr t d w le_rfl hw ht)

private theorem bShift_closed (t : V) (ht : IsTerm ℒₒᵣ t) : termBShift ℒₒᵣ t = t := by
  apply IsSemiterm.induction (L:=ℒₒᵣ) 𝚺 ?_ ?_ ?_ ?_ _ ht
  · definability
  · intro z hz; exact (not_lt_of_ge (zero_le z) hz).elim
  · intro z; rw [termBShift_fvar (L:=ℒₒᵣ)]
  · intro k f v hf hv ih
    rw [termBShift_func hf hv.isUTerm]
    congr 1
    apply nth_ext' k (len_termBShiftVec hv.isUTerm) hv.isUTerm.1.symm
    intro i hi
    rw [nth_termBShiftVec hv.isUTerm hi, ih i hi]

/-- Input is the pair (native term with no bound slots, native one-place matrix).
The designated variable may be vacuous. -/
def substs1P : Program := .call openFormulaP (.pair .zero (.pair (.fst .arg) (.snd .arg)))

theorem substs1P_exact {t p : V} (h : IsTerm ℒₒᵣ t) (hp : IsSemiformula ℒₒᵣ 1 p) :
    substs1P.eval ⟪t,p⟫ = substs1 ℒₒᵣ t p := by
  have hs : termBShift ℒₒᵣ t = t := bShift_closed t h
  have h1 : IsSemiformula ℒₒᵣ (0+1) p := by simpa using hp
  have he := formulaOut_exact (0:V) t p (?[t]) hs (stack₀ t h) h1
  simpa [substs1P,substs1,formulaOut] using he

def freeP : Program :=
  .call substs1P (.pair (.plus (.pair .one .zero) .one) NativeShiftProgram.shiftFormulaP)

theorem freeP_exact {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    freeP.eval p = free ℒₒᵣ p := by
  have ht : IsTerm ℒₒᵣ (^& (0:V)) := by simp
  have hshift : NativeShiftProgram.shiftFormulaP.eval p = shift ℒₒᵣ p :=
    NativeShiftProgram.shiftFormulaOut_exact p hp.isUFormula
  have h₁ : IsSemiformula ℒₒᵣ 1 (shift ℒₒᵣ p) := hp.shift
  simpa [freeP,hshift,free,qqFvar] using substs1P_exact ht h₁

theorem substs1P_primrec : Primrec (Native.run substs1P) := Native.run_primrec _
theorem freeP_primrec : Primrec (Native.run freeP) := Native.run_primrec _

end
end PropSnd.NumeralRule.NativeOpen
