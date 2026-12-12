import PropSnd.NumeralRule.NativeVectorSubstitutionTerm

/-! Executable simultaneous native substitution. A triangular table
over code and binder depth evaluates under the actual iterated qVec. -/
namespace PropSnd.NumeralRule.NativeVectorSubstitution
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def qIterP : Program := .recN .arg (.call qVecP acc)

def qIter (d w : V) : V := qIterP.eval ⟪d,w⟫

theorem qIter_zero (w : V) : qIter 0 w = w := by simp [qIter,qIterP]

private theorem qIter_raw_step (d w : V) :
    qIter (d+1) w = qVecP.eval (qIter d w) := by
  simp [qIter,qIterP,eval_rec_succ,Program.acc]

theorem qIter_legal {k n w : V} (hw : IsSemitermVec ℒₒᵣ k n w) (d : V) :
    IsSemitermVec ℒₒᵣ (k+d) (n+d) (qIter d w) := by
  induction d using paInd
  · unfold qIter; arith_def
  case z => simpa [qIter_zero] using hw
  case step d ih =>
    rw [qIter_raw_step,qVecP_exact ih.isUTerm,←add_assoc,←add_assoc]
    exact ih.qVec

theorem qIter_succ {k n w : V} (hw : IsSemitermVec ℒₒᵣ k n w) (d : V) :
    qIter (d+1) w = qVec ℒₒᵣ (qIter d w) := by
  rw [qIter_raw_step,qVecP_exact (qIter_legal hw d).isUTerm]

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
  let v' := Program.call substVecP (.pair (.call qIterP (.pair k x)) v)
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

def vectorSubstP : Program :=
  let t := .snd .arg
  let w := .fst .arg
  .entry (byCode formulaRow t (.pair t w)) .zero

def vectorSubstOut (w t : V) : V := vectorSubstP.eval ⟪w,t⟫

theorem vectorSubstP_primrec : Primrec (Native.run vectorSubstP) := Native.run_primrec _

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
    grid B x (^rel k r v) d = ^rel k r (substVecOut (qIter d x) v) := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^rel k r v) ⟪B,x⟫ = H
  simp [depthRow,qqRel,Program.k,Program.par,substVecOut,qIter]

private theorem grid_nrel (B x k r v d : V) (hd : d≤B) :
    grid B x (^nrel k r v) d = ^nrel k r (substVecOut (qIter d x) v) := by
  rw [row_at _ _ _ _ hd]
  generalize tab formulaRow (^nrel k r v) ⟪B,x⟫ = H
  simp [depthRow,qqNRel,Program.k,Program.par,substVecOut,qIter,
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

/-- The relevant triangular domain.  A binder changes depth to d+1
only along a strict syntactic subcode, so the sum stays within B. -/
theorem grid_exact (B x : V) {k n : V} (hw : IsSemitermVec ℒₒᵣ k n x) :
    ∀ t d, t+d≤B → IsUFormula ℒₒᵣ t → grid B x t d = subst ℒₒᵣ (qIter d x) t := by
  suffices H : ∀ b : V, ∀ t<b, ∀ d, t+d≤B → IsUFormula ℒₒᵣ t →
      grid B x t d = subst ℒₒᵣ (qIter d x) t from fun t d => H (t+1) t (lt_add_one _) d
  apply paInd
  · unfold grid
    arith_def
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t ht d hbd h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | rfl
    · exact ih _ hlt d hbd h
    have hdepth : d≤B := le_add_self.trans hbd
    rcases h.case with (⟨k,r,v,hR,hv,rfl⟩ | ⟨k,r,v,hR,hv,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · rw [grid_rel _ _ _ _ _ _ hdepth,substVecOut_exact _ _ _ hv,substs_rel hR hv]
    · rw [grid_nrel _ _ _ _ _ _ hdepth,substVecOut_exact _ _ _ hv,substs_nrel hR hv]
    · rw [grid_verum _ _ _ hdepth]
      simp
    · rw [grid_falsum _ _ _ hdepth]
      simp
    · have hl := lt_K!_left p q
      have hr := lt_K!_right p q
      rw [grid_and _ _ _ _ _ hdepth, ih p hl d ((add_le_add_right hl.le d).trans hbd) hp,
        ih q hr d ((add_le_add_right hr.le d).trans hbd) hq]
      simp [hp,hq]
    · have hl := lt_or_left p q
      have hr := lt_or_right p q
      rw [grid_or _ _ _ _ _ hdepth, ih p hl d ((add_le_add_right hl.le d).trans hbd) hp,
        ih q hr d ((add_le_add_right hr.le d).trans hbd) hq]
      simp [hp,hq]
    · have hl := lt_forall p
      have h₁ : p+1 ≤ ^∀ p := not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hl)
      have hb : p+(d+1)≤B := by
        rw [show p+(d+1)=p+1+d by ac_rfl]
        exact (add_le_add_right h₁ d).trans hbd
      rw [grid_all _ _ _ _ hdepth,ih p hl (d+1) hb hp,qIter_succ hw,substs_all hp]
    · have hl := lt_exists p
      have h₁ : p+1 ≤ ^∃ p := not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hl)
      have hb : p+(d+1)≤B := by
        rw [show p+(d+1)=p+1+d by ac_rfl]
        exact (add_le_add_right h₁ d).trans hbd
      rw [grid_ex _ _ _ _ hdepth,ih p hl (d+1) hb hp,qIter_succ hw,substs_ex hp]


theorem vectorSubstOut_exact {w t k n : V} (hw : IsSemitermVec ℒₒᵣ k n w)
    (ht : IsUFormula ℒₒᵣ t) : vectorSubstOut w t = subst ℒₒᵣ w t := by
  have he : vectorSubstOut w t = grid t w t 0 := by
    simp [vectorSubstOut,grid,vectorSubstP,byCode,Program.table,loop]
  rw [he,grid_exact _ _ hw _ _ (by simp) ht,qIter_zero]

end
end PropSnd.NumeralRule.NativeVectorSubstitution
