import PropSnd.Reflection.NamedNativeTruthQuantStep

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert Program
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

private def countRow : Program :=
  let d := Program.quot Program.k (Program.constant 4)
  let m := Program.modulo Program.k (Program.constant 4)
  let l := Program.entry Program.acc (.fst d)
  let r := Program.entry Program.acc (.snd d)
  .condEq m .zero .zero <| .condEq m .one (.plus (.entry Program.acc d) .one) <|
    .condEq m (Program.constant 2) (.plus (.plus l r) .one) (.plus r .one)

private def countProg : Program := Program.byCode countRow .arg .zero

/-- Counts named logical constructor nodes, forgetting the names, atom
payloads, and numeral sizes. This is a PA-internal arithmetic program. -/
noncomputable def logicCount (p : V) : V := countProg.eval p

instance logicCount_def : Language.DefinableFunction₁ ℒₒᵣ (logicCount : V → V) := by
  unfold logicCount
  arith_def

private theorem prev_count (p i : V) (h : i < p) :
    nth (Program.tab countRow p (0:V)) i = logicCount i := by
  rw [tab_entry _ _ _ _ h]
  simp [logicCount,countProg,eval_below]

private theorem count_eq (n : V) :
    logicCount n =
      let d := n/4
      let m := n%4
      let hist := Program.tab countRow n (0:V)
      if m=0 then 0 else if m=1 then nth hist d+1
      else if m=2 then nth hist (π₁ d)+nth hist (π₂ d)+1 else nth hist (π₂ d)+1 := by
  unfold logicCount countProg
  rw [eval_below]
  simp [countRow,k,acc]

@[simp] theorem logicCount_eqn (t u : V) : logicCount (Code.eqn t u) = 0 := by
  rw [count_eq]
  simp [Code.eqn]

@[simp] theorem logicCount_neg (p : V) : logicCount (Code.neg p) = logicCount p+1 := by
  have hl : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
  have hd : Code.neg p/4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have hm : Code.neg p%4 = (1:V) := by simp [Code.neg]
  rw [count_eq,hd,hm]
  simp [prev_count _ _ hl]

@[simp] theorem logicCount_and (p q : V) :
    logicCount (Code.and p q) = logicCount p+logicCount q+1 := by
  have H : (⟪p,q⟫:V) < Code.and p q := tag_lt _ 2 (by decide)
  have hd : Code.and p q/4 = ⟪p,q⟫ := tag_div _ 2 (by decide)
  have hm : Code.and p q%4 = (2:V) := tag_mod _ 2 (by decide)
  rw [count_eq,hd,hm]
  simp [prev_count _ _ ((le_pair_left _ _).trans_lt H),prev_count _ _ ((le_pair_right _ _).trans_lt H)]

@[simp] theorem logicCount_all (x p : V) : logicCount (Code.allQ x p) = logicCount p+1 := by
  have H : (⟪x,p⟫:V) < Code.allQ x p := tag_lt _ 3 (by decide)
  have hd : Code.allQ x p/4 = ⟪x,p⟫ := tag_div _ 3 (by decide)
  have hm : Code.allQ x p%4 = (3:V) := tag_mod _ 3 (by decide)
  rw [count_eq,hd,hm]
  simp [prev_count _ _ ((le_pair_right _ _).trans_lt H)]

theorem logicCount_replace (x r : V) : ∀ p : V,
    logicCount (Code.replace x r p) = logicCount p := by
  apply paStrong
  · arith_def
  intro p ih
  rcases formulaCases p with ⟨l,r,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨y,q,rfl⟩
  · simp
  · have hq : q < Code.neg q := by simpa [Code.neg] using tag_lt q 1 (by decide)
    simp [ih _ hq]
  · have H : (⟪q,s⟫:V) < Code.and q s := tag_lt _ 2 (by decide)
    simp [ih _ ((le_pair_left _ _).trans_lt H),ih _ ((le_pair_right _ _).trans_lt H)]
  · have H : (⟪y,q⟫:V) < Code.allQ y q := tag_lt _ 3 (by decide)
    by_cases h : y=x
    · simp [h]
    · simp [h,ih _ ((le_pair_right _ _).trans_lt H)]

end PropSnd.Reflection
