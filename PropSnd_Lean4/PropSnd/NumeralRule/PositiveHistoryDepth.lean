import PropSnd.Hilbert.LogicalTree
import PropSnd.Arithmetic.PrimitiveRecursive

/-! Actual model-internal logical depth in the named arithmetic-code
presentation. Equality is a leaf, irrespective of term-code depth. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
open Code
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Hilbert.LogicalTree

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def maxP (p q : Program) : Program := .condEq (.testLt p q) .one q p

@[simp] theorem maxP_eval (p q : Program) (a : V) : (maxP p q).eval a = max (p.eval a) (q.eval a) := by
  by_cases h : p.eval a < q.eval a
  · simp [maxP,h,max_eq_right h.le]
  · simp [maxP,h,max_eq_left (le_of_not_gt h)]

def depthStep : Program :=
  let d := Program.quot Program.k (.constant 4)
  let m := Program.modulo Program.k (.constant 4)
  let h := Program.acc
  .condEq m .one (.plus (.entry h d) .one)
    (.condEq m (.constant 2) (.plus (maxP (.entry h (.fst d)) (.entry h (.snd d))) .one)
      (.condEq m (.constant 3) (.plus (.entry h (.snd d)) .one) .zero))

def depthP : Program := Program.byCode depthStep .arg .zero

noncomputable def logicalDepth (f : V) : V := depthP.eval f

instance : Language.DefinableFunction₁ ℒₒᵣ (logicalDepth (V:=V)) := by
  unfold logicalDepth
  infer_instance

private theorem depth_unfold (f : V) :
    logicalDepth f = depthStep.eval ⟪f,⟪Program.tab depthStep f 0,0⟫⟫ := by
  simp [logicalDepth,depthP,Program.eval_below]

private theorem depth_prior (f i : V) (h : i < f) :
    nth (Program.tab depthStep f 0) i = logicalDepth i := by
  rw [Program.tab_entry _ _ _ _ h,depth_unfold]

private theorem depth_step_read (f t : V) :
    depthStep.eval ⟪f,⟪t,0⟫⟫ =
      if f%4=1 then nth t (f/4)+1 else
        if f%4=2 then max (nth t (π₁ (f/4))) (nth t (π₂ (f/4)))+1 else
          if f%4=3 then nth t (π₂ (f/4))+1 else 0 := by
  simp [depthStep,Program.k,Program.acc]

@[simp] theorem logicalDepth_eqn (a b : V) : logicalDepth (eqn a b) = 0 := by
  rw [depth_unfold,depth_step_read]
  simp [eqn]

@[simp] theorem logicalDepth_neg (p : V) :
    logicalDepth (Code.neg p) = logicalDepth p + 1 := by
  have d : (Code.neg p)/4=p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
  have m : (Code.neg p)%4=1 := by simp [Code.neg]
  rw [depth_unfold,depth_step_read,if_pos m,d,depth_prior _ _ (lt_negF p)]

@[simp] theorem logicalDepth_and (p q : V) :
    logicalDepth (Code.and p q) = max (logicalDepth p) (logicalDepth q) + 1 := by
  have d : (Code.and p q)/4=⟪p,q⟫ := by simpa [Code.and] using Code.tag_div ⟪p,q⟫ 2 (by decide)
  have m : (Code.and p q)%4=2 := by simpa [Code.and] using Code.tag_mod ⟪p,q⟫ 2 (by decide)
  rw [depth_unfold,depth_step_read]
  simp [m,d,depth_prior _ _ (lt_andL p q),depth_prior _ _ (lt_andR p q)]

@[simp] theorem logicalDepth_allQ (x p : V) :
    logicalDepth (allQ x p) = logicalDepth p + 1 := by
  have d : (allQ x p)/4=⟪x,p⟫ := by simpa [allQ] using Code.tag_div ⟪x,p⟫ 3 (by decide)
  have m : (allQ x p)%4=3 := by simpa [allQ] using Code.tag_mod ⟪x,p⟫ 3 (by decide)
  rw [depth_unfold,depth_step_read]
  simp [m,d,depth_prior _ _ (lt_allQF x p)]

/-- Even substituting nonstandard closed numerals cannot enlarge the
logical depth. The statement holds for every term, including open ones. -/
theorem logicalDepth_replace (x t : V) : ∀ f : V, logicalDepth (replace x t f) = logicalDepth f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a,b,rfl⟩|⟨p,rfl⟩|⟨p,q,rfl⟩|⟨v,p,rfl⟩
  · simp
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q),ih q (lt_andR p q)]
  · by_cases h : v=x
    · simp [h]
    · simp [h,ih p (lt_allQF v p)]

theorem logicalDepth_le_code : ∀ f : V, logicalDepth f ≤ f := by
  apply paStrong
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨a,b,rfl⟩|⟨p,rfl⟩|⟨p,q,rfl⟩|⟨v,p,rfl⟩
  · simp
  · rw [logicalDepth_neg,succ_le_iff_lt]
    exact (ih p (lt_negF p)).trans_lt (lt_negF p)
  · rw [logicalDepth_and,succ_le_iff_lt,max_lt_iff]
    exact ⟨(ih p (lt_andL p q)).trans_lt (lt_andL p q),
      (ih q (lt_andR p q)).trans_lt (lt_andR p q)⟩
  · rw [logicalDepth_allQ,succ_le_iff_lt]
    exact (ih p (lt_allQF v p)).trans_lt (lt_allQF v p)

theorem depthP_primrec : Primrec (Native.run depthP) := Native.run_primrec _

end PropSnd.NumeralRule.PositiveHistory
