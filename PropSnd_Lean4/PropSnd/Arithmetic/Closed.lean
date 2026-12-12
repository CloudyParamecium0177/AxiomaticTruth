import PropSnd.Arithmetic.Folds
import PropSnd.Arithmetic.Substitution
import PropSnd.Arithmetic.Verifier

namespace PropSnd.Arithmetic.Code
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

instance : Language.DefinableFunction₃ ℒₒᵣ (replaceTerm (V := V)) := by unfold replaceTerm; arith_def
instance : Language.DefinableFunction₃ ℒₒᵣ (replace (V := V)) := by unfold replace; arith_def
instance : Language.DefinableFunction₂ ℒₒᵣ (shift (V := V)) := by unfold shift; arith_def

@[simp] theorem sub_shift (x r n t : V) :
    replaceTerm x r (shift n t) = shift n (replaceTerm x r t) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n h => simp [h]

@[simp] theorem sub_num (x r n : V) : replaceTerm x r (num n) = num n := by simp [num]

@[simp] theorem sub_imp (x r p q : V) :
    replace x r (imp p q) = imp (replace x r p) (replace x r q) := by
  change replace _ _ (neg (and p (neg q))) = neg (and _ (neg _))
  simp
@[simp] theorem sub_or (x r p q : V) :
    replace x r (or p q) = or (replace x r p) (replace x r q) := by
  change replace _ _ (neg (and (neg p) (neg q))) = neg (and (neg _) (neg _))
  simp
@[simp] theorem sub_iff (x r p q : V) :
    replace x r (iffCode p q) = iffCode (replace x r p) (replace x r q) := by
  change replace _ _ (and (imp p q) (imp q p)) = and _ _
  rw [sub_and, sub_imp, sub_imp]
@[simp] theorem sub_z (x r p j : V) : replace x r (z p j) = z p j := by simp [z]
@[simp] theorem sub_edge (x r b t i j : V) :
    replace x r (Edge b t i j) = Edge b (replaceTerm x r t) i j := by simp [Edge]

@[simp] theorem sub_guard (x r b t i n : V) :
    replace x r (G b t i n) = G b (replaceTerm x r t) i n := by
  induction n using paInd
  · unfold G; arith_def
  case z => simp [top,zeroEq]
  case step n ih =>
    rw [G_succ, G_succ]; by_cases h : n=0 <;> simp only [h, if_true, if_false, sub_edge, sub_and, ih]

theorem zeroEq_code : (zeroEq : V) = 0 := by simp [zeroEq, eqn, pair]
theorem sentZeroEq : Sent (zeroEq : V) := by intro x r; simp [zeroEq]
theorem sentNeg (p : V) (h : Sent p) : Sent (neg p) := by intro x r; simp [h x r]
theorem sentAnd (p q : V) (h : Sent p) (h' : Sent q) : Sent (and p q) := by intro x r; simp [h x r, h' x r]
theorem sentZ (b j : V) : Sent (z b j) := by intro x r; simp
theorem sentE (b : V) : Sent (E b) := by intro x r; simp [E]
theorem sentG (b a i n : V) : Sent (G b (num a) i n) := by intro x r; simp

theorem sentEntry {s : V} (hs : SentSeq s) (i : V) : Sent (nth s i) := by
  by_cases h : i < len s
  · exact hs i h
  · rw [nth_lt_len (le_of_not_gt h), ←zeroEq_code]
    exact sentZeroEq

@[simp] theorem sub_row (x r s t i : V) (h : SentSeq s) :
    replace x r (Row s t i) = Row s (replaceTerm x r t) i := by
  simp [Row, sentEntry h i x r]
@[simp] theorem sub_matrix (x r s t n : V) (h : SentSeq s) :
    replace x r (Mx s t n) = Mx s (replaceTerm x r t) n := by
  induction n using paInd
  · arith_def
  case z => simp [zeroEq]
  case step n ih =>
    rw [Mx_succ, Mx_succ]; by_cases e : n=0 <;> simp only [e, if_true, if_false, sub_row _ _ _ _ _ h, sub_or, ih]

theorem sentRow {s : V} (hs : SentSeq s) (a i : V) : Sent (Row s (num a) i) := by
  intro x r; simp [hs]
theorem sentMx {s : V} (hs : SentSeq s) (a n : V) : Sent (Mx s (num a) n) := by
  intro x r; simp [hs]

noncomputable def Θ (s a : V) := thetaProg.eval ⟪s,a⟫

theorem theta_eq (s a : V) (h : SentSeq s) :
    Θ s a = imp (E (len s)) (iffCode (Mx s (num a) (len s)) (nth s a)) := by
  simp [Θ,thetaProg,Program.theta,Program.anchors,Program.matrix,Program.varTerm,Program.tag,
    E,factorial,show replaceTerm 0 (num a) 1 = num a by simpa [variableTerm] using sub_variableTerm (0:V) (num a) 0,h]

end PropSnd.Arithmetic.Code
