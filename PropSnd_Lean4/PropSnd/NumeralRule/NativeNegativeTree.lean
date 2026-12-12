import PropSnd.NumeralRule.NativeNegativeSchema

/-! The successor proof first takes the old negative lift at w.  Its actual
code x is kept in every conjunct of the reabstracted rule.  The arithmetic
premise provides either a rank-one terminal rejection or a counterinstance
transfer for each *internal* row; the latter uses the old universal lift
again, with a new eigenvariable. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open NativeDeductive (F Form name Plan Valid)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace Pat
def S (w : Nat) : Pat := .un 0 w false
def P (w : Nat) : Pat := .un 1 w false
def Q (w : Nat) : Pat := .un 2 w false
def H (w : Nat) : Pat := .un 3 w false
def N (x w : Nat) : Pat := .bin 0 x w false
def U (x w : Nat) : Pat := .bin 1 x w false
def T (w m : Nat) : Pat := .bin 2 w m false
def R (m u : Nat) : Pat := .bin 3 m u false
def L (c z : Nat) : Pat := .bin 4 c z false
def J (c x b : Nat) : Pat := .tri 0 c x b false

def suc (r : Nat → Pat) (w : Nat) : Pat :=
  .disj (r w) (.someQ (.conj (T (w+1) 0) (.full (arr (R 1 0) (r 0)))))

def liftAt (n : Nat → Nat → Pat) (p q : Nat → Pat) : Pat :=
  .full (.full (arr (S 1) (arr (n 0 1) (arr (p 1).dual (q 0)))))

def old := liftAt N P Q
def next := liftAt U (suc P) (suc Q)
def mono : Pat := .full (arr (H 0) (Q 0))
def link : Pat := .full (.full (arr (L 1 0) (arr (Q 1) (Q 0))))
def join : Pat := .full (.full (.full (arr (J 2 0 1) (arr (S 0) (arr (S 1)
  (arr (Q 0) (arr (Q 1) (Q 2))))))))

-- In the scopes below the result a is the literal pair x ∧ b.
def endRow (x b z : Nat) : Pat :=
  .someQ (.conj (J 0 (x+1) (b+1)) (L 0 (z+1)))
-- Scope m,z,g,x,q,w
def leftRow : Pat := .someQ (.conj (H 0) (.conj (S 0) (endRow 4 0 2)))
def rightRow : Pat := .conj (T 5 0) (.full (arr (R 1 0)
    (.someQ (.conj (S 1) (.conj (N 0 1) (.conj (S 0) (endRow 5 0 3)))))))
-- Scope g,x,q,w
def rows : Pat := .full (arr (R 1 0) (.someQ (.disj leftRow rightRow)))
def pack : Pat := .full (.full (arr (S 1) (arr (U 0 1)
  (.someQ (.someQ (.conj (N 1 3) (.conj (S 1) (.conj (T 2 0) rows))))))))

def premises : List Pat := [mono.dual,old.dual,pack.dual,join.dual,link.dual,next]

def tree : Plan :=
  (.eigen 5 (.eigen 0 (.either 0 (.either 1 (.either 1 (.either 0 (.either 3 (.inst 14 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.eigen 0 (.eigen 0 (.either 0 (.either 1 (.either 1 (.inst 25 3 (.inst 0 1 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.inst 18 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.inst 11 0 (.both 0 (.ax 0)
    (.eigen 0 (.both 0 (.eigen 0 (.either 0 (.either 1 (.inst 43 0 (.both 0 (.ax 0)
    (.eigen 3 (.either 0 (.inst 52 0 (.inst 0 3 (.both 0 (.ax 0)
    (.both 0 (.inst 55 0 (.inst 0 1 (.inst 0 5 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.ax 0)))))))))
    (.ax 0))))))))))))
    (.either 0 (.inst 31 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.inst 6 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.either 1 (.either 1 (.inst 55 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.eigen 6 (.either 0 (.inst 66 0 (.inst 0 4 (.both 0 (.ax 0)
    (.both 0 (.inst 69 0 (.inst 0 1 (.inst 0 6 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.ax 0)))))))))
    (.ax 0))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5500000 in
theorem tree_accept : accept tree premises = true := by decide +kernel

theorem tree_valid (A : Sig V) : Valid [∼(out A mono),∼(out A old),∼(out A pack),∼(out A join),
    ∼(out A link),out A next] tree := by
  simpa only [premises,List.map_cons,List.map_nil,out,read_dual] using valid A premises tree tree_accept
end Pat
end
end PropSnd.NumeralRule.NativeNegative
