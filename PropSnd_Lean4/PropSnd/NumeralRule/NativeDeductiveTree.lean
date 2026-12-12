import PropSnd.NumeralRule.NativeDeductiveCheck

/-! The actual finite proof of the rank successor equivalence. The forward
branch changes the terminal matrix and pulls each output instance back
along the implication graph. The reverse branch keeps the matrix unchanged
and uses append monotonicity on the previous rank. -/
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

namespace Pat
-- Unary holes: 0 = Sent, 1 = P_J, 2 = P_K.
-- Binary: 0 = I_v, 1 = T_J, 2 = T_K, 3 = range.
def sent (x : Nat) : Pat := .un 0 x false
def impG (y x : Nat) : Pat := .bin 0 y x false
def pred (j x : Nat) : Pat := .un j x false
def term (j x m : Nat) : Pat := .bin j x m false
def rng (m x : Nat) : Pat := .bin 3 m x false

def added (j x : Nat) : Pat :=
  .someQ (.conj (term j (x+1) 0) (.full (arr (rng 1 0) (pred j 0))))
def nextPred (j x : Nat) : Pat := .disj (pred j x) (added j x)
def guarded (p : Pat) : Pat := .full (.full (arr (sent 1) (arr (impG 0 1) p)))
def old : Pat := guarded (equiv (pred 1 1) (pred 2 0))
def next : Pat := guarded (equiv (nextPred 1 1) (nextPred 2 0))
def mono : Pat := .full (arr (pred 2 0) (pred 1 0))

-- Under y,n,m,u,w, related y's have a corresponding sentence x.
def back : Pat := .full (arr (rng 1 0)
  (.someQ (.conj (rng 3 0) (.conj (sent 0) (impG 1 0)))))
def forward : Pat := .full (arr (term 1 2 0)
  (.someQ (.conj (term 2 2 0) back)))
def reverse : Pat := .full (arr (term 2 1 0) (term 1 2 0))
def pack : Pat := guarded (.conj forward reverse)

def premises : List Pat := [mono.dual,old.dual,pack.dual,next]

/-- Fixed sequent analysis; a line of the shape "inst i k" specializes
slot i at eigenvariable k. The analyst checks every such index. -/
def stepTree : Plan :=
  (.eigen 3 (.eigen 0 (.either 0 (.either 1 (.both 1 (.either 0 (.either 1 (.both 2 (.inst 13 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.either 0 (.both 0 (.ax 0)
    (.ax 0)))))))
    (.inst 14 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.either 0 (.eigen 6 (.either 0 (.inst 3 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.inst 16 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.inst 6 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.either 1 (.inst 18 0 (.both 0 (.ax 0)
    (.inst 41 0 (.inst 0 1 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.either 0 (.both 0 (.ax 0)
    (.ax 0))))))))))))))))))))))))))))))))
    (.either 0 (.either 1 (.both 2 (.inst 13 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.either 0 (.both 1 (.ax 0)
    (.ax 0)))))))
    (.inst 14 1 (.inst 0 0 (.both 0 (.ax 0)
    (.both 0 (.ax 0)
    (.either 0 (.eigen 6 (.either 0 (.inst 4 0 (.both 0 (.ax 0)
    (.inst 13 0 (.both 0 (.ax 0)
    (.eigen 0 (.either 0 (.inst 8 0 (.both 0 (.ax 0)
    (.inst 30 0 (.both 0 (.ax 0)
    (.ax 0))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem step_accept : stepTree.accept premises = true := by decide +kernel

theorem step_valid (A : Sig V) : Valid [∼(out A mono),∼(out A old),∼(out A pack),out A next] stepTree := by
  simpa only [premises,List.map_cons,List.map_nil,out,read_dual] using stepTree.valid A premises step_accept
end Pat
end
end PropSnd.NumeralRule.NativeDeductive

