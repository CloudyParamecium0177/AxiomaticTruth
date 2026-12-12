import PropSnd.Arithmetic.Code
import PropSnd.Arithmetic.Path

namespace PropSnd.Arithmetic.Code
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Program
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def guardFn : Program :=
  let e := guardEdge (fst par) (fst (snd par)) (snd (snd par)) k
  recN (Program.imp (Program.eqn zero zero) (Program.eqn zero zero)) (condEq k zero e (conj acc e))

private def matrixFn : Program :=
  let r := row (fst par) (snd par) k
  recN (Program.neg (Program.eqn zero zero)) (condEq k zero r (Program.disj acc r))

noncomputable def G (b t i n : V) := guardFn.eval ⟪n,⟪b,⟪t,i⟫⟫⟫
noncomputable def Mx (s t n : V) := matrixFn.eval ⟪n,⟪s,t⟫⟫
noncomputable def H (b : V) := b + factorial b + 1
noncomputable def E (b : V) := Code.and (z b b) (Code.neg (z b (b+factorial b)))
noncomputable def Edge (b t i j : V) := Code.iffCode (Code.eqn (Code.shift j t) (Code.num b)) (z b (j+i))
noncomputable def Row (s t i : V) := Code.and (G (len s) t i (H (len s))) (nth s i)
noncomputable def zeroEq : V := Code.eqn 0 0
noncomputable def top : V := Code.imp zeroEq zeroEq

@[simp] theorem interpretGuard (b t i n : Program) (x : V) :
    (guardN b t i n).eval x = G (b.eval x) (t.eval x) (i.eval x) (n.eval x) := rfl
@[simp] theorem interpretMatrix (s t n : Program) (x : V) :
    (matrixN s t n).eval x = Mx (s.eval x) (t.eval x) (n.eval x) := rfl

@[simp] theorem interp_neg (p : Program) (v : V) : (Program.neg p).eval v = Code.neg (p.eval v) := by
  simp [Program.neg, tag, Code.neg]
@[simp] theorem interp_conj (p q : Program) (v : V) :
    (conj p q).eval v = Code.and (p.eval v) (q.eval v) := by simp [conj, tag, Code.and]
@[simp] theorem interp_eqn (p q : Program) (v : V) :
    (Program.eqn p q).eval v = Code.eqn (p.eval v) (q.eval v) := by simp [Program.eqn, tag, Code.eqn]
@[simp] theorem interp_imp (p q : Program) (v : V) : (Program.imp p q).eval v = Code.imp (p.eval v) (q.eval v) := by
  simp [Program.imp]; rfl
@[simp] theorem interp_or (p q : Program) (v : V) : (Program.disj p q).eval v = Code.or (p.eval v) (q.eval v) := by
  simp [Program.disj]; rfl
@[simp] theorem interp_iff (p q : Program) (v : V) : (Program.iffCode p q).eval v = Code.iffCode (p.eval v) (q.eval v) := by
  simp [Program.iffCode]; rfl
@[simp] theorem interp_num (p : Program) (v : V) : (Program.num p).eval v = Code.num (p.eval v) := by
  simp [Program.num, Code.num]
@[simp] theorem interp_z (p q : Program) (v : V) : (marker p q).eval v = z (p.eval v) (q.eval v) := by simp [marker,z]
@[simp] theorem interp_edge (p t i j : Program) (v : V) :
    (guardEdge p t i j).eval v = Edge (p.eval v) (t.eval v) (i.eval v) (j.eval v) := by simp [guardEdge,Edge]
@[simp] theorem interp_H (p : Program) (v : V) : (window p).eval v = H (p.eval v) := by simp [window,H,factorial]
@[simp] theorem interp_row (s t i : Program) (v : V) : (row s t i).eval v = Row (s.eval v) (t.eval v) (i.eval v) := by
  simp [row, Row]

@[simp] theorem G_zero (b t i : V) : G b t i 0 = top := by simp [G, guardFn, top, zeroEq]
theorem G_succ (b t i n : V) : G b t i (n+1) =
    if n=0 then Edge b t i n else Code.and (G b t i n) (Edge b t i n) := by
  unfold G guardFn
  rw [eval_rec_succ]
  simp [k, acc, par]
@[simp] theorem Mx_zero (s t : V) : Mx s t 0 = Code.neg zeroEq := by simp [Mx, matrixFn, zeroEq]
theorem Mx_succ (s t n : V) : Mx s t (n+1) =
    if n=0 then Row s t n else Code.or (Mx s t n) (Row s t n) := by
  unfold Mx matrixFn
  rw [eval_rec_succ]
  simp [k, acc, par]

instance gDef : Language.DefinableFunction₄ ℒₒᵣ (G (V := V)) := by unfold G; arith_def
instance mxDef : Language.DefinableFunction₃ ℒₒᵣ (Mx (V := V)) := by unfold Mx; arith_def
instance cAnd : Language.DefinableFunction₂ ℒₒᵣ (Code.and (V := V)) := by unfold Code.and; arith_def
instance cNeg : Language.DefinableFunction₁ ℒₒᵣ (Code.neg (V := V)) := by unfold Code.neg; arith_def
instance cImp : Language.DefinableFunction₂ ℒₒᵣ (Code.imp (V := V)) := by
  change Language.DefinableFunction₂ ℒₒᵣ (fun (p q : V) => Code.neg (Code.and p (Code.neg q)))
  arith_def
instance cNum : Language.DefinableFunction₁ ℒₒᵣ (Code.num (V := V)) := by unfold Code.num Code.shift; arith_def
instance cZ : Language.DefinableFunction₂ ℒₒᵣ (z (V := V)) := by unfold z Code.eqn; arith_def

@[simp] theorem edge_num (b a i j : V) :
    Edge b (Code.num a) i j = Code.iffCode (z b (j+a)) (z b (j+i)) := by simp [Edge,shift_numeral,z]

end PropSnd.Arithmetic.Code
