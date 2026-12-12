import PropSnd.NumeralRule.NativeDeductivePlan
/-! A finite schematic alphabet for the analytic compiler. Unary and
binary holes may contain formulas of arbitrary internal complexity. -/
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiterm V ℒₒᵣ n
structure Sig (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] where
  un : Nat → F V 1
  bin : Nat → F V 2
  hu : ∀ i, (un i).shift = un i
  hb : ∀ i, (bin i).shift = bin i

inductive Pat where
  | un (i x : Nat) (sgn : Bool)
  | bin (i x y : Nat) (sgn : Bool)
  | conj (p q : Pat)
  | disj (p q : Pat)
  | full (p : Pat)
  | someQ (p : Pat)
  deriving DecidableEq, Repr

namespace Pat
def dual : Pat → Pat
  | .un i x b => .un i x (!b)
  | .bin i x y b => .bin i x y (!b)
  | .conj p q => .disj p.dual q.dual
  | .disj p q => .conj p.dual q.dual
  | .full p => .someQ p.dual
  | .someQ p => .full p.dual

def arr (p q : Pat) := Pat.disj p.dual q
def equiv (p q : Pat) := Pat.conj (arr p q) (arr q p)

def liftRen (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => σ i + 1

def ren (σ : Nat → Nat) : Pat → Pat
  | .un i x b => .un i (σ x) b
  | .bin i x y b => .bin i (σ x) (σ y) b
  | .conj p q => .conj (ren σ p) (ren σ q)
  | .disj p q => .disj (ren σ p) (ren σ q)
  | .full p => .full (ren (liftRen σ) p)
  | .someQ p => .someQ (ren (liftRen σ) p)

def replaceTop (k : ℕ) : Nat → Nat
  | 0 => k
  | i+1 => i

variable {n m : ℕ}
def up (η : ℕ → Tm V n) : ℕ → Tm V (n+1)
  | 0 => Bootstrapping.Semiterm.bvar 0
  | i+1 => (η i).bShift

def read (A : Sig V) {n : ℕ} (η : ℕ → Tm V n) : Pat → F V n
  | .un i x b => if b then ∼((A.un i).subst ![η x]) else (A.un i).subst ![η x]
  | .bin i x y b => if b then ∼((A.bin i).subst ![η x,η y]) else (A.bin i).subst ![η x,η y]
  | .conj p q => read A η p ⋏ read A η q
  | .disj p q => read A η p ⋎ read A η q
  | .full p => ∀' read A (up η) p
  | .someQ p => ∃' read A (up η) p

def out (A : Sig V) : Pat → Form V := read A name

variable (A : Sig V)

theorem read_dual (η : ℕ → Tm V n) (p : Pat) :
    read A η p.dual = ∼read A η p := by
  induction p generalizing n with
  | un i x b => cases b <;> simp [dual,read]
  | bin i x y b => cases b <;> simp [dual,read]
  | _ => simp [dual,read, *]

theorem read_arr (η : ℕ → Tm V n) (p q : Pat) :
    read A η (arr p q) = (read A η p ➝ read A η q) := by
  simp [arr,read,read_dual,Bootstrapping.Semiformula.imp_def]

theorem read_equiv (η : ℕ → Tm V n) (p q : Pat) :
    read A η (equiv p q) = (read A η p ⭤ read A η q) := by
  simp [equiv,read,read_arr,LogicalConnective.iff]

theorem read_ren (η : ℕ → Tm V n) (σ : ℕ → ℕ) (p : Pat) :
    read A η (ren σ p) = read A (η ∘ σ) p := by
  have hu {k} (ρ : ℕ → Tm V k) (f : ℕ → ℕ) : up ρ ∘ liftRen f = up (ρ ∘ f) := by
    funext i; cases i <;> rfl
  induction p generalizing n σ <;> simp [read,ren,Function.comp_apply, *]

theorem read_subst (η : ℕ → Tm V n) (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) (p : Pat) :
    (read A η p).subst w = read A (fun i => (η i).subst w) p := by
  have hu {k l} (ρ : ℕ → Tm V k) (f : Bootstrapping.SemitermVec V ℒₒᵣ k l) :
      (fun i => (up ρ i).subst f.q) = up (fun i => (ρ i).subst f) := by
    funext i; cases i <;> simp [up]
  induction p generalizing n m with
  | un i x b => cases b <;> simp [read,Bootstrapping.Semiformula.substs_substs]
  | bin i x y b => cases b <;> simp [read,Bootstrapping.Semiformula.substs_substs]
  | _ => simp [read, *]

theorem read_shift (η : ℕ → Tm V n) (p : Pat) :
    (read A η p).shift = read A (fun i => (η i).shift) p := by
  have hu {k} (ρ : ℕ → Tm V k) :
      (fun i => (up ρ i).shift) = up (fun i => (ρ i).shift) := by
    funext i; cases i <;> simp [up,←Bootstrapping.Semiterm.bShift_shift_comm]
  induction p generalizing n with
  | un i x b => cases b <;> simp [read,Bootstrapping.Semiformula.shift_substs,A.hu]
  | bin i x y b => cases b <;> simp [read,Bootstrapping.Semiformula.shift_substs,A.hb]
  | _ => simp [read, *]

theorem out_shift (p : Pat) : out A (ren Nat.succ p) = (out A p).shift := by
  rw [out,read_ren,read_shift]
  congr 1
  funext i
  simp [name]

theorem out_eigen (p : Pat) : (read A (up name) p).free = out A p := by
  unfold Bootstrapping.Semiformula.free out
  rw [read_shift,read_subst]
  congr 1
  funext i
  cases i <;> simp [up,name]

theorem out_inst (k : ℕ) (p : Pat) :
    (read A (up name) p).subst ![name k] = out A (ren (replaceTop k) p) := by
  rw [read_subst,out,read_ren]
  congr 1
  funext i
  cases i <;> simp [up,name,replaceTop]
end Pat
end
end PropSnd.NumeralRule.NativeDeductive

