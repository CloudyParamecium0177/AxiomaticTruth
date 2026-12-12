import PropSnd.NumeralRule.NativeDeductiveCheck
/-! Extension of NativeDeductiveSchema for the ternary graph of the literal
conjunction constructor. The native proof compiler is reused unchanged. -/
namespace PropSnd.NumeralRule.NativeNegative
open NativeDeductive (F Form name Plan Valid)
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
  tri : Nat → F V 3
  hu : ∀ i, (un i).shift = un i
  hb : ∀ i, (bin i).shift = bin i
  ht : ∀ i, (tri i).shift = tri i

inductive Pat where
  | un (i x : Nat) (sgn : Bool)
  | bin (i x y : Nat) (sgn : Bool)
  | tri (i x y z : Nat) (sgn : Bool)
  | conj (p q : Pat)
  | disj (p q : Pat)
  | full (p : Pat)
  | someQ (p : Pat)
  deriving DecidableEq, Repr

namespace Pat
def dual : Pat → Pat
  | .un i x b => .un i x (!b)
  | .bin i x y b => .bin i x y (!b)
  | .tri i x y z b => .tri i x y z (!b)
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
  | .tri i x y z b => .tri i (σ x) (σ y) (σ z) b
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
  | .tri i x y z b => if b then ∼((A.tri i).subst ![η x,η y,η z]) else (A.tri i).subst ![η x,η y,η z]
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
  | tri i x y z b => cases b <;> simp [dual,read]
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
  | tri i x y z b => cases b <;> simp [read,Bootstrapping.Semiformula.substs_substs]
  | _ => simp [read, *]

theorem read_shift (η : ℕ → Tm V n) (p : Pat) :
    (read A η p).shift = read A (fun i => (η i).shift) p := by
  have hu {k} (ρ : ℕ → Tm V k) :
      (fun i => (up ρ i).shift) = up (fun i => (ρ i).shift) := by
    funext i; cases i <;> simp [up,←Bootstrapping.Semiterm.bShift_shift_comm]
  induction p generalizing n with
  | un i x b => cases b <;> simp [read,Bootstrapping.Semiformula.shift_substs,A.hu]
  | bin i x y b => cases b <;> simp [read,Bootstrapping.Semiformula.shift_substs,A.hb]
  | tri i x y z b => cases b <;> simp [read,Bootstrapping.Semiformula.shift_substs,A.ht]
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
open Pat
/-- This finite check only validates the *shape* of a fixed derivation.
Its soundness below constructs a proof checked by PA itself. -/
def accept : Plan → List Pat → Bool
  | .ax i, Γ =>
    match Γ[i]? with
    | some p => decide (p.dual ∈ Γ)
    | _ => false
  | .both i l r, Γ =>
    match Γ[i]? with
    | some (.conj p q) => accept l (p::Γ) && accept r (q::Γ)
    | _ => false
  | .either i d, Γ =>
    match Γ[i]? with
    | some (.disj p q) => accept d (p::q::Γ)
    | _ => false
  | .eigen i d, Γ =>
    match Γ[i]? with
    | some (.full p) => accept d (p::Γ.map (ren Nat.succ))
    | _ => false
  | .inst i k d, Γ =>
    match Γ[i]? with
    | some (.someQ p) => accept d (ren (replaceTop k) p::Γ)
    | _ => false

theorem valid (A : Sig V) (Γ : List Pat) (d : Plan)
    (h : accept d Γ = true) : Valid (Γ.map (out A)) d := by
  induction d generalizing Γ with
  | ax i =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some p =>
      simp [accept,e] at h
      apply Valid.ax (p:=out A p) (by simp [e])
      have H := List.mem_map_of_mem (f:=out A) h
      simpa only [out,read_dual] using H
  | both i l r hl hr =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case conj p q =>
        apply Valid.both (p:=out A p) (q:=out A q)
        · simp [e,out,Pat.read]
        · exact hl _ h.1
        · exact hr _ h.2
  | either i d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case disj p q =>
        apply Valid.either (p:=out A p) (q:=out A q)
        · simp [e,out,Pat.read]
        · exact ih _ h
  | eigen i d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case full p =>
        apply Valid.eigen (m:=Pat.read A (up name) p)
        · simp [e,out,Pat.read]
        · rw [out_eigen]
          have E : out A ∘ ren Nat.succ = (Bootstrapping.Semiformula.shift : Form V → Form V) ∘ out A := by
            funext z; exact out_shift A z
          simpa only [List.map_cons,List.map_map,E] using ih _ h
  | inst i k d ih =>
    cases e : Γ[i]? with
    | none => simp [accept,e] at h
    | some u =>
      cases u <;> simp [accept,e] at h
      case someQ p =>
        apply Valid.inst (m:=Pat.read A (up name) p)
        · simp [e,out,Pat.read]
        · rw [out_inst]
          exact ih _ h


end
end PropSnd.NumeralRule.NativeNegative
