import TruthLib.RigidityArithmeticUpperTowerHull

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Compact
open Filter
local notation "𝒰" => hyperfilter ℕ

variable (P : Panel) (i : ℕ)

def same : Setoid (hull P i) where
  r x y := ∀ᶠ k in 𝒰, x.val k = y.val k
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => rfl
    symm := fun h => h.mono fun _ e => e.symm
    trans := fun h g => (h.and g).mono fun _ e => e.1.trans e.2 }

def Domain := Quotient (same P i)

instance domain_small : Countable (Domain P i) := by
  have : Countable (hull P i) := (hull_small P i).to_subtype
  exact (Quotient.mk_surjective (s:=same P i)).countable

variable {P i}

noncomputable def sample (x : Domain P i) : Row P i :=
  (Quotient.out (s:=same P i) x).val

theorem sample_mem (x : Domain P i) : sample x ∈ hull P i :=
  (Quotient.out (s:=same P i) x).property

def project (x : Row P i) (hx : x ∈ hull P i) : Domain P i :=
  Quotient.mk (same P i) ⟨x,hx⟩

theorem sample_project (x : Row P i) (hx : x ∈ hull P i) :
    ∀ᶠ k in 𝒰, sample (project x hx) k = x k :=
  Quotient.exact (s:=same P i) (Quotient.out_eq (s:=same P i) (project x hx))

theorem sample_eq (x y : Domain P i) :
    x = y ↔ ∀ᶠ k in 𝒰, sample x k = sample y k := by
  constructor
  · rintro rfl
    exact Eventually.of_forall fun _ => rfl
  · intro h
    let a := Quotient.out (s:=same P i) x
    let b := Quotient.out (s:=same P i) y
    have hh : Quotient.mk (same P i) a = Quotient.mk (same P i) b := Quotient.sound h
    exact (Quotient.out_eq (s:=same P i) x).symm.trans (hh.trans (Quotient.out_eq y))

noncomputable def applyOp (o : Op) (v : Fin o.arity → Domain P i) : Domain P i :=
  project (run P i o (sample ∘ v)) (hull_run P i o _ (fun j => sample_mem (v j)))

theorem sample_op (o : Op) (v : Fin o.arity → Domain P i) :
    ∀ᶠ k in 𝒰, sample (applyOp o v) k = act ((P k).node i) o (fun j => sample (v j) k) :=
  sample_project _ _

noncomputable instance domain_arith : ORingStructure (Domain P i) where
  zero := applyOp .zero ![]
  one := applyOp .one ![]
  add x y := applyOp .add ![x,y]
  mul x y := applyOp .mul ![x,y]
  lt x y := ∀ᶠ k in 𝒰, sample x k < sample y k

theorem sample_lt (x y : Domain P i) :
    x < y ↔ ∀ᶠ k in 𝒰, sample x k < sample y k := Iff.rfl

theorem sample_zero (P : Panel) (i : ℕ) :
    ∀ᶠ k in 𝒰, sample (0 : Domain P i) k = 0 :=
  sample_op .zero (![] : Fin 0 → Domain P i)

theorem sample_one (P : Panel) (i : ℕ) :
    ∀ᶠ k in 𝒰, sample (1 : Domain P i) k = 1 :=
  sample_op .one (![] : Fin 0 → Domain P i)

theorem sample_add (x y : Domain P i) :
    ∀ᶠ k in 𝒰, sample (x+y) k = sample x k + sample y k :=
  sample_op .add ![x,y]

theorem sample_mul (x y : Domain P i) :
    ∀ᶠ k in 𝒰, sample (x*y) k = sample x k * sample y k :=
  sample_op .mul ![x,y]

theorem event_iff {p q : ℕ → Prop} (h : ∀ᶠ k in 𝒰, p k ↔ q k) :
    (∀ᶠ k in 𝒰, p k) ↔ ∀ᶠ k in 𝒰, q k :=
  ⟨fun hp => hp.congr h, fun hq => hq.congr (h.mono fun _ e => e.symm)⟩

theorem event_eq {X : ℕ → Type} {x y : ∀ k, X k}
    (h : ∀ᶠ k in 𝒰, x k = y k) (p : ∀ k, X k → Prop) :
    (∀ᶠ k in 𝒰, p k (x k)) ↔ ∀ᶠ k in 𝒰, p k (y k) :=
  event_iff (h.mono (fun _ e => e ▸ Iff.rfl))

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
