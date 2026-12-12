import PropSnd.NumeralRule.PortableBoundedSyntax
import Mathlib.Data.Fin.Basic

/-! Portable bounded validity is unchanged along arithmetic initial
embeddings, without any common proof numbering or model interface. -/
namespace ATPortableBounded

structure InitialArithmeticMap (A B : Type)
    [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]
    [OfNat B 0] [OfNat B 1] [Add B] [Mul B] [LT B] where
  app : A → B
  injective : Function.Injective app
  map_zero : app 0 = 0
  map_one : app 1 = 1
  map_add : ∀ x y, app (x+y) = app x + app y
  map_mul : ∀ x y, app (x*y) = app x * app y
  lt_iff : ∀ x y, app x < app y ↔ x < y
  initial : ∀ {x y}, y < app x → ∃ z, app z = y

variable {A B : Type}
    [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]
    [OfNat B 0] [OfNat B 1] [Add B] [Mul B] [LT B]

namespace InitialArithmeticMap

theorem map_term (f : InitialArithmeticMap A B) (t : Term n) (e : Fin n → A) :
    f.app (t.val e) = t.val (f.app ∘ e) := by
  induction t with
  | var => rfl
  | zero => exact f.map_zero
  | one => exact f.map_one
  | add t u ht hu => simp [Term.val, f.map_add, ht, hu]
  | mul t u ht hu => simp [Term.val, f.map_mul, ht, hu]

private theorem compose_cons (f : InitialArithmeticMap A B) (x : A) (e : Fin n → A) :
    (f.app ∘ Fin.cases x e) = Fin.cases (f.app x) (f.app ∘ e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem preserves_bounded (f : InitialArithmeticMap A B) (p : Formula n) (e : Fin n → A) :
    p.holds (f.app ∘ e) ↔ p.holds e := by
  induction p with
  | eq t u => simp only [Formula.holds, ← f.map_term, f.injective.eq_iff]
  | less t u => simp only [Formula.holds, ← f.map_term, f.lt_iff]
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | exLt t p ih =>
    simp only [Formula.holds, ← f.map_term]
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨x,rfl⟩ := f.initial hy
      rw [← f.compose_cons] at hp
      exact ⟨x,(f.lt_iff _ _).mp hy,(ih _).mp hp⟩
    · rintro ⟨x,hx,hp⟩
      refine ⟨f.app x,(f.lt_iff _ _).mpr hx,?_⟩
      rw [← f.compose_cons]
      exact (ih _).mpr hp

theorem hit_up (f : InitialArithmeticMap A B) (p : Formula 1) {x : A} (h : p.holds (fun _ => x)) :
    p.holds (fun _ => f.app x) := by
  exact (f.preserves_bounded p (fun _ => x)).mpr h

theorem noHit_down (f : InitialArithmeticMap A B) (p : Formula 1)
    (h : ∀ x : B, ¬p.holds (fun _ => x)) : ∀ x : A, ¬p.holds (fun _ => x) :=
  fun x hx => h (f.app x) (f.hit_up p hx)

end InitialArithmeticMap
#print axioms InitialArithmeticMap.preserves_bounded
#print axioms InitialArithmeticMap.hit_up
#print axioms InitialArithmeticMap.noHit_down
end ATPortableBounded
