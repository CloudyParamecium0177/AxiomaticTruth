import TruthLib.Arithmetic.PredicateLanguage
import Foundation.FirstOrder.Arithmetic.EA.Basic

/-! Eliminate the ambient arithmetic notation 1 and < without changing
the source predicate or the domain. This is an external, uniform syntax
translation for the *defining formulas*, not a regularity assumption on
truth about internal sentence codes. -/
namespace TruthLib.EAPaperLanguage
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperDefinitionFormulas

inductive Func : ℕ → Type where
  | zero : Func 0
  | succ : Func 1
  | add : Func 2
  | mul : Func 2

inductive Rel (k : ℕ) : ℕ → Type where
  | eq : Rel k 2
  | pred : Rel k k

def paperLang (k : ℕ) : Language where
  Func := Func
  Rel := Rel k

section construction
variable {k n : ℕ}

abbrev PT (k n : ℕ) := ClosedSemiterm (paperLang k) n
abbrev PF (k n : ℕ) := Semisentence (paperLang k) n

def z : PT k n := .func Func.zero ![]
def sc (t : PT k n) : PT k n := .func Func.succ ![t]
def ad (s t : PT k n) : PT k n := .func Func.add ![s,t]
def ml (s t : PT k n) : PT k n := .func Func.mul ![s,t]

def lowerTerm : ClosedSemiterm (Expanded k) n → PT k n
  | .bvar i => .bvar i
  | .fvar i => i.elim
  | .func (Sum.inr e) _ => e.elim
  | .func (Sum.inl Language.ORing.Func.zero) _ => z
  | .func (Sum.inl Language.ORing.Func.one) _ => sc z
  | .func (Sum.inl Language.ORing.Func.add) v => ad (lowerTerm (v 0)) (lowerTerm (v 1))
  | .func (Sum.inl Language.ORing.Func.mul) v => ml (lowerTerm (v 0)) (lowerTerm (v 1))

def less (s t : PT k n) : PF k n :=
  .exs (.rel Rel.eq ![sc (ad (Rew.bShift s) (.bvar 0)),Rew.bShift t])

def lowerRel {m : ℕ} (r : (Expanded k).Rel m) (v : Fin m → ClosedSemiterm (Expanded k) n) :
    PF k n :=
  match r with
  | Sum.inl Language.ORing.Rel.eq => .rel Rel.eq ![lowerTerm (v 0),lowerTerm (v 1)]
  | Sum.inl Language.ORing.Rel.lt => less (lowerTerm (v 0)) (lowerTerm (v 1))
  | Sum.inr PredSymbol.pred => .rel Rel.pred (lowerTerm ∘ v)

def lower (f : Semisentence (Expanded k) n) : PF k n :=
  Semiformula.rec' (C := fun n _ => PF k n)
    .verum .falsum
    (fun r v => lowerRel r v) (fun r v => (lowerRel r v).neg)
    (fun _ _ x y => .and x y)
    (fun _ _ x y => .or x y)
    (fun _ q => .all q)
    (fun _ q => .exs q) f

end construction

section semantics
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {k n : ℕ}

@[instance_reducible] def paperStructure (P : (Fin k → V) → Prop) :
    Tarski.Structure (paperLang k) V where
  func := fun _ f => match f with
    | .zero => fun _ => 0
    | .succ => fun e => e 0 + 1
    | .add => fun e => e 0 + e 1
    | .mul => fun e => e 0 * e 1
  rel := fun _ r => match r with
    | .eq => fun e => e 0 = e 1
    | .pred => P

theorem lowerTerm_eval (P : (Fin k → V) → Prop) (e : Fin n → V)
    (t : ClosedSemiterm (Expanded k) n) :
    (lowerTerm t).val (s := paperStructure P) e Empty.elim =
      t.val (s := expandedStructure P) e Empty.elim := by
  induction t with
  | bvar _ => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    rcases f with f | f
    · cases f
      · rfl
      · change (0 : V) + 1 = 1
        exact zero_add (1:V)
      · change (lowerTerm (v 0)).val (s := paperStructure P) e Empty.elim +
            (lowerTerm (v 1)).val (s := paperStructure P) e Empty.elim =
          (v 0).val (s := expandedStructure P) e Empty.elim +
            (v 1).val (s := expandedStructure P) e Empty.elim
        rw [ih,ih]
      · change (lowerTerm (v 0)).val (s := paperStructure P) e Empty.elim *
            (lowerTerm (v 1)).val (s := paperStructure P) e Empty.elim =
          (v 0).val (s := expandedStructure P) e Empty.elim *
            (v 1).val (s := expandedStructure P) e Empty.elim
        rw [ih,ih]
    · exact f.elim

theorem less_eval (P : (Fin k → V) → Prop) (e : Fin n → V) (s t : PT k n) :
    (less s t).Eval (s := paperStructure P) e Empty.elim ↔
      s.val (s := paperStructure P) e Empty.elim < t.val (s := paperStructure P) e Empty.elim := by
  change (∃ d : V,
    (Rew.bShift s).val (s := paperStructure P) (d :> e) Empty.elim + d + 1 =
      (Rew.bShift t).val (s := paperStructure P) (d :> e) Empty.elim) ↔ _
  simp only [Semiterm.val_bShift]
  constructor
  · rintro ⟨d,hd⟩
    rw [←hd]
    exact (le_self_add : _ ≤ _+d).trans_lt (lt_add_one _)
  · intro h
    obtain ⟨d,hd⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
    exact ⟨d,by rw [hd]; ac_rfl⟩

theorem lowerRel_eval (P : (Fin k → V) → Prop) (e : Fin n → V) {m : ℕ}
    (r : (Expanded k).Rel m) (v : Fin m → ClosedSemiterm (Expanded k) n) :
    (lowerRel r v).Eval (s := paperStructure P) e Empty.elim ↔
      (Semiformula.rel r v).Eval (s := expandedStructure P) e Empty.elim := by
  rcases r with r | r
  · cases r with
    | eq =>
      change ((lowerTerm (v 0)).val (s := paperStructure P) e Empty.elim =
        (lowerTerm (v 1)).val (s := paperStructure P) e Empty.elim) ↔
        ((v 0).val (s := expandedStructure P) e Empty.elim =
        (v 1).val (s := expandedStructure P) e Empty.elim)
      rw [lowerTerm_eval,lowerTerm_eval]
    | lt =>
      rw [lowerRel,less_eval,lowerTerm_eval,lowerTerm_eval]
      rfl
  · cases r
    change P (fun i => (lowerTerm (v i)).val (s := paperStructure P) e Empty.elim) ↔
      P (fun i => (v i).val (s := expandedStructure P) e Empty.elim)
    have h : (fun i => (lowerTerm (v i)).val (s := paperStructure P) e Empty.elim) =
      (fun i => (v i).val (s := expandedStructure P) e Empty.elim) :=
        funext (fun i => lowerTerm_eval P e (v i))
    rw [h]

theorem lower_eval (P : (Fin k → V) → Prop) {n : ℕ} (φ : Semisentence (Expanded k) n) :
    ∀ e : Fin n → V,
      (lower φ).Eval (s := paperStructure P) e Empty.elim ↔
        φ.Eval (s := expandedStructure P) e Empty.elim := by
  induction φ using Semiformula.rec' with
  | hverum => intro e; rfl
  | hfalsum => intro e; rfl
  | hrel r v => intro e; exact lowerRel_eval P e r v
  | hnrel r v =>
    intro e
    change ((lowerRel r v).neg).Eval (s := paperStructure P) e Empty.elim ↔
      ((Semiformula.rel r v).neg).Eval (s := expandedStructure P) e Empty.elim
    simp only [Semiformula.Eval, ← Semiformula.neg_eq, LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.neg_eq]
    exact not_congr (lowerRel_eval P e r v)
  | hand p q hp hq =>
    intro e
    exact and_congr (hp e) (hq e)
  | hor p q hp hq =>
    intro e
    exact or_congr (hp e) (hq e)
  | hall p h =>
    intro e
    exact forall_congr' (fun x => h (x :> e))
  | hexs p h =>
    intro e
    exact exists_congr (fun x => h (x :> e))

end semantics
end TruthLib.EAPaperLanguage
