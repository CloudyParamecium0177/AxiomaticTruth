import Std

/-! Finite proof schemata used *inside* the arithmetic construction.
A positive sign puts a formula on the left of a classical sequent, a
negative sign on the right. The target has only negation and conjunction. -/
namespace PropSnd.Sequent

inductive Sign (α : Type u) where
  | pos (f : α)
  | neg (f : α)
  deriving DecidableEq

structure Connectives (α : Type u) where
  not : α → α
  and : α → α → α

def Connectives.imp (c : Connectives α) (p q : α) := c.not (c.and p (c.not q))
def Connectives.or (c : Connectives α) (p q : α) := c.not (c.and (c.not p) (c.not q))
def Connectives.iff (c : Connectives α) (p q : α) := c.and (c.imp p q) (c.imp q p)

structure Calculus (α : Type u) extends Connectives α where
  refutes : List (Sign α) → Prop
  ax {g p} : .pos p ∈ g → .neg p ∈ g → refutes g
  weaken {g h} : (∀ x ∈ g, x ∈ h) → refutes g → refutes h
  cut {g p} : refutes (.pos p :: g) → refutes (.neg p :: g) → refutes g
  notL {g p} : refutes (.neg p :: g) → refutes (.pos (not p) :: g)
  notR {g p} : refutes (.pos p :: g) → refutes (.neg (not p) :: g)
  andL {g p q} : refutes (.pos p :: .pos q :: g) → refutes (.pos (and p q) :: g)
  andR {g p q} : refutes (.neg p :: g) → refutes (.neg q :: g) → refutes (.neg (and p q) :: g)

inductive Pattern (α : Type) where
  | var (i : α)
  | not (p : Pattern α)
  | and (p q : Pattern α)
  deriving DecidableEq

namespace Pattern

def imp (p q : Pattern α) := not (and p (not q))
def or (p q : Pattern α) := not (and (not p) (not q))
def iff (p q : Pattern α) := and (imp p q) (imp q p)

def inst (c : Connectives β) (r : α → β) : Pattern α → β
  | var i => r i
  | not p => c.not (inst c r p)
  | and p q => c.and (inst c r p) (inst c r q)

def val (r : α → Bool) : Pattern α → Bool
  | var i => r i
  | not p => !(val r p)
  | and p q => val r p && val r q

end Pattern

variable (C : Calculus β)

private theorem signed {r : α → β} {v : α → Bool} {g : List (Sign β)}
    (atoms : ∀ i, (if v i then Sign.pos (r i) else .neg (r i)) ∈ g)
    (p : Pattern α) :
    C.refutes ((if p.val v then Sign.neg (p.inst C.toConnectives r)
                           else .pos (p.inst C.toConnectives r)) :: g) := by
  induction p with
  | var i =>
    cases h : v i <;> simp only [Pattern.val, Pattern.inst, h, Bool.false_eq_true, if_false, if_true]
    · exact C.ax (.head _) (.tail _ (by simpa [h] using atoms i))
    · exact C.ax (.tail _ (by simpa [h] using atoms i)) (.head _)
  | not p ih =>
    cases h : p.val v <;> simp [h, Pattern.val, Pattern.inst] at ih ⊢
    · exact C.notR ih
    · exact C.notL ih
  | and p q hp hq =>
    cases hl : p.val v <;> cases hr : q.val v <;>
      simp [hl, hr, Pattern.val, Pattern.inst] at hp hq ⊢
    · apply C.andL
      exact C.weaken (by intro x hx; rcases List.mem_cons.mp hx with rfl | h
                         · exact .head _
                         · exact .tail _ (.tail _ h)) hp
    · apply C.andL
      exact C.weaken (by intro x hx; rcases List.mem_cons.mp hx with rfl | h
                         · exact .head _
                         · exact .tail _ (.tail _ h)) hp
    · apply C.andL
      exact C.weaken (by intro x hx; simp_all) hq
    · exact C.andR hp hq

private theorem splitAtoms {r : α → β} [DecidableEq α] (p : Pattern α)
    (h : ∀ v : α → Bool, p.val v = true) (xs : List α)
    (v : α → Bool) (g : List (Sign β))
    (assigned : ∀ i, i ∉ xs → (if v i then Sign.pos (r i) else .neg (r i)) ∈ g)
    (target : Sign.neg (p.inst C.toConnectives r) ∈ g) : C.refutes g := by
  induction xs generalizing v g with
  | nil =>
    have d := signed C (v := v) (fun i => assigned i (by simp)) p
    rw [h, if_pos rfl] at d
    exact C.weaken (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> assumption) d
  | cons a xs ih =>
    apply C.cut (p := r a)
    · apply ih (fun i => if i = a then true else v i) _ _ (.tail _ target)
      intro i hi
      by_cases e : i = a
      · subst i; simp
      · simp only [if_neg e]
        exact .tail _ (assigned i (by simp [e, hi]))
    · apply ih (fun i => if i = a then false else v i) _ _ (.tail _ target)
      intro i hi
      by_cases e : i = a
      · subst i; simp
      · simp only [if_neg e]
        exact .tail _ (assigned i (by simp [e, hi]))

def Calculus.proves (C : Calculus β) (p : β) := C.refutes [.neg p]

theorem tautology {n : Nat} (p : Pattern (Fin n)) (r : Fin n → β)
    (h : ∀ v : Fin n → Bool, p.val v = true) : C.proves (p.inst C.toConnectives r) := by
  apply splitAtoms C p h (List.finRange n) (fun _ => false) _
    (fun i hi => False.elim (hi (by simpa using List.getElem_mem (l := List.finRange n) (n := i.val) (by simp)))) (.head _)

theorem mp {a b : β} (ab : C.proves (C.imp a b)) (ha : C.proves a) : C.proves b := by
  apply C.cut (p := C.imp a b)
  · apply C.notL
    apply C.andR
    · exact C.weaken (by simp) ha
    · apply C.notR
      exact C.ax (.head _) (by simp)
  · exact C.weaken (by simp) ab

end PropSnd.Sequent
