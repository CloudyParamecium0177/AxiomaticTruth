import TruthLib.EASyntax.Words
import TruthLib.EAFormulaTemplates

/-! Serializing the fixed arithmetic graph formulas into the actual
five-connective, named, prefix language of paper III. External recursion
here is only on the chosen standard templates, never on internal input. -/
namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAStrings EAWordConstructors

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Bound-variable indices of the fixed template are mapped to named
variable tokens. The standard constant 1 is printed as successor of 0. -/
noncomputable def termCode {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) : V :=
  match t with
  | .bvar i => var (v i : V)
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => zero
  | .func Language.ORing.Func.one _ => next zero
  | .func Language.ORing.Func.add ts => sum (termCode (ts 0) v) (termCode (ts 1) v)
  | .func Language.ORing.Func.mul ts => prod (termCode (ts 0) v) (termCode (ts 1) v)

/-- Strict order is compiled into the paper's original language:
t<u iff some d satisfies S(t+d)=u. The compiler supplies a fresh name d. -/
noncomputable def relationCode {n m : ℕ} (r : (ℒₒᵣ).Rel m)
    (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (fresh : ℕ) : V :=
  match r with
  | Language.ORing.Rel.eq => eql (termCode (ts 0) v) (termCode (ts 1) v)
  | Language.ORing.Rel.lt =>
    ex (fresh : V) (eql (next (sum (termCode (ts 0) v) (var (fresh : V)))) (termCode (ts 1) v))

/-- Standard graph formulas from the weak arithmetic library can be
printed with arbitrary designated argument names. All introduced binders
have depth-indexed names at or above the initial fresh-name threshold. -/
noncomputable def code {n : ℕ} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (fresh : ℕ) : V :=
  Semiformula.rec' (C := fun n _ => (Fin n → ℕ) → ℕ → V)
    (fun _ _ => eql zero zero)
    (fun _ _ => neg (eql zero zero))
    (fun r ts v fresh => relationCode r ts v fresh)
    (fun r ts v fresh => neg (relationCode r ts v fresh))
    (fun _ _ l r v fresh => meet (l v fresh) (r v fresh))
    (fun _ _ l r v fresh => join (l v fresh) (r v fresh))
    (fun _ child v fresh => all (fresh : V) (child (fresh :> v) (fresh+1)))
    (fun _ child v fresh => ex (fresh : V) (child (fresh :> v) (fresh+1)))
    p v fresh

/-- The template list is concrete. x=0, y=1, w=2; internal graph
binders start at 3. Graph arguments are in the order printed in the paper. -/
noncomputable def templateWords (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) : Fin 9 → V :=
  let eqHead := eql (var 1) (var 0)
  let Rn : V := code Ln ![1,0] 3
  let R0 : V := code L0 ![1,0] 3
  let R1 : V := code L1 ![1,0] 3
  let j : V := code J ![1,2,0] 3
  let u (l : V) := ex 0 (node 7 l)
  ![ex 1 (node 7 eqHead), code E ![1] 3, neg (u Rn), node 7 (u R0), u R1,
    node 8 (u R0), u R1, ex 2 (u j), neg (ex 2 (ex 0 (append (node 7 j) (fixedToken 6))))]

theorem code_pos {n : ℕ} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (fresh : ℕ) :
    (0 : V) < code p v fresh := by
  induction p using Semiformula.rec' <;> simp only [code,Semiformula.rec']
  all_goals first
    | exact append_pos _ _
    | cases ‹(ℒₒᵣ).Rel _› <;> exact append_pos _ _

theorem templateWords_pos (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) (k : Fin 9) :
    (0 : V) < templateWords E Ln L0 L1 J k := by
  have hx : ∀ i : Fin 9, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  rcases hx k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact append_pos _ _
    | exact code_pos E _ _

/-- Width is taken over the nine actual fixed template words. -/
noncomputable def templates (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) :
    EAFormulaTemplates.Templates V where
  text := templateWords E Ln L0 L1 J
  width := ∑ k : Fin 9, log (templateWords (V := V) E Ln L0 L1 J k)
  pos := templateWords_pos E Ln L0 L1 J
  bounded := fun k => Finset.single_le_sum
    (f := fun k => log (templateWords (V := V) E Ln L0 L1 J k))
    (fun _ _ => zero_le) (Finset.mem_univ k)

end TruthLib.EAFixedGraphWords
