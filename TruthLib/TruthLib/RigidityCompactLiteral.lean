import TruthLib.RigidityPortableCompiler

/-! Represent a standard Gödel quote by the graph of its pairing tree.
This does not compute or expand the (possibly giant) natural digit string. -/
namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

inductive CodeTree where
  | lit (k : Nat)
  | succ (a : CodeTree)
  | pair (a b : CodeTree)

noncomputable def CodeTree.value {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    CodeTree → V
  | .lit k => (↑k : V)
  | .succ a => a.value + 1
  | .pair a b => ⟪a.value,b.value⟫

def CodeTree.graph : CodeTree → 𝚺ᴬ₀.Semisentence 1
  | .lit k => .mkSigma “x. x = ↑k”
  | .succ a => .mkSigma “x. ∃ s < x, !a.graph s ∧ x = s + 1”
  | .pair a b => .mkSigma “x. ∃ s <⁺ x, ∃ t <⁺ x, !a.graph s ∧ !b.graph t ∧ !pairDef x s t”

theorem CodeTree.graph_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (a : CodeTree) (x : V) : (V ⊧/![x] a.graph.val) ↔ x = a.value := by
  induction a generalizing x with
  | «lit» k => simp [CodeTree.graph,CodeTree.value,numeral_eq_natCast]
  | succ a ih =>
    simp [CodeTree.graph,CodeTree.value,Semiformula.Evalb,ih]
    rintro rfl
    exact lt_add_one _
  | pair a b ih₁ ih₂ =>
    simp [CodeTree.graph,CodeTree.value,Semiformula.Evalb,ih₁,ih₂]
    exact ⟨fun h => h.2.2, fun h => ⟨h ▸ le_pair_left _ _,h ▸ le_pair_right _ _,h⟩⟩

private def v2 (t u : CodeTree) : CodeTree := .succ (.pair t (.succ (.pair u (.lit 0))))
private def tag2 (tag : Nat) (a b : CodeTree) : CodeTree := .succ (.pair (.lit tag) (.pair a b))
private def tagged (tag : Nat) (a : CodeTree) : CodeTree := .succ (.pair (.lit tag) a)
private def atom (tag arity index : Nat) (v : CodeTree) : CodeTree :=
  tagged tag (.pair (.lit arity) (.pair (.lit index) v))

def termTree : ClosedSemiterm ℒₒᵣ n → CodeTree
  | .bvar i => tagged 0 (.lit i)
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => atom 2 0 0 (.lit 0)
  | .func Language.ORing.Func.one _ => atom 2 0 1 (.lit 0)
  | .func Language.ORing.Func.add v => atom 2 2 0 (v2 (termTree (v 0)) (termTree (v 1)))
  | .func Language.ORing.Func.mul v => atom 2 2 1 (v2 (termTree (v 0)) (termTree (v 1)))

def formulaTree : ArithmeticSemisentence n → CodeTree
  | .verum => tagged 2 (.lit 0)
  | .falsum => tagged 3 (.lit 0)
  | .rel Language.ORing.Rel.eq v => atom 0 2 0 (v2 (termTree (v 0)) (termTree (v 1)))
  | .rel Language.ORing.Rel.lt v => atom 0 2 1 (v2 (termTree (v 0)) (termTree (v 1)))
  | .nrel Language.ORing.Rel.eq v => atom 1 2 0 (v2 (termTree (v 0)) (termTree (v 1)))
  | .nrel Language.ORing.Rel.lt v => atom 1 2 1 (v2 (termTree (v 0)) (termTree (v 1)))
  | .and a b => tag2 4 (formulaTree a) (formulaTree b)
  | .or a b => tag2 5 (formulaTree a) (formulaTree b)
  | .all a => tagged 6 (formulaTree a)
  | .exs a => tagged 7 (formulaTree a)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


theorem termTree_value (t : ClosedSemiterm ℒₒᵣ n) :
    (termTree t).value = (⌜t⌝ : V) := by
  induction t with
  | bvar i => rfl
  | fvar x => cases x
  | func f v ih =>
    cases f
    case zero =>
      rw [show v = ![] from Matrix.empty_eq v]
      rfl
    case one =>
      rw [show v = ![] from Matrix.empty_eq v]
      change (^func 0 (↑(1 : ℕ)) 0 : V) = _
      rfl
    case add =>
      simp only [termTree,atom,tagged,v2,CodeTree.value,ih]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl
    case mul =>
      simp only [termTree,atom,tagged,v2,CodeTree.value,ih]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl

theorem formulaTree_value (p : ArithmeticSemisentence n) :
    (formulaTree p).value = (⌜p⌝ : V) := by
  induction p with
  | verum => rfl
  | falsum => rfl

  | rel r v =>
    cases r
    case eq =>
      simp only [formulaTree,atom,tagged,v2,CodeTree.value,termTree_value]
      rw [Matrix.fun_eq_vec_two v]
      rfl
    case lt =>
      have hl : (ltIndex : V) = 1 := by
        change (((1 : ℕ) : V) = 1); simp
      simp only [formulaTree,atom,tagged,v2,CodeTree.value,termTree_value]
      rw [Matrix.fun_eq_vec_two v]
      rw [show (⌜(.rel Language.ORing.Rel.lt ![v 0,v 1] : ArithmeticSemisentence _)⌝ : V) =
        qqLT ⌜v 0⌝ ⌜v 1⌝ from Sentence.quote_lessThan _ _]
      simp only [qqLT,qqRel,hl,adjoin_def,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  | nrel r v =>
    cases r
    case eq =>
      simp only [formulaTree,atom,tagged,v2,CodeTree.value,termTree_value]
      rw [Matrix.fun_eq_vec_two v]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Nat.cast_one,Nat.cast_ofNat]
      rfl
    case lt =>
      have hl : (ltIndex : V) = 1 := by
        change (((1 : ℕ) : V) = 1); simp
      simp only [formulaTree,atom,tagged,v2,CodeTree.value,termTree_value]
      rw [Matrix.fun_eq_vec_two v]
      rw [show (⌜(.nrel Language.ORing.Rel.lt ![v 0,v 1] : ArithmeticSemisentence _)⌝ : V) =
        qqNLT ⌜v 0⌝ ⌜v 1⌝ from Sentence.quote_notLessThan _ _]
      simp only [qqNLT,qqNRel,hl,adjoin_def,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  | and a b ih₁ ih₂ => simp only [formulaTree,tag2,CodeTree.value,ih₁,ih₂]; rfl
  | or a b ih₁ ih₂ => simp only [formulaTree,tag2,CodeTree.value,ih₁,ih₂]; rfl
  | all a ih =>
    rw [show (⌜(.all a : ArithmeticSemisentence _)⌝ : V) = ^∀ (⌜a⌝ : V) from Sentence.quote_all a]
    simp only [formulaTree,tagged,CodeTree.value,ih,qqAll,Nat.cast_ofNat]
  | exs a ih =>
    rw [show (⌜(.exs a : ArithmeticSemisentence _)⌝ : V) = ^∃ (⌜a⌝ : V) from Sentence.quote_ex a]
    simp only [formulaTree,tagged,CodeTree.value,ih,qqExs,Nat.cast_ofNat]

def quoteGraph (σ : ArithmeticSemisentence n) : 𝚺ᴬ₀.Semisentence 1 := (formulaTree σ).graph

theorem quoteGraph_exact (σ : ArithmeticSemisentence n) (x : V) :
    (V ⊧/![x] (quoteGraph σ).val) ↔ x = (⌜σ⌝ : V) := by
  rw [quoteGraph,CodeTree.graph_exact,formulaTree_value]

#print axioms quoteGraph_exact
end TruthLib.RigidityCompactLiteral
