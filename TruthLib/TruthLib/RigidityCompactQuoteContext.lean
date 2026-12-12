import TruthLib.RigidityCompactNumeralTree
import TruthLib.RigidityReflectionRawGraph

namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false

def planTag (k : Nat) (p : CodePlan) : CodePlan := .succ (.pair (.lit k) p)
def plan2 (k : Nat) (p q : CodePlan) : CodePlan := planTag k (.pair p q)
def planVec (p q : CodePlan) : CodePlan := .succ (.pair p (.succ (.pair q (.lit 0))))
def planAtom (k a i : Nat) (p : CodePlan) : CodePlan := planTag k (.pair (.lit a) (.pair (.lit i) p))

def termContext (h : ξ → CodePlan) : ArithmeticSemiterm ξ n → CodePlan
  | .bvar i => planTag 0 (.lit i)
  | .fvar x => h x
  | .func Language.ORing.Func.zero _ => planAtom 2 0 0 (.lit 0)
  | .func Language.ORing.Func.one _ => planAtom 2 0 1 (.lit 0)
  | .func Language.ORing.Func.add v => planAtom 2 2 0 (planVec (termContext h (v 0)) (termContext h (v 1)))
  | .func Language.ORing.Func.mul v => planAtom 2 2 1 (planVec (termContext h (v 0)) (termContext h (v 1)))

def formulaContext (h : ξ → CodePlan) : ArithmeticSemiformula ξ n → CodePlan
  | .verum => planTag 2 (.lit 0)
  | .falsum => planTag 3 (.lit 0)
  | .rel Language.ORing.Rel.eq v => planAtom 0 2 0 (planVec (termContext h (v 0)) (termContext h (v 1)))
  | .rel Language.ORing.Rel.lt v => planAtom 0 2 1 (planVec (termContext h (v 0)) (termContext h (v 1)))
  | .nrel Language.ORing.Rel.eq v => planAtom 1 2 0 (planVec (termContext h (v 0)) (termContext h (v 1)))
  | .nrel Language.ORing.Rel.lt v => planAtom 1 2 1 (planVec (termContext h (v 0)) (termContext h (v 1)))
  | .and a b => plan2 4 (formulaContext h a) (formulaContext h b)
  | .or a b => plan2 5 (formulaContext h a) (formulaContext h b)
  | .all a => planTag 6 (formulaContext h a)
  | .exs a => planTag 7 (formulaContext h a)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem termContext_quote (a : ArithmeticSemiterm ξ n) (h : ξ → CodePlan) (k : ξ → ℕ)
    (hh : ∀ x : ξ, (h x).value = (⌜(↑(k x) : ClosedSemiterm ℒₒᵣ n)⌝ : V)) :
    ((termContext h a).value : V) =
      ⌜((Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))) a)⌝ := by
  induction a with
  | bvar i => rfl
  | fvar x => exact hh x
  | func f v ih =>
    cases f
    case zero =>
      rw [show v = ![] from Matrix.empty_eq v]
      rfl
    case one =>
      rw [show v = ![] from Matrix.empty_eq v]
      rfl
    case add =>
      simp only [termContext,planAtom,planTag,planVec,CodePlan.value,ih,Rew.func]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl
    case mul =>
      simp only [termContext,planAtom,planTag,planVec,CodePlan.value,ih,Rew.func]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl

private theorem rewriteNumeral_q (k : ξ → Nat) :
    (Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))).q =
      Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ (n+1))) := by
  rw [Rew.q_rewrite]
  congr 1
  funext x
  exact TruthLib.RigidityFullReflection.rew_numeral _ _

theorem formulaContext_quote (a : ArithmeticSemiformula ξ n) (h : ξ → CodePlan) (k : ξ → ℕ)
    (hh : ∀ (n : Nat) (x : ξ), (h x).value = (⌜(↑(k x) : ClosedSemiterm ℒₒᵣ n)⌝ : V)) :
    ((formulaContext h a).value : V) =
      ⌜(Semiformula.rewAux (Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))) a)⌝ := by
  induction a with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r <;> simp only [formulaContext,planAtom,planTag,planVec,CodePlan.value,
      termContext_quote _ _ _ (hh _),Semiformula.rewAux] <;>
      nth_rw 2 [Matrix.fun_eq_vec_two v] <;> rfl
  | nrel r v =>
    rename_i n j
    cases r <;> (
      let R := Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))
      have eq : (⇑R ∘ v) = ![R (v 0),R (v 1)] := by
        exact Matrix.fun_eq_vec_two (⇑R ∘ v)
      simp only [formulaContext,planAtom,planTag,planVec,CodePlan.value,
        termContext_quote _ _ _ (hh _),Semiformula.rewAux]
      change _ = ⌜FirstOrder.Semiformula.nrel _ (⇑R ∘ v)⌝
      rw [eq])
    · rw [← formulaTree_value,← termTree_value,← termTree_value]
      rfl
    · rw [← formulaTree_value,← termTree_value,← termTree_value]
      rfl

  | and a b ia ib =>
    simp only [formulaContext,plan2,planTag,CodePlan.value,ia,ib]
    rfl
  | or a b ia ib =>
    simp only [formulaContext,plan2,planTag,CodePlan.value,ia,ib]
    rfl
  | all a ih =>
    simp only [formulaContext,planTag,CodePlan.value,ih,Semiformula.rewAux,rewriteNumeral_q, Sentence.quote_all,qqAll,Nat.cast_ofNat]
  | exs a ih =>
    simp only [formulaContext,planTag,CodePlan.value,ih,Semiformula.rewAux,rewriteNumeral_q, Sentence.quote_ex,qqExs,Nat.cast_ofNat]

#print axioms formulaContext_quote
end TruthLib.RigidityCompactLiteral
