import TruthLib.RigidityLiteralSlotPlan
import TruthLib.RigidityReflectionRawGraph

namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false

def slotPlanTag (k : Nat) (p : SlotPlan) : SlotPlan := .succ (.pair (.lit k) p)
def slotPlan2 (k : Nat) (p q : SlotPlan) : SlotPlan := slotPlanTag k (.pair p q)
def slotPlanVec (p q : SlotPlan) : SlotPlan := .succ (.pair p (.succ (.pair q (.lit 0))))
def slotPlanAtom (k a i : Nat) (p : SlotPlan) : SlotPlan := slotPlanTag k (.pair (.lit a) (.pair (.lit i) p))

def slotTermContext (h : ξ → SlotPlan) : ArithmeticSemiterm ξ n → SlotPlan
  | .bvar i => slotPlanTag 0 (.lit i)
  | .fvar x => h x
  | .func Language.ORing.Func.zero _ => slotPlanAtom 2 0 0 (.lit 0)
  | .func Language.ORing.Func.one _ => slotPlanAtom 2 0 1 (.lit 0)
  | .func Language.ORing.Func.add v => slotPlanAtom 2 2 0 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))
  | .func Language.ORing.Func.mul v => slotPlanAtom 2 2 1 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))

def slotFormulaContext (h : ξ → SlotPlan) : ArithmeticSemiformula ξ n → SlotPlan
  | .verum => slotPlanTag 2 (.lit 0)
  | .falsum => slotPlanTag 3 (.lit 0)
  | .rel Language.ORing.Rel.eq v => slotPlanAtom 0 2 0 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))
  | .rel Language.ORing.Rel.lt v => slotPlanAtom 0 2 1 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))
  | .nrel Language.ORing.Rel.eq v => slotPlanAtom 1 2 0 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))
  | .nrel Language.ORing.Rel.lt v => slotPlanAtom 1 2 1 (slotPlanVec (slotTermContext h (v 0)) (slotTermContext h (v 1)))
  | .and a b => slotPlan2 4 (slotFormulaContext h a) (slotFormulaContext h b)
  | .or a b => slotPlan2 5 (slotFormulaContext h a) (slotFormulaContext h b)
  | .all a => slotPlanTag 6 (slotFormulaContext h a)
  | .exs a => slotPlanTag 7 (slotFormulaContext h a)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem slotTermContext_quote (a : ArithmeticSemiterm ξ n) (h : ξ → SlotPlan) (k : ξ → ℕ)
    (hh : ∀ x : ξ, (h x).value = (⌜(↑(k x) : ClosedSemiterm ℒₒᵣ n)⌝ : V)) :
    ((slotTermContext h a).value : V) =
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
      simp only [slotTermContext,slotPlanAtom,slotPlanTag,slotPlanVec,SlotPlan.value,ih,Rew.func]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl
    case mul =>
      simp only [slotTermContext,slotPlanAtom,slotPlanTag,slotPlanVec,SlotPlan.value,ih,Rew.func]
      nth_rw 2 [Matrix.fun_eq_vec_two v]
      rfl

private theorem slotRewriteNumeral_q (k : ξ → Nat) :
    (Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))).q =
      Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ (n+1))) := by
  rw [Rew.q_rewrite]
  congr 1
  funext x
  exact TruthLib.RigidityFullReflection.rew_numeral _ _

theorem slotFormulaContext_quote (a : ArithmeticSemiformula ξ n) (h : ξ → SlotPlan) (k : ξ → ℕ)
    (hh : ∀ (n : Nat) (x : ξ), (h x).value = (⌜(↑(k x) : ClosedSemiterm ℒₒᵣ n)⌝ : V)) :
    ((slotFormulaContext h a).value : V) =
      ⌜(Semiformula.rewAux (Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))) a)⌝ := by
  induction a with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r <;> simp only [slotFormulaContext,slotPlanAtom,slotPlanTag,slotPlanVec,SlotPlan.value,
      slotTermContext_quote _ _ _ (hh _),Semiformula.rewAux] <;>
      nth_rw 2 [Matrix.fun_eq_vec_two v] <;> rfl
  | nrel r v =>
    rename_i n j
    cases r <;> (
      let R := Rew.rewrite (fun x => (↑(k x) : ClosedSemiterm ℒₒᵣ n))
      have eq : (⇑R ∘ v) = ![R (v 0),R (v 1)] := by
        exact Matrix.fun_eq_vec_two (⇑R ∘ v)
      simp only [slotFormulaContext,slotPlanAtom,slotPlanTag,slotPlanVec,SlotPlan.value,
        slotTermContext_quote _ _ _ (hh _),Semiformula.rewAux]
      change _ = ⌜FirstOrder.Semiformula.nrel _ (⇑R ∘ v)⌝
      rw [eq])
    · rw [← formulaTree_value,← termTree_value,← termTree_value]
      rfl
    · rw [← formulaTree_value,← termTree_value,← termTree_value]
      rfl

  | and a b ia ib =>
    simp only [slotFormulaContext,slotPlan2,slotPlanTag,SlotPlan.value,ia,ib]
    rfl
  | or a b ia ib =>
    simp only [slotFormulaContext,slotPlan2,slotPlanTag,SlotPlan.value,ia,ib]
    rfl
  | all a ih =>
    simp only [slotFormulaContext,slotPlanTag,SlotPlan.value,ih,Semiformula.rewAux,slotRewriteNumeral_q, Sentence.quote_all,qqAll,Nat.cast_ofNat]
  | exs a ih =>
    simp only [slotFormulaContext,slotPlanTag,SlotPlan.value,ih,Semiformula.rewAux,slotRewriteNumeral_q, Sentence.quote_ex,qqExs,Nat.cast_ofNat]

#print axioms slotFormulaContext_quote
end TruthLib.RigidityCompactLiteral
