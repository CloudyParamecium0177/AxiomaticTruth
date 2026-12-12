import PropSnd.Definability.TemplateEnvironment

/-! Standard external term templates agree with the internal evaluator
when their assignments agree slot by slot. No bound is imposed on values
stored in either assignment. -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open CanonicalTermValue

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private theorem termQuote_legal {n} (t : ClosedSemiterm ℒₒᵣ n) :
    IsUTerm ℒₒᵣ (⌜t⌝ : M) :=
  (show IsSemiterm ℒₒᵣ (n : M) (⌜t⌝ : M) from (⌜t⌝ : Bootstrapping.Semiterm M ℒₒᵣ n).isSemiterm).isUTerm

theorem value_quote {n} (b f : M) (u : Fin n → M)
    (assign : ∀ i : Fin n, b.[(i.val : M)] = u i)
    (t : ClosedSemiterm ℒₒᵣ n) :
    value b f (⌜t⌝ : M) = FirstOrder.Semiterm.val (standardModel M) u Empty.elim t := by
  induction t with
  | bvar i => simpa [FirstOrder.Semiterm.empty_quote_def] using assign i
  | fvar i => exact i.elim
  | func g v ih =>
    cases g with
    | zero =>
      have hv : v = ![] := Subsingleton.elim _ _
      subst v
      simpa [FirstOrder.Semiterm.empty_quote_def, Bootstrapping.Arithmetic.zero, Bootstrapping.Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc, standardModel] using value_zero b f
    | one =>
      have hv : v = ![] := Subsingleton.elim _ _
      subst v
      simpa [FirstOrder.Semiterm.empty_quote_def, Bootstrapping.Arithmetic.one, Bootstrapping.Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc, standardModel] using value_one b f
    | add =>
      have h := value_add b f (⌜v 0⌝ : M) (⌜v 1⌝ : M) (termQuote_legal (v 0)) (termQuote_legal (v 1))
      rw [ih 0, ih 1] at h
      convert h using 1
    | mul =>
      have h := value_mul b f (⌜v 0⌝ : M) (⌜v 1⌝ : M) (termQuote_legal (v 0)) (termQuote_legal (v 1))
      rw [ih 0, ih 1] at h
      convert h using 1

end PropSnd.Definability
