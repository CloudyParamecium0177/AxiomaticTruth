import PropSnd.Definability.SuccessorNumeralCompat

/-! # Evaluation of Foundation's internally coded arithmetic terms -/
namespace PropSnd.Definability.CanonicalTermValue
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (zeroIndex oneIndex addIndex mulIndex)

/-- Both assignments are model-internal vectors. Values outside a vector's
domain use Foundation's total indexed read; the semantics below on legal
assignments only uses in-domain indices. -/
def blueprint : Language.TermRec.Blueprint 2 where
  bvar := .mkSigma “y z bound free. !nthDef y bound z”
  fvar := .mkSigma “y z bound free. !nthDef y free z”
  func := .mkSigma “y k f t vs bound free. ∃ x z,
    !nthDef x vs 0 ∧ !nthDef z vs 1 ∧
    (((k = 0 ∧ f = ↑oneIndex) → y = 1) ∧
      (¬(k = 0 ∧ f = ↑oneIndex) ∧ (k = 2 ∧ f = ↑addIndex) → y = x + z) ∧
      (¬(k = 0 ∧ f = ↑oneIndex) ∧ ¬(k = 2 ∧ f = ↑addIndex) ∧ (k = 2 ∧ f = ↑mulIndex) → y = x * z) ∧
      (¬(k = 0 ∧ f = ↑oneIndex) ∧ ¬(k = 2 ∧ f = ↑addIndex) ∧ ¬(k = 2 ∧ f = ↑mulIndex) → y = 0))”

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

noncomputable def recursor : Language.TermRec.Construction M blueprint where
  bvar := fun a z => (a 0).[z]
  fvar := fun a z => (a 1).[z]
  func := fun _ k f _ vs =>
    if k = 0 ∧ f = (oneIndex : ℕ) then 1 else
      if k = 2 ∧ f = (addIndex : ℕ) then vs.[0] + vs.[1] else
        if k = 2 ∧ f = (mulIndex : ℕ) then vs.[0] * vs.[1] else 0
  bvar_defined := .mk fun v => by simp [blueprint]
  fvar_defined := .mk fun v => by simp [blueprint]
  func_defined := .mk fun v => by
    simp [blueprint, numeral_eq_natCast]
    split_ifs <;> simp_all
    tauto

noncomputable def value (bound free term : M) : M :=
  recursor.result ℒₒᵣ ![bound,free] term

noncomputable def valueGraph : 𝚺₁.Semisentence 4 := blueprint.result ℒₒᵣ

theorem valueGraph_spec (y term bound free : M) :
    FirstOrder.Semiformula.Evalbm M ![y,term,bound,free] valueGraph.val ↔
      y = value bound free term := by
  simpa [valueGraph, value, Matrix.comp_vecCons']
    using (recursor (M := M)).result_graphDef (L := ℒₒᵣ) ![y,term,bound,free]

@[simp] theorem value_bvar (b f i : M) : value b f (^#i) = b.[i] := by
  simp [value, recursor]

@[simp] theorem value_fvar (b f i : M) : value b f (^&i) = f.[i] := by
  simp [value, recursor]

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (qqAdd qqMul qqFunc_absolute)

private theorem add_ne_mul : addIndex ≠ mulIndex := by decide
private theorem one_ne_zero : oneIndex ≠ zeroIndex := by decide

@[simp] theorem value_zero (b f : M) :
    value b f (Bootstrapping.Arithmetic.zero : M) = 0 := by
  simp [value, Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc,
    recursor, one_ne_zero.symm]

@[simp] theorem value_one (b f : M) :
    value b f (Bootstrapping.Arithmetic.one : M) = 1 := by
  simp [value, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc, recursor]

theorem value_add (b f x y : M) (hx : IsUTerm ℒₒᵣ x) (hy : IsUTerm ℒₒᵣ y) :
    value b f (qqAdd x y) = value b f x + value b f y := by
  simp only [value, qqAdd]
  rw [recursor.result_func' (L := ℒₒᵣ) (param := ![b,f]) (k := 2) (f := (addIndex : M)) (v := ?[x,y]) (by simp) (by simp [hx,hy])]
  rw [show recursor.func (![b,f] : Fin 2 → M) 2 (addIndex : M) (?[x,y] : M)
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]) =
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]).[0] +
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]).[1] by simp [recursor]]
  rw [recursor.nth_resultVec ℒₒᵣ _ (by simp [hx,hy]) (by simp),
    recursor.nth_resultVec ℒₒᵣ _ (by simp [hx,hy]) (by simp)]
  simp

theorem value_mul (b f x y : M) (hx : IsUTerm ℒₒᵣ x) (hy : IsUTerm ℒₒᵣ y) :
    value b f (qqMul x y) = value b f x * value b f y := by
  simp only [value, qqMul]
  rw [recursor.result_func' (L := ℒₒᵣ) (param := ![b,f]) (k := 2) (f := (mulIndex : M)) (v := ?[x,y]) (by simp) (by simp [hx,hy])]
  rw [show recursor.func (![b,f] : Fin 2 → M) 2 (mulIndex : M) (?[x,y] : M)
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]) =
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]).[0] *
      (recursor.resultVec ℒₒᵣ ![b,f] 2 ?[x,y]).[1] by simp [recursor, add_ne_mul.symm]]
  rw [recursor.nth_resultVec ℒₒᵣ _ (by simp [hx,hy]) (by simp),
    recursor.nth_resultVec ℒₒᵣ _ (by simp [hx,hy]) (by simp)]
  simp

instance valueDefined :
    𝚺₁-Function₃ (fun t b f : M => value b f t) via valueGraph := .mk fun v => by
  simpa only [valueGraph, value, Matrix.comp_vecCons'] using
    (recursor (M := M)).result_graphDef (L := ℒₒᵣ) v

set_option maxHeartbeats 800000 in
@[simp] theorem value_successorNumeral (b f x : M) :
    value b f (successorNumeral x) = x := by
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  haveI : 𝚺₁-Function₃ (fun t b f : M => value b f t) := valueDefined.to_definable
  haveI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (successorNumeral : M → M) :=
    PropSnd.Arithmetic.fromSigma
  haveI : FirstOrder.Language.DefinableFunction₃ ℒₒᵣ (fun t b f : M => value b f t) :=
    PropSnd.Arithmetic.fromSigma
  induction x using PropSnd.Arithmetic.paInd
  · exact Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₃.comp (F := fun t b f => value b f t)
        (Language.DefinableFunction₁.comp (F := successorNumeral) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction.const b) (Language.DefinableFunction.const f))
      (Language.DefinableFunction.projection 0)
  case z => simp
  case step x ih =>
    rw [successorNumeral_succ, value_add _ _ _ _ (successorNumeral_closed x).isUTerm
      (Bootstrapping.Arithmetic.one_semiterm (n := 0)).isUTerm, ih, value_one]

end PropSnd.Definability.CanonicalTermValue
