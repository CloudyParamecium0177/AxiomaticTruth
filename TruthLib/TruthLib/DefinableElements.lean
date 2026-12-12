import TruthLib.DefinableElementsCore

/-! Unary truth and the two truth/satisfaction conversions of Paper I. -/

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A presentation of a sentence as a one-variable matrix instantiated by a closed
term of value `x`. All codes and the displayed value can be nonstandard. -/
def Presentation (s f x : M) : Prop :=
  (ℒₒᵣ).IsSemisentence 1 f ∧ ∃ t : M, (ℒₒᵣ).IsClosedSemiterm 0 t ∧
    s = Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) f ∧ x = termVal (0 : M) t

private theorem instance_reads (φ : ArithmeticSemisentence 1) {N : ℕ} (h : φ.complexity ≤ N)
    {t : M} (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    ComplexitySatisfied N (0 : M) (Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) ⌜φ⌝) ↔
      M ⊧/![termVal (0 : M) t] φ := by
  have hvec : IsSemitermVec ℒₒᵣ (1 : M) 0 (adjoin t (0 : M)) := by simp [ht.isSemiterm]
  have hφ : IsSemiformula ℒₒᵣ (1 : M) ⌜φ⌝ := by simp
  rw [ComplexitySatisfied.subst hvec hφ, termValVec_cons₁ ht.isSemiterm.isUTerm]
  simpa [Matrix.vecHead, Matrix.vecTail] using
    ComplexitySatisfied.quote_iff (V := M) φ h ![termVal (0 : M) t]

/-- Literal coincidences of instances may involve different standard formulas and
different, arbitrarily long internal terms. One external depth bound handles both. -/
theorem agree_of_presentations (φ ψ : ArithmeticSemisentence 1) {s a b : M}
    (h : Presentation s ⌜φ⌝ a) (g : Presentation s ⌜ψ⌝ b) :
    M ⊧/![a] φ ↔ M ⊧/![b] ψ := by
  obtain ⟨_, t, ht, hs, rfl⟩ := h
  obtain ⟨_, u, hu, hs', rfl⟩ := g
  have eq := hs.symm.trans hs'
  exact (instance_reads φ (le_max_left φ.complexity ψ.complexity) ht).symm.trans
    (eq ▸ instance_reads ψ (le_max_right φ.complexity ψ.complexity) hu)

def unaryTruth (S : M → M → Prop) (s : M) : Prop :=
  ∃ e x, IsLeast {f | ∃ y, Presentation s f y} e ∧ Presentation s e x ∧ S e x

/-- The unary conversion works for every internal closed term and every standard
matrix. This includes the paper's unary successor numerals with their literal codes. -/
theorem unaryTruth_instances {S : M → M → Prop} (hS : USBScheme S) (φ : ArithmeticSemisentence 1)
    {t : M} (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    unaryTruth S (Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) ⌜φ⌝) ↔ M ⊧/![termVal (0 : M) t] φ := by
  let s := Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) ⌜φ⌝
  have hφ : Presentation s ⌜φ⌝ (termVal (0 : M) t) :=
    ⟨by simpa using (Language.IsSemisentence.quote (V := M) φ), t, ht, rfl, rfl⟩
  have ex : ∃ n : ℕ, ∃ y, Presentation s (n : M) y := by
    exact ⟨⌜φ⌝, _, by simpa [Sentence.coe_quote_eq_quote] using hφ⟩
  obtain ⟨n, hn⟩ := least_natCast (fun e => ∃ y, Presentation s e y) ex
  obtain ⟨y, hy⟩ := hn.1
  have codeOK : (ℒₒᵣ).IsSemisentence ((1 : ℕ) : M) n := by simpa using hy.1
  obtain ⟨δ, hδ⟩ := Language.IsSemisentence.sound_natCast codeOK
  have eq : (n : M) = (⌜δ⌝ : M) := by rw [← Sentence.coe_quote_eq_quote, hδ]
  rw [eq] at hn hy
  constructor
  · rintro ⟨e, x, he, hx, hs⟩
    rw [he.unique hn] at hx hs
    exact (agree_of_presentations δ φ hx hφ).mp ((hS δ x).mp hs)
  · intro yes
    exact ⟨_, y, hn, hy, (hS δ y).mpr ((agree_of_presentations φ δ hφ hy).mp yes)⟩

private noncomputable def presGraph : ArithmeticSemisentence 3 :=
  “s f x. !isUnary f ∧ ∃ t, !(isSemiterm ℒₒᵣ).sigma 0 t ∧
    !(termFreeVariablesGraph ℒₒᵣ) 0 t ∧ ∃ v, !adjoinDef v t 0 ∧
      !(substsGraph ℒₒᵣ) s v f ∧ !termValGraph x 0 t”

private theorem eval_presGraph (s f x : M) : M ⊧/![s,f,x] presGraph ↔ Presentation s f x := by
  simp [presGraph, Presentation, eval_isUnary, Language.IsClosedSemiterm, emptyset_def,
    Bounding.HierarchySymbol.Semiformula.val_sigma, IsSemiterm.defined.iff,
    termFreeVariables.defined.iff, Bootstrapping.subst.defined.iff, termVal.defined.iff,
    adjoin_defined.iff, eq_comm, and_assoc, Matrix.comp_vecCons'', Matrix.empty_eq]

private def templateChoice {ξ : Type} (P : Semiformula DefLanguage ξ 3)
    (B S : Semiformula DefLanguage ξ 2) : Semiformula DefLanguage ξ 1 :=
  “s. ∃ e x, !P s e x ∧ (∀ f, !B f e → ¬ ∃ y, !P s f y) ∧ !S e x”

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem eval_templateChoice {ξ : Type} (D : M → M → Prop) (P : Semiformula DefLanguage ξ 3)
    (B S : Semiformula DefLanguage ξ 2) (p : ξ → M) (s : M) :
    (templateChoice P B S).Eval (s := expanded D) ![s] p ↔
      ∃ e x, P.Eval (s := expanded D) ![s,e,x] p ∧
        (∀ f, B.Eval (s := expanded D) ![f,e] p →
          ¬ ∃ y, P.Eval (s := expanded D) ![s,f,y] p) ∧
        S.Eval (s := expanded D) ![e,x] p := by
  simp [templateChoice, Matrix.comp_vecCons'', Matrix.empty_eq]

noncomputable def toUnary (S : Semisentence DefLanguage 2) : Semisentence DefLanguage 1 :=
  templateChoice (liftArith presGraph) (liftArith isBelow) S

/-- §5 with free parameters: the two arithmetic tests have no free variables.
The parameter assignment of the candidate satisfaction predicate is unchanged. -/
noncomputable def toUnaryParams {ξ : Type} (S : Semiformula DefLanguage ξ 2) :
    Semiformula DefLanguage ξ 1 :=
  templateChoice (Rewriting.emb (liftArith presGraph)) (Rewriting.emb (liftArith isBelow)) S

theorem toUnaryParams_empty (S : Semisentence DefLanguage 2) :
    toUnaryParams S = toUnary S := by
  simp [toUnaryParams, toUnary, Rewriting.emb]

theorem eval_toUnaryParams {ξ : Type} (D : M → M → Prop) (S : Semiformula DefLanguage ξ 2)
    (p : ξ → M) (s : M) :
    (toUnaryParams S).Eval (s := expanded D) ![s] p ↔
      unaryTruth (fun e x => S.Eval (s := expanded D) ![e,x] p) s := by
  rw [toUnaryParams, eval_templateChoice]
  simp only [Semiformula.eval_emb, eval_lift, eval_presGraph]
  have hb (f e : M) : M ⊧/![f,e] isBelow ↔ f < e := by simp [isBelow]
  simp only [hb]
  constructor
  · rintro ⟨e, x, hp, hmin, hx⟩
    exact ⟨e, x, ⟨⟨x, hp⟩, fun f hf => le_of_not_gt (fun h => hmin f h hf)⟩, hp, hx⟩
  · rintro ⟨e, x, hmin, hp, hx⟩
    exact ⟨e, x, hp, fun f h hy => (not_lt_of_ge (hmin.2 hy)) h, hx⟩

theorem eval_toUnary (D : M → M → Prop) (S : Semisentence DefLanguage 2) (s : M) :
    (toUnary S).Eval (s := expanded D) ![s] Empty.elim ↔
      unaryTruth (fun e x => S.Eval (s := expanded D) ![e,x] Empty.elim) s := by
  rw [← toUnaryParams_empty]
  exact eval_toUnaryParams D S Empty.elim s

/-- All closed terms of the model, not only successor numerals. The template
is standard; no disquotation for arbitrary nonstandard matrices is asserted. -/
theorem toUnaryParams_instances {ξ : Type} (D : M → M → Prop)
    (S : Semiformula DefLanguage ξ 2) (p : ξ → M)
    (hS : USBScheme (fun e x => S.Eval (s := expanded D) ![e,x] p))
    (φ : ArithmeticSemisentence 1) {t : M} (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    (toUnaryParams S).Eval (s := expanded D)
      ![Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) ⌜φ⌝] p ↔ M ⊧/![termVal (0 : M) t] φ :=
  (eval_toUnaryParams D S p _).trans (unaryTruth_instances hS φ ht)

theorem cofinal_defines_closed_term_truth (D : M → M → Prop) (hD : DefScheme D)
    (cof : CofinalDefinitions M) (φ : ArithmeticSemisentence 1) {t : M}
    (ht : (ℒₒᵣ).IsClosedSemiterm 0 t) :
    (toUnary usbFormula).Eval (s := expanded D)
      ![Bootstrapping.subst ℒₒᵣ (adjoin t (0 : M)) ⌜φ⌝] Empty.elim ↔ M ⊧/![termVal (0 : M) t] φ := by
  rw [← toUnaryParams_empty]
  exact toUnaryParams_instances D usbFormula Empty.elim (cofinal_defines_USB D hD cof) φ ht

namespace SuccessorNumeral

open Bootstrapping.Arithmetic

private def blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = ↑Bootstrapping.Arithmetic.zero”
  succ := .mkSigma “y t n. !qqAddGraph y t ↑Bootstrapping.Arithmetic.one”

private noncomputable def construction : PR.Construction M blueprint where
  zero := fun _ => 𝟎
  succ := fun _ _ t => t ^+ 𝟏
  zero_defined := .mk fun v => by simp [blueprint, numeral_eq_natCast]
  succ_defined := .mk fun v => by simp [blueprint, qqAdd, numeral_eq_natCast]

/-- Use the literal successor context `x + 1` of the ordered-ring language, starting
at the term 0. The first positive term is the compound term `0 + 1`. -/
noncomputable def code (x : M) : M := construction.result ![] x

@[simp] theorem zero : code (0 : M) = 𝟎 := by simp [code, construction]
@[simp] theorem succ (x : M) : code (x+1) = code x ^+ 𝟏 := by simp [code, construction]

def graph : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance : 𝚺ᴬ₁-Function₁ (code : M → M) via graph := .mk
  fun v => by simp [construction.result_defined_iff, graph]; rfl

instance : 𝚺ᴬ₁-Function₁ (code : M → M) :=
  (show 𝚺ᴬ₁-Function₁ (code : M → M) via graph from inferInstance).to_definable

private theorem term (x : M) : IsSemiterm ℒₒᵣ 0 (code x) := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih => simp [qqAdd, ih]

theorem closed (x : M) : (ℒₒᵣ).IsClosedSemiterm 0 (code x) := by
  apply Language.IsClosedSemiterm.of_termShift_eq (term x)
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc]
  case succ x ih =>
    have h := (term x).isUTerm
    simp only [succ, qqAdd]
    rw [termShift_func (L := ℒₒᵣ) (by simp)
      (by simp [h, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc])]
    simp [ih, h, Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

@[simp] theorem value (x : M) : termVal 0 (code x) = x := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ x ih =>
    simp [termVal_add (term x).isUTerm (one_semiterm (n := (0 : M))).isUTerm, ih]

end SuccessorNumeral

def UTBScheme (T : M → Prop) : Prop :=
  ∀ (φ : ArithmeticSemisentence 1) (a : M),
    T (Bootstrapping.subst ℒₒᵣ (adjoin (SuccessorNumeral.code a) 0) ⌜φ⌝) ↔ M ⊧/![a] φ

theorem cofinal_defines_UTB (D : M → M → Prop) (hD : DefScheme D) (cof : CofinalDefinitions M) :
    UTBScheme (fun s => (toUnary usbFormula).Eval (s := expanded D) ![s] Empty.elim) := by
  intro φ a
  simpa only [SuccessorNumeral.value] using cofinal_defines_closed_term_truth D hD cof φ (SuccessorNumeral.closed a)

private noncomputable def numeralInstance : ArithmeticSemisentence 3 :=
  “s f a. ∃ t v, !SuccessorNumeral.graph t a ∧ !adjoinDef v t 0 ∧ !(substsGraph ℒₒᵣ) s v f”

/-- Reverse the interpretation, retaining the parameter variables of the unary definition. -/
noncomputable def fromUnary {ξ : Type} (T : Semiformula DefLanguage ξ 1) :
    Semiformula DefLanguage ξ 2 :=
  let g : Semiformula DefLanguage ξ 3 := Rewriting.emb (liftArith numeralInstance)
  “f a. ∃ s, !g s f a ∧ !T s”

theorem fromUnary_USB {ξ : Type} (D : M → M → Prop) (T : Semiformula DefLanguage ξ 1)
    (params : ξ → M) (hT : UTBScheme (fun s => T.Eval (s := expanded D) ![s] params)) :
    USBScheme (fun f a => (fromUnary T).Eval (s := expanded D) ![f,a] params) := by
  intro φ a
  simpa [fromUnary, eval_lift, numeralInstance, Matrix.comp_vecCons'', Matrix.empty_eq]
    using hT φ a

/-- Existence of a definition is equivalent at the same parameter assignment.
No identity of the input and round-trip predicates on arbitrary codes is asserted. -/
theorem definesUSB_iff_definesUTB {ξ : Type} (D : M → M → Prop) (p : ξ → M) :
    (∃ S : Semiformula DefLanguage ξ 2,
      USBScheme (fun e x => S.Eval (s := expanded D) ![e,x] p)) ↔
    (∃ T : Semiformula DefLanguage ξ 1,
      UTBScheme (fun s => T.Eval (s := expanded D) ![s] p)) := by
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨toUnaryParams S, ?_⟩
    intro φ a
    simpa only [SuccessorNumeral.value] using
      toUnaryParams_instances D S p hS φ (SuccessorNumeral.closed a)
  · rintro ⟨T,hT⟩
    exact ⟨fromUnary T,fromUnary_USB D T p hT⟩

end TruthLib.DefinableElements
