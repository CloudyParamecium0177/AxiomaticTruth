import PropSnd.Definability.CanonicalUnary
import PropSnd.Definability.StandardMinimum
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Coding

/-! # Definable binary words for the positive direction of Paper I

The word is required to have no bits at or above the given bound; by binary
extensionality this is equivalent to the paper's bound by the exponential.
Its existence uses induction only for the original arithmetic formula. -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Five
namespace Cofinal

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private def bitAt : Semisentence ℒₒᵣ 3 := “i b z. i ∈ z”
private def below : Semisentence ℒₒᵣ 3 := “i b z. i < b”

/-- A standard formula defining the unique coded word of a given arithmetic
formula below the unique element defined by the first input formula. -/
def wordFormula (δ φ : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 1 :=
  ∃' ((δ ⇜ ![#0]) ⋏ (∀' (bitAt ⭤ (below ⋏ (φ ⇜ ![#0])))))

theorem eval_wordFormula (δ φ : Semisentence ℒₒᵣ 1) (w : M) :
    Semiformula.Evalbm M ![w] (wordFormula δ φ) ↔ ∃ b : M,
      Semiformula.Evalbm M ![b] δ ∧ ∀ i : M,
          i ∈ w ↔ i < b ∧ Semiformula.Evalbm M ![i] φ := by
  simp [wordFormula, bitAt, below, Matrix.constant_eq_singleton]

private theorem uniqueWord (φ : Semisentence ℒₒᵣ 1) (b : M) :
    ∃! w : M, ∀ i : M, i ∈ w ↔ i < b ∧ Semiformula.Evalbm M ![i] φ := by
  let P := fun i : M => Semiformula.Evalbm M ![i] φ
  haveI : Language.DefinablePred ℒₒᵣ P := by
    refine ⟨Rewriting.emb φ, fun v => ?_⟩
    change Semiformula.Eval (standardModel M) v id (Rewriting.emb φ) ↔ _
    rw [Semiformula.eval_emb]
    change Semiformula.Evalbm M v φ ↔ Semiformula.Evalbm M ![v 0] φ
    rw [← Matrix.fun_eq_vec_one (v := v)]
  obtain ⟨w, ⟨hb, h⟩, _⟩ := arithmeticWord P b
  have hw (i : M) : i ∈ w ↔ i < b ∧ P i :=
    ⟨fun hi => ⟨lt_exp_iff.mp hb i hi, (h i (lt_exp_iff.mp hb i hi)).mp hi⟩,
     fun ⟨hi, hp⟩ => (h i hi).mpr hp⟩
  exact ⟨w, hw, fun z hz => mem_ext fun i => (hz i).trans (hw i).symm⟩

theorem defines_word {δ : Semisentence ℒₒᵣ 1} (φ : Semisentence ℒₒᵣ 1) {b : M}
    (hb : Defines δ b) : ∃ w : M, Defines (wordFormula δ φ) w ∧
       ∀ i : M, i ∈ w ↔ i < b ∧ Semiformula.Evalbm M ![i] φ := by
  obtain ⟨w, hw, unique⟩ := uniqueWord φ b
  refine ⟨w, fun z => (eval_wordFormula δ φ z).trans ⟨?_, ?_⟩, hw⟩
  · rintro ⟨b', hb', hz⟩
    rw [(hb b').mp hb'] at hz
    exact unique z hz
  · rintro rfl
    exact ⟨b, (hb b).mpr rfl, hw⟩

private noncomputable def weakenCode (f : M) : M :=
  Bootstrapping.substs1 ℒₒᵣ (Bootstrapping.qqBvar 0) f

private theorem quote_weaken {n : ℕ} (φ : Semisentence ℒₒᵣ 1) :
    (⌜(φ ⇜ ![(#(0 : Fin (n+1)) : ClosedSemiterm ℒₒᵣ (n+1))])⌝ : M) =
      weakenCode (⌜φ⌝ : M) := by
  change (⌜((↑((φ ⇜ ![(#(0 : Fin (n+1)) : ClosedSemiterm ℒₒᵣ (n+1))]) : Semisentence ℒₒᵣ (n+1))) : SyntacticSemiformula ℒₒᵣ (n+1))⌝ : M) = _
  rw [Semiformula.coe_subst_eq_subst_coe]
  change (⌜(↑φ : SyntacticSemiformula ℒₒᵣ 1) ⇜
      (fun i => (↑(![(#(0 : Fin (n+1)) : ClosedSemiterm ℒₒᵣ (n+1))] i) : SyntacticSemiterm ℒₒᵣ (n+1)))⌝ :
      Bootstrapping.Semiformula M ℒₒᵣ (n+1)).val = _
  rw [Semiformula.typed_quote_substs (V := M) (L := ℒₒᵣ)]
  rfl

/-- The value at every input is arithmetic; on the standard codes selected in
the argument, it is the literal Foundation code of the word definition. -/
noncomputable def wordCode (e f : M) : M :=
  Bootstrapping.qqEx (Bootstrapping.qqAnd (weakenCode e)
    (Bootstrapping.qqAll (Bootstrapping.iff ℒₒᵣ ⌜bitAt⌝ (Bootstrapping.qqAnd ⌜below⌝ (weakenCode f)))))

theorem wordCode_eq (δ φ : Semisentence ℒₒᵣ 1) :
    wordCode (standardCode M δ) (standardCode M φ) = standardCode M (wordFormula δ φ) := by
  simp only [standardCode, ← Sentence.quote_eq_encode (V := M) (L := ℒₒᵣ)]
  symm
  change (⌜wordFormula δ φ⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).val = _
  unfold wordFormula
  simp only [LCWQIsoGödelQuote.ex, LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.iff]
  change Bootstrapping.qqEx (Bootstrapping.qqAnd (⌜δ ⇜ ![(#0 : ClosedSemiterm ℒₒᵣ 2)]⌝ : M)
      (Bootstrapping.qqAll (Bootstrapping.iff ℒₒᵣ (⌜bitAt⌝ : M) (Bootstrapping.qqAnd (⌜below⌝ : M) (⌜φ ⇜ ![(#0 : ClosedSemiterm ℒₒᵣ 3)]⌝ : M)))) ) = _
  rw [quote_weaken (M := M) (n := 1) δ, quote_weaken (M := M) (n := 2) φ]
  rfl

private noncomputable def weakenGraph : Semisentence ℒₒᵣ 2 :=
  “y f. ∃ v, !qqBvarDef v 0 ∧ !(Bootstrapping.substs1Graph ℒₒᵣ) y v f”

private theorem eval_weakenGraph (y f : M) : Semiformula.Evalbm M ![y,f] weakenGraph ↔ y = weakenCode f := by
  simp [weakenGraph, weakenCode]

/-- Keep the two fixed formula codes as variables during this graph proof.
The literal codes of expanded arithmetic formulas need not be evaluated by Lean. -/
private noncomputable def wordGraphCore : Semisentence ℒₒᵣ 5 :=
  “h e f lo bit. ∃ d p q l m k, !weakenGraph d e ∧ !weakenGraph p f ∧
       !qqAndDef q lo p ∧ !(Bootstrapping.iffGraph ℒₒᵣ) l bit q ∧
       !qqAllDef m l ∧ !qqAndDef k d m ∧ !qqExDef h k”

private theorem eval_wordGraphCore (h e f lo bit : M) :
    Semiformula.Evalbm M ![h,e,f,lo,bit] wordGraphCore ↔
     h = Bootstrapping.qqEx (Bootstrapping.qqAnd (weakenCode e)
       (Bootstrapping.qqAll (Bootstrapping.iff ℒₒᵣ bit (Bootstrapping.qqAnd lo (weakenCode f))))) := by
  simp [wordGraphCore, eval_weakenGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]

noncomputable def wordGraph : Semisentence ℒₒᵣ 3 :=
  wordGraphCore ⇜ ![#0,#1,#2,⌜below⌝,⌜bitAt⌝]

omit [M ⊧ₘ* 𝗣𝗔] in
private theorem eval_closeGraph (H : Semisentence ℒₒᵣ 5) (t u : ClosedSemiterm ℒₒᵣ 3)
    (h e f : M) :
    Semiformula.Evalbm M ![h,e,f] (H ⇜ ![#0,#1,#2,t,u]) ↔
    Semiformula.Evalbm M ![h,e,f,Semiterm.valm M ![h,e,f] Empty.elim t,
      Semiterm.valm M ![h,e,f] Empty.elim u] H := by
  simp [Matrix.comp_vecCons', Matrix.constant_eq_singleton]

omit [M ⊧ₘ* 𝗣𝗔] in
private theorem eval_closeGraph_values (H : Semisentence ℒₒᵣ 5) (t u : ClosedSemiterm ℒₒᵣ 3)
    (h e f x y : M)
    (ht : Semiterm.valm M ![h,e,f] Empty.elim t = x)
    (hu : Semiterm.valm M ![h,e,f] Empty.elim u = y) :
    Semiformula.Evalbm M ![h,e,f] (H ⇜ ![#0,#1,#2,t,u]) ↔
    Semiformula.Evalbm M ![h,e,f,x,y] H := by
  rw [eval_closeGraph H t u h e f, ht, hu]

theorem eval_wordGraph (h e f : M) :
    Semiformula.Evalbm M ![h,e,f] wordGraph ↔ h = wordCode e f :=
  (eval_closeGraph_values wordGraphCore (⌜below⌝ : ClosedSemiterm ℒₒᵣ 3)
    (⌜bitAt⌝ : ClosedSemiterm ℒₒᵣ 3) h e f (⌜below⌝ : M) (⌜bitAt⌝ : M)
    (Sentence.val_quote (V := M) below) (Sentence.val_quote (V := M) bitAt)).trans
    (eval_wordGraphCore h e f (⌜below⌝ : M) (⌜bitAt⌝ : M))

theorem reads_word (D : M → M → Prop) (hd : IsDEF (standardCode M) D)
    (δ φ : Semisentence ℒₒᵣ 1) (b a : M) (hab : a < b) (hb : Defines δ b) :
    (∃ z : M, D (wordCode (standardCode M δ) (standardCode M φ)) z ∧ a ∈ z) ↔
      Semiformula.Evalbm M ![a] φ := by
  obtain ⟨w, hw, bits⟩ := defines_word φ hb
  rw [wordCode_eq]
  constructor
  · rintro ⟨z, hz, ha⟩
    have hzw := ((hd _ z).mp hz w).mp ((hw w).mpr rfl)
    rw [← hzw] at ha
    exact ((bits a).mp ha).2
  · intro ha
    exact ⟨w, (hd _ w).mpr hw, (bits a).mpr ⟨hab, ha⟩⟩

/-- The least defining code must be selected by a test for parameter-free
unary arithmetic formulas, not just general unary semiformulas. -/
private def lessThan : Semisentence ℒₒᵣ 2 := “a b. a < b”

private def candidateFormula (G : Semisentence ℒₒᵣ 1) : Semisentence L2 2 :=
  “a e. !(lift2 G) e ∧ ∃ b, !(lift2 lessThan) a b ∧ !dr e b”

private def Candidate (G : Semisentence ℒₒᵣ 1) (D : M → M → Prop) (a e : M) : Prop :=
  Semiformula.Evalbm M ![e] G ∧ ∃ b : M, a < b ∧ D e b

omit [M ⊧ₘ* 𝗣𝗔] in
private theorem eval_candidate (G : Semisentence ℒₒᵣ 1) (D : M → M → Prop) (a e : M) :
    Semiformula.Eval (expanded2 D) ![a,e] Empty.elim (candidateFormula G) ↔
        Candidate G D a e := by
  simp [candidateFormula, Candidate, lessThan, Matrix.comp_vecCons', Matrix.constant_eq_singleton]

private def membership : Semisentence ℒₒᵣ 2 := “i w. i ∈ w”

noncomputable def usbFormulaWith (G : Semisentence ℒₒᵣ 1) : Semisentence L2 2 :=
  “f a. !(lift2 G) f ∧ ∃ e, !(candidateFormula G) a e ∧
        (∀ c, !(lift2 lessThan) c e → ¬ !(candidateFormula G) a c) ∧
        ∃ z h, !(lift2 wordGraph) h e f ∧ !dr h z ∧ !(lift2 membership) a z”

private theorem eval_usbFormulaWith (G : Semisentence ℒₒᵣ 1) (D : M → M → Prop) (f a : M) :
    Semiformula.Eval (expanded2 D) ![f,a] Empty.elim (usbFormulaWith G) ↔
      Semiformula.Evalbm M ![f] G ∧ ∃ e : M,
        Candidate G D a e ∧ (∀ c : M, c < e → ¬ Candidate G D a c) ∧
        ∃ z : M, D (wordCode e f) z ∧ a ∈ z := by
  simp [usbFormulaWith, eval_candidate, eval_wordGraph, membership, lessThan, Matrix.comp_vecCons', Matrix.constant_eq_singleton]

/-- Generic assembly of the binary scheme from an actual arithmetic formula
recognizing precisely the standard unary codes on the standard cut. No claim
about its behavior on nonstandard codes is required. -/
theorem positive_of_guard (G : Semisentence ℒₒᵣ 1)
    (guard_ok : ∀ φ : Semisentence ℒₒᵣ 1, Semiformula.Evalbm M ![standardCode M φ] G)
    (guard_std : ∀ n : ℕ, Semiformula.Evalbm M ![(n : M)] G →
       ∃ δ : Semisentence ℒₒᵣ 1, standardCode M δ = (n : M))
    (D : M → M → Prop) (hd : IsDEF (standardCode M) D)
    (cof : ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b) :
    UniformSatisfaction (standardCode M)
      (fun f a => Semiformula.Eval (expanded2 D) ![f,a] Empty.elim (usbFormulaWith G)) := by
  intro φ a
  dsimp only
  rw [eval_usbFormulaWith, and_iff_right (guard_ok φ)]
  obtain ⟨b₀, ⟨δ₀, hδ₀⟩, hab₀⟩ := cof a
  have std : ∃ n : ℕ, Candidate G D a (n : M) :=
    ⟨Encodable.encode δ₀, guard_ok δ₀, b₀, hab₀, (hd δ₀ b₀).mpr hδ₀⟩
  obtain ⟨n, hn, least⟩ := standard_minimum_of_standard_witness (Candidate G D a) std
  obtain ⟨δ, eqn⟩ := guard_std n hn.1
  obtain ⟨b, hab, d⟩ := hn.2
  rw [← eqn] at d
  have read := reads_word D hd δ φ b a hab ((hd δ b).mp d)
  rw [eqn] at read
  constructor
  · rintro ⟨e, he, low, w⟩
    have same : (n : M) = e :=
      le_antisymm (least e he) (le_of_not_gt fun h => low _ h hn)
    rw [← same] at w
    exact read.mp w
  · intro yes
    exact ⟨_, hn, fun c h hc => (not_lt_of_ge (least c hc)) h, read.mpr yes⟩

/-- One parameter-free L2 formula, with standard syntax independent of M and D. -/
noncomputable def usbFormula : Semisentence L2 2 := usbFormulaWith canonicalUnaryFormula

/-- Paper I, §2: every DEF expansion of a model with cofinal definables
satisfies all USB instances using the *same parameter-free formula*. -/
theorem cofinal_defines_USB (D : M → M → Prop) (hD : IsDEF (standardCode M) D)
    (cof : ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b) :
    UniformSatisfaction (standardCode M)
      (fun f a => Semiformula.Eval (expanded2 D) ![f,a] Empty.elim usbFormula) :=
  positive_of_guard canonicalUnaryFormula
    (fun φ => (canonicalUnaryFormula_spec _).mpr (canonicalUnary_standardCode φ))
    (fun _ hn => canonicalUnary_decodeNat ((canonicalUnaryFormula_spec _).mp hn)) D hD cof

/-- The complete binary classification: finite parameters permitted on the
left, no parameters needed on the sufficient side. Both directions use
exactly the same standardCode from the minimal-DEF obstruction. -/
theorem allDEF_defineUSB_iff_cofinal :
    (∀ D : M → M → Prop, IsDEF (standardCode M) D →
        ∃ (k : ℕ) (θ : Semisentence L2 (k+2)) (params : Fin k → M),
          UniformSatisfaction (standardCode M) (fun f a =>
            Semiformula.Eval (expanded2 D) (f :> a :> params) Empty.elim θ)) ↔
    ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b := by
  constructor
  · intro every a
    by_contra bad
    have bound (b : M) (hb : DclEmpty b) : b ≤ a :=
      le_of_not_gt (fun hab => bad ⟨b, hb, hab⟩)
    obtain ⟨D, defD, no⟩ := existsDEF_noUSB bound
    obtain ⟨k, θ, params, usb⟩ := every D defD
    exact no k θ params usb
  · intro cof D hd
    exact ⟨0, usbFormula, ![], cofinal_defines_USB D hd cof⟩

end Cofinal
end PropSnd.Definability
