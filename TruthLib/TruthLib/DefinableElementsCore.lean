import TruthLib.Arithmetic.LocalCoding.Definable
import AlphaCentauri.ToFoundation.FirstOrder.Model.DefinableElement
import AlphaCentauri.Bootstrapping.PartialTruth.Complexity

/-! The definable-element and uniform satisfaction schemes of *Definable Elements and
Uniform Truth*. A formula in either scheme is standard and has no parameters.
All values, relation arguments and coded bounds range over the given model. -/

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def DefScheme (D : M → M → Prop) : Prop :=
  ∀ (δ : ArithmeticSemisentence 1) (b : M), D ⌜δ⌝ b ↔
    (∃! x : M, M ⊧/![x] δ) ∧ M ⊧/![b] δ

def USBScheme (S : M → M → Prop) : Prop :=
  ∀ (φ : ArithmeticSemisentence 1) (a : M), S ⌜φ⌝ a ↔ M ⊧/![a] φ

def CofinalDefinitions (M : Type) [ORingStructure M] : Prop :=
  ∀ a : M, ∃ b ∈ definableElements ℒₒᵣ M, a < b

def Candidate (D : M → M → Prop) (a e : M) : Prop :=
  (ℒₒᵣ).IsSemisentence 1 e ∧ ∃ b, a < b ∧ D e b

theorem least_natCast (P : M → Prop) (ex : ∃ n : ℕ, P (n : M)) :
    ∃ n : ℕ, IsLeast {e | P e} (n : M) := by
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  intro e he
  by_contra! h
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  exact (not_lt_of_ge (Nat.find_min' ex he)) (by exact_mod_cast h)

/-- The arbitrary predicate is only searched below one standard candidate. This uses
external natural-number least search and the initiality of the standard cut. -/
theorem least_candidate (D : M → M → Prop) (hD : DefScheme D)
    (cof : CofinalDefinitions M) (a : M) :
    ∃ (δ : ArithmeticSemisentence 1) (b : M), a < b ∧
      (∀ x : M, M ⊧/![x] δ ↔ x = b) ∧ IsLeast {e | Candidate D a e} (⌜δ⌝ : M) := by
  classical
  obtain ⟨b, hb, hab⟩ := cof a
  obtain ⟨δ, hδ⟩ := mem_definableElements_iff.mp hb
  have dc : D ⌜δ⌝ b := (hD δ b).mpr
    ⟨⟨b, (hδ b).mpr rfl, fun y hy => (hδ y).mp hy⟩, (hδ b).mpr rfl⟩
  have ex : ∃ n : ℕ, Candidate D a (n : M) := by
    use (⌜δ⌝ : ℕ)
    rw [Sentence.coe_quote_eq_quote]
    exact ⟨by simpa using (Language.IsSemisentence.quote (V := M) δ), b, hab, dc⟩
  obtain ⟨n, least⟩ := least_natCast (Candidate D a) ex
  have hn := least.1
  have hsyn : (ℒₒᵣ).IsSemisentence ((1 : ℕ) : M) n := by simpa using hn.1
  obtain ⟨θ, hθ⟩ := Language.IsSemisentence.sound_natCast hsyn
  have code : (⌜θ⌝ : M) = (n : M) := by
    rw [← Sentence.coe_quote_eq_quote, hθ]
  obtain ⟨y, hay, dy⟩ := hn.2
  rw [← code, hD] at dy
  refine ⟨θ, y, hay, fun x => ⟨fun hx => dy.1.unique hx dy.2,
    fun h => h ▸ dy.2⟩, code ▸ least⟩

/-- The expansion supported exactly on the standard definitions, completely specifying
the relation even at nonstandard and malformed inputs. -/
def minimalD (e b : M) : Prop :=
  ∃ δ : ArithmeticSemisentence 1, e = ⌜δ⌝ ∧ ∀ x : M, M ⊧/![x] δ ↔ x = b

theorem minimalD_scheme : DefScheme (minimalD (M := M)) := by
  intro δ b
  constructor
  · rintro ⟨θ, eq, h⟩
    have hθ := (Sentence.quote_inj_iff (V := M)).mp eq
    subst θ
    exact ⟨⟨b, (h b).mpr rfl, fun x hx => (h x).mp hx⟩, (h b).mpr rfl⟩
  · rintro ⟨hu, hb⟩
    exact ⟨δ, rfl, fun x => ⟨fun hx => hu.unique hx hb, fun h => h ▸ hb⟩⟩

private theorem nat_definable (n : ℕ) : (n : M) ∈ definableElements ℒₒᵣ M := by
  apply mem_definableElements_iff.mpr
  exact ⟨“#0 = !!(n : ClosedSemiterm ℒₒᵣ 1)”, by simp [numeral_eq_natCast]⟩

theorem minimalD_bounded (h : ¬ CofinalDefinitions M) :
    ∃ c : M, ∀ e b : M, minimalD e b → e < c ∧ b < c := by
  classical
  unfold CofinalDefinitions at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a + 1, ?_⟩
  rintro _ b ⟨δ, rfl, hδ⟩
  constructor
  · rw [← Sentence.coe_quote_eq_quote]
    exact lt_of_le_of_lt (ha _ (nat_definable _)) (lt_add_one _)
  · exact lt_of_le_of_lt (ha _ (mem_definableElements_iff.mpr ⟨δ, hδ⟩)) (lt_add_one _)

/-- A bounded relation satisfying all the DEF axioms exists exactly when the
parameter-free definable elements fail to be cofinal. -/
theorem not_cofinal_iff_bounded_expansion :
    ¬ CofinalDefinitions M ↔ ∃ (D : M → M → Prop) (c : M),
      DefScheme D ∧ ∀ e b, D e b → e < c ∧ b < c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := minimalD_bounded h
    exact ⟨minimalD, c, minimalD_scheme, hc⟩
  · rintro ⟨D, c, hD, hc⟩ cof
    obtain ⟨b, hb, hcb⟩ := cof c
    obtain ⟨δ, hδ⟩ := mem_definableElements_iff.mp hb
    have hd : D ⌜δ⌝ b := (hD δ b).mpr
      ⟨⟨b, (hδ b).mpr rfl, fun y hy => (hδ y).mp hy⟩, (hδ b).mpr rfl⟩
    exact (not_lt_of_gt hcb) (hc _ _ hd).2

/-- The three bound slots are respectively the tested index, the bound, and the word. -/
private def bitAt : ArithmeticSemisentence 3 := “#0 ∈ #2”
private def belowBound : ArithmeticSemisentence 3 := “#0 < #1”

private def wordFormula (δ φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  ∃¹ ((δ ⇜ ![#0]) ⋏ (∀¹ (bitAt 🡘 (belowBound ⋏ (φ ⇜ ![#0])))))

private theorem eval_wordFormula (δ φ : ArithmeticSemisentence 1) (w : M) :
    M ⊧/![w] (wordFormula δ φ) ↔ ∃ b : M, (M ⊧/![b] δ) ∧
      ∀ i : M, i ∈ w ↔ i < b ∧ M ⊧/![i] φ := by
  simp [wordFormula, bitAt, belowBound, Matrix.comp_vecCons'', Matrix.empty_eq]

/-- Its implementation on *internal* numbers. The quoted tests are fixed standard
formulas. Substitution of the first slot lets the matrices occur under new binders. -/
private noncomputable def wordCode (e f : M) : M :=
  qqExs (qqAnd e (qqAll (Bootstrapping.iff ℒₒᵣ ⌜bitAt⌝ (qqAnd ⌜belowBound⌝ f))))


private theorem quote_wordFormula (δ φ : ArithmeticSemisentence 1) :
    (⌜wordFormula δ φ⌝ : M) = wordCode ⌜δ⌝ ⌜φ⌝ := by
  have quoteIff (σ τ : ArithmeticSemisentence 3) :
      (⌜σ 🡘 τ⌝ : M) = Bootstrapping.iff ℒₒᵣ ⌜σ⌝ ⌜τ⌝ := by
    change (⌜(σ 🡒 τ) ⋏ (τ 🡒 σ)⌝ : M) = _
    rw [Sentence.quote_and, Semisentence.quote_imp, Semisentence.quote_imp]
    rfl
  have identity {p : M} (hp : IsSemiformula ℒₒᵣ (1 : M) p) :
      subst ℒₒᵣ ((^#(0 : M)) ∷ (0 : M)) p = p := by
    apply subst_eq_self hp (by simp)
    intro i hi
    have hi' : i = 0 := by simpa using hi
    simp [hi']
  have hd : IsSemiformula ℒₒᵣ (1 : M) ⌜δ⌝ := by simp
  have hf : IsSemiformula ℒₒᵣ (1 : M) ⌜φ⌝ := by simp
  simp [wordFormula, wordCode, quoteIff, Semisentence.quote_substs,
    Matrix.vecHead, Matrix.vecTail, identity hd, identity hf]

private theorem word_exists_unique (φ : ArithmeticSemisentence 1) (b : M) :
    ∃! w : M, ∀ i : M, i ∈ w ↔ i < b ∧ M ⊧/![i] φ := by
  obtain ⟨w, hw, _⟩ := TruthLib.Arithmetic.LocalCoding.table_of_formula φ (Empty.elim : Empty → M) b
  exact ⟨w, hw.exact, fun v hv => mem_ext (fun i => (hv i).trans (hw.exact i).symm)⟩

/-- A single predicate constructor, independent of both the model and the particular
standard formula being tested. The witness for the least code is quantified in M. -/
def uniformSat (D : M → M → Prop) (f a : M) : Prop :=
  (ℒₒᵣ).IsSemisentence 1 f ∧
    ∃ e w : M, IsLeast {c | Candidate D a c} e ∧ D (wordCode e f) w ∧ a ∈ w

theorem cofinal_uniformSat (D : M → M → Prop) (hD : DefScheme D)
    (cof : CofinalDefinitions M) : USBScheme (uniformSat D) := by
  intro φ a
  obtain ⟨δ, b, hab, hδ, least⟩ := least_candidate D hD cof a
  obtain ⟨w, hw, uniq⟩ := word_exists_unique φ b
  have fixed (z : M) : M ⊧/![z] (wordFormula δ φ) ↔ z = w := by
    rw [eval_wordFormula]
    constructor
    · rintro ⟨b', hb', hz⟩
      rw [(hδ b').mp hb'] at hz
      exact uniq z hz
    · rintro rfl
      exact ⟨b, (hδ b).mpr rfl, hw⟩
  have dd (z : M) : D (wordCode ⌜δ⌝ ⌜φ⌝) z ↔ z = w := by
    rw [← quote_wordFormula, hD, fixed]
    exact ⟨And.right, fun hz => ⟨⟨w, (fixed w).mpr rfl, fun k hk => (fixed k).mp hk⟩, hz⟩⟩
  constructor
  · rintro ⟨_, e, z, he, hz, haz⟩
    rw [he.unique least] at hz
    rw [(dd z).mp hz] at haz
    exact ((hw a).mp haz).2
  · intro hφ
    exact ⟨by simpa using (Language.IsSemisentence.quote (V := M) φ),
      _, w, least, (dd w).mpr rfl, (hw a).mpr ⟨hab, hφ⟩⟩

private noncomputable def wordGraph : ArithmeticSemisentence 3 :=
  “h e f. ∃ q l m k, !qqAndDef q !!(⌜belowBound⌝) f ∧
       !(iffGraph ℒₒᵣ) l !!(⌜bitAt⌝) q ∧ !qqAllDef m l ∧ !qqAndDef k e m ∧ !qqExsDef h k”

private theorem eval_wordGraph (h e f : M) : M ⊧/![h, e, f] wordGraph ↔ h = wordCode e f := by
  simp [wordGraph, wordCode, qqAnd_defined.iff, Bootstrapping.iff.defined.iff, qqForall_defined.iff, qqExsists_defined.iff]

inductive BinaryRel : ℕ → Type where
  | d : BinaryRel 2

def binaryLanguage : Language := ⟨fun _ => Empty, BinaryRel⟩

abbrev DefLanguage := (ℒₒᵣ).add binaryLanguage

private abbrev binaryInterpret (D : M → M → Prop) : Tarski.Structure binaryLanguage M where
  func := fun _ f _ => nomatch f
  rel := fun | _, .d, v => D (v 0) (v 1)

abbrev expanded (D : M → M → Prop) : Tarski.Structure DefLanguage M :=
  letI := binaryInterpret D
  Tarski.Structure.add ℒₒᵣ binaryLanguage M

def liftArith {n : ℕ} (φ : ArithmeticSemisentence n) : Semisentence DefLanguage n :=
  φ.lMap (Language.Hom.add₁ ℒₒᵣ binaryLanguage)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem eval_lift (D : M → M → Prop) {n : ℕ} (φ : ArithmeticSemisentence n)
    (v : Fin n → M) : (liftArith φ).Eval (s := expanded D) v Empty.elim ↔ M ⊧/v φ := by
  let _ := binaryInterpret D
  exact Tarski.Structure.eval_lMap_add₁ φ v Empty.elim

private def relD : Semisentence DefLanguage 2 := .rel (Sum.inr BinaryRel.d) ![#0,#1]

noncomputable def isUnary : ArithmeticSemisentence 1 := “e. !(isSemisentence ℒₒᵣ).sigma 1 e”

def isBelow : ArithmeticSemisentence 2 := “#0 < #1”
private def hasBit : ArithmeticSemisentence 2 := “#0 ∈ #1”

private noncomputable def candidateFormula : Semisentence DefLanguage 2 :=
  “a e. !(liftArith isUnary) e ∧ ∃ b, !(liftArith isBelow) a b ∧ !relD e b”

theorem eval_isUnary (e : M) : M ⊧/![e] isUnary ↔ (ℒₒᵣ).IsSemisentence 1 e := by
  simp [isUnary, Bounding.HierarchySymbol.Semiformula.val_sigma]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem eval_relD (D : M → M → Prop) (e b : M) :
    relD.Eval (s := expanded D) ![e,b] Empty.elim ↔ D e b := Iff.rfl

private theorem eval_candidateFormula (D : M → M → Prop) (a e : M) :
    candidateFormula.Eval (s := expanded D) ![a,e] Empty.elim ↔ Candidate D a e := by
  simp [candidateFormula, Candidate, eval_relD, eval_lift, eval_isUnary, isBelow,
    Matrix.comp_vecCons'', Matrix.empty_eq]

/-- One standard, parameter-free formula in arithmetic with one binary relation.
The first free slot is the formula code and the second is its argument. -/
noncomputable def usbFormula : Semisentence DefLanguage 2 :=
  “f a. !(liftArith isUnary) f ∧ ∃ e w, !candidateFormula a e ∧
    (∀ c, !(liftArith isBelow) c e → ¬ !candidateFormula a c) ∧
    (∃ h, !(liftArith wordGraph) h e f ∧ !relD h w) ∧ !(liftArith hasBit) a w”

theorem eval_usbFormula (D : M → M → Prop) (f a : M) :
    usbFormula.Eval (s := expanded D) ![f,a] Empty.elim ↔ uniformSat D f a := by
  have least_iff (e : M) : IsLeast {c | Candidate D a c} e ↔
      Candidate D a e ∧ ∀ c, c < e → ¬ Candidate D a c :=
    ⟨fun h => ⟨h.1, fun _ hc hC => (not_lt_of_ge (h.2 hC)) hc⟩,
      fun ⟨h, hmin⟩ => ⟨h, fun c hc => le_of_not_gt (fun hl => hmin c hl hc)⟩⟩
  simp [usbFormula, eval_lift, eval_candidateFormula, eval_isUnary, eval_wordGraph, isBelow, hasBit,
    eval_relD, Matrix.comp_vecCons'', Matrix.empty_eq, uniformSat, least_iff, and_assoc]

private noncomputable def codeOf (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. e = !!(⌜φ⌝)”

private def definesAt (δ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “b. !δ b ∧ ∀ x, !δ x → x = b”

/-- The specific new axiom of DEF⁻ for a standard matrix. -/
noncomputable def defAxiom (δ : ArithmeticSemisentence 1) : Sentence DefLanguage :=
  “∀ e, !(liftArith (codeOf δ)) e → ∀ b, !relD e b ↔ !(liftArith (definesAt δ)) b”

/-- Disquotation of one standard matrix for a proposed satisfaction definition. -/
noncomputable def usbAxiom (S : Semisentence DefLanguage 2) (φ : ArithmeticSemisentence 1) :
    Sentence DefLanguage :=
  “∀ e, !(liftArith (codeOf φ)) e → ∀ a, !S e a ↔ !(liftArith φ) a”

theorem eval_defAxiom (D : M → M → Prop) (δ : ArithmeticSemisentence 1) :
    (defAxiom δ).Eval (s := expanded D) ![] Empty.elim ↔
      ∀ b : M, D ⌜δ⌝ b ↔ (∃! x : M, M ⊧/![x] δ) ∧ M ⊧/![b] δ := by
  simp only [defAxiom]
  simp [eval_lift, eval_relD, codeOf, definesAt, Matrix.comp_vecCons'', Matrix.empty_eq]
  constructor
  · intro h b
    rw [h b]
    exact ⟨fun ⟨hb, hall⟩ => ⟨⟨b, hb, hall⟩, hb⟩,
      fun ⟨hu, hb⟩ => ⟨hb, fun x hx => hu.unique hx hb⟩⟩
  · intro h b
    rw [h b]
    exact ⟨fun ⟨hu, hb⟩ => ⟨hb, fun x hx => hu.unique hx hb⟩,
      fun ⟨hb, hall⟩ => ⟨⟨b, hb, hall⟩, hb⟩⟩

theorem eval_usbAxiom (D : M → M → Prop) (S : Semisentence DefLanguage 2)
    (φ : ArithmeticSemisentence 1) :
    (usbAxiom S φ).Eval (s := expanded D) ![] Empty.elim ↔
      ∀ a : M, S.Eval (s := expanded D) ![(⌜φ⌝ : M),a] Empty.elim ↔ M ⊧/![a] φ := by
  simp [usbAxiom, codeOf, eval_lift, Matrix.comp_vecCons'', Matrix.empty_eq]

/-- Positive direction of the classification in the binary (USB) presentation.
The same standard formula works at all internal arguments of every admissible expansion. -/
theorem cofinal_defines_USB (D : M → M → Prop) (hD : DefScheme D) (cof : CofinalDefinitions M) :
    USBScheme (fun f a => usbFormula.Eval (s := expanded D) ![f,a] Empty.elim) :=
  fun φ a => (eval_usbFormula D _ a).trans (cofinal_uniformSat D hD cof φ a)

end TruthLib.DefinableElements
