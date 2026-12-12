import PropSnd.Arithmetic.Theory
import PropSnd.Hilbert.PADeltaOne

/-! A numbering of the truth-language extension which leaves *all*
arithmetic expression codes unchanged. The added predicate is unary;
there is no unary arithmetic relation competing for its index. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic.Object
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def relCode (k : ℕ) : L.Rel k → ℕ :=
  Sum.elim (fun r : Language.ORing.Rel k => Encodable.encode r) (fun _ => 0)

theorem relCode_injective (k : ℕ) : Function.Injective (relCode k) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Encodable.encode_injective h)
  · cases b; cases a
  · cases a; cases b
  · cases a; cases b; rfl

def languageCode : L.Encodable where
  func k := inferInstanceAs (Encodable (Language.ORing.Func k))
  rel k := Encodable.ofInj (relCode k) (relCode_injective k)

attribute [local instance] languageCode

theorem relCode_arithmetic {k : ℕ} (r : (ℒₒᵣ).Rel k) :
    Encodable.encode (incl.rel r) = Encodable.encode r := rfl

theorem funcCode_arithmetic {k : ℕ} (f : (ℒₒᵣ).Func k) :
    Encodable.encode (incl.func f) = Encodable.encode f := rfl

theorem relCode_range {k r : ℕ} :
    r ∈ Set.range (Encodable.encode : L.Rel k → ℕ) ↔
      (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) ∨ (k = 1 ∧ r = 0) := by
  constructor
  · rintro ⟨q,rfl⟩
    rcases q with q | q
    · cases q
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · cases q
      exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨Sum.inl Language.ORing.Rel.eq,rfl⟩
    · exact ⟨Sum.inl Language.ORing.Rel.lt,rfl⟩
    · exact ⟨Sum.inr TruthSym.truth,rfl⟩

def languageDef : L.LORDefinable where
  func := (ℒₒᵣ).isFunc
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) ∨ (k = 1 ∧ r = 0)”
  func_iff := (ℒₒᵣ).iff_isFunc
  rel_iff {k c} := by simpa [models_iff] using relCode_range (k:=k) (r:=c)

attribute [local instance] languageDef

def languageFinite : L.Finite where
  func := Language.Finite.func (L:=ℒₒᵣ)
  rel := by
    classical
    let vals : Fin 3 → ((k : ℕ) × L.Rel k) :=
      ![⟨2,Sum.inl Language.ORing.Rel.eq⟩,⟨2,Sum.inl Language.ORing.Rel.lt⟩,⟨1,Sum.inr TruthSym.truth⟩]
    apply Fintype.ofSurjective vals
    rintro ⟨k,r⟩
    rcases r with r | r
    · cases r
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · cases r
      exact ⟨2,rfl⟩

variable {ξ : Type} [Encodable ξ] {n : ℕ}

theorem term_lift (t : Semiterm ℒₒᵣ ξ n) :
    Encodable.encode (t.lMap incl) = Encodable.encode t := by
  simp only [Semiterm.encode_eq_toNat]
  induction t with
  | bvar => rfl
  | fvar => rfl
  | func f v ih =>
    simp only [Semiterm.lMap_func,Semiterm.toNat_func,funcCode_arithmetic,ih]

theorem formula_lift (p : Semiformula ℒₒᵣ ξ n) :
    Encodable.encode (p.lMap incl) = Encodable.encode p := by
  induction p using Semiformula.rec' <;> try rfl
  all_goals
    simp only [Semiformula.lMap_rel,Semiformula.lMap_nrel,Semiformula.lMap_all,
      Semiformula.lMap_ex,LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_or,
      Semiformula.encode_rel,Semiformula.encode_nrel,Semiformula.encode_and,
      Semiformula.encode_or,Semiformula.encode_all,Semiformula.encode_ex,
      relCode_arithmetic,term_lift,←Semiformula.encode_eq_toNat, *]

theorem quote_lift (σ : Semisentence ℒₒᵣ n) :
    (⌜lift σ⌝ : ℕ) = (⌜σ⌝ : ℕ) := by
  simp only [Sentence.quote_eq_encode,lift,formula_lift]

theorem quote_formula_lift (φ : SyntacticSemiformula ℒₒᵣ n) :
    (⌜φ.lMap incl⌝ : ℕ) = (⌜φ⌝ : ℕ) := by
  simp only [Semiformula.quote_eq_encode,formula_lift]

end
end PropSnd.NumeralRule.NativeExpanded
