import TruthLib.RigidityArithmeticUpperRelativeCutReadout
import TruthLib.RigidityArithmeticUpperCutSubstitution
import TruthLib.RigidityArithmeticUpperRelativeInterpretation

/-! An ordinary arithmetic formula, and its instance at arbitrary
internal numerals, have exactly the same code in the expanded language. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def inclusion : (ℒₒᵣ) →ᵥ L := Language.Hom.add₁ _ _

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem include_func_quote {k : ℕ} (f : (ℒₒᵣ).Func k) :
    (⌜inclusion.func f⌝ : M) = ⌜f⌝ := by
  rw [quote_func_def,quote_func_def]
  cases f <;> rfl

private theorem include_rel_quote {k : ℕ} (r : (ℒₒᵣ).Rel k) :
    (⌜inclusion.rel r⌝ : M) = ⌜r⌝ := by
  rw [quote_rel_def,quote_rel_def]
  cases r <;> rfl

theorem quoted_old_term {n : ℕ} (t : SyntacticSemiterm ℒₒᵣ n) :
    (⌜FirstOrder.Semiterm.lMap inclusion t⌝ : M) = ⌜t⌝ := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f v ih =>
    simp [FirstOrder.Semiterm.lMap,include_func_quote,SemitermVec.val]
    exact congrArg matrixToVec (funext ih)

theorem quoted_old_formula {n : ℕ} (p : Semiproposition ℒₒᵣ n) :
    (⌜FirstOrder.Semiformula.lMap inclusion p⌝ : M) = ⌜p⌝ := by
  induction p using Semiformula.rec' with
  | hrel R v =>
    simp [FirstOrder.Semiformula.lMap_rel,include_rel_quote,SemitermVec.val]
    exact congrArg matrixToVec (funext fun i => quoted_old_term (v i))
  | hnrel R v =>
    simp [FirstOrder.Semiformula.lMap_nrel,include_rel_quote,SemitermVec.val]
    exact congrArg matrixToVec (funext fun i => quoted_old_term (v i))
  | hverum => rfl
  | hfalsum => rfl
  | hand p q ihp ihq => simp [ihp,ihq]
  | hor p q ihp ihq => simp [ihp,ihq]
  | hall p ih => simp [ih]
  | hexs p ih => simp [ih]

theorem quoted_old_closed {n : ℕ} (φ : ArithmeticSemisentence n) :
    (⌜FirstOrder.Semiformula.lMap inclusion φ⌝ : M) = ⌜φ⌝ := by
  change (⌜(Rewriting.emb (Semiformula.lMap inclusion φ) : Semiproposition L n)⌝ : M) =
    ⌜(Rewriting.emb φ : Semiproposition ℒₒᵣ n)⌝
  rw [← Semiformula.lMap_emb]
  exact quoted_old_formula (Rewriting.emb φ)

theorem symbolsStandard : L.SymbolsStandard M := by
  constructor
  · intro k r h
    simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨2,.inl Language.Eq.eq,rfl,by
        change (0:M) = (Encodable.encode (show L.Rel 2 from .inl Language.Eq.eq) : M)
        rw [show Encodable.encode (show L.Rel 2 from .inl Language.Eq.eq) = 0 from rfl]
        simp⟩
    · exact ⟨2,.inl Language.LT.lt,rfl,by
        change (1:M) = (Encodable.encode (show L.Rel 2 from .inl Language.LT.lt) : M)
        rw [show Encodable.encode (show L.Rel 2 from .inl Language.LT.lt) = 1 from rfl]
        simp⟩
    · exact ⟨2,.inr ExtraRel.sat,rfl,by
        change (2:M) = (Encodable.encode (show L.Rel 2 from .inr ExtraRel.sat) : M)
        rw [show Encodable.encode (show L.Rel 2 from .inr ExtraRel.sat) = 2 from rfl]
        simp⟩
  · intro k f h
    simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨0,.inl Language.Zero.zero,rfl,by
        change (0:M) = (Encodable.encode (show L.Func 0 from .inl Language.Zero.zero) : M)
        rw [show Encodable.encode (show L.Func 0 from .inl Language.Zero.zero) = 0 from rfl]
        simp⟩
    · exact ⟨0,.inl Language.One.one,rfl,by
        change (1:M) = (Encodable.encode (show L.Func 0 from .inl Language.One.one) : M)
        rw [show Encodable.encode (show L.Func 0 from .inl Language.One.one) = 1 from rfl]
        simp⟩
    · exact ⟨2,.inl Language.Add.add,rfl,by
        change (0:M) = (Encodable.encode (show L.Func 2 from .inl Language.Add.add) : M)
        rw [show Encodable.encode (show L.Func 2 from .inl Language.Add.add) = 0 from rfl]
        simp⟩
    · exact ⟨2,.inl Language.Mul.mul,rfl,by
        change (1:M) = (Encodable.encode (show L.Func 2 from .inl Language.Mul.mul) : M)
        rw [show Encodable.encode (show L.Func 2 from .inl Language.Mul.mul) = 1 from rfl]
        simp⟩
    · exact ⟨0,.inr ExtraFunc.cutoff,rfl,by
        change (2:M) = (Encodable.encode (show L.Func 0 from .inr ExtraFunc.cutoff) : M)
        rw [show Encodable.encode (show L.Func 0 from .inr ExtraFunc.cutoff) = 2 from rfl]
        simp⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
