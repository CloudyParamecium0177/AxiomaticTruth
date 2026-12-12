import TruthLib.RigidityNativeInductionBody
import AlphaCentauri.Bootstrapping.Proof.PeanoMinusAxiom

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativePAMinusList : List ArithmeticSentence :=
  [FirstOrder.Theory.Eq.refl ℒₒᵣ,
    FirstOrder.Theory.Eq.symm ℒₒᵣ,
    FirstOrder.Theory.Eq.trans ℒₒᵣ,
    FirstOrder.Theory.Eq.funcExt (Language.ORing.Func.zero : (ℒₒᵣ).Func 0),
    FirstOrder.Theory.Eq.funcExt (Language.ORing.Func.one : (ℒₒᵣ).Func 0),
    FirstOrder.Theory.Eq.funcExt (Language.ORing.Func.add : (ℒₒᵣ).Func 2),
    FirstOrder.Theory.Eq.funcExt (Language.ORing.Func.mul : (ℒₒᵣ).Func 2),
    FirstOrder.Theory.Eq.relExt (Language.ORing.Rel.eq : (ℒₒᵣ).Rel 2),
    FirstOrder.Theory.Eq.relExt (Language.ORing.Rel.lt : (ℒₒᵣ).Rel 2),
    PeanoMinus.Axiom.addZero, PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm, PeanoMinus.Axiom.addEqOfLt, PeanoMinus.Axiom.zeroLe, PeanoMinus.Axiom.zeroLtOne, PeanoMinus.Axiom.oneLeOfZeroLt, PeanoMinus.Axiom.addLtAdd, PeanoMinus.Axiom.mulZero, PeanoMinus.Axiom.mulOne, PeanoMinus.Axiom.mulAssoc, PeanoMinus.Axiom.mulComm, PeanoMinus.Axiom.mulLtMul, PeanoMinus.Axiom.distr, PeanoMinus.Axiom.ltIrrefl, PeanoMinus.Axiom.ltTrans, PeanoMinus.Axiom.ltTri]

theorem nativePAMinusList_exact (φ : ArithmeticSentence) :
    φ ∈ nativePAMinusList ↔ φ ∈ 𝗣𝗔⁻ := by
  constructor
  · intro h
    simp only [nativePAMinusList,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.refl)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.symm)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.trans)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.relExt _)
    · exact IsPeanoMinusAxiom.equal _ (FirstOrder.Theory.IsEqAxiom.relExt _)
    · exact IsPeanoMinusAxiom.addZero
    · exact IsPeanoMinusAxiom.addAssoc
    · exact IsPeanoMinusAxiom.addComm
    · exact IsPeanoMinusAxiom.addEqOfLt
    · exact IsPeanoMinusAxiom.zeroLe
    · exact IsPeanoMinusAxiom.zeroLtOne
    · exact IsPeanoMinusAxiom.oneLeOfZeroLt
    · exact IsPeanoMinusAxiom.addLtAdd
    · exact IsPeanoMinusAxiom.mulZero
    · exact IsPeanoMinusAxiom.mulOne
    · exact IsPeanoMinusAxiom.mulAssoc
    · exact IsPeanoMinusAxiom.mulComm
    · exact IsPeanoMinusAxiom.mulLtMul
    · exact IsPeanoMinusAxiom.distr
    · exact IsPeanoMinusAxiom.ltIrrefl
    · exact IsPeanoMinusAxiom.ltTrans
    · exact IsPeanoMinusAxiom.ltTri
  · intro h
    rcases h with ⟨⟩ <;> simp [nativePAMinusList]
    rename_i h
    rcases h with ⟨⟩
    · simp
    · simp
    · simp
    · rename_i f
      cases f <;> simp
    · rename_i r
      cases r <;> simp

def rawAxiomCodeList : List ArithmeticSentence → 𝚺ᴬ₀.Semisentence 1
  | [] => .mkSigma “p. ⊥”
  | a :: xs => .mkSigma “p. p = ↑(Encodable.encode a) ∨ !(rawAxiomCodeList xs) p”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem rawAxiomCodeList_eval (xs : List ArithmeticSentence) (p : V) :
    (V ⊧/![p] (rawAxiomCodeList xs).val) ↔ ∃ a ∈ xs, p = (⌜a⌝ : V) := by
  induction xs with
  | nil => simp [rawAxiomCodeList]
  | cons t ts ih => simp [rawAxiomCodeList,numeral_eq_natCast,ih,Sentence.quote_eq_encode]

theorem nativePAMinusList_check (p : V) :
    (V ⊧/![p] (rawAxiomCodeList nativePAMinusList).val) ↔ p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class := by
  rw [rawAxiomCodeList_eval,mem_peanoMinus_Δ₁Class_iff]
  simp only [nativePAMinusList_exact]

#print axioms nativePAMinusList_check
end
end TruthLib.RigidityFullReflection
