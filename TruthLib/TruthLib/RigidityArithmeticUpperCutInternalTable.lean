import TruthLib.RigidityArithmeticUpperSatLiteralClosed
import TruthLib.RigidityArithmeticUpperCutQuotes
import AlphaCentauri.Bootstrapping.Interpretability.Commutation

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def cutDomainFormula : ArithmeticSemisentence 1 := “x. ⊤”
noncomputable def cutEqFormula : ArithmeticSemisentence 2 := “x y. x = y”
noncomputable def cutLtFormula : ArithmeticSemisentence 2 := “x y. x < y”
noncomputable def cutZeroFormula : ArithmeticSemisentence 1 := “y. y = 0”
noncomputable def cutOneFormula : ArithmeticSemisentence 1 := “y. y = 1”
noncomputable def cutAddFormula : ArithmeticSemisentence 3 := “y x z. y = x + z”
noncomputable def cutMulFormula : ArithmeticSemisentence 3 := “y x z. y = x * z”

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def cutConstantGraph (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  Bootstrapping.Semiformula.equal (Bootstrapping.Semiterm.bvar 0) (𝕹 a)

noncomputable def cutRelationRows (a : M) : Fin 9 → M
  | 6 => ⌜cutEqFormula⌝
  | 7 => ⌜cutLtFormula⌝
  | 8 => (satSemiformula a).val
  | _ => 0

noncomputable def cutFunctionRows (a : M) : Fin 8 → M
  | 0 => ⌜cutZeroFormula⌝
  | 1 => ⌜cutOneFormula⌝
  | 4 => (cutConstantGraph a).val
  | 6 => ⌜cutAddFormula⌝
  | 7 => ⌜cutMulFormula⌝
  | _ => 0

/-- Actual source-internal AlphaCentauri table encoding: domain, relation
vector, and function vector. Relation/functional address is Nat.pair
of arity and native symbol code. Nonstandard a is an internal numeral
in the cutoff graph, not an external quotation. -/
noncomputable def cutInterpretationTable (a : M) : M :=
  ?[⌜cutDomainFormula⌝,matrixToVec (cutRelationRows a),matrixToVec (cutFunctionRows a)]

theorem cutConstantGraph_literal (a : M) :
    (cutConstantGraph a).val = ((^#(0 : M)) ^= numeral a) := by
  simp [cutConstantGraph,Bootstrapping.Semiformula.equal,qqEQ]

theorem cutConstantGraph_closed (a : M) :
    (ℒₒᵣ).IsSemisentence (1:M) (cutConstantGraph a).val := by
  apply Language.IsSemisentence.of_shift_eq (by simp)
  rw [cutConstantGraph_literal,qqEQ,shift_rel]
  · rw [termShiftVec_cons₂ (by simp) (numeral_uterm a),termShift_bvar,numeral_shift]
  · simp 
  · simp

private theorem cutRowAddress {N : ℕ} (v : Fin N → M) (k r : ℕ) (h : Nat.pair k r < N) :
    (matrixToVec v).[⟪(k:M),(r:M)⟫] = v ⟨Nat.pair k r,h⟩ := by
  rw [←coe_pair_eq_pair_coe]
  exact matrixToVec_nth v ⟨Nat.pair k r,h⟩

theorem cutInterpretationTable_domain (a : M) :
    (cutInterpretationTable a).[0] = (⌜cutDomainFormula⌝ : M) := by simp [cutInterpretationTable]

theorem cutInterpretationTable_eq (a : M) :
    ((cutInterpretationTable a).[1]).[⟪(2:M),0⟫] = (⌜cutEqFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[1] = matrixToVec (cutRelationRows a) by simp [cutInterpretationTable]]
  exact cutRowAddress (cutRelationRows a) 2 0 (by decide)

theorem cutInterpretationTable_lt (a : M) :
    ((cutInterpretationTable a).[1]).[⟪(2:M),1⟫] = (⌜cutLtFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[1] = matrixToVec (cutRelationRows a) by simp [cutInterpretationTable]]
  have h := cutRowAddress (cutRelationRows a) 2 1 (by decide)
  have e : (⟨Nat.pair 2 1,by decide⟩ : Fin 9) = 7 := by decide
  rw [e] at h
  rw [show cutRelationRows a 7 = (⌜cutLtFormula⌝ : M) by rfl] at h
  simpa only [Nat.cast_ofNat,Nat.cast_one] using h

theorem cutInterpretationTable_sat (a : M) :
    ((cutInterpretationTable a).[1]).[⟪(2:M),2⟫] = (satSemiformula a).val := by
  rw [show (cutInterpretationTable a).[1] = matrixToVec (cutRelationRows a) by simp [cutInterpretationTable]]
  exact cutRowAddress (cutRelationRows a) 2 2 (by decide)

theorem cutInterpretationTable_cutoff (a : M) :
    ((cutInterpretationTable a).[2]).[⟪(0:M),2⟫] = (cutConstantGraph a).val := by
  rw [show (cutInterpretationTable a).[2] = matrixToVec (cutFunctionRows a) by
    simp [cutInterpretationTable,←one_add_one_eq_two]]
  exact cutRowAddress (cutFunctionRows a) 0 2 (by decide)

theorem cutInterpretationTable_zero (a : M) :
    ((cutInterpretationTable a).[2]).[⟪(0:M),0⟫] = (⌜cutZeroFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[2] = matrixToVec (cutFunctionRows a) by
    simp [cutInterpretationTable,←one_add_one_eq_two]]
  exact cutRowAddress (cutFunctionRows a) 0 0 (by decide)

theorem cutInterpretationTable_one (a : M) :
    ((cutInterpretationTable a).[2]).[⟪(0:M),1⟫] = (⌜cutOneFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[2] = matrixToVec (cutFunctionRows a) by
    simp [cutInterpretationTable,←one_add_one_eq_two]]
  have h := cutRowAddress (cutFunctionRows a) 0 1 (by decide)
  have e : (⟨Nat.pair 0 1,by decide⟩ : Fin 8) = 1 := by decide
  rw [e] at h
  rw [show cutFunctionRows a 1 = (⌜cutOneFormula⌝ : M) by rfl] at h
  simpa only [Nat.cast_zero,Nat.cast_one] using h

theorem cutInterpretationTable_add (a : M) :
    ((cutInterpretationTable a).[2]).[⟪(2:M),0⟫] = (⌜cutAddFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[2] = matrixToVec (cutFunctionRows a) by
    simp [cutInterpretationTable,←one_add_one_eq_two]]
  exact cutRowAddress (cutFunctionRows a) 2 0 (by decide)

theorem cutInterpretationTable_mul (a : M) :
    ((cutInterpretationTable a).[2]).[⟪(2:M),1⟫] = (⌜cutMulFormula⌝ : M) := by
  rw [show (cutInterpretationTable a).[2] = matrixToVec (cutFunctionRows a) by
    simp [cutInterpretationTable,←one_add_one_eq_two]]
  have h := cutRowAddress (cutFunctionRows a) 2 1 (by decide)
  have e : (⟨Nat.pair 2 1,by decide⟩ : Fin 8) = 7 := by decide
  rw [e] at h
  rw [show cutFunctionRows a 7 = (⌜cutMulFormula⌝ : M) by rfl] at h
  simpa only [Nat.cast_ofNat,Nat.cast_one] using h

theorem cutInterpretationTable_typed (a : M) :
    IsTable ℒₒᵣ L (cutInterpretationTable a) where
  domain := by
    rw [tableDomain,cutInterpretationTable_domain]
    simpa using Language.IsSemisentence.quote (V:=M) cutDomainFormula
  rel := by
    intro k r hr
    simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel] at hr
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [tableRel,cutInterpretationTable_eq]
      simpa using Language.IsSemisentence.quote (V:=M) cutEqFormula
    · rw [tableRel,cutInterpretationTable_lt]
      simpa using Language.IsSemisentence.quote (V:=M) cutLtFormula
    · rw [tableRel,cutInterpretationTable_sat]
      exact satCode_closed a
  func := by
    intro k f hf
    simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func] at hf
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [tableFunc,cutInterpretationTable_zero]
      simpa using Language.IsSemisentence.quote (V:=M) cutZeroFormula
    · rw [tableFunc,cutInterpretationTable_one]
      simpa using Language.IsSemisentence.quote (V:=M) cutOneFormula
    · rw [tableFunc,cutInterpretationTable_add]
      simpa [show (2:M)+1=3 by norm_num] using Language.IsSemisentence.quote (V:=M) cutAddFormula
    · rw [tableFunc,cutInterpretationTable_mul]
      simpa [show (2:M)+1=3 by norm_num] using Language.IsSemisentence.quote (V:=M) cutMulFormula
    · rw [tableFunc,cutInterpretationTable_cutoff,zero_add]
      exact cutConstantGraph_closed a

/-- Translation is performed on an arbitrary source-internal formula
code, using the actual table, not on a metalevel induction over standard
formulas. -/
theorem cutInterpretationTable_translate_typed (a : M) {n p : M}
    (hp : IsSemiformula L n p) :
    IsSemiformula ℒₒᵣ n (translate ℒₒᵣ L (cutInterpretationTable a) p) :=
  hp.translate (cutInterpretationTable_typed a)

theorem cutInterpretationTable_translate_closed (a : M) {n p : M}
    (hp : L.IsSemisentence n p) :
    (ℒₒᵣ).IsSemisentence n (translate ℒₒᵣ L (cutInterpretationTable a) p) := by
  apply Language.IsSemisentence.of_shift_eq (cutInterpretationTable_translate_typed a hp.isSemiformula)
  rw [←translate_shift (cutInterpretationTable_typed a) hp.isSemiformula,hp.shift_eq]

end TruthLib.RigidityArithmeticUpper.CutLanguage
