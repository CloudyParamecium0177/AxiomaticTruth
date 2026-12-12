import Mathlib.Tactic.FinCases
import PropSnd.Witness.SimulBinder
import PropSnd.Witness.Assignment
import PropSnd.NumeralRule.NativeFixedNormalize

/-! Arithmetic reduction of the exact rank-zero sentencehood guard to a
bounded scan for the single replacement term 0. The equivalence and the
zero/successor clauses are object-language PA theorems. -/
namespace PropSnd.NumeralRule.NativeSentenceBounded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- One exact replacement instance, with arguments x,f. -/
def cell : Semisentence ℒₒᵣ 2 :=
  normalFormula (“x f. !(ternaryApp subProg) f x 0 f”)

/-- Scan names below the first argument n in the second argument f. -/
def scan : Semisentence ℒₒᵣ 2 :=
  normalFormula (“n f. ∀ x < n, !cell x f”)

theorem cell_eval (x f : V) :
    Semiformula.Evalbm V ![x,f] cell ↔ replace x 0 f = f := by
  simp only [cell,normalFormula_eval]
  rw [show (ternaryApp subProg)/[#1,#0,↑(0:Nat),#1] =
    ((ternaryApp subProg) ⇜ ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,↑(0:Nat),#1]) from rfl]
  change Semiformula.Eval (standardModel V) ![x,f] Empty.elim
      ((ternaryApp subProg) ⇜ ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,↑(0:Nat),#1]) ↔ _
  rw [Semiformula.eval_substs]
  have he : (fun i => Semiterm.val (standardModel V) ![x,f] Empty.elim
      (![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,↑(0:Nat),#1] i)) = ![f,x,0,f] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [he]
  exact (eval_ternaryApp subProg ![f,x,0,f]).trans (show f = replace x 0 f ↔ _ from eq_comm)

theorem scan_eval (n f : V) :
    Semiformula.Evalbm V ![n,f] scan ↔ ∀ x < n, replace x 0 f = f := by
  simp [scan,normalFormula_eval]
  have he (x : V) : (fun i => Semiterm.val (standardModel V) ![x,n,f] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2] i)) = ![x,f] := by
    funext i; fin_cases i <;> rfl
  simp [he,cell_eval]

theorem bounded_sent (f : V) :
    (∀ x < f, replace x 0 f = f) ↔ Sent f := by
  rw [sent_iff_not_freeIn]
  constructor
  · intro h x hx
    exact (freeIn_iff_zero x f).mp hx (h x (freeIn_lt hx))
  · intro h x _
    by_contra hn
    exact h x ((freeIn_iff_zero x f).mpr hn)

def scanZero : Sentence ℒₒᵣ := “∀ f, !scan 0 f”
def scanNext : Sentence ℒₒᵣ := “∀ n f j, !scan n f → !cell n f → n+(0+1)=j → !scan j f”
def scanSeal : Sentence ℒₒᵣ := “∀ f, !scan f f ↔ !(normalFormula sentenceDef) f”


theorem paScanZero : (𝗣𝗔 : ArithmeticTheory) ⊢ scanZero := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [scanZero,models_iff]
  intro f
  have hf : (fun i => Semiterm.val (standardModel M) ![f] Empty.elim
      (![(↑(0:Nat) : ClosedSemiterm ℒₒᵣ 1),#0] i)) = ![0,f] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [hf]
  exact (scan_eval _ _).mpr (fun x hx => (not_lt_of_ge (zero_le x) hx).elim)

theorem paScanNext : (𝗣𝗔 : ArithmeticTheory) ⊢ scanNext := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [scanNext,models_iff]
  intro n f j h hn hj
  have h₁ : (fun i => Semiterm.val (standardModel M) ![j,f,n] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#1] i)) = ![n,f] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i => Semiterm.val (standardModel M) ![j,f,n] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#1] i)) = ![j,f] := by
    funext i; fin_cases i <;> rfl
  rw [h₁] at h hn
  rw [h₂]
  have ha := (scan_eval n f).mp h
  have hna := (cell_eval n f).mp hn
  apply (scan_eval j f).mpr
  intro x hx
  rw [←hj] at hx
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with hh | rfl
  · exact ha x hh
  · exact hna

theorem paScanSeal : (𝗣𝗔 : ArithmeticTheory) ⊢ scanSeal := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [scanSeal,models_iff,normalFormula_eval]
  intro f
  have hf : (fun i => Semiterm.val (standardModel M) ![f] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 1),#0] i)) = ![f,f] := by
    funext i; fin_cases i <;> rfl
  rw [hf]
  exact (scan_eval f f).trans (bounded_sent f)

#print axioms bounded_sent
#print axioms paScanZero
#print axioms paScanNext
#print axioms paScanSeal

end PropSnd.NumeralRule.NativeSentenceBounded