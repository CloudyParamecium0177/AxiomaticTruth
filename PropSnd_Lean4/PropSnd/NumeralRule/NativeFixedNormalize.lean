import PropSnd.NumeralRule.NativeCheckedRejection
import PropSnd.Witness.FixedFormula
import Foundation.FirstOrder.Completeness.Completeness

namespace PropSnd.NumeralRule.NativeFixedNormalize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open scoped LO.FirstOrder.Arithmetic

def normalTerm : Semiterm ℒₒᵣ Empty n → Semiterm ℒₒᵣ Empty n
  | #i => #i
  | &x => x.elim
  | .func .zero _ => .func .zero ![]
  | .func .one _ => .func .add ![.func .zero ![], .func .one ![]]
  | .func .add v => .func .add ![normalTerm (v 0), normalTerm (v 1)]
  | .func .mul v => .func .mul ![normalTerm (v 0), normalTerm (v 1)]

def normalLt (s t : Semiterm ℒₒᵣ Empty n) : Semisentence ℒₒᵣ n :=
  .ex “#0 + 1 + !!(Rew.bShift s) = !!(Rew.bShift t)”

def normalFormula : {n : ℕ} → Semisentence ℒₒᵣ n → Semisentence ℒₒᵣ n
  | _, .verum => “0 = 0”
  | _, .falsum => “0 ≠ 0”
  | _, .rel .eq v => .rel .eq ![normalTerm (v 0), normalTerm (v 1)]
  | _, .nrel .eq v => .nrel .eq ![normalTerm (v 0), normalTerm (v 1)]
  | _, .rel .lt v => normalLt (normalTerm (v 0)) (normalTerm (v 1))
  | _, .nrel .lt v => ∼normalLt (normalTerm (v 0)) (normalTerm (v 1))
  | _, .and p q => .and (normalFormula p) (normalFormula q)
  | _, .or p q => .or (normalFormula p) (normalFormula q)
  | _, .all p => .all (normalFormula p)
  | _, .ex p => .ex (normalFormula p)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem normalTerm_val (a : Fin n → V) :
    ∀ t : Semiterm ℒₒᵣ Empty n, Semiterm.val (standardModel V) a Empty.elim (normalTerm t)
      = Semiterm.val (standardModel V) a Empty.elim t
  | #_ => rfl
  | &x => x.elim
  | .func .zero _ => rfl
  | .func .one _ => by simp [normalTerm,Semiterm.val_func,standardModel]
  | .func .add v => by
    simp only [normalTerm,Semiterm.val_func,standardModel,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrArg₂ (· + ·) (normalTerm_val a (v 0)) (normalTerm_val a (v 1))
  | .func .mul v => by
    simp only [normalTerm,Semiterm.val_func,standardModel,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrArg₂ (· * ·) (normalTerm_val a (v 0)) (normalTerm_val a (v 1))

private theorem exists_succ_add_iff (p q : V) : (∃ c : V, c + 1 + p = q) ↔ p < q := by
  constructor
  · rintro ⟨c, rfl⟩
    calc p < p + 1 := lt_add_one p
      _ ≤ c + 1 + p := by rw [add_comm (c + 1) p]; exact add_le_add_left (le_add_self) p
  · intro h
    have h1 : p + 1 ≤ q := lt_iff_succ_le.mp h
    refine ⟨q - (p + 1), ?_⟩
    calc q - (p + 1) + 1 + p = (p + 1) + (q - (p + 1)) := by
          rw [add_assoc, add_comm 1 p, add_comm]
      _ = q := add_tsub_cancel_of_le h1

theorem normalLt_eval (a : Fin n → V) (s t : Semiterm ℒₒᵣ Empty n) :
    Semiformula.Evalbm V a (normalLt s t) ↔
      Semiterm.val (standardModel V) a Empty.elim s < Semiterm.val (standardModel V) a Empty.elim t := by
  change Semiformula.Evalbm V a (∃' “#0 + 1 + !!(Rew.bShift s) = !!(Rew.bShift t)”) ↔ _
  simp only [Semiformula.eval_ex]
  change (∃ x : V, x+1+(Rew.bShift s).val (standardModel V) (x :> a) Empty.elim =
      (Rew.bShift t).val (standardModel V) (x :> a) Empty.elim) ↔ _
  simp only [Semiterm.val_bShift,exists_succ_add_iff]

theorem normalFormula_eval :
    ∀ {n : ℕ} (p : Semisentence ℒₒᵣ n) (a : Fin n → V),
      Semiformula.Evalbm V a (normalFormula p) ↔ Semiformula.Evalbm V a p
  | _, .verum, a => by change Semiformula.Evalbm V a “0 = 0” ↔ Semiformula.Evalbm V a ⊤; simp
  | _, .falsum, a => by change Semiformula.Evalbm V a “0 ≠ 0” ↔ Semiformula.Evalbm V a ⊥; simp
  | _, .rel .eq v, a => by
    change (Semiterm.val (standardModel V) a Empty.elim (normalTerm (v 0)) = Semiterm.val (standardModel V) a Empty.elim (normalTerm (v 1))) ↔
      (Semiterm.val (standardModel V) a Empty.elim (v 0) = Semiterm.val (standardModel V) a Empty.elim (v 1))
    simp only [normalTerm_val]
  | _, .nrel .eq v, a => by
    change (Semiterm.val (standardModel V) a Empty.elim (normalTerm (v 0)) ≠ Semiterm.val (standardModel V) a Empty.elim (normalTerm (v 1))) ↔
      (Semiterm.val (standardModel V) a Empty.elim (v 0) ≠ Semiterm.val (standardModel V) a Empty.elim (v 1))
    simp only [normalTerm_val]
  | _, .rel .lt v, a => by
    change Semiformula.Evalbm V a (normalLt (normalTerm (v 0)) (normalTerm (v 1))) ↔
      Semiterm.val (standardModel V) a Empty.elim (v 0) < Semiterm.val (standardModel V) a Empty.elim (v 1)
    simp only [normalLt_eval,normalTerm_val]
  | _, .nrel .lt v, a => by
    change Semiformula.Evalbm V a (∼normalLt (normalTerm (v 0)) (normalTerm (v 1))) ↔
      ¬Semiterm.val (standardModel V) a Empty.elim (v 0) < Semiterm.val (standardModel V) a Empty.elim (v 1)
    simpa [normalTerm_val] using not_congr (normalLt_eval a (normalTerm (v 0)) (normalTerm (v 1)))
  | _, .and p q, _ => by
    change Semiformula.Evalbm V _ (normalFormula p ⋏ normalFormula q) ↔ Semiformula.Evalbm V _ (p ⋏ q)
    simp [normalFormula_eval p,normalFormula_eval q]
  | _, .or p q, _ => by
    change Semiformula.Evalbm V _ (normalFormula p ⋎ normalFormula q) ↔ Semiformula.Evalbm V _ (p ⋎ q)
    simp [normalFormula_eval p,normalFormula_eval q]
  | _, .all p, _ => by
    change Semiformula.Evalbm V _ (∀' normalFormula p) ↔ Semiformula.Evalbm V _ (∀' p)
    simp [normalFormula_eval p]
  | _, .ex p, _ => by
    change Semiformula.Evalbm V _ (∃' normalFormula p) ↔ Semiformula.Evalbm V _ (∃' p)
    simp [normalFormula_eval p]

theorem rejectionNormalize : (𝗣𝗔 : ArithmeticTheory) ⊢
    (∀' ∀' ∀' (NativeCheckedRejection.rejectProof.val ⭤
      normalFormula NativeCheckedRejection.rejectProof.val)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' (NativeCheckedRejection.rejectProof.val ⭤ normalFormula NativeCheckedRejection.rejectProof.val))
  simp [normalFormula_eval]

end PropSnd.NumeralRule.NativeFixedNormalize
