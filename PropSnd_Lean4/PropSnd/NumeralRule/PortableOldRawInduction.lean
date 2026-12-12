import PropSnd.NumeralRule.PortablePredBoundedInduction
import PropSnd.NumeralRule.PositiveHistoryObject

namespace PropSnd.NumeralRule.PortableBounded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open ATPortableBounded

def ofOldTerm : BTerm n → Term n
  | .var i => .var i
  | .zero => .zero
  | .succ t => .add (ofOldTerm t) .one
  | .add t u => .add (ofOldTerm t) (ofOldTerm u)
  | .mul t u => .mul (ofOldTerm t) (ofOldTerm u)

def ofOldFormula : BFormula n → PredFormula n
  | .eqt t u => .eq (ofOldTerm t) (ofOldTerm u)
  | .less t u => .less (ofOldTerm t) (ofOldTerm u)
  | .truth t => .pred (ofOldTerm t)
  | .neg p => .neg (ofOldFormula p)
  | .conj p q => .conj (ofOldFormula p) (ofOldFormula q)
  | .exLt t p => .exLt (ofOldTerm t) (ofOldFormula p)

variable {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔]

theorem ofOldTerm_val (t : BTerm n) (e : Fin n → W) :
    (ofOldTerm t).val e = t.val (packV e) := by
  induction t <;> simp [ofOldTerm, Term.val, BTerm.val, BTerm.compile, *]

theorem ofOldFormula_holds (T : W → Prop) (p : BFormula n) (e : Fin n → W) :
    (ofOldFormula p).holds T e ↔ p.holdsRaw T (packV e) := by
  induction p with
  | eqt t u => simp [ofOldFormula, PredFormula.holds, BFormula.holdsRaw, ofOldTerm_val]
  | less t u => simp [ofOldFormula, PredFormula.holds, BFormula.holdsRaw, ofOldTerm_val]
  | truth t => simp [ofOldFormula, PredFormula.holds, BFormula.holdsRaw, ofOldTerm_val]
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | exLt t p ih =>
    have he (x : W) : Fin.cases x e = x :> e := by
      funext i
      cases i using Fin.cases <;> rfl
    simp [ofOldFormula, PredFormula.holds, BFormula.holdsRaw, ofOldTerm_val, ih, he]

theorem models_old_raw_induction_of_portable (T : W → Prop) (h : PredBoundedInduction T) :
    (expanded T).toStruc ⊧* inductionRaw := by
  constructor
  intro σ hσ
  obtain ⟨⟨k,p⟩,rfl⟩ := hσ
  apply (models_inductionSentenceRaw T p).mpr
  intro e h0 hs x
  have he (y : W) : Fin.cases y e = y :> e := by
    funext i
    cases i using Fin.cases <;> rfl
  have read (y : W) :
      (ofOldFormula p).holds T (Fin.cases y e) ↔ p.holdsRaw T (adjoin y (packV e)) := by
    rw [he,ofOldFormula_holds,packV_cons]
  exact (read x).mp (h k _ e ((read 0).mpr h0)
    (fun y hy => (read (y+1)).mpr (hs y ((read y).mp hy))) x)


/-- Package the exact old object-language theory. Only the independently
needed typing, original-code compositionality, and simultaneous REG remain
as model hypotheses; bounded induction is supplied in the common syntax. -/
theorem models_old_rigidity_of_portable (T : W → Prop)
    (hi : PredBoundedInduction T) (cl : Clauses T)
    (ht : ∀ p, T p → Code.Sent p) (hr : Simul.Reg T) :
    (expanded T).toStruc ⊧* PositiveHistory.rigidityTheory := by
  apply (PositiveHistory.models_rigidityTheory T).mpr
  refine ⟨?_,hr⟩
  letI expW := expanded T
  haveI : Structure.Eq L W := ⟨fun _ _ => Iff.rfl⟩
  change W ⊧ₘ* CT0
  refine ModelsTheory.add_iff.mpr ⟨?_,models_old_raw_induction_of_portable T hi⟩
  apply ModelsTheory.add_iff.mpr
  constructor
  · apply ModelsTheory.add_iff.mpr
    refine ⟨ModelsTheory.add_iff.mpr ⟨inferInstance,?_⟩,?_⟩
    · exact Theory.modelsTheory_onTheory₁.mpr (inferInstanceAs (W ⊧ₘ* 𝗣𝗔))
    · exact modelsTheory_iff.mpr fun hσ => by
        rw [Set.mem_singleton_iff.mp hσ]
        exact Standard.satisfies_clauseSentence cl
  · exact modelsTheory_iff.mpr fun hσ => by
      rw [Set.mem_singleton_iff.mp hσ]
      exact (models_typing T).mpr ht

#print axioms models_old_rigidity_of_portable
#print axioms ofOldFormula_holds
#print axioms models_old_raw_induction_of_portable
end PropSnd.NumeralRule.PortableBounded
