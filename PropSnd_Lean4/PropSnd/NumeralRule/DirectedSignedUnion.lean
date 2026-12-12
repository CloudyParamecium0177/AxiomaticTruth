import PropSnd.NumeralRule.WitnessVectorConsequence
import PropSnd.NumeralRule.WitnessTupleProofFold
import PropSnd.NumeralRule.NativeLiteralConsistencyImp
import PropSnd.NumeralRule.HistoryTableReadout

/-! Sound ordinary proof transport into a directed union of actual signed
premise vectors. Not every internally long list of individually accepted
sentences is presumed to occur in one vector. -/
namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeLiteralConsistencyImp
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {I : Type*} (K : I → V)

def signedUnion (p : V) : Prop := ∃ i, hasEntry (K i) p

def DirectedEntries : Prop :=
  ∀ i j, ∃ l, ∀ p, hasEntry (K i) p ∨ hasEntry (K j) p → hasEntry (K l) p

theorem signedUnion_ordinary {out p : V}
    (hl : ∀ i j, j < len (K i) → Sent (nth (K i) j))
    (hdir : DirectedEntries K) (hout : Sent out)
    (hCons : ∀ i, ¬ Level VBase 0 (K i) out)
    (hDec : ∀ q, Sent q → signedUnion K q ∨ signedUnion K (neg q))
    (hp : Sent p) {i : I} (hProof : VBase (K i) p) : signedUnion K p := by
  rcases hDec p hp with hs | ⟨j,hj⟩
  · exact hs
  · obtain ⟨l,h⟩ := hdir i j
    have hLift : ∀ r < len (K i), Sent (nth (K i) r) ∧ VBase (K l) (nth (K i) r) := by
      intro r hr
      obtain ⟨s,hs,es⟩ := h _ (Or.inl ⟨r,hr,rfl⟩)
      exact ⟨hl i r hr, vector_base_listed hs es⟩
    have hpos := vector_consequence_transfer hp hLift hProof
    obtain ⟨s,hs,es⟩ := h _ (Or.inr hj)
    have hneg := vector_base_listed hs es
    have he : VBase (K l) (imp p (imp (neg p) out)) := vector_of_native_PA (proof_explosion p out)
    exact (hCons l ⟨hout,vector_base_mp (vector_base_mp he hpos) hneg⟩).elim

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- Closure under ordinary PA-provable implications at their exact old
named sentence codes. No extra assumption about internal rank reflection. -/
def OrdinaryImpClosed (S : V → Prop) : Prop :=
  ∀ p q, Sent q → (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp p q)) → S p → S q

theorem signedUnion_impClosed {out : V}
    (hl : ∀ i j, j < len (K i) → Sent (nth (K i) j))
    (hdir : DirectedEntries K) (hout : Sent out)
    (hCons : ∀ i, ¬ Level VBase 0 (K i) out)
    (hDec : ∀ q, Sent q → signedUnion K q ∨ signedUnion K (neg q)) :
    OrdinaryImpClosed (signedUnion K) := by
  rintro p q hq hImp ⟨i,r,hr,he⟩
  exact signedUnion_ordinary K hl hdir hout hCons hDec hq
    (vector_base_mp (vector_of_native_PA hImp) (vector_base_listed hr he))

end PropSnd.NumeralRule.WitnessTable
