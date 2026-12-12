import PropSnd.NumeralRule.NativeTraceFormulaRows
import PropSnd.NumeralRule.NativeTraceValue
import PropSnd.NumeralRule.PortableReading
import PropSnd.NumeralRule.NativeMarkedGround

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000


open NamedEncode NativeOpen NativeRankSource ATPortableBounded
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory CountableWitness SlotDirectCutoff

theorem computes_neg {k p : V} (hp : FF k p) : Computes none k p (neg ℒₒᵣ p) :=
  computes_of_FF (r:=none) (k:=k) (p:=p) trivial hp

theorem computes_subst {p t : V} (hp : FF 1 p) (ht : TT 0 t) :
    Computes (some t) 0 p (substs1 ℒₒᵣ t p) := by
  have hp' : FF (0+1) p := by simpa using hp
  have h := computes_of_FF (r:=some t) (k:=0) (p:=p) ht.1 hp'
  rw [formulaResult, formulaOut_exact _ _ _ _ (closed_bshift ht.1) (stack₀ _ ht.1) hp'.1] at h
  exact h

/-- The only quantification over tables is first order in the carrier:
one internal pair of beta parameters per triangular table. -/
theorem reading_ground {S : V → Prop} (hs : Reading S) : GroundTruth (groundLanguage V) S := by
  refine ⟨?_,?_,?_,?_,hs.induction⟩
  · intro t u ht hu
    have h := hs.eqn _ _ _ _ (eval_of_TT (t:=t) ht) (eval_of_TT (t:=u) hu)
    rw [atom_pos] at h
    exact h
  · intro p hp
    exact hs.neg _ _ (computes_neg (k:=0) (p:=p) hp)
  · intro p q hp hq
    have h := hs.conj _ _ _ _ (computes_neg (k:=0) (p:=p) hp) (computes_neg (k:=0) (p:=q) hq)
    rw [bool_pos] at h
    exact h
  · intro p hp f hf
    have h := hs.all _ _ (computes_neg (k:=1) (p:=p) hp) f (fun a => substs1 ℒₒᵣ (f a) p)
    rw [quant_pos] at h
    apply h
    intro a
    obtain ⟨ht,he⟩ := hf a
    have hv := eval_of_TT (t:=f a) ht
    change CanonicalTermValue.value 0 0 (f a) = a at he
    rw [he] at hv
    exact ⟨hv,computes_subst (p:=p) (t:=f a) hp ht⟩

theorem marked_ground {S : V → Prop} {b : V} (hs : Marked S b) :
    MarkedGround (groundLanguage V) S b := ⟨reading_ground hs.1,hs.2⟩

theorem of_trace {S : V → Prop} {b : V} (hs : Marked S b) : SelectedConclusion :=
  of_marked_ground (marked_ground hs)

theorem of_trace_same_domain [Countable V] {S : V → Prop} {b : V} (hs : Marked S b) :
    ∃ z, nativeTruthPullback S (signedPrefix b z) ∧
      ∃ U : V → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
        (expanded fun s => U (chosenRho.eval s)).toStruc ⊧* rigidityTheory ∧
        ∃ r, Reversal chosenTest U b z r :=
  of_marked_same_domain (marked_ground hs)

end
end PropSnd.NumeralRule.NativeTrace
