import PropSnd.NumeralRule.Interpretation
import PropSnd.Reflection.FoundationTruthChart

namespace PropSnd.NumeralRule.Internal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness PropSnd.Reflection
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1700000

/-- Base extension on the actual internal rank family. Θ is applied to one
coded family of closed universal implications, not to separate traces for
individual conclusions (the latter do not justify the numeral-rule step). -/
theorem truth_atCode_transport_base {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T) (base base' : Semisentence ℒₒᵣ 2)
    (D B n : V)
    (ordinary : ∀ w, Sent w → Semiformula.Evalbm V ![D,w] base →
      Semiformula.Evalbm V ![B,w] base') :
    ∀ w, T (atCode base n D w) → T (atCode base' n B w) := by
  let f : V → V := fun i => allQ 0 (Code.imp (template base i D) (template base' i B))
  haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
    unfold f template Code.imp Code.allQ
    arith_def
  have legal (i : V) : Sent (f i) := by
    apply sent_all
    intro x y hx
    rw [sub_imp,only_template base D i x y hx,only_template base' B i x y hx]
  have read (i : V) : T (f i) ↔ ∀ w, T (atCode base i D w) → T (atCode base' i B w) := by
    change T (allQ 0 (Code.imp (template base i D) (template base' i B))) ↔ _
    rw [cl.allQ _ _ (legal i)]
    apply forall_congr'
    intro w
    rw [sub_imp]
    exact cl.toAtomBool.impl (sent_atCode base i D w) (sent_atCode base' i B w)
  have trace := definable_truth_trace θ f (n+1) (by
    intro i _ ih
    apply (read i).mpr
    intro w hw
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · have hD := (truth_atCode_standard cl base 0 D w).mp (by simpa only [Nat.cast_zero] using hw)
      have hB := (truth_atCode_standard cl base' 0 B w).mpr ⟨hD.1,ordinary w hD.1 hD.2⟩
      simpa only [Nat.cast_zero] using hB
    · have prev := (read j).mp (ih j (lt_add_one j))
      rcases (truth_atCode_succ cl base j D w).mp hw with h | ⟨hw,m,hm,policy,hTerm⟩
      · exact (truth_atCode_succ cl base' j B w).mpr (Or.inl (prev w h))
      · exact (truth_atCode_succ cl base' j B w).mpr
          (Or.inr ⟨hw,m,hm,fun x => prev _ (policy x),ordinary _ (sentImp _ _ hm hw) hTerm⟩))
  exact (read n).mp (trace n (lt_add_one _))

end PropSnd.NumeralRule.Internal
