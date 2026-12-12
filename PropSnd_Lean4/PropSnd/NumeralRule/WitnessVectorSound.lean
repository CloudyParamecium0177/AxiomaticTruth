import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.Reflection.NamedNativeTruthReflection

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object PropSnd.Witness
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Reflection
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem vector_named_finite_reflection {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {k w : V} (hk : ∀ i < len k, Sent (nth k i) ∧ T (nth k i)) (hw : Sent w)
    (H : VBase k w) : T w := by
  have hp : Semiformula.Evalbm V ![vectorToSeq k,w] namedProvability :=
    (namedProvability_exact ![vectorToSeq k,w]).mpr ((vector_base_iff k w).mp H)
  apply named_finite_PA_reflection ct _ hw hp
  intro i hi
  rw [(vectorToSeq_spec k).2.1] at hi
  rw [(vectorToSeq_spec k).2.2 i hi]
  exact hk i hi

theorem vector_named_level_sound {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {k w : V} (hk : ∀ i < len k, Sent (nth k i) ∧ T (nth k i)) (n : ℕ) :
    Level VBase n k w → T w := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  exact level_sound cl VBase k (fun _ hw H => vector_named_finite_reflection ct hk hw H) n w

theorem exists_vectorToSeq {K : V} (hK : Seq K) : ∃ k, vectorToSeq k = K := by
  haveI : Language.DefinableFunction₁ ℒₒᵣ (znth K) := by arith_def
  obtain ⟨k,hk,ha⟩ := definable_rows (znth K) (lh K)
  have hs := (vectorToSeq_spec k).1
  have he := (vectorToSeq_spec k).2.1.trans hk
  refine ⟨k,Seq.lh_ext hs hK he ?_⟩
  intro i x y hx hy
  have hi : i < lh K := hK.lt_lh_of_mem hy
  rw [←hs.znth_eq_of_mem hx,←hK.znth_eq_of_mem hy,
    (vectorToSeq_spec k).2.2 i (hk.symm ▸ hi),ha i hi]

/-- The two standard-level hierarchies coincide at exactly corresponding
list codes. No arithmetic expression for an internal unbounded level
of the hierarchy is inferred. -/
theorem vector_level_eq_named {K k : V} (h : vectorToSeq k = K) (n : ℕ) (w : V) :
    Level VBase n k w ↔
      Level (fun k w => Semiformula.Evalbm V ![k,w] namedProvability) n K w := by
  have hbase (w : V) : VBase k w ↔ Semiformula.Evalbm V ![K,w] namedProvability := by
    rw [vector_base_iff,namedProvability_exact]
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using
      Iff.of_eq (congrArg (fun j => FinitePAProof.Provable (encodePremises j) (encodeFormula w)) h)
  induction n generalizing w with
  | zero => exact and_congr Iff.rfl (hbase w)
  | succ n ih =>
    change (Level VBase n k w ∨ _) ↔ (Level (fun k w => Semiformula.Evalbm V ![k,w] namedProvability) n K w ∨ _)
    apply or_congr (ih w)
    apply and_congr Iff.rfl
    apply exists_congr
    intro m
    exact and_congr Iff.rfl (and_congr (forall_congr' (fun a => ih _)) (hbase _))

end PropSnd.NumeralRule.WitnessVectorBase
