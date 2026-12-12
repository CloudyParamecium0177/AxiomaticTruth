import PropSnd.NumeralRule.FinitePAProof
import PropSnd.Arithmetic.Induction

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem not_listed_empty (p : V) : ¬ Listed 0 p := by
  intro h
  obtain ⟨i, hi, _⟩ := h.2
  have h0 : lh (0:V) = 0 := by simpa only [←emptyset_def] using (show lh (∅:V) = 0 by simp)
  rw [h0] at hi
  exact (not_lt_of_ge (zero_le i)) hi

theorem phi_empty (C : Set V) (d : V) :
    Phi 0 C d ↔ Bootstrapping.Derivation.Phi (𝗣𝗔 : ArithmeticTheory) C d := by
  simp [Phi,Bootstrapping.Derivation.Phi]

private theorem limSeq_empty (i : V) :
    construction.limSeq ![(0 : V)] i =
      (Bootstrapping.Derivation.construction (𝗣𝗔 : ArithmeticTheory)).limSeq ![] i := by
  induction i using paInd
  · haveI h : 𝚺₁-Function₁ (fun a : V => construction.limSeq ![(0:V)] a) := by
      exact ⟨(blueprint.limSeqDef).rew (Rew.embSubsts ![#0,#1,↑(0:ℕ)]),
        fun v => by simp [construction.eval_limSeqDef]; rfl⟩
    haveI g : 𝚺₁-Function₁ (fun a : V =>
        (Bootstrapping.Derivation.construction (𝗣𝗔 : ArithmeticTheory)).limSeq ![] a) := by
      exact ⟨(Bootstrapping.Derivation.blueprint (𝗣𝗔 : ArithmeticTheory)).limSeqDef.rew (Rew.embSubsts ![#0,#1]),
        fun v => by
          have hSlot : (fun x : Fin 2 => FirstOrder.Semiterm.val (standardModel V) v id
              (![ (#0 : FirstOrder.Semiterm ℒₒᵣ V 2), #1] x)) = v := by
            funext x
            match x with | ⟨0,_⟩ | ⟨1,_⟩ => rfl
          simp only [HierarchySymbol.Semiformula.val_rew, FirstOrder.Semiformula.eval_embSubsts]
          rw [hSlot]
          change Semiformula.Evalbm V v
            (Bootstrapping.Derivation.blueprint (𝗣𝗔 : ArithmeticTheory)).limSeqDef.val ↔ _
          rw [(Bootstrapping.Derivation.construction (𝗣𝗔 : ArithmeticTheory)).eval_limSeqDef]
          have he : (fun x : Fin 0 => v x.succ.succ) = ![] := Subsingleton.elim ..
          rw [he]; rfl⟩
    arith_def
  case z => simp
  case step i ih =>
    apply mem_ext
    intro d
    rw [construction.mem_limSeq_succ_iff,
      (Bootstrapping.Derivation.construction (𝗣𝗔 : ArithmeticTheory)).mem_limSeq_succ_iff]
    change (d ≤ i ∧ Phi 0 {z | z ∈ construction.limSeq ![(0:V)] i} d) ↔ _
    rw [ih,phi_empty]
    rfl

theorem derivation_empty (d : V) :
    Derivation 0 d ↔ (𝗣𝗔 : ArithmeticTheory).Derivation d := by
  unfold Derivation Theory.Derivation Fixpoint.Construction.Fixpoint
  exact exists_congr fun i => by rw [limSeq_empty]

theorem proof_empty (d w : V) : Proof 0 d w ↔ (𝗣𝗔 : ArithmeticTheory).Proof d w := by
  unfold Proof Theory.Proof Theory.DerivationOf
  rw [derivation_empty]

theorem provable_empty (w : V) : Provable 0 w ↔ (𝗣𝗔 : ArithmeticTheory).Provable w :=
  exists_congr fun d => proof_empty d w

end
end PropSnd.NumeralRule.FinitePAProof
