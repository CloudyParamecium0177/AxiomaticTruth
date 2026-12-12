import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaMonotone : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem phi_extend {K J : V} (h : ∀ p, Listed K p → Listed J p) {S : Set V} {d : V} :
    Phi K S d → Phi J S d := by
  intro hd
  obtain ⟨hs,hN⟩ := hd
  refine ⟨hs,?_⟩
  rcases hN with (h₁|h₂|h₃|h₄|h₅|h₆|h₇|h₈|h₉|⟨s,p,he,hp,ha⟩)
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · exact .inr (.inr (.inl h₃))
  · exact .inr (.inr (.inr (.inl h₄)))
  · exact .inr (.inr (.inr (.inr (.inl h₅))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h₆)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h₇))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h₈)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h₉))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s,p,he,hp,ha.imp id (h p)⟩))))))))

private instance limSeq_def (K : V) : 𝚺₁-Function₁ (fun a : V => construction.limSeq ![K] a) := by
  exact ⟨(blueprint.limSeqDef).rew (Rew.embSubsts ![#0,#1,&K]),
    fun v => by simp [construction.eval_limSeqDef]; rfl⟩

private theorem limSeq_extend {K J : V} (h : ∀ p, Listed K p → Listed J p) (i : V) :
    construction.limSeq ![K] i ⊆ construction.limSeq ![J] i := by
  induction i using paInd
  · arith_def
  case z => simp
  case step i ih =>
    intro x hx
    rw [construction.mem_limSeq_succ_iff] at hx ⊢
    exact ⟨hx.1,construction.monotone (v := ![J]) (fun _ h' => ih h')
      (phi_extend h hx.2)⟩

theorem derivation_extend {K J d : V} (h : ∀ p, Listed K p → Listed J p) :
    Derivation K d → Derivation J d := by
  rintro ⟨i,hi⟩
  exact ⟨i,limSeq_extend h i hi⟩

theorem native_PA_proof_in_extension {K d w : V} :
    (𝗣𝗔 : ArithmeticTheory).Proof d w → Proof K d w := by
  intro hd
  obtain ⟨hs,hp⟩ := (proof_empty d w).mpr hd
  exact ⟨hs,derivation_extend (fun p h => (not_listed_empty p h).elim) hp⟩

end
end PropSnd.NumeralRule.FinitePAProof
