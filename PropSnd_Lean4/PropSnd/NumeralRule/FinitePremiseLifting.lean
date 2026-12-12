import PropSnd.NumeralRule.FinitePAProofSound
import PropSnd.Arithmetic.Induction

/-! Internally finite deduction, context step: replace each additional
axiom leaf by an initial sequent under its negated premise. The added
context commutes with the actual eigenvariable shift. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaLifting : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem insert_union (p s Γ : V) : insert p (s ∪ Γ) = insert p s ∪ Γ := by
  apply mem_ext
  intro x
  simp [or_assoc]

private theorem PA_context_progress {K Γ d : V}
    (hΓ : IsFormulaSet ℒₒᵣ Γ) (hshift : setShift ℒₒᵣ Γ = Γ)
    (hneg : ∀ p, Listed K p → neg ℒₒᵣ p ∈ Γ)
    (hd : Derivation K d)
    (ih : ∀ j < d, Derivation K j → (𝗣𝗔 : ArithmeticTheory).Derivable (fstIdx j ∪ Γ)) :
    (𝗣𝗔 : ArithmeticTheory).Derivable (fstIdx d ∪ Γ) := by
  obtain ⟨hs,h⟩ := (derivation_cases K d).mp hd
  have memL {x s : V} (hx : x ∈ s) : x ∈ s ∪ Γ := mem_cup_iff.mpr (.inl hx)
  have memR {x s : V} (hx : x ∈ Γ) : x ∈ s ∪ Γ := mem_cup_iff.mpr (.inr hx)
  rcases h with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,ht⟩ |
      ⟨s,p,q,dp,dq,rfl,hpq,hp,hq⟩ | ⟨s,p,q,dpq,rfl,hpq,hp⟩ |
      ⟨s,p,dp,rfl,hpa,hp⟩ | ⟨s,p,t,dp,rfl,hpa,ht,hp⟩ |
      ⟨s,d',rfl,hsub,hp⟩ | ⟨s,d',rfl,hshift',hp⟩ |
      ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ | ⟨s,p,rfl,hp,ha⟩)
  · simp only [fstIdx_axL] at hs ⊢
    refine ⟨axL (s∪Γ) p,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inl ⟨_,_,rfl,memL hp,memL hn⟩
  · simp only [fstIdx_verumIntro] at hs ⊢
    refine ⟨verumIntro (s∪Γ),by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inl ⟨_,rfl,memL ht⟩)
  · simp only [fstIdx_andIntro] at hs ⊢
    have hl := ih dp (by simp) hp.2
    have hr := ih dq (by simp) hq.2
    rw [hp.1,← insert_union] at hl
    rw [hq.1,← insert_union] at hr
    obtain ⟨l,hl⟩ := hl
    obtain ⟨r,hr⟩ := hr
    refine ⟨andIntro (s∪Γ) p q l r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inl ⟨_,_,_,_,_,rfl,memL hpq,hl,hr⟩))
  · simp only [fstIdx_orIntro] at hs ⊢
    have h' := ih dpq (by simp) hp.2
    rw [hp.1,← insert_union,← insert_union] at h'
    obtain ⟨r,hr⟩ := h'
    refine ⟨orIntro (s∪Γ) p q r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,memL hpq,hr⟩)))
  · simp only [fstIdx_allIntro] at hs ⊢
    have h' := ih dp (by simp) hp.2
    rw [hp.1,← insert_union,← hshift,← mem_setShift_union (L := ℒₒᵣ)] at h'
    obtain ⟨r,hr⟩ := h'
    refine ⟨allIntro (s∪Γ) p r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,memL hpa,hr⟩))))
  · simp only [fstIdx_exIntro] at hs ⊢
    have h' := ih dp (by simp) hp.2
    rw [hp.1,← insert_union] at h'
    obtain ⟨r,hr⟩ := h'
    refine ⟨exIntro (s∪Γ) p t r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,memL hpa,ht,hr⟩)))))
  · simp only [fstIdx_wkRule] at hs ⊢
    obtain ⟨r,hr,hdr⟩ := ih d' (by simp) hp
    have hsub' : fstIdx r ⊆ s ∪ Γ := by
      intro x hx
      rw [hr] at hx
      exact mem_cup_iff.mpr ((mem_cup_iff.mp hx).imp (fun hx => hsub hx) id)
    refine ⟨wkRule (s∪Γ) r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,hsub',hdr⟩))))))
  · simp only [fstIdx_shiftRule] at hs ⊢
    obtain ⟨r,hr,hdr⟩ := ih d' (by simp) hp
    have eq : s ∪ Γ = setShift ℒₒᵣ (fstIdx r) := by
      rw [hr,mem_setShift_union (L := ℒₒᵣ),hshift,← hshift']
    refine ⟨shiftRule (s∪Γ) r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,eq,hdr⟩)))))))
  · simp only [fstIdx_cutRule] at hs ⊢
    have hl := ih d₁ (by simp) h₁.2
    have hr := ih d₂ (by simp) h₂.2
    rw [h₁.1,← insert_union] at hl
    rw [h₂.1,← insert_union] at hr
    obtain ⟨l,hl⟩ := hl
    obtain ⟨r,hr⟩ := hr
    refine ⟨cutRule (s∪Γ) p l r,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,hl,hr⟩))))))))
  · simp only [fstIdx_axm] at hs ⊢
    rcases ha with ha|ha
    · refine ⟨axm (s∪Γ) p,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,memL hp,ha⟩))))))))
    · refine ⟨axL (s∪Γ) p,by simp,Theory.Derivation.mk ⟨by simp [hs,hΓ],?_⟩⟩
      exact .inl ⟨_,_,rfl,memL hp,memR (hneg p ha)⟩

/-- For a shift-invariant well-formed context containing all complements
of K, every internal extension proof yields an ordinary PA derivation of
the augmented sequent. The induction is first-order arithmetic. -/
theorem PA_context_lifting {K Γ d : V}
    (hΓ : IsFormulaSet ℒₒᵣ Γ) (hshift : setShift ℒₒᵣ Γ = Γ)
    (hneg : ∀ p, Listed K p → neg ℒₒᵣ p ∈ Γ) (hd : Derivation K d) :
    (𝗣𝗔 : ArithmeticTheory).Derivable (fstIdx d ∪ Γ) := by
  have h (n : V) : ∀ j < n, Derivation K j → (𝗣𝗔 : ArithmeticTheory).Derivable (fstIdx j ∪ Γ) := by
    induction n using paInd
    · apply Language.Definable.all
      apply Language.Definable.imp (by arith_def)
      have hd₀ : 𝚺₁.Definable (fun v : Fin 2 → V => Derivation K (v 0)) :=
        .of_deltaOne (HierarchySymbol.Definable.retraction (definable_derivation (M:=V) K) (![0] : Fin 1 → Fin 2))
      apply Language.Definable.imp (fromSigma (h := hd₀))
      have hf : 𝚺₁.DefinableFunction (fun v : Fin 2 → V => fstIdx (v 0) ∪ Γ) := by definability
      exact fromSigma (h := HierarchySymbol.Definable.comp₁
        (P := (𝗣𝗔 : ArithmeticTheory).Derivable) hf)
    case z =>
      intro j hj
      exact False.elim ((not_lt_of_ge (zero_le j)) hj)
    case step i ih =>
      intro j hj hProof
      have hj' := lt_succ_iff_le.mp hj
      rcases lt_or_eq_of_le hj' with hlt|rfl
      · exact ih j hlt hProof
      · exact PA_context_progress hΓ hshift hneg hProof ih
  exact h (d+1) d (lt_add_one d) hd

end
end PropSnd.NumeralRule.FinitePAProof
