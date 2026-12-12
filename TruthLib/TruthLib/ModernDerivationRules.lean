import TruthLib.ModernSequentSoundness

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

/-- Formula-local laws needed for the single-node soundness proof. The
existential law is stated only for the actual term instance at that rule. -/
structure RuleReadout (R : M → M → Prop) (A : Theory ℒₒᵣ) [A.Δ₁] : Prop where
  verum : ∀ e, R (^⊤ : M) e
  neg : ∀ p, IsFormula ℒₒᵣ p → ∀ e, (R (neg ℒₒᵣ p) e ↔ ¬R p e)
  and : ∀ p q, IsFormula ℒₒᵣ p → IsFormula ℒₒᵣ q → ∀ e, (R (p ^⋏ q) e ↔ R p e ∧ R q e)
  or : ∀ p q, IsFormula ℒₒᵣ p → IsFormula ℒₒᵣ q → ∀ e, (R (p ^⋎ q) e ↔ R p e ∨ R q e)
  all : ∀ p, IsSemiformula ℒₒᵣ 1 p → ∀ e,
    (R (^∀ p) e ↔ ∀ a, R (free ℒₒᵣ p) (a ∷ e))
  exs : ∀ p t, IsSemiformula ℒₒᵣ 1 p → IsTerm ℒₒᵣ t → ∀ e,
    R (substs1 ℒₒᵣ t p) e → R (^∃ p) e
  shift : ∀ p, IsFormula ℒₒᵣ p → ∀ a e,
    (R (Bootstrapping.shift ℒₒᵣ p) (a ∷ e) ↔ R p e)
  shiftTail : ∀ p, IsFormula ℒₒᵣ p → ∀ e,
    (R (Bootstrapping.shift ℒₒᵣ p) e ↔ R p (sndIdx e))
  axiomTrue : ∀ p ∈ A.Δ₁Class, ∀ e, R p e

private theorem sequent_add_or {R : M → M → Prop} {p s e : M} :
    SeqSat R (insert p s) e ↔ R p e ∨ SeqSat R s e := by
  constructor
  · rintro ⟨q,hq,h⟩
    rcases mem_bitInsert_iff.mp hq with rfl | hq
    · exact .inl h
    · exact .inr ⟨q,hq,h⟩
  · rintro (hp | ⟨q,hq,h⟩)
    · exact ⟨p,mem_bitInsert_iff.mpr (.inl rfl),hp⟩
    · exact ⟨q, mem_bitInsert_iff.mpr (.inr hq),h⟩

/-- Every actual Foundation rule preserves the sequent reading.
The only induction premises are on strictly smaller internal derivation
codes. The theorem does not take derivation soundness as a hypothesis. -/
theorem readout_progress {R : M → M → Prop} (laws : RuleReadout R A)
    {d : M} (hd : Derivation A d)
    (ih : ∀ k < d, Derivation A k → ∀ e, SeqSat R (fstIdx k) e) :
    ∀ e, SeqSat R (fstIdx d) e := by
  obtain ⟨hs,h⟩ := Derivation.case hd
  rcases h with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,ht⟩ |
      ⟨s,p,q,dp,dq,rfl,hpq,hp,hq⟩ | ⟨s,p,q,dpq,rfl,hpq,hp⟩ |
      ⟨s,p,dp,rfl,hpa,hp⟩ | ⟨s,p,t,dp,rfl,hpa,ht,hp⟩ |
      ⟨s,d',rfl,hsub,hp⟩ | ⟨s,d',rfl,hshift,hp⟩ |
      ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ | ⟨s,p,rfl,hp,ha⟩)
  · simp only [fstIdx_axL] at hs ⊢
    intro e
    classical
    by_cases v : R p e
    · exact ⟨p,hp,v⟩
    · exact ⟨_,hn,(laws.neg p (hs p hp) e).mpr v⟩
  · simp only [fstIdx_verumIntro]
    exact fun e => ⟨_,ht,laws.verum e⟩
  · simp only [fstIdx_andIntro] at hs ⊢
    have hf : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
    have pl := ih dp (by simp) hp.2
    have pq := ih dq (by simp) hq.2
    rw [hp.1] at pl
    rw [hq.1] at pq
    intro e
    rcases sequent_add_or.mp (pl e) with hp | h
    · rcases sequent_add_or.mp (pq e) with hq | h
      · exact ⟨_,hpq,(laws.and p q hf.1 hf.2 e).mpr ⟨hp,hq⟩⟩
      · exact h
    · exact h
  · simp only [fstIdx_orIntro] at hs ⊢
    have hf : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
    have prem := ih dpq (by simp) hp.2
    rw [hp.1] at prem
    intro e
    rcases sequent_add_or.mp (prem e) with hp | h
    · exact ⟨_,hpq,(laws.or p q hf.1 hf.2 e).mpr (.inl hp)⟩
    · rcases sequent_add_or.mp h with hq | h
      · exact ⟨_,hpq,(laws.or p q hf.1 hf.2 e).mpr (.inr hq)⟩
      · exact h
  · simp only [fstIdx_allIntro] at hs ⊢
    have prem := ih dp (by simp) hp.2
    rw [hp.1] at prem
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hpa
    exact seqSat_allIntro (L := ℒₒᵣ) (fun e a => a ∷ e) hpa
      (fun e a q hq => laws.shift q (hs q hq) a e) (laws.all p hf) prem
  · simp only [fstIdx_exsIntro] at hs ⊢
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hpa
    have prem := ih dp (by simp) hp.2
    rw [hp.1] at prem
    intro e
    rcases sequent_add_or.mp (prem e) with hp | h
    · exact ⟨_,hpa,laws.exs p t hf ht e hp⟩
    · exact h
  · simp only [fstIdx_wkRule]
    intro e
    obtain ⟨p,hm,h⟩ := ih d' (by simp) hp e
    exact ⟨p,hsub hm,h⟩
  · simp only [fstIdx_shiftRule, hshift]
    intro e
    obtain ⟨p,hm,h⟩ := ih d' (by simp) hp (sndIdx e)
    have hf := (Derivation.case hp).1 p hm
    exact ⟨_,shift_mem_setShift hm,(laws.shiftTail p hf e).mpr h⟩
  · simp only [fstIdx_cutRule]
    have hf : IsFormula ℒₒᵣ p := by
      have hps := (Derivation.case h₁.2).1
      rw [h₁.1] at hps
      exact hps p (by simp)
    have prem₁ := ih d₁ (by simp) h₁.2
    have prem₂ := ih d₂ (by simp) h₂.2
    rw [h₁.1] at prem₁
    rw [h₂.1] at prem₂
    intro e
    rcases sequent_add_or.mp (prem₁ e) with yes | h
    · rcases sequent_add_or.mp (prem₂ e) with no | h
      · exact False.elim ((laws.neg p hf e).mp no yes)
      · exact h
    · exact h
  · simp only [fstIdx_axm]
    exact fun e => ⟨p,hp,laws.axiomTrue p ha e⟩

end TruthLib.FirstOrderReflection
