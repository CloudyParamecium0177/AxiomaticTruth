import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Basic

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open scoped LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- Existential sequent semantics on Foundation's internally coded sets.
This does not assume soundness of an internal disjunction truth function. -/
def SeqSat (R : V → V → Prop) (s e : V) : Prop :=
  ∃ q ∈ s, R q e

theorem seqSat_setShift {R : V → V → Prop} {s e e' : V}
    (he : ∀ p ∈ s, R (Bootstrapping.shift L p) e' ↔ R p e) :
    SeqSat R (setShift L s) e' ↔ SeqSat R s e := by
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨p, hp, rfl⟩ := mem_setShift_iff.mp hq
    exact ⟨p, hp, (he p hp).mp hr⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, shift_mem_setShift hp, (he p hp).mpr h⟩

/-- Semantic soundness of Foundation's actual eigenvariable sequent transition.
The hypotheses are formula-local compositional laws, not derivation soundness.
An inductive reading satisfying these laws must still be constructed from CT₀. -/
theorem seqSat_allIntro {R : V → V → Prop} (upd : V → V → V)
    {s p : V} (hp : (^∀ p : V) ∈ s)
    (shiftLaw : ∀ e a q, q ∈ s → (R (Bootstrapping.shift L q) (upd e a) ↔ R q e))
    (allLaw : ∀ e, R (^∀ p) e ↔ ∀ a, R (free L p) (upd e a))
    (prem : ∀ e, SeqSat R (insert (free L p) (setShift L s)) e) :
    ∀ e, SeqSat R s e := by
  intro e
  classical
  by_cases hs : SeqSat R s e
  · exact hs
  refine ⟨_, hp, (allLaw e).mpr ?_⟩
  intro a
  obtain ⟨q, hq, hr⟩ := prem (upd e a)
  have hCases : q = free L p ∨ q ∈ setShift L s := by simpa using hq
  rcases hCases with hq | hq
  · rwa [hq] at hr
  · exact False.elim (hs ((seqSat_setShift (L := L) (R := R) (s := s) (e := e) (e' := upd e a) (by intro p hp; exact shiftLaw e a p hp)).mp ⟨q,hq,hr⟩))

variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

/-- Formula-local laws needed for the single-node soundness proof. The
existential law is stated only for the actual term instance at that rule. -/
structure LogicalReadout (R : M → M → Prop) : Prop where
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

/-- A theory contributes only its axiom case. The checker-independent logical
fields apply also to an extension by a nonstandard parameter list. -/
structure RuleReadout (R : M → M → Prop) (A : Theory ℒₒᵣ) [A.Δ₁] : Prop
    extends LogicalReadout R where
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

/-- A single unfolding of the actual ten sequent rules with an arbitrary
axiom test X and child-acceptance predicate D. No new coding or fixed point:
both concrete checkers below reduce to this proposition by definition.
No definability of X or D is needed for the single-step argument. -/
def RuleStep (X D : M → Prop) (d : M) : Prop :=
  IsFormulaSet ℒₒᵣ (fstIdx d) ∧
  ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg ℒₒᵣ p ∈ s) ∨
    (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
    (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧ (fstIdx dp = insert p s ∧ D dp) ∧ (fstIdx dq = insert q s ∧ D dq)) ∨
    (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧ fstIdx dpq = insert p (insert q s) ∧ D dpq) ∨
    (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧ fstIdx dp = insert (free ℒₒᵣ p) (setShift ℒₒᵣ s) ∧ D dp) ∨
    (∃ s p t dp, d = exIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm ℒₒᵣ t ∧ fstIdx dp = insert (substs1 ℒₒᵣ t p) s ∧ D dp) ∨
    (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ D d') ∨
    (∃ s d', d = shiftRule s d' ∧ s = setShift ℒₒᵣ (fstIdx d') ∧ D d') ∨
    (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧ (fstIdx d₁ = insert p s ∧ D d₁) ∧ (fstIdx d₂ = insert (neg ℒₒᵣ p) s ∧ D d₂)) ∨
    (∃ s p, d = axm s p ∧ p ∈ s ∧ X p) )

theorem foundation_step {d : M} (hd : A.Derivation d) :
    RuleStep (fun p => p ∈ A.Δ₁Class) A.Derivation d :=
  hd.case

/-- Only the forward unfolding of the checker is needed. The legality of a
cut formula and of a shifted child is read from that same unfolding. An
axiom is queried only if it actually occurs in a legal sequent. -/
theorem readout_progress_of_step {R : M → M → Prop} {X D : M → Prop}
    (laws : LogicalReadout R)
    (leaf : ∀ p, IsFormula ℒₒᵣ p → X p → ∀ e, R p e)
    (step : ∀ {i}, D i → RuleStep X D i)
    {d : M} (hd : D d)
    (ih : ∀ j < d, D j → ∀ e, SeqSat R (fstIdx j) e) :
    ∀ e, SeqSat R (fstIdx d) e := by
  obtain ⟨hs,h⟩ := step hd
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
  · simp only [fstIdx_exIntro] at hs ⊢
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
    have hf := (step hp).1 p hm
    exact ⟨_,shift_mem_setShift hm,(laws.shiftTail p hf e).mpr h⟩
  · simp only [fstIdx_cutRule]
    have hf : IsFormula ℒₒᵣ p := by
      have hps := (step h₁.2).1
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
  · simp only [fstIdx_axm] at hs ⊢
    exact fun e => ⟨p,hp,leaf p (hs p hp) ha e⟩

/-- Original rule lemma, still for any Δ₁ theory over IΣ₁. -/
theorem readout_progress {R : M → M → Prop} (laws : RuleReadout R A)
    {d : M} (hd : A.Derivation d)
    (ih : ∀ k < d, A.Derivation k → ∀ e, SeqSat R (fstIdx k) e) :
    ∀ e, SeqSat R (fstIdx d) e :=
  readout_progress_of_step laws.toLogicalReadout (X := fun p => p ∈ A.Δ₁Class)
    (fun p _ => laws.axiomTrue p) (fun h => foundation_step h) hd ih

end PropSnd.Reflection.OldKernel
