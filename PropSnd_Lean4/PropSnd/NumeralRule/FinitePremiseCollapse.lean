import PropSnd.NumeralRule.FinitePremiseConjunction
import PropSnd.NumeralRule.FinitePremiseLifting

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaCollapse : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def complementBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y K. y = 0”
  succ := .mkSigma “y ih j K. ∃ q, !znthDef q K j ∧ ∃ nq, !(negGraph ℒₒᵣ) nq q ∧ !insertDef y nq ih”

def complementConstruction : PR.Construction V complementBlueprint where
  zero _ := ∅
  succ v j ih := insert (neg ℒₒᵣ (znth (v 0) j)) ih
  zero_defined := .mk fun v => by simp [complementBlueprint,emptyset_def]
  succ_defined := .mk fun v => by simp [complementBlueprint]

def complementContext (K i : V) : V := complementConstruction.result ![K] i

@[simp] theorem complement_zero (K : V) : complementContext K 0 = ∅ := by
  simp [complementContext,complementConstruction]

@[simp] theorem complement_succ (K i : V) :
    complementContext K (i+1) = insert (neg ℒₒᵣ (znth K i)) (complementContext K i) := by
  simp [complementContext,complementConstruction]

def complementGraph : 𝚺₁.Semisentence 3 := complementBlueprint.resultDef |>.rew (Rew.subst ![#0,#2,#1])

instance complement_defined : 𝚺₁-Function₂ (complementContext : V → V → V) via complementGraph := .mk fun v => by
  simp [complementGraph,complementContext,complementConstruction.result_defined_iff,Matrix.constant_eq_singleton]

instance complement_definable : 𝚺₁-Function₂ (complementContext : V → V → V) :=
  complement_defined.to_definable

theorem mem_complement (K : V) (i : V) :
    ∀ x, x ∈ complementContext K i ↔ ∃ j < i, x=neg ℒₒᵣ (znth K j) := by
  induction i using paInd
  · arith_def
  case z =>
    intro x
    simp [not_lt_of_ge (zero_le (_ : V))]
  case step j ih =>
    intro x
    rw [complement_succ,mem_bitInsert_iff,ih]
    constructor
    · rintro (rfl|⟨k,hk,he⟩)
      · exact ⟨j,lt_add_one j,rfl⟩
      · exact ⟨k,hk.trans (lt_add_one j),he⟩
    · rintro ⟨k,hk,he⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hk) with hk|rfl
      · exact .inr ⟨k,hk,he⟩
      · exact .inl he

private theorem insert_union (p s Γ : V) : insert p (s ∪ Γ) = insert p s ∪ Γ := by
  apply mem_ext
  intro x; simp [or_assoc]

private theorem union_insert (p s Γ : V) : s ∪ insert p Γ = insert p s ∪ Γ := by
  apply mem_ext
  intro x; simp [or_assoc,or_left_comm]

private theorem PA_weaken {s r : V} (hf : IsFormulaSet ℒₒᵣ r)
    (hsub : s ⊆ r) (hd : (𝗣𝗔 : ArithmeticTheory).Derivable s) :
    (𝗣𝗔 : ArithmeticTheory).Derivable r := by
  obtain ⟨d,he,hd⟩ := hd
  refine ⟨wkRule r d,by simp,Theory.Derivation.mk ⟨by simp [hf],?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,he.symm ▸ hsub,hd⟩))))))

private theorem PA_or {p q s : V} (hf : IsFormulaSet ℒₒᵣ s)
    (hm : p ^⋎ q ∈ s) (hd : (𝗣𝗔 : ArithmeticTheory).Derivable (insert p (insert q s))) :
    (𝗣𝗔 : ArithmeticTheory).Derivable s := by
  obtain ⟨d,hd⟩ := hd
  refine ⟨orIntro s p q d,by simp,Theory.Derivation.mk ⟨by simp [hf],?_⟩⟩
  exact .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,hm,hd⟩)))

theorem collapse_context (K : V) (hw : ∀ i < lh K, IsFormula ℒₒᵣ (znth K i)) :
    ∀ i ≤ lh K, ∀ s, IsFormulaSet ℒₒᵣ s →
      (𝗣𝗔 : ArithmeticTheory).Derivable (s ∪ complementContext K i) →
      (𝗣𝗔 : ArithmeticTheory).Derivable (insert (neg ℒₒᵣ (conjunction K i)) s) := by
  intro i
  induction i using paInd
  · arith_def
  case z =>
    intro _ s hs hd
    rw [complement_zero] at hd
    have hsub : s ∪ (∅:V) ⊆ insert (neg ℒₒᵣ (conjunction K 0)) s := by
      intro x hx; simp at hx; simp [hx]
    have hs' : IsFormulaSet ℒₒᵣ (insert (neg ℒₒᵣ (conjunction K 0)) s) := by simp [hs]
    exact PA_weaken hs' hsub hd
  case step i ih =>
    intro hbound s hs hd
    have hl := lt_of_lt_of_le (lt_add_one i) hbound
    have hq := hw i hl
    have hc := conjunction_formula K hw i hl.le
    let p := neg ℒₒᵣ (znth K i)
    let q := neg ℒₒᵣ (conjunction K i)
    rw [complement_succ,union_insert] at hd
    have h' := ih hl.le (insert p s) (by simp [p,hq,hs]) hd
    rw [conjunction_succ,neg_and hq.isUFormula hc.isUFormula]
    let r := p ^⋎ q
    have hsf : IsFormulaSet ℒₒᵣ (insert r s) := by simp [r,p,q,hq,hc,hs]
    apply PA_or (p:=p) (q:=q) hsf (by simp [r])
    have hwk : IsFormulaSet ℒₒᵣ (insert p (insert q (insert r s))) := by
      simp [p,q,hq,hc,hsf]
    apply PA_weaken hwk _ h'
    intro x hx
    simp only [mem_bitInsert_iff] at hx ⊢
    tauto

/-- One direction of internal finite deduction, using both the explicit native
extension checker and the literal finite conjunction as antecedent.
The shift condition is the sequent-kernel closedness obligation on the listed
codes, not a deduction, proof-soundness, or consistency hypothesis. -/
theorem finite_deduction_forward {K w : V}
    (hw : IsFormula ℒₒᵣ w)
    (hK : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j))
    (hfix : ∀ j < lh K, shift ℒₒᵣ (neg ℒₒᵣ (znth K j)) = neg ℒₒᵣ (znth K j))
    (hd : Provable K w) : FromPremiseConjunction K w := by
  let Γ := complementContext K (lh K)
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (mem_complement K (lh K) x).mp hx
    simpa using hK j hj
  have hshift : setShift ℒₒᵣ Γ = Γ := by
    apply mem_ext
    intro x
    rw [mem_setShift_iff (L := ℒₒᵣ)]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (mem_complement K (lh K) p).mp hp
      rwa [hfix j hj]
    · intro hx
      obtain ⟨j,hj,rfl⟩ := (mem_complement K (lh K) x).mp hx
      exact ⟨_,hx,(hfix j hj).symm⟩
  have hneg (p : V) (hp : Listed K p) : neg ℒₒᵣ p ∈ Γ := by
    obtain ⟨_,j,hj,rfl⟩ := hp
    exact (mem_complement K (lh K) _).mpr ⟨j,hj,rfl⟩
  obtain ⟨d,he,hproof⟩ := hd
  have h := PA_context_lifting hΓ hshift hneg hproof
  rw [he] at h
  have hi := collapse_context K hK (lh K) le_rfl {w} (by simp [hw]) h
  change (𝗣𝗔 : ArithmeticTheory).Derivable {neg ℒₒᵣ (conjunction K (lh K)) ^⋎ w}
  let p := neg ℒₒᵣ (conjunction K (lh K))
  have hpf : IsFormula ℒₒᵣ p := by simpa [p] using conjunction_formula K hK (lh K) le_rfl
  have hsf : IsFormulaSet ℒₒᵣ ({p ^⋎ w} : V) := by simp [hw,hpf]
  apply PA_or (p := p) (q := w) hsf (by simp)
  apply PA_weaken (by simp [hpf,hw,hsf]) _ hi
  intro x hx
  simp at hx ⊢
  exact hx.elim Or.inl (fun h => Or.inr (.inl h))

end
end PropSnd.NumeralRule.FinitePAProof
