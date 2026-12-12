import PropSnd.NumeralRule.FinitePremiseConjunction
import PropSnd.NumeralRule.FinitePAMonotone

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def SequentProof (K d s : V) : Prop := fstIdx d = s ∧ Derivation K d

theorem proof_listed {K p : V} (hs : IsFormula ℒₒᵣ p) (hp : Listed K p) :
    Proof K (axm ({p}:V) p) p := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hs],?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,by simp,.inr hp⟩))))))))

private theorem proof_verum (K : V) : Proof K (verumIntro ({^⊤}:V)) ^⊤ := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp,?_⟩⟩
  exact .inr (.inl ⟨_,rfl,by simp⟩)

private theorem seq_weaken {K d s q : V} (hf : IsFormulaSet ℒₒᵣ q) (hsub : s ⊆ q) (hd : SequentProof K d s) :
    SequentProof K (wkRule q d) q := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hf],?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,hd.1.symm ▸ hsub,hd.2⟩))))))

private theorem seq_and {K l r p q s : V} (hf : IsFormulaSet ℒₒᵣ s) (hm : p ^⋏ q ∈ s)
    (hl : SequentProof K l (insert p s)) (hr : SequentProof K r (insert q s)) :
    SequentProof K (andIntro s p q l r) s := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hf],?_⟩⟩
  exact .inr (.inr (.inl ⟨_,_,_,_,_,rfl,hm,hl,hr⟩))

/-- Literal ordinary proof code for conjoining two existing conclusions. -/
def conjProofCode (p q l r : V) : V :=
  let s : V := {p ^⋏ q}
  andIntro s p q (wkRule (insert p s) l) (wkRule (insert q s) r)

theorem conjProofCode_ok {K l r p q : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hl : Proof K l p) (hr : Proof K r q) : Proof K (conjProofCode p q l r) (p ^⋏ q) := by
  apply seq_and (by simp [hp,hq]) (by simp)
  · exact seq_weaken (by simp [hp,hq]) (by intro x hx; simp at hx; simp [hx]) hl
  · exact seq_weaken (by simp [hp,hq]) (by intro x hx; simp at hx; simp [hx]) hr

private theorem seq_EM {K p s : V} (hf : IsFormulaSet ℒₒᵣ s) (hp : p ∈ s) (hn : neg ℒₒᵣ p ∈ s) :
    SequentProof K (axL s p) s := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hf],?_⟩⟩
  exact .inl ⟨_,_,rfl,hp,hn⟩

private theorem seq_cut {K l r p s : V} (hf : IsFormulaSet ℒₒᵣ s)
    (hl : SequentProof K l (insert p s)) (hr : SequentProof K r (insert (neg ℒₒᵣ p) s)) :
    SequentProof K (cutRule s p l r) s := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [hf],?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,hl,hr⟩))))))))

/-- Literal ordinary modus ponens proof; every node is an actual native
proof constructor. -/
def mpProofCode (p q major minor : V) : V :=
  let c := neg ℒₒᵣ p ^⋎ q
  let s : V := {q}
  let r := insert (neg ℒₒᵣ c) s
  cutRule s c (wkRule (insert c s) major)
    (andIntro r p (neg ℒₒᵣ q) (wkRule (insert p r) minor) (axL (insert (neg ℒₒᵣ q) r) q))

theorem mpProofCode_ok {K p q major minor : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hm : Proof K major (neg ℒₒᵣ p ^⋎ q)) (hn : Proof K minor p) :
    Proof K (mpProofCode p q major minor) q := by
  unfold mpProofCode
  apply seq_cut (by simp [hq])
  · exact seq_weaken (by simp [hp,hq]) (by intro x hx; simp at hx; simp [hx]) hm
  · have hnp : IsFormula ℒₒᵣ (neg ℒₒᵣ p) := by simpa using hp
    have eq : neg ℒₒᵣ (neg ℒₒᵣ p ^⋎ q) = p ^⋏ neg ℒₒᵣ q := by
      rw [neg_or hnp.isUFormula hq.isUFormula,hp.isUFormula.neg_neg]
    apply seq_and (by simp [hp,hq]) (by simp [eq])
    · exact seq_weaken (by simp [hp,hq]) (by intro x hx; simp at hx; simp [hx]) hn
    · exact seq_EM (by simp [hp,hq]) (by simp) (by simp)

private def provabilitySigma : 𝚺₁.Semisentence 2 := .mkSigma
  “k w. ∃ d, ∃ s, !insertDef s w 0 ∧ !blueprint.fixpointDef d k ∧ !fstIdxDef s d”

theorem derives_conjunction (K : V) (hs : Seq K) (hf : ∀ i < lh K, IsFormula ℒₒᵣ (znth K i)) :
    ∀ i ≤ lh K, Provable K (conjunction K i) := by
  intro i
  induction i using paInd
  · haveI hD : 𝚺₁.DefinableRel (Provable : V → V → Prop) :=
      ⟨provabilitySigma.rew (Rew.embSubsts ![#0,#1]),fun v => by
        have hv : (fun i : Fin 2 => FirstOrder.Semiterm.val (standardModel V) v id
              (![ (#0 : FirstOrder.Semiterm ℒₒᵣ V 2), #1] i)) = v := by
          funext i
          match i with | ⟨0,_⟩ | ⟨1,_⟩ => rfl
        simp only [HierarchySymbol.Semiformula.val_rew, FirstOrder.Semiformula.eval_embSubsts,hv]
        exact provabilityFormula_exact v⟩
    arith_def
  case z =>
    intro _
    rw [conjunction_zero]
    exact ⟨_,proof_verum K⟩
  case step i ih =>
    intro hl
    have hlt := lt_of_lt_of_le (lt_add_one i) hl
    obtain ⟨d,hd⟩ := ih hlt.le
    rw [conjunction_succ]
    exact ⟨_,conjProofCode_ok (hf i hlt) (conjunction_formula K hf i hlt.le)
      (proof_listed (hf i hlt) ⟨hs,i,hlt,rfl⟩) hd⟩

theorem finite_deduction_reverse {K w : V} (hs : Seq K) (hw : IsFormula ℒₒᵣ w)
    (hK : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j))
    (hd : FromPremiseConjunction K w) : Provable K w := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨e,he⟩ := derives_conjunction K hs hK _ le_rfl
  exact ⟨_,mpProofCode_ok (conjunction_formula K hK _ le_rfl) hw (native_PA_proof_in_extension hd) he⟩

end
end PropSnd.NumeralRule.FinitePAProof
