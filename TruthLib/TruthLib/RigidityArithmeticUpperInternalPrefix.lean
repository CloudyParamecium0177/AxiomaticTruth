import TruthLib.RigidityArithmeticUpperSigmaStarSeed
import AlphaCentauri.Bootstrapping.Proof.FvSubst

/-! Internally coded prenex prefixes. Each bit represents one binder;
rank counts blocks, not binders. Arbitrarily long homogeneous blocks
therefore retain rank one. This is the prenex target grammar, not a
proof of general normalizer totality. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def wrapBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y p. y = p”
  adjoin := .mkSigma “y b s ih p. (b = 0 ∧ !qqExsDef y ih) ∨ (b ≠ 0 ∧ !qqAllDef y ih)”

private noncomputable def wrapConstruction : VecRec.Construction M wrapBlueprint where
  nil w := w 0
  adjoin _ b _ ih := if b = 0 then ^∃ ih else ^∀ ih
  nil_defined := .mk fun v => by simp [wrapBlueprint]
  adjoin_defined := .mk fun v => by
    simp [wrapBlueprint]; by_cases v 1 = 0 <;> simp_all

noncomputable def wrap (v p : M) : M := wrapConstruction.result ![p] v

def wrapGraph : 𝚺ᴬ₁.Semisentence 3 := wrapBlueprint.resultDef

instance wrap.definable : 𝚺ᴬ₁-Function₂ (wrap : M → M → M) := by
  let h : 𝚺ᴬ₁-Function₂ (wrap : M → M → M) via wrapGraph :=
    .mk fun v => by simpa [wrap,wrapGraph,Matrix.constant_eq_singleton] using (wrapConstruction (M := M)).eval_resultDef v
  exact h.to_definable

@[simp] theorem wrap_nil (p : M) : wrap 0 p = p := by simp [wrap,wrapConstruction]

@[simp] theorem wrap_adjoin (b v p : M) :
    wrap (b ∷ v) p = if b = 0 then ^∃ (wrap v p) else ^∀ (wrap v p) := by
  simp [wrap,wrapConstruction]

theorem wrap_semiformula (v p n : M) :
    IsSemiformula ℒₒᵣ n (wrap v p) ↔ IsSemiformula ℒₒᵣ (n + len v) p := by
  suffices ∀ v n : M, IsSemiformula ℒₒᵣ n (wrap v p) ↔
      IsSemiformula ℒₒᵣ (n + len v) p from this v n
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih n
    have hn : n + len (b ∷ v) = (n + 1) + len v := by simp; ac_rfl
    rw [hn]
    by_cases hb : b = 0 <;> simp [hb,ih]

theorem wrap_old_shift (v p n : M) (hp : IsSemiformula ℒₒᵣ (n + len v) p) :
    shift ℒₒᵣ (wrap v p) = wrap v (shift ℒₒᵣ p) := by
  suffices ∀ v n : M, IsSemiformula ℒₒᵣ (n + len v) p →
      shift ℒₒᵣ (wrap v p) = wrap v (shift ℒₒᵣ p) from this v n hp
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih n h
    have hn : n + len (b ∷ v) = (n + 1) + len v := by simp; ac_rfl
    rw [hn] at h
    have hw := (wrap_semiformula v p (n+1)).mpr h
    by_cases hb : b = 0 <;> simp [hb,hw.isUFormula,ih (n+1) h]

def Bits (v : M) : Prop := ∀ i < len v, v.[i] = 0 ∨ v.[i] = 1

instance Bits.definable : 𝚫ᴬ₁-Predicate (Bits : M → Prop) := by
  unfold Bits
  definability

@[simp] theorem bits_nil : Bits (0:M) := by simp [Bits]

@[simp] theorem bits_adjoin (b v : M) :
    Bits (b ∷ v) ↔ (b = 0 ∨ b = 1) ∧ Bits v := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), fun i hi => by simpa using h (i+1) (by simpa using hi)⟩
  · rintro ⟨h,hv⟩ i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simpa
    · simpa using hv i (by simpa using hi)

private def blocksBlueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “y. y = 0”
  adjoin := .mkSigma “y b s ih. ∃ h, !nthDef h s 0 ∧
    (((s = 0 ∨ b ≠ h) ∧ y = ih + 1) ∨ (s ≠ 0 ∧ b = h ∧ y = ih))”

private noncomputable def blocksConstruction : VecRec.Construction M blocksBlueprint where
  nil _ := 0
  adjoin _ b s ih := if s = 0 ∨ b ≠ s.[0] then ih+1 else ih
  nil_defined := .mk fun v => by simp [blocksBlueprint]
  adjoin_defined := .mk fun v => by
    simp [blocksBlueprint]
    by_cases h : v 2 = 0 ∨ v 1 ≠ (v 2).[0]
    · simp_all; tauto
    · simp_all

noncomputable def blocks (v : M) : M := blocksConstruction.result ![] v

def blocksGraph : 𝚺ᴬ₁.Semisentence 2 := blocksBlueprint.resultDef

instance blocks.definable : 𝚺ᴬ₁-Function₁ (blocks : M → M) := by
  exact (show 𝚺ᴬ₁-Function₁ (blocks : M → M) via blocksGraph from blocksConstruction.result_defined).to_definable

theorem blocks_graph_iff (b v : M) : blocksGraph.val.Eval ![b,v] Empty.elim ↔ b = blocks v :=
  (blocksConstruction (M := M)).eval_resultDef ![b,v]

@[simp] theorem blocks_nil : blocks (0:M) = 0 := by simp [blocks,blocksConstruction]

@[simp] theorem blocks_adjoin (b v : M) :
    blocks (b ∷ v) = if v = 0 ∨ b ≠ v.[0] then blocks v + 1 else blocks v := by
  simp [blocks,blocksConstruction]

/-- A leading universal block requires one dummy existential when
expressed at a Σ level. -/
noncomputable def sigmaRank (v : M) : M :=
  if v = 0 ∨ v.[0] = 0 then blocks v else blocks v + 1

instance sigmaRank.definable : 𝚺ᴬ₁-Function₁ (sigmaRank : M → M) := by
  let F : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y v. ∃ h m, !nthDef h v 0 ∧ !blocksGraph m v ∧
    (((v = 0 ∨ h = 0) ∧ y = m) ∨ (v ≠ 0 ∧ h ≠ 0 ∧ y = m + 1))”
  refine (show 𝚺ᴬ₁-Function₁ (sigmaRank : M → M) via F from .mk fun v => ?_).to_definable
  have he (m b : M) : blocksGraph.val.Eval ![m,b] Empty.elim ↔ m = blocks b := by
    exact (blocksConstruction (M := M)).eval_resultDef ![m,b]
  simp [F,sigmaRank,he]
  by_cases h : v 1 = 0 ∨ (v 1).[0] = 0
  · simp_all; tauto
  · simp_all

/-- Native prenex target of Σ-rank at most the internal cutoff. -/
def PrenexBelow (c n p : M) : Prop :=
  ∃ v θ, Bits v ∧ IsBounded θ ∧ IsSemiformula ℒₒᵣ (n + len v) θ ∧
    wrap v θ = p ∧ sigmaRank v ≤ c

instance PrenexBelow.definable : 𝚺ᴬ₁-Relation₃ (PrenexBelow : M → M → M → Prop) := by
  unfold PrenexBelow
  definability

theorem oldCutPredecessors_internal_target (b c : M) (hc : 2 ≤ c) :
    PrenexBelow c 0 (CutLanguage.oldCutPredecessors b).val := by
  have h := SigmaStarSeed.oldCutPredecessors_prenex b
  have he : IsSemiformula ℒₒᵣ 1 (SigmaStarSeed.predecessorMatrix b) := by
    simp [SigmaStarSeed.predecessorMatrix,qqNLT,SigmaStarSeed.predecessorDisj_wellFormed]
  refine ⟨?[1],_,by simp,SigmaStarSeed.predecessorMatrix_bounded b,by simpa using he,?_,?_⟩
  · rw [h]
    simp
  · simpa [sigmaRank,one_add_one_eq_two] using hc

theorem wrap_repeat_universal (k p : M) : wrap (repeatVec 1 k) p = qqAlls p k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

theorem blocks_repeat_succ (b k : M) : blocks (repeatVec b (k+1)) = 1 := by
  suffices ∀ i : M, i ≠ 0 → blocks (repeatVec b i) = 1 from this (k+1) (by simp)
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro i ih _
    by_cases h : i = 0
    · subst i
      rw [repeatVec_succ b (0:M)]
      simp
    · have hi : (0:M) < i := lt_of_le_of_ne (Arithmetic.zero_le (x := i)) (Ne.symm h)
      have hn : repeatVec b i ≠ 0 := by
        intro he
        have hl := congrArg len he
        simp at hl
        exact h hl
      have hh := nth_repeatVec b i hi
      rw [repeatVec_succ b i,blocks_adjoin,
        ite_eq_right (by rw [hh]; exact not_or_intro hn (not_not_intro rfl)),ih h]

theorem universal_block_sigmaRank (k : M) :
    sigmaRank (repeatVec 1 (k+1)) = 2 := by
  have hpos : (0:M) < k+1 := (Arithmetic.zero_le (x := k)).trans_lt (lt_add_one k)
  have hn : repeatVec 1 (k+1) ≠ 0 := by
    intro h
    have hlen := congrArg len h
    simp at hlen
  have hh := nth_repeatVec (1:M) (k+1) hpos
  unfold sigmaRank
  rw [ite_eq_right (by rw [hh]; exact not_or_intro hn Arithmetic.one_ne_zero),
    blocks_repeat_succ,one_add_one_eq_two]

theorem universal_block_below (k c n p : M) (hc : 2 ≤ c)
    (hp : IsBounded p) (ht : IsSemiformula ℒₒᵣ (n+(k+1)) p) :
    PrenexBelow c n (qqAlls p (k+1)) := by
  refine ⟨repeatVec 1 (k+1),p,?_,hp,by simpa using ht,wrap_repeat_universal _ _,?_⟩
  · intro i hi
    exact Or.inr (nth_repeatVec 1 (k+1) (by simpa using hi))
  · rwa [universal_block_sigmaRank]

/-- Literal concatenation is not a same-level merge even at level two. -/
theorem concatenation_raises_rank :
    let r := sigmaRank (?[0,1] : M)
    r = 2 ∧ sigmaRank (?[0,1,0,1] : M) = r + 1 + 1 := by
  simp [sigmaRank,one_add_one_eq_two]

/-- A same-cutoff parent for a sentence already in the prenex target.
Prepending an existential does not consume another Σ block, except
for an initially empty prefix. -/
theorem prepend_exists_sigmaRank_le (v c : M)
    (hc : 1 ≤ c) (hv : sigmaRank v ≤ c) : sigmaRank (0 ∷ v) ≤ c := by
  by_cases hv0 : v = 0
  · simpa [hv0,sigmaRank] using hc
  · by_cases hhead : v.[0] = 0
    · simpa [sigmaRank,hv0,hhead] using hv
    · simpa [sigmaRank,hv0,hhead,Ne.symm hhead] using hv

theorem prenexBelow_exists_closed {c p : M} (hc : 1 ≤ c) (hp : PrenexBelow c 0 p) :
    PrenexBelow c 0 (^∃ p) := by
  rcases hp with ⟨v,θ,hv,hd,ht,rfl,hr⟩
  refine ⟨0 ∷ v,θ,by simp [hv],hd,?_,by simp,prepend_exists_sigmaRank_le v c hc hr⟩
  apply ht.weaken
  simp

theorem oldCutPredecessors_proper_subformula_target (b c : M) (hc : 2 ≤ c) :
    ∃ p, PrenexBelow c 0 p ∧ p = ^∃ (CutLanguage.oldCutPredecessors b).val ∧
      (CutLanguage.oldCutPredecessors b).val < p := by
  refine ⟨_,prenexBelow_exists_closed ?_ (oldCutPredecessors_internal_target b c hc),rfl,by simp⟩
  exact (lt_add_one (1:M)).le.trans (by simpa [one_add_one_eq_two] using hc)


theorem wrapGraph_iff (y v p : M) : wrapGraph.val.Eval ![y,v,p] Empty.elim ↔ y = wrap v p := by
  simpa [wrap,wrapGraph,Matrix.constant_eq_singleton] using (wrapConstruction (M := M)).eval_resultDef ![y,v,p]

end TruthLib.RigidityArithmeticUpper.InternalPrefix
