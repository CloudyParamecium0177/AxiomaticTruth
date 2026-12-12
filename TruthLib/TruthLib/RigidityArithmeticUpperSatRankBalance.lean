import TruthLib.RigidityArithmeticUpperSatNegLocal

/-! A Σ and a Π rank of the same actual compiler state differ by at
most one block, at arbitrary internal code and arity. This gives the
missing unchanged-cutoff restriction at the universal child's
actual positive code, not a larger cutoff. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def stateSigma (a : M) : M := sigmaRank (π₁ (π₁ a))
noncomputable def statePi (a : M) : M := piRank (π₁ (π₂ a))

def RankBalance (a : M) : Prop :=
  stateSigma a ≤ statePi a+1 ∧ statePi a ≤ stateSigma a+1

theorem sigJoin_rank_lower (d : Bool) {n a b : M} (ha : View n a) (hb : View n b)
    (hA : SigFirst a) (hB : SigFirst b) :
    sigmaRank (π₁ a) ≤ sigmaRank (π₁ (sigJoin d n a b)) ∧
      sigmaRank (π₁ b) ≤ sigmaRank (π₁ (sigJoin d n a b)) := by
  have hS := sigJoin_SigFirst d (n := n) hA hB
  unfold SigFirst at hA hB hS
  simp only [sigmaRank,hA,hB,hS,or_true,ite_true]
  simpa only [sigJoin,joinData,pi₁_pair] using merge_blocks_lower
    (Or.inl (rfl : (0:M)=0)) ha.1 hb.1 (Or.inr hA) (Or.inr hB)

theorem piJoin_rank_lower (d : Bool) {n a b : M} (ha : View n a) (hb : View n b)
    (hA : PiFirst a) (hB : PiFirst b) :
    piRank (π₁ a) ≤ piRank (π₁ (piJoin d n a b)) ∧
      piRank (π₁ b) ≤ piRank (π₁ (piJoin d n a b)) := by
  unfold piJoin
  rw [dual_piRank (sigJoin_view (!d) (dual_view ha) (dual_view hb)).1,
    ←dual_sigmaRank ha.1,←dual_sigmaRank hb.1]
  exact sigJoin_rank_lower (!d) (dual_view ha) (dual_view hb) (dual_SigFirst hA) (dual_SigFirst hB)

theorem joins_rank_balance (d : Bool) {n a b : M} (ha : StateView n a) (hb : StateView n b)
    (hA : RankBalance a) (hB : RankBalance b) : RankBalance (joins d n a b) := by
  have qS := sigJoin_rank_lower d ha.1 hb.1 ha.2.2.1 hb.2.2.1
  have qP := piJoin_rank_lower d ha.2.1 hb.2.1 ha.2.2.2 hb.2.2.2
  simp only [RankBalance,stateSigma,statePi,joins,pi₁_pair,pi₂_pair] at hA hB ⊢
  exact ⟨sigJoin_rank d ha.1 hb.1 ha.2.2.1 hb.2.2.1
      (hA.1.trans (add_le_add_left qP.1 1)) (hB.1.trans (add_le_add_left qP.2 1)),
    piJoin_rank d ha.2.1 hb.2.1 ha.2.2.2 hb.2.2.2
      (hA.2.trans (add_le_add_left qS.1 1)) (hB.2.trans (add_le_add_left qS.2 1))⟩

theorem bindPi_rank_eq (n a : M) : stateSigma (bindPi n a) = statePi (bindPi n a)+1 := by
  simp [stateSigma,statePi,bindPi,prepend,canon,canonData,joinData,tags_schedule_dummy,
    sigmaRank,piRank,blocks_adjoin]

theorem bindSig_rank_eq {n a : M} (h : StateView (n+1) a) :
    statePi (bindSig n a) = stateSigma (bindSig n a)+1 := by
  let s := prepend 0 (π₁ a)
  have hs := prepend_view h.1 (b := 0) (Or.inl rfl)
  simp only [stateSigma,statePi,bindSig,pi₁_pair,pi₂_pair]
  change piRank (π₁ (dual (canon n (dual s)))) = sigmaRank (π₁ s)+1
  rw [dual_piRank (canon_view (dual_view hs)).1]
  simp [s,prepend,canon,canonData,joinData,tags_schedule_dummy,dual,dualData,flip_adjoin,
    flipBit,sigmaRank,blocks_adjoin,flip_blocks _ h.1.1]
  by_cases hnil : (π₁ (π₁ a)) = 0
  · simp [hnil]
  · have hhead : (π₁ (π₁ a)).[0]=0 := h.2.2.1
    have hlen : 0 < len (π₁ (π₁ a)) := pos_iff_ne_zero.mpr
      (not_congr len_zero_iff_eq_nil |>.mpr hnil)
    have hflip : flip (π₁ (π₁ a)) ≠ 0 := by
      intro he
      have hl := flip_len (π₁ (π₁ a))
      rw [he] at hl
      simp only [len_nil] at hl
      exact hnil (len_zero_iff_eq_nil.mp hl.symm)
    simp [hnil,hhead,hflip,flip_nth hlen,flipBit]

theorem leaf_rank_balance (p : M) : RankBalance (leaf p) := by
  simp [RankBalance,stateSigma,statePi,leaf,sigmaRank,piRank]

theorem favorBounded_rank_balance (p r : M) (h : RankBalance r) : RankBalance (favorBounded p r) := by
  by_cases hb : IsBounded p <;> simp [favorBounded,hb,h,leaf_rank_balance]

instance nativePiRank_definable : 𝚺ᴬ₁-Function₁ (piRank : M → M) := by
  let F : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y v. ∃ h m, !nthDef h v 0 ∧ !blocksGraph m v ∧
    (((v = 0 ∨ h = 1) ∧ y = m) ∨ (v ≠ 0 ∧ h ≠ 1 ∧ y = m + 1))”
  refine (show 𝚺ᴬ₁-Function₁ (piRank : M → M) via F from .mk fun v => ?_).to_definable
  have he (m b : M) : blocksGraph.val.Eval ![m,b] Empty.elim ↔ m = blocks b := by
    exact blocks_graph_iff m b
  simp [F,piRank,he]
  by_cases h : v 1 = 0 ∨ (v 1).[0] = 1
  · simp_all; tauto
  · simp_all

theorem compile_rank_balance {n p : M} (hp : IsSemiformula ℒₒᵣ n p) : RankBalance (compile n p) := by
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ)
    (P := fun n p => RankBalance (compile n p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · unfold RankBalance stateSigma statePi
    definability
  · intro n k r v hr hv
    rw [compile_atom hr hv.isUTerm]
    exact leaf_rank_balance _
  · intro n k r v hr hv
    rw [compile_natom hr hv.isUTerm]
    exact leaf_rank_balance _
  · intro n; simpa using leaf_rank_balance (M := M) (^⊤)
  · intro n; simpa using leaf_rank_balance (M := M) (^⊥)
  · intro n p q hp hq ihp ihq
    rw [compile_and hp.isUFormula hq.isUFormula]
    exact favorBounded_rank_balance _ _ (joins_rank_balance true (compile_stateView hp) (compile_stateView hq) ihp ihq)
  · intro n p q hp hq ihp ihq
    rw [compile_or hp.isUFormula hq.isUFormula]
    exact favorBounded_rank_balance _ _ (joins_rank_balance false (compile_stateView hp) (compile_stateView hq) ihp ihq)
  · intro n p hp _
    rw [compile_all hp.isUFormula]
    apply favorBounded_rank_balance
    rw [RankBalance,bindPi_rank_eq]
    exact ⟨le_rfl,le_add_right (le_add_right le_rfl)⟩
  · intro n p hp _
    rw [compile_exs hp.isUFormula]
    apply favorBounded_rank_balance
    rw [RankBalance,bindSig_rank_eq (compile_stateView hp)]
    exact ⟨le_add_right (le_add_right le_rfl),le_rfl⟩

theorem sigmaPullback_from_pi_at_succ {a n p : M} (h : PiPullback a n p) : SigmaPullback (a+1) n p := by
  have hb := (compile_rank_balance h.1).1
  exact ⟨h.1,hb.trans (add_le_add_left h.2 1)⟩

theorem sigmaPullback_all_child {a n p : M} (h : SigmaPullback a n (^∀ p)) :
    SigmaPullback a (n+1) p := by
  have hp := IsSemiformula.all.mp h.1
  by_cases hb : IsBounded (^∀ p)
  · exact sigmaPullback_bounded hp (boundedSat_native_all (e := (0:M)) hb hp.isUFormula).1
  rcases zero_or_succ a with rfl | ⟨b,rfl⟩
  · exact (nonbounded_all_not_at_zero hb h).elim
  · exact sigmaPullback_from_pi_at_succ (sigmaPullback_all_child_pi hb h)

end TruthLib.RigidityArithmeticUpper.SatBlock
