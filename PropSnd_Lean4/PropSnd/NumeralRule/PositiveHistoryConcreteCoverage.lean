import PropSnd.NumeralRule.PositiveHistoryBoxHorizon
import PropSnd.NumeralRule.PositiveHistoryCoverageBound
import PropSnd.NumeralRule.PositiveHistoryDescentBoxes
import PropSnd.NumeralRule.PositiveHistoryDescentTruth
import PropSnd.NumeralRule.PositiveHistoryBadRankStartMajorant
import PropSnd.NumeralRule.PositiveHistoryEtaSeed
import PropSnd.NumeralRule.PositiveHistoryInternalRankChoice

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private vectorPrefix_nth from PropSnd.NumeralRule.PositiveHistoryVectorParity
set_option maxHeartbeats 800000

noncomputable def descentMajorantPrograms : List Program :=
  [badStartBoxP,descentFirstBoxP,descentNextBoxP,descentBadCodeBoxP]

noncomputable def descentMajorant : Semisentence ℒₒᵣ 4 := boxedMajorant descentMajorantPrograms

theorem descentMajorant_single : HistoryMajorantSingle (V:=V) descentMajorant :=
  boxedMajorant_single _

theorem descentMajorant_total (b g s : V) :
    ∃ a, Semiformula.Evalbm V ![b,g,a,s] descentMajorant := boxedMajorant_total _ b g s

/-- With first source failure at h=R+4 and the exact initial even-seed
consistency at h−1, no actual computation can reach the h−2-th row.
Then the checked finite-choice budget produces a genuine terminal
table covering any requested s≥p. -/
theorem boxed_history_coverage_from_initial {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB)
    (p z R s : V) (ps : p ≤ s) (cap : R+3 ≤ p)
    (pref : U (signedPrefix p z))
    (source : U (Internal.atCode vectorNamedProvability (R+3+1) (vectorPrefixTheory p z)
      (Code.neg (Code.eqn 0 0))))
    (initial : ¬ U (Internal.atCode vectorNamedProvability (R+3) (historySeed p z)
      (Code.neg (Code.eqn 0 0)))) :
    Nonempty (CoveredHistory U descentMajorant s p (Code.neg (Code.eqn 0 0))
      (historySeed p z) (historySeedBound p z)) := by
  let K := vectorPrefixTheory p z
  let w : V := Code.neg (Code.eqn 0 0)
  let d := descentMajorantPrograms
  let A := descentMajorant
  let k := historySeed p z
  let b := historySeedBound p z
  let q := historyState p w k b 0
  let start := badStart K (R+3) w
  have hw : Sent w := sentNeg _ sentZeroEq
  have nw : ¬ U w := fun h => (cl.neg _ sentZeroEq).mp h cl.atomTrue
  have base : ∀ i < len K, Sent (nth K i) ∧ U (nth K i) := by
    intro i hi
    rw [vectorPrefix_nth p z i hi]
    exact ⟨signedPrefix_sent z p,pref⟩
  have legal : ∀ i < len k, Sent (nth k i) := by
    change ∀ i < len (historySeed p z), Sent (nth (historySeed p z) i)
    rw [historySeed_vector_exact]
    exact vectorInitialTheory_sent p z
  have choice : InternalChoiceLift U := by
    intro k b w a hw hk hp
    exact historySuccess_of_internalOmega cl θ a k b w hk hw hp
  have pr : U (Code.neg (Internal.atCode vectorNamedProvability (R+3) k w)) :=
    (cl.neg _ (Internal.sent_atCode _ _ _ _)).mpr initial
  apply history_coverage_from_rank_bound cl θ ind choice A s p w k b (R+3) ps hw legal cap pr
    (fun b g => descentMajorant_total b g s)
  intro h walk
  have first : stateB (nth h 0) = b := by rw [walk.2.1]; simp [stateB,historyState]
  have pb : p ≤ b := by
    change p ≤ historySeedBound p z
    rw [historySeedBound_exact]
    exact (le_max_left _ _).trans le_add_self
  have zb : z ≤ b := by
    change z ≤ historySeedBound p z
    rw [historySeedBound_exact]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans le_add_self
  have rank0 : R+3 ≤ stateB (nth h 0) := by rw [first]; exact cap.trans pb
  suffices short : len h ≤ R+2 from short.trans
    (add_le_add_left (by exact_mod_cast (by decide : (2:ℕ)≤3)) R)
  apply le_of_not_gt
  intro reach
  let W := max p (max z (stateB (nth h (R+2))))
  let C := (boxedMajorantP d).eval ⟪W,W⟫
  have Wrows (j : V) (hj : j ≤ R+2) : stateB (nth h j) ≤ W :=
    (historyWalk_bound_mono A s q h j walk (R+2) reach hj).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have Cbound (i : V) (hi : i ≤ R+3) (u : V) (hu : u ≤ W) (m : V) (hm : m ≤ W) :
      badRankCode K i u m ≤ C := by
    have h0 : p ≤ W := le_max_left _ _
    have h1 : z ≤ W := (le_max_left _ _).trans (le_max_right _ _)
    exact descentBadCodeBox_dominated d (by simp [d,descentMajorantPrograms]) p z i u m W W
      (h0.trans (le_max_left _ _)) (h1.trans (le_max_left _ _))
      ((hi.trans (cap.trans h0)).trans (le_max_left _ _))
      (hu.trans (le_max_left _ _)) (hm.trans (le_max_left _ _))
  refine historyWalk_no_exhausted_box_descent ct cl ind A descentMatrixP descentPayloadP firstDescentPayloadP
    s q h R K start W C walk base Wrows Cbound ?_ (badStart_sentence _ _ _)
    (badStart_from_positive cl _ _ _ hw nw source) rank0 ?_ ?_ ?_ ?_ reach
  · intro g a hA
    have eq : a = (boxedMajorantP d).eval ⟪stateB (nth h 0),g⟫ :=
      (boxedMajorant_read d _ _ _ _).mp hA
    rw [eq]
    have pB : p ≤ max (stateB (nth h 0)) g := (first.symm ▸ pb).trans (le_max_left _ _)
    have zB : z ≤ max (stateB (nth h 0)) g := (first.symm ▸ zb).trans (le_max_left _ _)
    exact badStartBoxP_dominated d (by simp [d,descentMajorantPrograms]) p z (R+3) _ g pB zB (cap.trans pB)
  · intro u hU
    rw [firstDescentPayloadP_exact,pi₁_pair,pi₂_pair]
    exact (badStart_instance cl _ _ _ _ hw nw).mp hU
  · intro B g a u hB hu ha
    have pB : p ≤ max B g := (pb.trans ((first ▸ hB))).trans (le_max_left _ _)
    have zB : z ≤ max B g := (zb.trans ((first ▸ hB))).trans (le_max_left _ _)
    have eq : a = (boxedMajorantP d).eval ⟪B,g⟫ := (boxedMajorant_read d _ _ _ _).mp ha
    rw [eq,firstDescentPayloadP_exact,pi₁_pair,pi₂_pair,requestMatrix,descentMatrixP_exact]
    have hs := descentFirstBox_dominated d (by simp [d,descentMajorantPrograms]) p z (R+3) u B g
      pB zB (cap.trans pB) (hu.trans (le_max_right _ _))
    have E : (R+3)-1 = R+2 := by
      have hnum : (3:V) = 2+1 := by exact_mod_cast (by decide : (3:ℕ)=2+1)
      rw [hnum, ←add_assoc, add_tsub_cancel_right]
    simpa only [E] using hs
  · intro i x m bad
    rw [requestMatrix,descentMatrixP_exact]
    have h := descentRequest_true ct cl θ K i x m base bad
    refine ⟨h.1,h.2,?_⟩
    intro u hu
    rw [descentPayloadP_exact]
    dsimp only
    rw [pi₁_pair,pi₂_pair]
    exact descentRequest_numeral_payload cl θ K i x m u bad hu
  · intro B g a i x m u hB hi hx hm hu ha
    have pB : p ≤ max B g := (pb.trans ((first ▸ hB))).trans (le_max_left _ _)
    have zB : z ≤ max B g := (zb.trans ((first ▸ hB))).trans (le_max_left _ _)
    have eq : a = (boxedMajorantP d).eval ⟪B,g⟫ := (boxedMajorant_read d _ _ _ _).mp ha
    rw [eq,descentPayloadP_exact]
    dsimp only
    rw [pi₁_pair,pi₂_pair,requestMatrix,descentMatrixP_exact]
    exact descentNextBox_dominated d (by simp [d,descentMajorantPrograms]) p z i x m u B g pB zB
      (hi.trans (le_max_left _ _)) (hx.trans (le_max_left _ _)) (hm.trans (le_max_left _ _))
      (hu.trans (le_max_right _ _))

end PropSnd.NumeralRule.PositiveHistory
