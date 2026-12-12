import TruthLib.EAPaperTransferRoot
import TruthLib.EAPaperRawCT
import TruthLib.EAPaperInstanceClosure

namespace TruthLib.EAPaperTransferGuarded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EASatisfactionTransfer TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EAPaperTransferNodes
open TruthLib.EAPaperTransferReadout TruthLib.EAPaperTransferRoot TruthLib.EAPaperLeafChildGraph
open TruthLib.EAPaperInstanceGraph TruthLib.EAPaperRawCT
open TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates TruthLib.EAFieldLexer
open TruthLib.EAFixedGraphWords TruthLib.EAFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem leftForm {s i : V} (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i ≠ 0) :
    left (rawTokens s) i < EA.lh (rawTokens s) ∧ sort (rawTokens s) (left (rawTokens s) i) = 2 := by
  have hlt : i < EA.lh (rawTokens s) := hs.1 ▸ lt_add_one i
  rcases formulaChildCases hs.2.1 with ht | ⟨_,hlt',hf⟩ | ⟨_,hlt',_,hf,_⟩
  · exact (h ht).elim
  · exact ⟨hlt'.trans hlt,hf⟩
  · exact ⟨hlt'.trans hlt,hf⟩

private theorem rightForm {s i : V} (hs : ClosedRoot s i)
    (h : logicalTag (rawTokens s) i = 2 ∨ logicalTag (rawTokens s) i = 3) :
    right (rawTokens s) i < EA.lh (rawTokens s) ∧ sort (rawTokens s) (right (rawTokens s) i) = 2 := by
  have hlt : i < EA.lh (rawTokens s) := hs.1 ▸ lt_add_one i
  rcases formulaChildCases hs.2.1 with ht | ⟨ht,_,_⟩ | ⟨_,_,hlt',_,hf⟩
  · rw [ht] at h
    norm_num at h
  · rcases ht with ht|ht|ht <;> rw [ht] at h <;> norm_num at h
  · exact ⟨hlt'.trans hlt,hf⟩

private theorem atLeft {D : V → V → Prop} {closed : Bool} {s i z : V}
    (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i ≠ 0)
    (hz : z = subtreeWord s (rawTokens s) (EA.lh (rawTokens s)) (left (rawTokens s) i))
    (hc : SentenceWord z) :
    ReadF D closed (leftNode (RootNode s i hs)) z ↔ compiledTruth D closed z := by
  obtain ⟨hi,hf⟩ := leftForm hs h
  simpa [leftNode,RootNode,hf] using (childTruth (D:=D) (closed:=closed)
    (complete_of_closedRoot hs) hi hf hz hc).symm

private theorem atRight {D : V → V → Prop} {closed : Bool} {s i z : V}
    (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i = 2 ∨ logicalTag (rawTokens s) i = 3)
    (hz : z = subtreeWord s (rawTokens s) (EA.lh (rawTokens s)) (right (rawTokens s) i))
    (hc : SentenceWord z) :
    ReadF D closed (rightNode (RootNode s i hs)) z ↔ compiledTruth D closed z := by
  obtain ⟨hi,hf⟩ := rightForm hs h
  simpa [rightNode,RootNode,hf] using (childTruth (D:=D) (closed:=closed)
    (complete_of_closedRoot hs) hi hf hz hc).symm

private theorem atInstance {D : V → V → Prop} {closed : Bool} {s i a z : V}
    (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i ≠ 0)
    (hz : (paperGraphs closed).instanceOf s a z) :
    ReadF D closed (leftNode (RootNode s i hs)) z ↔ compiledTruth D closed z := by
  let p := templates (V:=V) closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed)
  have hex : ∃ u j, ClosedRoot s u ∧ ClosedRoot z j ∧
      F p skeleton (rawTokens z) j =
        F p skeleton (rawTokens s) (left (rawTokens s) u) := by
    cases closed
    · exact Jnum_closed_F p ![s,a,z] hz
    · exact Jterm_closed_F p ![s,a,z] hz
  obtain ⟨u,j,hu,hj,he⟩ := hex
  have hi : u=i := (EAPaperTransferRoot.ClosedRoot.root_eq hu).trans
    (EAPaperTransferRoot.ClosedRoot.root_eq hs).symm
  subst u
  rw [compiledTruth_root hj]
  have hForm := (leftForm hs h).2
  have he' : (Fword closed (RootNode z j hj)).1 =
      (Fword closed (leftNode (RootNode s i hs))).1 := by
    simpa [Fword,leftNode,RootNode,hForm,p] using he
  rw [ReadF,ReadF,he']

private theorem guardExists {A : Type} {g P Q : A → Prop} (h : ∀ a, g a → (P a ↔ Q a)) :
    (∃ a, g a ∧ P a) ↔ ∃ a, g a ∧ Q a := by
  exact exists_congr (fun a => and_congr_right (h a))

private theorem guardForall {A : Type} {g P Q : A → Prop} (h : ∀ a, g a → (P a ↔ Q a)) :
    (∀ a, g a → P a) ↔ ∀ a, g a → Q a := by
  exact forall_congr' (fun a => imp_congr_right (h a))

private theorem leftGraph {D : V → V → Prop} {closed : Bool} {s i z : V}
    (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i ≠ 0)
    (hz : (paperGraphs closed).leftChild s z) :
    ReadF D closed (leftNode (RootNode s i hs)) z ↔ compiledTruth D closed z := by
  obtain ⟨j,hj,_,hw⟩ := (binaryLeftGraph_spec ![s,z]).mp hz
  have he : j=i := (EAPaperTransferRoot.ClosedRoot.root_eq hj).trans
    (EAPaperTransferRoot.ClosedRoot.root_eq hs).symm
  subst j
  exact atLeft hs h hw (binaryLeftGraph_closed ![s,z] hz)

private theorem rightGraph {D : V → V → Prop} {closed : Bool} {s i z : V}
    (hs : ClosedRoot s i) (h : logicalTag (rawTokens s) i = 2 ∨ logicalTag (rawTokens s) i = 3)
    (hz : (paperGraphs closed).rightChild s z) :
    ReadF D closed (rightNode (RootNode s i hs)) z ↔ compiledTruth D closed z := by
  obtain ⟨j,hj,_,hw⟩ := (binaryRightGraph_spec ![s,z]).mp hz
  have he : j=i := (EAPaperTransferRoot.ClosedRoot.root_eq hj).trans
    (EAPaperTransferRoot.ClosedRoot.root_eq hs).symm
  subst j
  exact atRight hs h hw (binaryRightGraph_closed ![s,z] hz)

set_option maxHeartbeats 1000000 in
theorem compiledTruth_guarded_of_one_node {D : V → V → Prop} (closed : Bool)
    (recurrence : ∀ i a,
    ReadF D closed i a ↔ match nodeTag i with
      | .leaf => (paperGraphs closed).eqVal a
      | .neg p => ¬ ∃ b, (paperGraphs closed).negChild a b ∧ ReadF D closed p b
      | .conj p q => (∃ b, (paperGraphs closed).leftChild a b ∧ ReadF D closed p b) ∧
                      (∃ b, (paperGraphs closed).rightChild a b ∧ ReadF D closed q b)
      | .disj p q => (∃ b, (paperGraphs closed).leftChild a b ∧ ReadF D closed p b) ∨
                      (∃ b, (paperGraphs closed).rightChild a b ∧ ReadF D closed q b)
      | .ex p => ∃ n b, (paperGraphs closed).instanceOf a n b ∧ ReadF D closed p b
      | .all p => ∀ n b, (paperGraphs closed).instanceOf a n b → ReadF D closed p b) :
    GuardedCT closed (compiledTruth D closed) := by
  constructor
  · rintro _ ⟨i,hi,_⟩; exact ⟨i,hi⟩
  all_goals
    intro s i hs ht
    have hrec := recurrence (RootNode s i hs) s
    rw [compiledTruth_root hs,hrec]
  · simp [nodeTag,RootNode,logicalTag,ht]
  · have h : logicalTag (rawTokens s) i = 1 := by simp [logicalTag,ht]
    simp [nodeTag,RootNode,logicalTag,ht]
    change (∀ z, (paperGraphs closed).negChild s z → ¬ReadF D closed (leftNode (RootNode s i hs)) z) ↔ _
    apply guardForall
    intro z hz
    obtain ⟨j,hj,_,hw⟩ := (negChildGraph_spec ![s,z]).mp hz
    have he : j=i := (EAPaperTransferRoot.ClosedRoot.root_eq hj).trans
      (EAPaperTransferRoot.ClosedRoot.root_eq hs).symm
    subst j
    exact not_congr (atLeft hs (by rw [h]; simp) hw (negChildGraph_closed ![s,z] hz))
  · have h : logicalTag (rawTokens s) i = 2 := by simp [logicalTag,ht]
    simp [nodeTag,RootNode,logicalTag,ht]
    apply and_congr (guardExists _) (guardExists _)
    · exact fun _ hz => leftGraph hs (by rw [h]; norm_num) hz
    · exact fun _ hz => rightGraph hs (.inl h) hz
  · have h : logicalTag (rawTokens s) i = 3 := by simp [logicalTag,ht]
    simp [nodeTag,RootNode,logicalTag,ht]
    apply or_congr (guardExists _) (guardExists _)
    · exact fun _ hz => leftGraph hs (by rw [h]; norm_num) hz
    · exact fun _ hz => rightGraph hs (.inr h) hz
  · have h : logicalTag (rawTokens s) i = 4 := by simp [logicalTag,ht]
    simp [nodeTag,RootNode,logicalTag,ht]
    exact exists_congr (fun _ => guardExists (fun _ hz => atInstance hs (by rw [h]; norm_num) hz))
  · have h : logicalTag (rawTokens s) i = 5 := by simp [logicalTag,ht]
    simp [nodeTag,RootNode,logicalTag,ht]
    exact forall_congr' (fun _ => guardForall (fun _ hz => atInstance hs (by rw [h]; norm_num) hz))

theorem compiledTruth_guardedCT {D : V → V → Prop} (hD : CanonicalCS D) (closed : Bool) :
    GuardedCT closed (compiledTruth D closed) :=
  compiledTruth_guarded_of_one_node closed (readF_one_node hD closed)

end TruthLib.EAPaperTransferGuarded
