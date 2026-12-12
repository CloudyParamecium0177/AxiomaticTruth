import TruthLib.EAPaperTransferReadout
import TruthLib.EAFixedTemplateSlice
import TruthLib.EARawChildClosed

namespace TruthLib.EAPaperTransferRoot
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperTransferSyntax TruthLib.EAFixedGraphDisquotation
open TruthLib.EASatisfactionTransfer TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EAPaperTransferNodes
open TruthLib.EAPaperTransferReadout TruthLib.EAPaperLeafChildGraph
open TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates TruthLib.EAFieldLexer
open TruthLib.EAFixedGraphWords TruthLib.EAFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem ClosedRoot.root_eq {s i : V} (h : ClosedRoot s i) : i = root s := by
  unfold root
  rw [← h.1,add_tsub_cancel_right]

noncomputable def RootNode (s i : V) (hs : ClosedRoot s i) : FormulaNode V :=
  ⟨(rawTokens s,i),hs.2.1⟩

def compiledTruth (D : V → V → Prop) (closed : Bool) (s : V) : Prop :=
  ∃ i, ∃ hs : ClosedRoot s i, ReadF D closed (RootNode s i hs) s

theorem compiledTruth_root {D : V → V → Prop} {closed : Bool} {s i : V}
    (hs : ClosedRoot s i) :
    compiledTruth D closed s ↔ ReadF D closed (RootNode s i hs) s := by
  constructor
  · rintro ⟨j,hj,h⟩
    have he : j=i := (ClosedRoot.root_eq hj).trans (ClosedRoot.root_eq hs).symm
    subst j
    exact h
  · intro h; exact ⟨i,hs,h⟩

theorem child_Fword {closed : Bool} {s n k : V} (hs : RawComplete s n) (hk : k<n)
    (hd : sort (rawTokens s) k = 2) :
    let z := subtreeWord s (rawTokens s) n k
    ∀ i, ∀ h : ClosedRoot z i,
      Fword closed (RootNode z i h) = Fword closed ⟨(rawTokens s,k),hd⟩ := by
  intro z i hi
  let d := endpoint (rawTokens s) k-1
  let c := k+1-d
  have hn : sort (rawTokens s) k ≠ 0 := by rw [hd]; simp
  obtain ⟨hz,_,_,_,_⟩ := subtreeWord_reparse hs hk hn
  have he : i = c-1 := by
    rw [ClosedRoot.root_eq hi,root,(rawTokens_spec hz).2.1]
  apply Subtype.ext
  have hf := (subtreeWord_compiles_same
    (templates closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed)) hs hk hd).1
  change F _ _ (rawTokens z) i = _
  rw [he]
  exact hf

theorem childTruth {D : V → V → Prop} {closed : Bool} {s n k : V} (hs : RawComplete s n)
    (hk : k<n) (hd : sort (rawTokens s) k=2)
    {z : V} (hz : z = subtreeWord s (rawTokens s) n k) (hc : ∃ i, ClosedRoot z i) :
    compiledTruth D closed z ↔ ReadF D closed ⟨(rawTokens s,k),hd⟩ z := by
  subst z
  obtain ⟨i,hi⟩ := hc
  rw [compiledTruth_root hi,ReadF,ReadF,child_Fword hs hk hd _ hi]

end TruthLib.EAPaperTransferRoot
