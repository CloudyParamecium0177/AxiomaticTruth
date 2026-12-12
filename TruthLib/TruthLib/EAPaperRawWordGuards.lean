import TruthLib.EAPaperRawConstructorCuts

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperTransferRoot TruthLib.EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem SentenceWord.formulaWord {s : V} (h : SentenceWord s) : FormulaWord s := by
  obtain ⟨i,hi⟩ := h
  have hc := EAPaperInstanceGraph.complete_of_closedRoot hi
  have he : EA.lh (rawTokens s)-1=i := by rw [←hi.1,add_tsub_cancel_right]
  have hn : 0 < EA.lh (rawTokens s) := hi.1 ▸ zero_le.trans_lt (lt_add_one i)
  refine ⟨_,hc,hn,?_,?_⟩ <;> rw [← rawTokens_of_complete hc,he]
  · exact hi.2.2.1
  · exact hi.2.1

theorem formulaWord_closedRoot {s : V} (hs : FormulaWord s) (hf : ∀ x, ¬ HasFree s x) :
    ClosedRoot s (EAPaperRawCT.root s) := by
  obtain ⟨n,hn⟩ := hs
  have he : EAPaperRawCT.root s=n-1 := by
    unfold EAPaperRawCT.root
    rw [(rawTokens_spec hn.1).2.1]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,sub_add_self_of_le (pos_iff_one_le.mp hn.2.1),(rawTokens_spec hn.1).2.1]
  · rw [he,rawTokens_of_complete hn.1]; exact hn.2.2.2
  · rw [he,rawTokens_of_complete hn.1]; exact hn.2.2.1
  · rintro ⟨x,hx⟩
    apply hf x
    refine ⟨n,hn.1,?_⟩
    rw [RawFV,← rawTokens_of_complete hn.1,←he]
    exact hx

theorem closedRoot_noFree {s i : V} (h : ClosedRoot s i) (x : V) : ¬ HasFree s x := by
  rintro ⟨n,hn,hx⟩
  have he : n-1=i := by rw [← (rawTokens_spec hn).2.1,← h.1,add_tsub_cancel_right]
  apply h.2.2.2
  exact ⟨x,by simpa [RawFV,← rawTokens_of_complete hn,he] using hx⟩

end TruthLib.EAPaperRawConstructorCuts
