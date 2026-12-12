import TruthLib.EAClosingRepresentations
import TruthLib.EAClosingTokenAssembly
import TruthLib.EAFreeSplice

/-! Literal substitution into the output of a closure scan. All words
in this file are actual reparsed lexical packets, not syntax modulo REG. -/
namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAPaperLeafChildGraph EAWordScan
open EAClosingTokenAssembly EAClosingWordCuts
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Substituting for a name which is absent even from the nonstandard
free-occurrence set is a literal no-op on a complete packet. This
supplies the inserted-closed-term leaf of composition. -/
theorem vacuous {s n : V} (hs : RawComplete s n) {i x w W : V} (hi : i+1=n)
    (he : endpoint (tokenize s (log s) n) i=1) (hw : log s+1≤W)
    (absent : ¬RawFV s n x) :
    replacementWord (tokenize s (log s) n) i W (tokenWord s (log s) n)
      (EAPaperInstanceGraph.single x w) (tokenWord_local ..) (EAPaperInstanceGraph.single_local ..) = s := by
  let t := tokenize s (log s) n
  have hl : lowRow t i=0 := by simp [lowRow,t,he]
  have hni : n-1=i := by simp [←hi]
  have hn : ¬FreeSlot t i x := by simpa only [RawFV,hni,t] using absent
  unfold replacementWord
  change scanPrefix W (shiftedPiece (lowRow t i) _) _ (i-lowRow t i+1)=_
  simp only [hl,tsub_zero,hi]
  calc
    _ = scanPrefix W (shiftedPiece 0 (tokenWord s (log s) n)) (shiftedPiece_local 0 (tokenWord_local ..)) n := by
      apply prefix_congr
      intro j _
      change selected t i _ (EAPaperInstanceGraph.single x w) (j+0)=_
      rw [add_zero]
      by_cases ho : FreeOcc t i j (name t j)
      · have hn' : name t j≠x := fun e => hn ⟨j,ho.1.1,e ▸ ho⟩
        simp [selected,EAPaperInstanceGraph.single,hn',shiftedPiece]
      · simp [selected,ho,shiftedPiece]
    _ = s := by
      have eq := literal_assembly (width:=W) hs hw 0 n (by simp)
      simpa only [zero_add,edge_end,edge_zero hs,tsub_zero,cut_whole hs.1] using eq

end TruthLib.EAClosingFusion
