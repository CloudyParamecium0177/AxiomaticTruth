import TruthLib.EAClosingFusionConcat

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def act (W s n : V) (r : V → V) (hr : LocallyDelta0Function₁ r) : V :=
  replacementWord (tokenize s (log s) n) (n-1) W (tokenWord s (log s) n) r (tokenWord_local ..) hr

theorem act_embedding {s n t m d k : V} (hs : ParsedPacket s n k) (hk : k≠0)
    (he : TokenEmbedding (tokenize s (log s) n) (tokenize t (log t) m) d)
    (words : ∀ i<n, tokenWord t (log t) m (d+i)=tokenWord s (log s) n i)
    (W : V) (r : V → V) (hr : LocallyDelta0Function₁ r) :
    replacementWord (tokenize t (log t) m) (d+(n-1)) W (tokenWord t (log t) m) r (tokenWord_local ..) hr =
      act W s n r hr := by
  classical
  let S := tokenize s (log s) n
  let T := tokenize t (log t) m
  have hL : EA.lh S=n := (tokenize_table ..).2
  have hidx : n-1 < EA.lh S := hL.symm ▸ pred_lt_self_of_pos hs.2.1
  have hsort : sort S (n-1)≠0 := hs.2.2.2.symm ▸ hk
  have hE := (he.subtree _ hidx hsort).2
  have hlL : lowRow S (n-1)=0 := by simp [lowRow,S,hs.2.2.1]
  have hlR : lowRow T (d+(n-1))=d := by
    change endpoint T (d+(n-1))-1=d
    rw [hE,hs.2.2.1,add_tsub_cancel_right]
  have hn : n-1+1=n := sub_add_self_of_le (pos_iff_one_le.mp hs.2.1)
  unfold act replacementWord
  change scanPrefix W (shiftedPiece (lowRow T (d+(n-1))) _) _ (d+(n-1)-lowRow T (d+(n-1))+1) =
    scanPrefix W (shiftedPiece (lowRow S (n-1)) _) _ (n-1-lowRow S (n-1)+1)
  have countR : d+(n-1)-lowRow T (d+(n-1))+1=n := by rw [hlR,add_tsub_cancel_left,hn]
  have countL : n-1-lowRow S (n-1)+1=n := by rw [hlL,tsub_zero,hn]
  rw [countR,countL]
  apply prefix_congr
  intro j hj
  have hName := he.name_eq (hL.symm ▸ hj)
  have hf := he.freeOcc_iff (x:=name S j) (j:=j) hidx hsort
  change selected T (d+(n-1)) _ r (j+lowRow T (d+(n-1))) = selected S (n-1) _ r (j+lowRow S (n-1))
  rw [hlR,hlL,add_comm j d,add_zero]
  unfold selected
  rw [hName,words j hj]
  by_cases ho : FreeOcc S (n-1) j (name S j)
  · have ho' := hf.mpr ho
    simp only [S,T] at ho ho' ⊢
    simp only [ho,ho',true_and]
  · have ho' : ¬ FreeOcc T (d+(n-1)) (d+j) (name S j) := fun h => ho (hf.mp h)
    simp only [S,T] at ho ho' ⊢
    simp only [ho,ho',false_and,ite_false]

end TruthLib.EAClosingFusion
