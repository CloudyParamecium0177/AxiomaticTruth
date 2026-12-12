import TruthLib.EAClosingFusionUniform
import TruthLib.EALexicalCutWords
import TruthLib.EAPaperInstanceGraphSlice

/-! Literal token identity inside both components of a concatenation,
including the leading zero bits of the original lexical fields. -/
namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAPaperLeafChildGraph EAWordScan
open EAClosingWordCuts EAClosingTokenAssembly
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem embedded_cut {z s w a : V} (hz : 0<z) (hl : log z=w)
    (emb : FieldEmbedding z w s (log s) a) :
    cutWord s (log s) a w=z := by
  let hc := cutWord_embedding (s:=s) emb.1
  apply word_ext (cut_pos ..) hz (cut_width ..) hl
  intro j hj
  exact (hc.frontBit_iff hj).symm.trans (emb.frontBit_iff hj)

theorem concat_split_boundary {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v) :
    boundary (append p q) (u+v) u=log p := by
  rcases hp.2.2 with ⟨rfl,hw⟩ | ⟨h,hw⟩
  · rw [boundary_zero,hw]
  · obtain ⟨j,rfl⟩ := eq_succ_of_pos h
    rw [boundary_succ ((lt_add_one j).trans_le le_self_add),(rawConcat_rows hp hq).1 j (lt_add_one j),pi₁_pair]
    simpa only [add_tsub_cancel_right] using hw

theorem concat_token_left {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v)
    {i : V} (hi : i<u) :
    tokenWord (append p q) (log (append p q)) (u+v) (v+i)=tokenWord p (log p) u i := by
  have h := cut_tokenWord (rawConcat_complete hp hq) (p:=(0:V)) (q:=u)
    (zero_le.trans_lt hi) le_self_add (i:=i) (by simpa using hi)
  have hc := embedded_cut hp.1 rfl (append_left_embedding hp.1 hq.1)
  simpa only [tsub_zero,boundary_zero,concat_split_boundary hp hq,add_tsub_cancel_left,hc] using h

theorem concat_token_right {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v)
    {i : V} (hi : i<v) :
    tokenWord (append p q) (log (append p q)) (u+v) i=tokenWord q (log q) v i := by
  have ht := rawConcat_complete hp hq
  have h := cut_tokenWord ht (p:=u) (q:=u+v) (lt_add_of_pos_right u (zero_le.trans_lt hi))
    le_rfl (i:=i) (by simpa using hi)
  have hc := embedded_cut hq.1 rfl (append_right_embedding hp.1 hq.1)
  have he : boundary (append p q) (u+v) (u+v)=log (append p q) := by
    simpa only [edge,tsub_zero] using edge_zero ht
  rw [log_append hp.1 hq.1] at hc
  simpa only [tsub_self,zero_add,add_tsub_cancel_left,concat_split_boundary hp hq,
    he,log_append hp.1 hq.1,hc] using h

end TruthLib.EAClosingFusion
