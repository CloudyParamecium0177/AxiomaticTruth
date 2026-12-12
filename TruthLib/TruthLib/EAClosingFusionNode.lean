import TruthLib.EAClosingFusionBinary

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
open EAPaperInstanceGraph EAClosingRepresentations
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem masked_act {s n k W : V} (h : ParsedPacket s n k) (r : V → V) (hr : LocallyDelta0Function₁ r) :
    maskedScan W (fun _ => r) (hr.comp₁ (.var 1)) s n 0=act W s n r hr := by
  unfold act replacementWord maskedScan
  let t := tokenize s (log s) n
  have hl : lowRow t (n-1)=0 := by simp [lowRow,t,h.2.2.1]
  have hj : n-1-lowRow t (n-1)+1=n := by rw [hl,tsub_zero,sub_add_self_of_le (pos_iff_one_le.mp h.2.1)]
  rw [hj]
  apply prefix_congr
  intro j _
  unfold shiftedPiece
  rw [hl,add_zero]

private theorem low_le (s i : V) : lowRow s i≤i := by
  unfold lowRow
  by_cases h : endpoint s i=0
  · simp [h]
  · have z : endpoint s i-1+1 ≤ i+1 := by
      rw [sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h))]
      exact endpoint_le _ _
    exact le_of_add_le_add_right z

theorem row_lt {s i j : V} (hj : j<i-lowRow s i+1) : j+lowRow s i≤i := by
  have h := add_le_add_left (lt_succ_iff_le.mp hj) (lowRow s i)
  rwa [sub_add_self_of_le (low_le s i)] at h

theorem dead_node {s i W B x w : V} (hi : i<EA.lh s) {p : V → V} (hp : LocallyDelta0Function₁ p)
    (b : ∀ j<EA.lh s, 0<p j ∧ p j≤Exp.exp W) (hWB : W≤B)
    (h : ¬FreeSlot s i x) :
    replacementWord s i B p (single x w) hp (single_local ..) = chunk s i W p hp := by
  unfold replacementWord chunk
  have no (j : V) : selected s i p (single x w) j=p j := by
    unfold selected single
    by_cases hN : name s j=x
    · have no' : ¬FreeOcc s i j x := fun hocc => h ⟨j,hocc.1.1,hocc⟩
      simp [hN,no']
    · simp [hN]
  apply same_scan
  · intro j _; exact no _
  · intro j hj
    rw [shiftedPiece,no]
    obtain ⟨pos,le⟩ := b _ ((row_lt hj).trans_lt hi)
    exact ⟨pos,le.trans (EA.exp_monotone_le.mpr hWB)⟩
  · intro j hj; exact b _ ((row_lt hj).trans_lt hi)

theorem leaf_single {s n x w W : V} (h : HeadPacket s 0 1) (hn : n=1)
    (hx : name (tokenize s (log s) 1) 0=x)
    (hw : 0<w ∧ w≤Exp.exp W) :
    act W s n (single x w) (single_local ..)=w := by
  subst n
  let t := tokenize s (log s) 1
  let p := selected t 0 (tokenWord s (log s) 1) (single x w)
  have hfree : FreeOcc t 0 0 x := (freeOcc_leaf h.2.1).2 ⟨rfl,h.2.2,hx⟩
  have hp : p 0=w := by simp [p,selected,hx,single,hfree,hw.1,t] at *
  have hz : (1:V)-1=0 := by simp
  unfold act
  rw [hz]
  change chunk t 0 W p (selected_local _ _ (tokenWord_local ..) (single_local ..))=w
  rw [chunk_leaf h.2.1 _ (hp.symm ▸ hw),hp]

end TruthLib.EAClosingFusion
