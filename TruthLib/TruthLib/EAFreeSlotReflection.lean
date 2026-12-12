import TruthLib.EASliceFreeSlots

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem TokenEmbedding.inTree_shift_iff {s t d i j : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    InTree t (d+i) (d+j) ↔ InTree s i j := by
  unfold InTree
  rw [(h.subtree i hi hs).2,add_assoc]
  constructor
  · exact fun h => ⟨le_of_add_le_add_left h.1, le_of_add_le_add_left h.2⟩
  · exact fun h => ⟨add_le_add_right h.1 _,add_le_add_right h.2 _⟩

theorem TokenEmbedding.freeOcc_iff {s t d i j x : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    FreeOcc t (d+i) (d+j) x ↔ FreeOcc s i j x := by
  refine ⟨?_,h.freeOcc hi hs⟩
  rintro ⟨hI,ht,hn,hU⟩
  have hj := (h.inTree_shift_iff hi hs).mp hI
  have hjb : j < EA.lh s := hj.1.trans_lt hi
  refine ⟨hj,(h.tag_eq hjb).symm.trans ht,(h.name_eq hjb).symm.trans hn,?_⟩
  intro k hk hK hOcc hb
  have hkb : k < EA.lh s := hk.trans_lt hi
  have hks : sort s k ≠ 0 := (parsed_nested s i hs k hK.1 hK.2).1
  exact hU _ (add_le_add_right hk d) ((h.inTree_shift_iff hi hs).mpr hK)
    ((h.inTree_shift_iff hkb hks).mpr hOcc) ((h.binds_eq hkb).mpr hb)

theorem TokenEmbedding.freeSlot_iff {s t d i x : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    FreeSlot t (d+i) x ↔ FreeSlot s i x := by
  refine ⟨?_,h.freeSlot hi hs⟩
  rintro ⟨j,hj,hF⟩
  have hend := (h.subtree i hi hs).2
  have hd : d+1 ≤ endpoint t (d+i) := by
    rw [hend]
    exact add_le_add_right (pos_iff_one_le.mp (endpoint_pos_of_sort s i hs)) _
  have hjd : d ≤ j := le_of_add_le_add_right (hd.trans hF.1.2)
  let q := j-d
  have hq : d+q=j := add_tsub_self_of_le hjd
  have hf : FreeOcc t (d+i) (d+q) x := hq.symm ▸ hF
  have hfs := (h.freeOcc_iff hi hs).mp hf
  exact ⟨q,hfs.1.1,hfs⟩

end TruthLib.EATypedPrefix
