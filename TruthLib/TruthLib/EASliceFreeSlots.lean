import TruthLib.EATypedSlice

/-! Uncaptured occurrences are preserved when re-lexing the literal
subtree packet; a binder outside a subtree cannot become internal. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem TokenEmbedding.name_eq {s t d i : V} (h : TokenEmbedding s t d) (hi : i < EA.lh s) :
    name t (d+i) = name s i := by unfold name; rw [(h.2.2 i hi).2]

theorem TokenEmbedding.binds_eq {s t d i x : V} (h : TokenEmbedding s t d) (hi : i < EA.lh s) :
    BindsAt t (d+i) x ↔ BindsAt s i x := by simp [BindsAt,h.tag_eq hi,h.name_eq hi]

theorem TokenEmbedding.freeOcc {s t d i j x : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    FreeOcc s i j x → FreeOcc t (d+i) (d+j) x := by
  rintro ⟨hI,ht,hn,hU⟩
  have hE := (h.subtree i hi hs).2
  have hj := hI.1.trans_lt hi
  refine ⟨⟨add_le_add_right hI.1 d,?_⟩, (h.tag_eq hj).trans ht,
    (h.name_eq hj).trans hn,?_⟩
  · rw [hE,add_assoc]
    exact add_le_add_right hI.2 d
  · intro k hk hroot hocc hb
    have hd1 : d+1 ≤ endpoint t (d+i) := by
      rw [hE]
      exact add_le_add_right (pos_iff_one_le.mp (endpoint_pos_of_sort s i hs)) d
    have hdk : d ≤ k := le_of_add_le_add_right (hd1.trans hroot.2)
    let l := k-d
    have he : d+l=k := add_tsub_self_of_le hdk
    have hl : l ≤ i := le_of_add_le_add_left (he ▸ hk)
    have hli : l < EA.lh s := hl.trans_lt hi
    have hIl : InTree s i l := by
      refine ⟨hl,?_⟩
      apply le_of_add_le_add_left (a := d)
      rw [← hE,← add_assoc,he]
      exact hroot.2
    have hSl := (parsed_nested s i hs l hIl.1 hIl.2).1
    have hEl := (h.subtree l hli hSl).2
    have ho : InTree s l j := by
      refine ⟨le_of_add_le_add_left (he ▸ hocc.1),?_⟩
      apply le_of_add_le_add_left (a := d)
      rw [← hEl,he,←add_assoc]
      exact hocc.2
    exact hU l hl hIl ho ((h.binds_eq hli).mp (he ▸ hb))

theorem TokenEmbedding.freeSlot {s t d i x : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    FreeSlot s i x → FreeSlot t (d+i) x := by
  rintro ⟨j,hj,hf⟩
  exact ⟨d+j,add_le_add_right hj d,h.freeOcc hi hs hf⟩

end TruthLib.EATypedPrefix
