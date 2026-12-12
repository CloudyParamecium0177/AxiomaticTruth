import TruthLib.EATypedSlice

/-! The actual raw subtree string re-lexes and re-parses over EA. -/
namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem subtreeWord_reparse {s n i : V} (h : RawComplete s n) (hi : i < n)
    (hacc : sort (rawTokens s) i ≠ 0) :
    let t := rawTokens s
    let z := subtreeWord s t n i
    let d := endpoint t i-1
    let c := i+1-d
    RawComplete z c ∧ TokenEmbedding (rawTokens z) t d ∧
      d+(c-1) = i ∧ sort (rawTokens z) (c-1) = sort t i ∧ endpoint (rawTokens z) (c-1) = 1 := by
  let t := rawTokens s
  let z := subtreeWord s t n i
  let d := endpoint t i-1
  let c := i+1-d
  let p := n-(i+1)
  let q := n+1-endpoint t i
  have he := endpoint_pos_of_sort t i hacc
  have hd : d+1=endpoint t i := sub_add_self_of_le (pos_iff_one_le.mp he)
  have hdi : d ≤ i := le_of_add_le_add_right (hd ▸ endpoint_le t i)
  have hdn : d ≤ n := hdi.trans hi.le
  have hq : q=n-d := by
    change n+1-endpoint t i = n-d
    rw [← hd,add_tsub_add_eq_tsub_right]
  have hqn : q ≤ n := hq ▸ tsub_le_self
  have hdq : d+q=n := by rw [hq,add_tsub_self_of_le hdn]
  have hp : p+(i+1)=n := sub_add_self_of_le (lt_iff_succ_le.mp hi)
  have hdo : n-q=d := by
    calc
      _ = d+q-q := congrArg (fun x : V => x-q) hdq.symm
      _ = _ := add_tsub_cancel_right d q
  have hpq : p < q := by
    have hh : p+d < p+(i+1) := add_lt_add_right (hdi.trans_lt (lt_add_one _)) p
    rw [hp,←hdq,add_comm p d] at hh
    exact lt_of_add_lt_add_left hh
  have hcc : q-p=c := by
    have hh : d+(q-p) = i+1 := by
      rw [← add_tsub_assoc_of_le hpq.le,hdq]
      calc
        _ = p+(i+1)-p := congrArg (fun a : V => a-p) hp.symm
        _ = _ := add_tsub_cancel_left _ _
    apply add_left_cancel (a := d)
    exact hh.trans (add_tsub_self_of_le (le_trans hdi le_self_add)).symm
  obtain ⟨hz,hEmb⟩ := cutTokenEmbedding h hpq hqn
  change RawComplete z (q-p) at hz
  change TokenEmbedding (rawTokens z) t (n-q) at hEmb
  rw [hdo] at hEmb
  have hcz : 0 < c := by
    by_contra hn
    have hzero : c=0 := le_antisymm (le_of_not_gt hn) zero_le
    have hh : d+c=i+1 := add_tsub_self_of_le (le_trans hdi le_self_add)
    rw [hzero,add_zero] at hh
    exact (hdi.trans_lt (lt_add_one _)).ne hh
  have hc : d+(c-1)=i := by
    rw [← add_tsub_assoc_of_le (pos_iff_one_le.mp hcz),show d+c=i+1 from
      add_tsub_self_of_le (le_trans hdi le_self_add),add_tsub_cancel_right]
  have hc' : c-1 < EA.lh (rawTokens z) := by
    rw [(rawTokens_spec hz).2.1,hcc]
    exact pred_lt_self_of_pos hcz
  obtain ⟨hs,he⟩ := hEmb.reflectSubtree (c-1) hc' (hc ▸ hacc)
    (by rw [hc,← hd]; exact lt_add_one d)
  rw [hc] at hs he
  change RawComplete z c ∧ TokenEmbedding (rawTokens z) t d ∧ _
  exact ⟨hcc ▸ hz,hEmb,hc,hs,add_left_cancel (he.trans hd.symm)⟩

end TruthLib.EAPaperLeafChildGraph
