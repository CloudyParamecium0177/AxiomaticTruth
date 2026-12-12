import TruthLib.EALexicalCutWords
import TruthLib.EARawChildParse
import TruthLib.EAFreeSplice

namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EATypedPrefix TruthLib.EAFieldLexer TruthLib.EALiteralSubstitution
open TruthLib.EAWordScan

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The exact emitted replacement word for an internal subtree equals
the standalone replacement of its actual raw child packet. -/
theorem replacementWord_subtree {s n i width : V} (hs : RawComplete s n) (hi : i < n)
    (hiSort : sort (rawTokens s) i ≠ 0)
    {r : V → V} (hr : LocallyDelta0Function₁ r) :
    let t := rawTokens s
    let z := subtreeWord s t n i
    let d := lowRow t i
    let c := i+1-d
    replacementWord t i width (tokenWord s (log s) n) r (tokenWord_local ..) hr =
      replacementWord (rawTokens z) (c-1) width (tokenWord z (log z) c) r (tokenWord_local ..) hr := by
  let t := rawTokens s
  let z := subtreeWord s t n i
  let d := lowRow t i
  let c := i+1-d
  let p := n-(i+1)
  let q := n+1-endpoint t i
  have re := subtreeWord_reparse hs hi hiSort
  change RawComplete z c ∧ TokenEmbedding (rawTokens z) t d ∧
    d+(c-1)=i ∧ sort (rawTokens z) (c-1)=sort t i ∧ endpoint (rawTokens z) (c-1)=1 at re
  obtain ⟨hz,hEmb,hidx,hSort,hEnd⟩ := re
  have hpos := endpoint_pos_of_sort t i hiSort
  have hd : d+1=endpoint t i := sub_add_self_of_le (pos_iff_one_le.mp hpos)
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
        _ = p+(i+1)-p := congrArg (fun x : V => x-p) hp.symm
        _ = _ := add_tsub_cancel_left _ _
    apply add_left_cancel (a := d)
    exact hh.trans (add_tsub_self_of_le (hdi.trans le_self_add)).symm
  have hRaw : ∀ j < c, tokenWord s (log s) n (d+j) = tokenWord z (log z) c j := by
    intro j hj
    have he := cut_tokenWord hs hpq hqn (hcc.symm ▸ hj)
    change tokenWord s (log s) n (n-q+j) = tokenWord z (log z) (q-p) j at he
    rwa [hcc,hdo] at he
  have hC0 : 0 < c := by
    by_contra h
    have hz' : c=0 := le_antisymm (le_of_not_gt h) zero_le
    have hpc : p+(q-p)=q := add_tsub_self_of_le hpq.le
    rw [hcc,hz',add_zero] at hpc
    exact hpq.ne hpc
  have hsmall : c-1 < EA.lh (rawTokens z) := by
    rw [(rawTokens_spec hz).2.1]; exact pred_lt_self_of_pos hC0
  have hsmall' : sort (rawTokens z) (c-1) ≠ 0 := hSort.symm ▸ hiSort
  have hLow0 : lowRow (rawTokens z) (c-1) = 0 := by simp [lowRow,hEnd]
  have hleftCount : i-lowRow t i+1 = c := by
    change i-d+1 = i+1-d
    rw [add_comm i 1,add_tsub_assoc_of_le hdi,add_comm 1]
  have hrightCount : c-1-lowRow (rawTokens z) (c-1)+1 = c := by
    rw [hLow0,tsub_zero,sub_add_self_of_le (pos_iff_one_le.mp hC0)]
  change replacementWord t i width (tokenWord s (log s) n) r (tokenWord_local ..) hr =
    replacementWord (rawTokens z) (c-1) width (tokenWord z (log z) c) r (tokenWord_local ..) hr
  unfold replacementWord
  rw [hleftCount,hrightCount]
  apply prefix_congr
  intro j hj
  have hLoc : j < EA.lh (rawTokens z) := (rawTokens_spec hz).2.1.symm ▸ hj
  have hShift := hEmb.name_eq hLoc
  have hFV := hEmb.freeOcc_iff (j := j) (x := name (rawTokens z) j) hsmall hsmall'
  rw [hidx] at hFV
  unfold shiftedPiece
  change selected t i (tokenWord s (log s) n) r (j+d) =
    selected (rawTokens z) (c-1) (tokenWord z (log z) c) r (j+lowRow (rawTokens z) (c-1))
  rw [add_comm j d,hLow0,add_zero]
  unfold selected
  rw [hShift,hRaw j hj]
  classical
  rw [hFV]

end TruthLib.EAPaperLeafChildGraph
