import TruthLib.EABinderWord

namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix TruthLib.EAStrings

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem lowRow_le (s i : V) : lowRow s i ≤ i := by
  unfold lowRow
  by_cases h0 : endpoint s i = 0
  · simp [h0]
  · have hx : (endpoint s i-1)+1 ≤ i+1 := by
      rw [sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0))]
      exact endpoint_le _ _
    exact le_of_add_le_add_right hx

private theorem inTree_from_offset {s i k : V} (hs : sort s i ≠ 0)
    (hk : k < i-lowRow s i+1) : InTree s i (k+lowRow s i) := by
  have hP : 0 < endpoint s i := endpoint_pos_of_sort s i hs
  refine ⟨?_,?_⟩
  · have hh := add_le_add_left (lt_succ_iff_le.mp hk) (lowRow s i)
    rwa [sub_add_self_of_le (lowRow_le _ _)] at hh
  · have hLow : lowRow s i+1 = endpoint s i :=
      sub_add_self_of_le (pos_iff_one_le.mp hP)
    rw [← hLow]
    exact add_le_add_left le_add_self 1

/-- Exact binary raw-word substitution identity. It substitutes beneath
the two children independently and retains their literal left/right order. -/
theorem replacementWord_binary {s i width : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) (htag : tag s i ≠ 1)
    (hb : tag s i ≠ 9 ∧ tag s i ≠ 10)
    (hL : sort s (left s i) ≠ 0) (hR : sort s (right s i) ≠ 0)
    {token r : V → V} (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ r)
    (hword : 0 < token i ∧ token i ≤ Exp.exp width) :
    replacementWord s i width token r ht hr =
      append (token i) (append
        (replacementWord s (left s i) width token r ht hr)
        (replacementWord s (right s i) width token r ht hr)) := by
  let l := left s i
  let q := right s i
  let z := lowRow s i
  let a := lowRow s l
  let b := lowRow s q
  let n := l-a+1
  let d := q-b+1
  have hl : l+1 = i := sub_add_self_of_le (pos_iff_one_le.mp hi)
  have hz : z = b := by
    change endpoint s i-1 = endpoint s q-1
    rw [show endpoint s i = endpoint s q from
      EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hu]
  have ha' : a = q+1 := by
    change endpoint s l-1 = (endpoint s l-2)+1
    rw [← one_add_one_eq_two, ← tsub_tsub,sub_add_self_of_le]
    have hu' : 1+1 ≤ endpoint s l := lt_iff_succ_le.mp hu
    have hh : (1:V)+1 ≤ (endpoint s l-1)+1 := by
      rw [sub_add_self_of_le (pos_iff_one_le.mp (zero_le.trans_lt hu))]
      exact hu'
    exact le_of_add_le_add_right hh
  have hh : d+z = a := by
    rw [hz,ha']
    unfold d
    rw [add_right_comm,sub_add_self_of_le (lowRow_le _ _)]
  have hk : n+d = i-z := by
    have hsum : n+d+z = i := by
      rw [add_assoc,hh]
      unfold n
      rw [add_right_comm,sub_add_self_of_le (lowRow_le _ _),hl]
    calc
      n+d = (n+d+z)-z := by rw [add_tsub_cancel_right]
      _ = _ := congrArg (fun x : V => x-z) hsum
  let f := selected s i token r
  let fl := selected s l token r
  let fr := selected s q token r
  have hf := selected_local s i ht hr
  have hfl := selected_local s l ht hr
  have hfr := selected_local s q ht hr
  have hzI : (i-z)+z = i := sub_add_self_of_le (lowRow_le _ _)
  unfold replacementWord
  change scanPrefix width (shiftedPiece z f) (shiftedPiece_local _ hf) (i-z+1) =
    append (token i) (append (scanPrefix width (shiftedPiece a fl) (shiftedPiece_local _ hfl) n)
       (scanPrefix width (shiftedPiece b fr) (shiftedPiece_local _ hfr) d))
  rw [prefix_succ]
  have hv : shiftedPiece z f (i-z) = token i := by
    unfold shiftedPiece f
    rw [hzI,selected_nonvariable htag]
  rw [hv,show norm (token i) (Exp.exp width) = token i from ite_eq_left hword]
  congr 1
  rw [← hk,prefix_concat]
  congr 1
  · apply prefix_congr
    intro j hj
    have he : j+d+z = j+a := by rw [add_assoc,hh]
    unfold shiftedPiece f fl
    rw [he]
    exact selected_binary_left hi ha hu htag hb hL hR (inTree_from_offset hL hj) _ _
  · apply prefix_congr
    intro j hj
    unfold shiftedPiece f fr
    rw [hz]
    exact selected_binary_right hi ha hu htag hb hL hR (inTree_from_offset hR hj) _ _

end TruthLib.EAWordScan
