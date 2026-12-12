import TruthLib.EABinaryWord
import TruthLib.EAWordParameter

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


/-- Assemble the replacement words for the exact parsed interval. -/
noncomputable def chunk (s i width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) : V :=
  scanPrefix width (shiftedPiece (lowRow s i) piece) (shiftedPiece_local _ hp) (i-lowRow s i+1)

theorem chunk_local (s width : V) {piece : V → V} (hp : LocallyDelta0Function₁ piece) :
    LocallyDelta0Function₁ (fun i => chunk s i width piece hp) := by
  let f := fun (p : Fin 1 → V) => shiftedPiece (p 0) piece
  have hl : LocallyDelta0Function₁ (lowRow s) :=
    LocallyDelta0Function.sub.comp₂ (endpoint_locallyDelta0.comp₂ (.const s) (.var 0)) (.const 1)
  have hf : LocallyDelta0Function (fun v : Fin 2 → V => f (v ·.succ) (v 0)) :=
    hp.comp₁ (LocallyDelta0Function.add.comp₂ (.var 0) (.var 1))
  have hD := LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.var (V := V) (0 : Fin 1)) hl
  have hT := (family width f hf).result_locallyDelta0.comp_cons hD (fun _ => hl)
  have he : (fun v : Fin 1 → V =>
      (family width f hf).result (fun _ => lowRow s (v 0)) (v 0-lowRow s (v 0))) =
      fun v => chunk s (v 0) width piece hp := by
    funext v
    rw [specialize_scan width f hf (fun _ => lowRow s (v 0))
      (shiftedPiece_local _ hp) (v 0-lowRow s (v 0))]
    unfold chunk scanPrefix
    simp [f]
  change LocallyDelta0Function (fun v : Fin 1 → V =>
    (family width f hf).result (fun _ => lowRow s (v 0)) (v 0-lowRow s (v 0))) at hT
  change LocallyDelta0Function (fun v : Fin 1 → V => chunk s (v 0) width piece hp)
  rw [← he]
  exact hT

theorem chunk_leaf {s i width : V} (ha : arity s i = 0) {piece : V → V}
    (hp : LocallyDelta0Function₁ piece) (h : 0 < piece i ∧ piece i ≤ Exp.exp width) :
    chunk s i width piece hp = piece i := by
  have he : endpoint s i = i+1 := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 ha
  have hz : lowRow s i = i := by simp [lowRow,he]
  unfold chunk
  rw [tsub_eq_zero_of_le hz.ge,prefix_succ,prefix_zero]
  have hEq : shiftedPiece (lowRow s i) piece 0 = piece i := by simp [shiftedPiece,hz]
  rw [hEq,show norm (piece i) (Exp.exp width) = piece i from ite_eq_left h,append_one h.1]

theorem chunk_unary {s i width : V} (hi : 0 < i) (ha : arity s i = 1)
    {piece : V → V} (hp : LocallyDelta0Function₁ piece) (hw : 0 < piece i ∧ piece i ≤ Exp.exp width) :
    chunk s i width piece hp = append (piece i) (chunk s (left s i) width piece hp) := by
  have he : endpoint s i = endpoint s (left s i) :=
    EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
  have hlow : lowRow s i = lowRow s (left s i) := by simp [lowRow,he]
  have hlo : lowRow s i ≤ left s i := hlow.symm ▸ lowRow_le _ _
  have hli : left s i + 1 = i := sub_add_self_of_le (pos_iff_one_le.mp hi)
  have hh : i-lowRow s i = left s i-lowRow s i+1 := by
    calc
      i-lowRow s i = (left s i+1)-lowRow s i := by rw [hli]
      _ = 1+(left s i-lowRow s i) := by rw [add_comm (left s i) 1,add_tsub_assoc_of_le hlo]
      _ = left s i-lowRow s i+1 := add_comm _ _
  have hj : (i-lowRow s i)+lowRow s i = i := sub_add_self_of_le (lowRow_le _ _)
  unfold chunk
  rw [prefix_succ]
  simp only [shiftedPiece,hj]
  rw [show norm (piece i) (Exp.exp width) = piece i from ite_eq_left hw]
  congr 1
  rw [hh]
  exact congrArg (fun o : V => scanPrefix width (shiftedPiece o piece)
    (shiftedPiece_local o hp) (left s i-o+1)) hlow

theorem chunk_binary {s i width : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) {piece : V → V}
    (hp : LocallyDelta0Function₁ piece) (hw : 0 < piece i ∧ piece i ≤ Exp.exp width) :
    chunk s i width piece hp =
      append (piece i) (append (chunk s (left s i) width piece hp)
        (chunk s (right s i) width piece hp)) := by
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
  have hzI : (i-z)+z = i := sub_add_self_of_le (lowRow_le _ _)
  unfold chunk
  change scanPrefix width (shiftedPiece z piece) (shiftedPiece_local _ hp) (i-z+1) =
    append (piece i) (append (scanPrefix width (shiftedPiece a piece) (shiftedPiece_local _ hp) n)
       (scanPrefix width (shiftedPiece b piece) (shiftedPiece_local _ hp) d))
  rw [prefix_succ]
  have hv : shiftedPiece z piece (i-z) = piece i := by unfold shiftedPiece; rw [hzI]
  rw [hv,show norm (piece i) (Exp.exp width) = piece i from ite_eq_left hw]
  congr 1
  rw [← hk,prefix_concat]
  congr 1
  · apply prefix_congr
    intro j _
    unfold shiftedPiece
    rw [add_assoc,hh]
  · apply prefix_congr
    intro j _
    unfold shiftedPiece
    rw [hz]

end TruthLib.EAWordScan
