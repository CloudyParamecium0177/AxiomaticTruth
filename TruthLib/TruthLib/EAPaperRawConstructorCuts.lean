import TruthLib.EAPaperTransferGuarded
import TruthLib.EALexicalSliceStep

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors TruthLib.EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem boundary_end {s n : V} (hs : RawComplete s n) : boundary s n n = log s := by
  unfold boundary
  rcases hs.2.2 with ⟨rfl,he⟩ | ⟨hn,he⟩
  · simp [he]
  · rw [ite_eq_right hn.ne']
    rw [lexTable_entry (pred_lt_self_of_pos hn)]
    exact he

theorem boundary_append {s t n m : V} (hs : RawComplete s n) (ht : RawComplete t m) :
    boundary (append s t) (n+m) n = log s := by
  unfold boundary
  rcases hs.2.2 with ⟨rfl,he⟩ | ⟨hn,he⟩
  · simp [he]
  · rw [ite_eq_right hn.ne']
    rw [lexTable_entry ((pred_lt_self_of_pos hn).trans_le le_self_add)]
    rw [(rawConcat_rows hs ht).1 _ (pred_lt_self_of_pos hn),pi₁_pair,he]

theorem block_frontField_self {s : V} (hs : 0<s) : block (log s) (frontField s (log s) 0 (log s))=s := by
  have hex : Exp.exp (log s) ≤ s := exp_log_le_self hs
  have hlt : s-Exp.exp (log s)<Exp.exp (log s) := by
    apply (tsub_lt_iff_left hex).mpr
    rw [← two_mul]
    exact lt_two_mul_exponential_log hs
  have hf : frontField s (log s) 0 (log s) = s-Exp.exp (log s) := by
    unfold frontField
    rw [zero_add,tsub_self]
    apply Eq.symm
    apply (slice_eq_iff ..).mpr
    refine ⟨hlt,?_⟩
    intro i hi
    rw [zero_add]
    have he := bit_block hlt hi
    rw [block,add_tsub_self_of_le hex] at he
    exact he.symm
  rw [hf,block,add_tsub_self_of_le hex]

theorem cut_append_right {p q : V} (hp : 0<p) (hq : 0<q) :
    cutWord (append p q) (log (append p q)) (log p) (log q) = q := by
  unfold cutWord
  rw [show frontField (append p q) (log (append p q)) (log p) (log q) =
      frontField q (log q) 0 (log q) from by
      simpa only [add_zero] using (append_right_embedding hp hq).2 0 (log q) (by simp)]
  exact block_frontField_self hq

theorem cut_append_left {p q : V} (hp : 0<p) (hq : 0<q) :
    cutWord (append p q) (log (append p q)) 0 (log p) = p := by
  unfold cutWord
  rw [show frontField (append p q) (log (append p q)) 0 (log p) =
      frontField p (log p) 0 (log p) from by
      simpa only [zero_add] using (append_left_embedding hp hq).2 0 (log p) (by simp)]
  exact block_frontField_self hp

theorem cut_append_middle {h p q : V} (hh : 0<h) (hp : 0<p) (hq : 0<q) :
    cutWord (append h (append p q)) (log (append h (append p q))) (log h) (log p) = p := by
  unfold cutWord
  have he := (append_right_embedding hh (append_pos p q)).2 0 (log p)
    (by rw [zero_add,log_append hp hq]; exact le_self_add)
  rw [add_zero] at he
  rw [he]
  exact cut_append_left hp hq

end TruthLib.EAPaperRawConstructorCuts
