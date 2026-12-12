import TruthLib.EAFieldLexer

/-! The arithmetic inverse of a padded field embedded in a binary word.
There is no externally standard limit on the width or offsets. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem slice_eq_div_mod (s off w : V) :
    slice s off w = (s / Exp.exp off) % Exp.exp w := by
  symm
  apply (slice_eq_iff s off w _).2
  refine ⟨Arithmetic.mod_lt _ (EA.exp_pos _),?_⟩
  intro i hi
  change LenBit (Exp.exp i) ((s / Exp.exp off) % Exp.exp w) ↔
    LenBit (Exp.exp (off+i)) s
  have hdiv : 2 * Exp.exp i ∣ Exp.exp w := by
    refine ⟨Exp.exp (w-(i+1)),?_⟩
    rw [←EA.exp_succ,←EA.exp_add,add_tsub_self_of_le (lt_iff_succ_le.mp hi)]
  rw [LenBit.mod hdiv,LenBit.iff_rem,LenBit.iff_rem,
    EA.exp_add,Arithmetic.div_mul]

/-- Reading a field from between arbitrary prefix and suffix payloads
returns exactly that field, retaining its separately specified width. -/
theorem slice_embedded {pre field tail w off : V} (hf : field < Exp.exp w) (ht : tail < Exp.exp off) :
    slice ((pre*Exp.exp w+field)*Exp.exp off+tail) off w = field := by
  rw [slice_eq_div_mod,Arithmetic.div_mul_add _ _ ht,Arithmetic.mod_mul_add_of_lt _ _ hf]

/-- A left-to-right scanner sees the same field when the width counts
prefix, field, and suffix. The leading marker stays in the prefix. -/
theorem frontField_embedded {pre field tail a w off : V} (hf : field < Exp.exp w) (ht : tail < Exp.exp off) :
    frontField ((pre*Exp.exp w+field)*Exp.exp off+tail) (a+w+off) a w = field := by
  unfold frontField
  have h : a+w+off-(a+w) = off := by rw [add_comm (a+w) off, add_tsub_cancel_right]
  rw [h,slice_embedded hf ht]

open EAStrings

/-- Exact arithmetic concatenation in the leading-one representation. -/
theorem append_eq_mul_payload {a b : V} (ha : 0 < a) (hb : 0 < b) :
    append a b = a * Exp.exp (log b) + (b - Exp.exp (log b)) := by
  let m := log b
  have hle : Exp.exp m ≤ b := exp_log_le_self hb
  have hlt : b - Exp.exp m < Exp.exp m := by
    apply (tsub_lt_iff_left hle).mpr
    rw [←two_mul]
    exact lt_two_mul_exponential_log hb
  have h : block m (b - Exp.exp m) = b := by
    unfold block
    exact add_tsub_self_of_le hle
  exact (congrArg (append a) h).symm.trans (append_block ha hlt)

theorem packet_field_after_append {pre field tail w : V}
    (hp : 0 < pre) (ht : 0 < tail) (hf : field < Exp.exp w) :
    let s := append (append pre (block w field)) tail
    frontField s (log s) (log pre) w = field := by
  dsimp only
  have hpre := append_pos pre (block w field)
  have hh : log (append (append pre (block w field)) tail) = log pre + w + log tail := by
    rw [log_append hpre ht,log_append hp (block_pos _ _),log_block hf]
  rw [hh,append_eq_mul_payload hpre ht,append_block hp hf]
  apply frontField_embedded hf
  apply (tsub_lt_iff_left (exp_log_le_self ht)).mpr
  rw [←two_mul]
  exact lt_two_mul_exponential_log ht

/-- Inversion of raw encoding for any non-name token, at any internal
position and with an arbitrary positive suffix. -/
theorem lex_constant_token {pre tail tag : V} (hp : 0 < pre) (ht : 0 < tail)
    (htag : tag ≤ 10) (hwidth : tag < Exp.exp 4) (hn : ¬ nameTag tag) :
    let s := append (append pre (block 4 tag)) tail
    lexStep s (log s) (log pre) = ⟪log pre+4,⟪tag,0⟫⟫ := by
  dsimp only
  let s := append (append pre (block 4 tag)) tail
  have hfield : frontField s (log s) (log pre) 4 = tag :=
    packet_field_after_append hp ht hwidth
  have hwidth' : log pre+4 ≤ log s := by
    unfold s
    rw [log_append (append_pos _ _) ht,log_append hp (block_pos _ _),log_block hwidth]
    exact le_self_add
  change lexStep s (log s) (log pre) = _
  simp [lexStep,hfield,hwidth',htag,hn]

/-- Convert a left-to-right bit inside a field to the corresponding
least-significant-bit index of its extracted payload. -/
theorem frontBit_iff_field {s m a w j : V} (hw : a+w ≤ m) (hj : j < w) :
    frontBit s m (a+j) ↔ (w-(j+1)) ∈ frontField s m a w := by
  have hj' : j+1 ≤ w := lt_iff_succ_le.mp hj
  have hr : w-(j+1) < w := by
    exact tsub_lt_self (lt_of_le_of_lt zero_le hj) (lt_of_le_of_lt zero_le (lt_add_one j))
  have bit := frontField_bits (s := s) (m := m) (start := a) hr
  have d : m - (a + (j+1)) = m - (a+w) + (w-(j+1)) := by
    have hm : a+w+(m-(a+w))=m := add_tsub_self_of_le hw
    have hw' : j+1+(w-(j+1))=w := add_tsub_self_of_le hj'
    have h : (a + (j+1)) + (m-(a+w)+(w-(j+1))) = m := by
      calc
        _ = a + (j+1+(w-(j+1))) + (m-(a+w)) := by ring
        _ = m := by rw [hw',hm]
    calc
      m - (a+(j+1)) = ((a+(j+1))+(m-(a+w)+(w-(j+1)))) - (a+(j+1)) :=
        congrArg (fun x => x-(a+(j+1))) h.symm
      _ = m-(a+w)+(w-(j+1)) := by rw [add_comm (a+(j+1)),add_tsub_cancel_right]
  unfold frontBit
  rw [add_assoc,d]
  exact bit.symm

private noncomputable def unaryOnes (k : V) : V := block k (EA.under k)
private noncomputable def zeroMarker (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] : V :=
  block 1 0

/-- Literal encoding of a name-carrying token, excluding optional preceding
and following words. The name width is fixed by the chosen payload. -/
noncomputable def namedToken (tag k payload : V) : V :=
  append (append (append (block 4 tag) (unaryOnes k)) (zeroMarker V)) (block k payload)

/-- A token carrying a canonical name re-scans to the very same tag and
name, at any internal cursor. Leading payload zeros are excluded by the
stated condition; width zero encodes index zero. -/
theorem lex_named_token {pre tail tag k payload : V} (hp : 0 < pre) (ht : 0 < tail)
    (htag : tag ≤ 10) (hwidth : tag < Exp.exp 4) (hn : nameTag tag)
    (hval : payload < Exp.exp k) (hcanonical : k=0 ∨ k-1 ∈ payload) :
    let s := append (append pre (namedToken tag k payload)) tail
    lexStep s (log s) (log pre) =
      ⟪log pre+4+k+1+k,⟪tag,payload⟫⟫ := by
  let a := log pre
  let p1 := append pre (block 4 tag)
  let p2 := append p1 (unaryOnes k)
  let p3 := append p2 (zeroMarker V)
  let p4 := append p3 (block k payload)
  let s := append p4 tail
  let t := log s
  have runWidth : EA.under k < Exp.exp k := pred_lt_self_of_pos (exp_pos _)
  have p1pos : 0 < p1 := append_pos _ _
  have p2pos : 0 < p2 := append_pos _ _
  have p3pos : 0 < p3 := append_pos _ _
  have p4pos : 0 < p4 := append_pos _ _
  have p1len : log p1 = a+4 := by
    unfold p1 a
    rw [log_append hp (block_pos _ _),log_block hwidth]
  have p2len : log p2 = a+4+k := by
    unfold p2 unaryOnes
    rw [log_append p1pos (block_pos _ _),p1len,log_block runWidth]
  have p3len : log p3 = a+4+k+1 := by
    unfold p3 zeroMarker
    rw [log_append p2pos (block_pos _ _),p2len,log_block (by simp : (0:V)<Exp.exp 1)]
  have p4len : log p4 = a+4+k+1+k := by
    unfold p4
    rw [log_append p3pos (block_pos _ _),p3len,log_block hval]
  have totalLen : t = a+4+k+1+k+log tail := by
    unfold t s
    rw [log_append p4pos ht,p4len]
  have suffix3 : s = append p3 (append (block k payload) tail) := by
    unfold s p4
    exact append_assoc p3pos (block_pos _ _) ht
  have suffix2 : s = append p2 (append (zeroMarker V) (append (block k payload) tail)) := by
    rw [suffix3]
    unfold p3
    exact append_assoc p2pos (block_pos _ _) (append_pos _ _)
  have suffix1 : s = append p1 (append (unaryOnes k)
      (append (zeroMarker V) (append (block k payload) tail))) := by
    rw [suffix2]
    unfold p2
    exact append_assoc p1pos (block_pos _ _) (append_pos _ _)
  have evtag : frontField s t a 4 = tag := by
    unfold t a
    rw [suffix1]
    exact packet_field_after_append hp (append_pos _ _) hwidth
  have evrun : frontField s t (a+4) k = EA.under k := by
    rw [←p1len]
    unfold t
    rw [suffix2]
    exact packet_field_after_append p1pos (append_pos _ _) runWidth
  have evmark : frontField s t (a+4+k) 1 = 0 := by
    rw [←p2len]
    unfold t
    rw [suffix3,show p3 = append p2 (block 1 0) from rfl]
    exact packet_field_after_append p2pos (append_pos _ _) (by simp)
  have evp : frontField s t (a+4+k+1) k = payload := by
    rw [←p3len]
    exact packet_field_after_append p3pos ht hval
  have hun : a+4 ≤ t := by rw [totalLen]; exact le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))
  have hrun : a+4+k ≤ t := by rw [totalLen]; exact le_trans le_self_add (le_trans le_self_add le_self_add)
  have hnext : a+4+k+1+k ≤ t := by rw [totalLen]; exact le_self_add
  have hk : k < t-(a+4) := by
    apply lt_tsub_iff_right.2
    rw [add_comm k (a+4)]
    exact (lt_add_one _).trans_le (le_trans le_self_add hnext)
  have evzero : ¬ frontBit s t (a+4+k) := by
    have h := frontBit_iff_field (s := s) (a := a+4+k) (j := 0) (w := 1)
      ((le_trans le_self_add hnext) : a+4+k+1 ≤ t) (by simp)
    simpa [evmark] using not_congr h
  have evones (j : V) (hj : j < k) : frontBit s t (a+4+j) := by
    apply (frontBit_iff_field hrun hj).2
    rw [evrun, EA.mem_under_iff]
    exact tsub_lt_self (lt_of_le_of_lt zero_le hj)
      (lt_of_le_of_lt zero_le (lt_add_one j))
  have eh : firstStop s t (a+4) = k := by
    symm
    apply (firstStop_eq_iff s t (a+4) k).2
    refine ⟨hk.le,Or.inr evzero,?_⟩
    intro j hj bad
    rcases bad with hj' | bad
    · exact (hj.trans hk).ne hj'
    · exact bad (evones j hj)
  have leading : k=0 ∨ frontBit s t (a+4+k+1) := by
    rcases hcanonical with h0 | hmem
    · exact Or.inl h0
    · by_cases h0 : k=0
      · exact Or.inl h0
      · have hk0 : 0 < k := pos_iff_ne_zero.mpr h0
        right
        have h : frontBit s t (a+4+k+1) ↔ k-1 ∈ payload := by
          simpa [evp] using (frontBit_iff_field (s := s) (a := a+4+k+1) (j := 0) hnext hk0)
        exact h.mpr hmem
  have s_eq : s = append (append pre (namedToken tag k payload)) tail := by
    apply congrArg (fun x : V => append x tail)
    unfold p4 p3 p2 p1 namedToken unaryOnes zeroMarker
    rw [append_assoc hp (block_pos _ _) (block_pos _ _),
      append_assoc hp (append_pos _ _) (block_pos _ _),
      append_assoc hp (append_pos _ _) (block_pos _ _)]
  dsimp only
  rw [←s_eq]
  change lexStep s t a = _
  simp [lexStep,evtag,hun,htag,hn,eh,hk,hnext,leading,evp]
  rfl

end TruthLib.EAFieldLexer
