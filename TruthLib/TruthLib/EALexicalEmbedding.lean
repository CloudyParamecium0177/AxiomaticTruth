import TruthLib.EABitFieldRoundTrip

/-! An already-valid token stays literally the same after embedding its
packet in a larger packet. All offsets and widths are internal to EA. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- All fields fitting inside a source interval are read without change. -/
def FieldEmbedding (s m t n a : V) : Prop :=
  a+m ≤ n ∧ ∀ i w, i+w ≤ m → frontField t n (a+i) w = frontField s m i w

private theorem add_sub_suffix {x y z : V} (h : x ≤ y) :
    y+z-x = z+(y-x) := by
  rw [add_comm y z,add_tsub_assoc_of_le h]

private theorem payload_lt {p : V} (h : 0 < p) : p-Exp.exp (log p) < Exp.exp (log p) := by
  apply (tsub_lt_iff_left (exp_log_le_self h)).mpr
  rw [← two_mul]
  exact lt_two_mul_exponential_log h

theorem append_left_embedding {p q : V} (hp : 0 < p) (hq : 0 < q) :
    FieldEmbedding p (log p) (append p q) (log (append p q)) 0 := by
  refine ⟨by rw [log_append hp hq,zero_add]; exact le_self_add, ?_⟩
  intro i w h
  unfold frontField
  rw [zero_add,log_append hp hq,add_sub_suffix h,
    slice_eq_div_mod,slice_eq_div_mod,EA.exp_add,Arithmetic.div_mul,
    append_eq_mul_payload hp hq, Arithmetic.div_mul_add _ _ (payload_lt hq)]

/-- A field strictly internal to the right packet cannot read either the
left packet's payload or the discarded right packet marker. -/
theorem append_right_embedding {p q : V} (hp : 0 < p) (hq : 0 < q) :
    FieldEmbedding q (log q) (append p q) (log (append p q)) (log p) := by
  refine ⟨by rw [log_append hp hq],?_⟩
  intro i w h
  have hsum : log p + log q - (log p + i + w) = log q - (i+w) := by
    rw [add_assoc, add_tsub_add_eq_tsub_left]
  unfold frontField
  rw [log_append hp hq,hsum,slice_eq_div_mod,slice_eq_div_mod]
  let off := log q - (i+w)
  let v := Exp.exp off
  let B := Exp.exp w
  have hOff : log q = off+w+i := by
    change log q = log q-(i+w)+w+i
    rw [add_assoc,add_comm w i,sub_add_self_of_le h]
  have hPow : Exp.exp (log q) = (Exp.exp i*B)*v := by
    rw [hOff,EA.exp_add,EA.exp_add]
    simp [B,v,mul_assoc,mul_comm]
  have hword : append p q = ((p-1)* (Exp.exp i*B))*v+q := by
    rw [append_eq_mul_payload hp hq]
    have hSplit : Exp.exp (log q) + (q-Exp.exp (log q)) = q :=
      add_tsub_self_of_le (exp_log_le_self hq)
    calc
      _ = (p-1)*Exp.exp (log q) + (Exp.exp (log q) + (q-Exp.exp (log q))) := by
        have he : (p-1)*(Exp.exp (log q)) + Exp.exp (log q) = p*Exp.exp (log q) := by
          calc
            _ = ((p-1)+1)*Exp.exp (log q) := by rw [add_mul,one_mul]
            _ = _ := by rw [sub_add_self_of_le (pos_iff_one_le.mp hp)]
        rw [← add_assoc,he]
      _ = _ := by rw [hSplit,hPow,← mul_assoc]
  change ((append p q)/v)%B = (q/v)%B
  rw [hword,Arithmetic.div_mul_add_self _ _ (EA.exp_pos off),←mul_assoc,
    Arithmetic.mod_mul_add _ _ (EA.exp_pos w)]

theorem FieldEmbedding.frontBit_iff {s m t n a : V} (h : FieldEmbedding s m t n a)
    {j : V} (hj : j < m) : frontBit t n (a+j) ↔ frontBit s m j := by
  have hf := h.2 j 1 (lt_iff_succ_le.mp hj)
  have h₁ := frontField_bits (s := s) (m := m) (start := j) (i := 0) (width := 1) (by simp)
  have h₂ := frontField_bits (s := t) (m := n) (start := a+j) (i := 0) (width := 1) (by simp)
  unfold frontBit
  simp only [add_zero] at h₁ h₂
  exact h₂.symm.trans ((iff_of_eq (congrArg (fun q => (0:V) ∈ q) hf)).trans h₁)

private theorem shift_stop {s m t n a j k : V} (h : FieldEmbedding s m t n a)
    (hk : k < m-j) (hf : k = firstStop s m j) : k = firstStop t n (a+j) := by
  have hJM : j ≤ m := by
    by_contra hh
    have hz : m-j = 0 := tsub_eq_zero_of_le (le_of_not_ge hh)
    simp [hz] at hk
  have hJK : j+k < m := by
    have hh := add_lt_add_right hk j
    rwa [add_tsub_self_of_le hJM] at hh
  have hbound : a+(j+k) < n :=
    (add_lt_add_right hJK a).trans_le h.1
  have hK : k < n-(a+j) := by
    have hAJ : a+j ≤ n := (add_le_add_right hJM a).trans h.1
    have hh : (a+j)+k < (a+j)+(n-(a+j)) := by
      simpa [add_tsub_self_of_le hAJ,add_assoc] using hbound
    exact lt_of_add_lt_add_left hh
  have hh := firstStop_delimiter (s := s) (m := m) (start := j) (hf ▸ hk)
  rw [← hf] at hh
  apply (firstStop_eq_iff _ _ _ _).mpr
  refine ⟨hK.le,Or.inr ?_,?_⟩
  · have hn : ¬frontBit s m (j+k) := hh.1
    rw [add_assoc,h.frontBit_iff hJK]
    exact hn
  · intro l hl hstop
    rcases hstop with he | hz
    · exact (ne_of_lt (hl.trans hK)) he
    · apply hz
      rw [add_assoc,h.frontBit_iff ((add_lt_add_right hl j).trans hJK)]
      exact hh.2 _ hl

/-- Every successful lexical row is transported exactly through a field
embedding. Failed rows are intentionally not asserted to transport:
additional suffix bits can complete an otherwise truncated token. -/
theorem FieldEmbedding.lexStep_success {s m t n a j : V} (h : FieldEmbedding s m t n a)
    (hs : lexStep s m j ≠ 0) :
    lexStep t n (a+j) = ⟪a+π₁ (lexStep s m j),π₂ (lexStep s m j)⟫ := by
  let tag := frontField s m j 4
  have hg : j+4 ≤ m ∧ tag ≤ 10 := by
    by_contra hh
    exact hs (by simp [lexStep,tag,hh])
  have ht : frontField t n (a+j) 4 = tag := h.2 _ _ hg.1
  have hGTe : a+j+4 ≤ n := by
    simpa only [add_assoc] using (add_le_add_right hg.1 a).trans h.1
  have hgT : a+j+4 ≤ n ∧ tag ≤ 10 := ⟨hGTe,hg.2⟩
  by_cases hn : nameTag tag
  · let k := firstStop s m (j+4)
    let v := j+4+k+1
    have hs' : k < m-(j+4) ∧ v+k ≤ m ∧ (k = 0 ∨ frontBit s m v) := by
      by_contra hh
      exact hs (by simp [lexStep,tag,k,v,hg,hn,hh])
    have hk := shift_stop h hs'.1 (rfl : k = firstStop s m (j+4))
    have hk' : firstStop t n (a+j+4) = k := by simpa [add_assoc] using hk.symm
    have hv : a+j+4+k+1 = a+v := by simp [v,add_assoc]
    have hBound : k < n-(a+j+4) := by
      have old := add_lt_add_right hs'.1 (j+4)
      rw [add_tsub_self_of_le hg.1] at old
      have hh := (add_lt_add_right old a).trans_le h.1
      have hu : (a+j+4)+k < (a+j+4)+(n-(a+j+4)) := by
        rw [add_tsub_self_of_le hgT.1]
        simpa only [add_assoc] using hh
      exact lt_of_add_lt_add_left hu
    have hNew : (a+v)+k ≤ n := by
      simpa only [add_assoc] using (add_le_add_right hs'.2.1 a).trans h.1
    have hbit : k = 0 ∨ frontBit t n (a+v) := by
      rcases hs'.2.2 with hz | hb
      · exact .inl hz
      · by_cases hz : k=0
        · exact .inl hz
        · exact .inr ((h.frontBit_iff ((lt_add_of_pos_right v (pos_iff_ne_zero.mpr hz)).trans_le hs'.2.1)).mpr hb)
    have hpay : frontField t n (a+v) k = frontField s m v k := h.2 _ _ hs'.2.1
    have hSrc : lexStep s m j = ⟪v+k,⟪tag,frontField s m v k⟫⟫ := by
      unfold lexStep
      dsimp only
      rw [ite_eq_left hg,ite_eq_left hn,ite_eq_left hs']
    rw [hSrc]
    unfold lexStep
    dsimp only
    rw [ht,ite_eq_left hgT,ite_eq_left hn,hk',hv,
      ite_eq_left (And.intro hBound (And.intro hNew hbit)),hpay]
    simp [add_assoc]
  · have hSrc : lexStep s m j = ⟪j+4,⟪tag,0⟫⟫ := by
      unfold lexStep
      dsimp only
      rw [ite_eq_left hg,ite_eq_right hn]
    rw [hSrc]
    unfold lexStep
    dsimp only
    rw [ht,ite_eq_left hgT,ite_eq_right hn]
    simp [add_assoc]

end TruthLib.EAFieldLexer
