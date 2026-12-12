import TruthLib.EALexicalEmbedding

/-! Internally bounded extraction of a lexical interval. The converse transport
requires that the original successful token ends inside the selected interval. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def cutWord (s m a w : V) : V := block w (frontField s m a w)

theorem cutWord_embedding {s m a w : V} (h : a+w ≤ m) :
    FieldEmbedding (cutWord s m a w) w s m a := by
  refine ⟨h,?_⟩
  intro i v hi
  symm
  apply (slice_eq_iff s (m-(a+i+v)) v _).mpr
  refine ⟨frontField_lt _ _ _ _, ?_⟩
  intro k hk
  have hkw : w-(i+v)+k < w := by
    calc
      _ < w-(i+v)+v := add_lt_add_right hk _
      _ ≤ w-(i+v)+(i+v) := add_le_add_right le_add_self _
      _ = w := sub_add_self_of_le hi
  rw [frontField_bits hk, cutWord, bit_block (frontField_lt _ _ _ _) hkw, frontField_bits hkw]
  have hEq : m-(a+w)+(w-(i+v)+k) = m-(a+i+v)+k := by
    have hA : a+i+v ≤ a+w := by simpa only [add_assoc] using add_le_add_right hi a
    have hB : (a+w)-(a+i+v) = w-(i+v) := by rw [add_assoc,add_tsub_add_eq_tsub_left]
    rw [← add_assoc,← hB,tsub_add_tsub_cancel h hA]
  rw [hEq]

private theorem firstStop_back {s m t n a u k : V} (h : FieldEmbedding s m t n a)
    (hu : u+k < m) (hk : k = firstStop t n (a+u)) :
    k = firstStop s m u := by
  have hum : u ≤ m := le_of_lt ((le_self_add : u ≤ u+k).trans_lt hu)
  have hg : k < m-u := by
    have g : u+k < u+(m-u) := by rwa [add_tsub_self_of_le hum]
    exact lt_of_add_lt_add_left g
  have hbig : k < n-(a+u) := by
    have hau : a+u ≤ n := (add_le_add_right hum a).trans h.1
    have hh : (a+u)+k < (a+u)+(n-(a+u)) := by
      rw [add_tsub_self_of_le hau,add_assoc]
      exact (add_lt_add_right hu a).trans_le h.1
    exact lt_of_add_lt_add_left hh
  have hd := firstStop_delimiter (s := t) (m := n) (start := a+u) (hk ▸ hbig)
  rw [← hk] at hd
  apply (firstStop_eq_iff _ _ _ _).mpr
  refine ⟨hg.le,.inr ?_,?_⟩
  · intro hb
    apply hd.1
    rw [add_assoc,h.frontBit_iff hu]
    exact hb
  · intro l hl hlstop
    rcases hlstop with he | hz
    · exact (ne_of_lt (hl.trans hg)) he
    · have hb := hd.2 l hl
      rw [add_assoc,h.frontBit_iff ((add_lt_add_right hl u).trans hu)] at hb
      exact hz hb

/-- Successful large-packet lexing can be reflected to a field window
when it does not read beyond the end. The position is translated back
literally, and the entire token is unchanged. -/
theorem FieldEmbedding.lexStep_back {s m t n a j : V} (h : FieldEmbedding s m t n a)
    (hs : lexStep t n (a+j) ≠ 0)
    (hend : π₁ (lexStep t n (a+j)) ≤ a+m) :
    lexStep t n (a+j) = ⟪a+π₁ (lexStep s m j),π₂ (lexStep s m j)⟫ ∧
    lexStep s m j ≠ 0 := by
  let u := j+4
  let t₀ := frontField t n (a+j) 4
  have hg : a+j+4 ≤ n ∧ t₀ ≤ 10 := by
    by_contra hh
    exact hs (by simp [lexStep,t₀,hh])
  by_cases ht : nameTag t₀
  · let k := firstStop t n (a+u)
    let v := u+k+1
    have hK : firstStop t n (a+j+4) = k := by simp [k,u,add_assoc]
    have hV : a+j+4+k+1 = a+v := by simp [v,u,add_assoc]
    have hgood : k < n-(a+j+4) ∧ a+v+k ≤ n ∧ (k=0 ∨ frontBit t n (a+v)) := by
      by_contra hh
      exact hs (by simp [lexStep,t₀,hg,ht,hK,hV,hh])
    have hex : lexStep t n (a+j) = ⟪a+v+k,⟪t₀,frontField t n (a+v) k⟫⟫ := by
      simp [lexStep,t₀,hg,ht,hK,hV,hgood]
    have hm : v+k ≤ m := by
      rw [hex,pi₁_pair,add_assoc] at hend
      exact le_of_add_le_add_left hend
    have hv : u+k < m := (lt_add_one (u+k)).trans_le (le_self_add.trans hm)
    have hu : u ≤ m := le_of_lt (le_self_add.trans_lt hv)
    have hsmall : k < m-u := by
      have hh : u+k < u+(m-u) := by rwa [add_tsub_self_of_le hu]
      exact lt_of_add_lt_add_left hh
    have htag : frontField s m j 4 = t₀ := (h.2 j 4 hu).symm
    have hstop := firstStop_back h hv (rfl : k = firstStop t n (a+u))
    have hbit : k=0 ∨ frontBit s m v := by
      by_cases hz : k=0
      · exact .inl hz
      · exact .inr ((h.frontBit_iff ((lt_add_of_pos_right v (pos_iff_ne_zero.mpr hz)).trans_le hm)).mp
          (hgood.2.2.resolve_left hz))
    have he : lexStep s m j = ⟪v+k,⟪t₀,frontField s m v k⟫⟫ := by
      have hsm := And.intro hsmall (And.intro hm hbit)
      have hsmg := And.intro hu hg.2
      unfold lexStep
      dsimp only
      change k = firstStop s m (j+4) at hstop
      rw [htag,ite_eq_left hsmg,ite_eq_left ht,← hstop,ite_eq_left hsm]
    have hne : lexStep s m j ≠ 0 := by
      intro hz
      have hz' := congrArg (fun x : V => π₁ x) (he.symm.trans hz)
      rw [pi₁_pair,show π₁ (0:V) = 0 from le_antisymm (pi₁_le_self _) zero_le] at hz'
      exact ((lt_add_one (u+k)).trans_le le_self_add).not_ge (hz'.symm ▸ zero_le)
    exact ⟨h.lexStep_success hne,hne⟩
  · have hex : lexStep t n (a+j) = ⟪a+j+4,⟪t₀,0⟫⟫ := by simp [lexStep,t₀,hg,ht]
    have hm : j+4 ≤ m := by
      rw [hex,pi₁_pair,add_assoc] at hend
      exact le_of_add_le_add_left hend
    have htag : frontField s m j 4 = t₀ := (h.2 j 4 hm).symm
    have he : lexStep s m j = ⟪j+4,⟪t₀,0⟫⟫ := by
      have hg' := And.intro hm hg.2
      simp [lexStep,htag,hg',ht]
    have hne : lexStep s m j ≠ 0 := by
      intro hz
      have hz' := congrArg (fun x : V => π₁ x) (he.symm.trans hz)
      rw [pi₁_pair,show π₁ (0:V) = 0 from le_antisymm (pi₁_le_self _) zero_le] at hz'
      exact (lt_add_of_pos_right j (show (0:V)<4 by simp)).not_ge (hz'.symm ▸ zero_le)
    exact ⟨h.lexStep_success hne,hne⟩
end TruthLib.EAFieldLexer
