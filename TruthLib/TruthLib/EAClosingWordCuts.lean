import TruthLib.EALexicalSliceStep

/-! Reassembling adjacent raw substrings, including all their leading
zero payload bits. No well-formedness of the enclosed token is needed. -/
namespace TruthLib.EAClosingWordCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EAFieldLexer
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem word_ext {p q w : V} (hp : 0 < p) (hq : 0 < q)
    (wl : log p = w) (wr : log q = w)
    (bits : ∀ j < w, frontBit p w j ↔ frontBit q w j) : p=q := by
  apply EA.mem_ext
  intro k
  rcases lt_trichotomy k w with hk | he | hg
  · have hk1 : k+1 ≤ w := lt_iff_succ_le.mp hk
    let j := w-(k+1)
    have hj : j < w := tsub_lt_self (zero_le.trans_lt hk) (zero_le.trans_lt (lt_add_one k))
    have hc : j+(k+1)=w := sub_add_self_of_le hk1
    have back : w-(j+1)=k := by
      have hs : k+(j+1)=w := by calc
        _ = j+(k+1) := by ring
        _ = _ := hc
      rw [←hs,add_tsub_cancel_right]
    simpa [frontBit,back] using bits j hj
  · subst k
    exact iff_of_true (wl ▸ log_mem_of_pos hp) (wr ▸ log_mem_of_pos hq)
  · have hbound : w+1 ≤ k := lt_iff_succ_le.mp hg
    have pbound := (EA.lt_exp_iff.mp (code_lt hp))
    have qbound := (EA.lt_exp_iff.mp (code_lt hq))
    exact iff_of_false (fun hm => (pbound k hm).not_ge (wl.symm ▸ hbound))
      (fun hm => (qbound k hm).not_ge (wr.symm ▸ hbound))

theorem cut_pos (s m a w : V) : 0 < cutWord s m a w := block_pos _ _
theorem cut_width (s m a w : V) : log (cutWord s m a w) = w := log_block (frontField_lt ..)

theorem cut_empty (s m a : V) : cutWord s m a 0 = 1 := by
  have h := frontField_lt s m a 0
  have hz : frontField s m a 0 = 0 := by simpa using h
  simp [cutWord,block,hz]

theorem cut_whole {s : V} (hs : 0 < s) : cutWord s (log s) 0 (log s)=s := by
  have h : FieldEmbedding (cutWord s (log s) 0 (log s)) (log s) s (log s) 0 :=
    cutWord_embedding (by simp)
  apply word_ext (cut_pos ..) hs (cut_width ..) rfl
  intro j hj
  simpa using (h.frontBit_iff hj).symm

theorem cut_concat {s m a u v : V} (h : a+(u+v) ≤ m) :
    append (cutWord s m a u) (cutWord s m (a+u) v) = cutWord s m a (u+v) := by
  let l := cutWord s m a u
  let r := cutWord s m (a+u) v
  let z := cutWord s m a (u+v)
  have hl : FieldEmbedding l u s m a := cutWord_embedding ((show a+u ≤ a+(u+v) by
    simp [←add_assoc]).trans h)
  have hr : FieldEmbedding r v s m (a+u) := cutWord_embedding (by simpa only [add_assoc] using h)
  have hz : FieldEmbedding z (u+v) s m a := cutWord_embedding h
  have h₁ := append_left_embedding (cut_pos s m a u) (cut_pos s m (a+u) v)
  have h₂ := append_right_embedding (cut_pos s m a u) (cut_pos s m (a+u) v)
  have hw : log (append l r) = u+v := by
    rw [log_append (cut_pos ..) (cut_pos ..),cut_width,cut_width]
  change append l r = z
  apply word_ext (append_pos ..) (cut_pos ..) hw (cut_width ..)
  intro j hj
  by_cases hju : j < u
  · have P := h₁.frontBit_iff (show j < log l by rwa [cut_width])
    change frontBit (append l r) (log (append l r)) (0+j) ↔ frontBit l (log l) j at P
    rw [zero_add,hw,cut_width] at P
    exact P.trans ((hl.frontBit_iff hju).symm.trans (hz.frontBit_iff hj))
  · have huj : u ≤ j := le_of_not_gt hju
    have hjv : j-u < v := (tsub_lt_iff_left huj).mpr (by simpa [add_comm] using hj)
    have ju : u+(j-u)=j := add_tsub_self_of_le huj
    have P := h₂.frontBit_iff (show j-u < log r by rwa [cut_width])
    change frontBit (append l r) (log (append l r)) (log l+(j-u)) ↔ frontBit r (log r) (j-u) at P
    rw [hw,cut_width,cut_width,ju] at P
    have H := hr.frontBit_iff hjv
    rw [add_assoc,ju] at H
    exact P.trans (H.symm.trans (hz.frontBit_iff hj))

end TruthLib.EAClosingWordCuts
