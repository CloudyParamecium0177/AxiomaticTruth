import TruthLib.EARawTypedConstructors
import TruthLib.EATermValueEmbedding

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

open TruthLib.EATypedTermValues

theorem raw_value_unary_children (e : V) {h s t n : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n 1) :
    let cs := tokenize (append h s) (log (append h s)) (1+n)
    tag cs n = t ∧
      value cs e (left cs n) = value (tokenize s (log s) n) e (n-1) := by
  let cs := tokenize (append h s) (log (append h s)) (1+n)
  obtain ⟨eh,es⟩ := rawConcat_embeddings hh.1 hs.1
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have hb : n-1 < EA.lh (tokenize s (log s) n) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hs.2.1
  have hF := es.termValue_typed e _ hb hs.2.2.2
  exact ⟨by simpa only [add_zero] using (eh.tag_eq base0).trans hh.2.2,
    by simpa only [zero_add,left] using hF⟩

theorem raw_value_binary_children (e : V) {h p q t u v : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u 1) (hq : ParsedPacket q v 1) :
    let m := u+v
    let b := append p q
    let cs := tokenize (append h b) (log (append h b)) (1+m)
    tag cs m = t ∧ 1 < endpoint cs (left cs m) ∧
      value cs e (left cs m) = value (tokenize p (log p) u) e (u-1) ∧
      value cs e (right cs m) = value (tokenize q (log q) v) e (v-1) := by
  let m := u+v
  let b := append p q
  let bs := tokenize b (log b) m
  let cs := tokenize (append h b) (log (append h b)) (1+m)
  obtain ⟨ep,eq⟩ := rawConcat_embeddings hp.1 hq.1
  obtain ⟨eh,eb⟩ := rawConcat_embeddings hh.1 (rawConcat_complete hp.1 hq.1)
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have htag : tag cs m = t := by simpa only [add_zero] using (eh.tag_eq base0).trans hh.2.2
  have hL0 : u-1 < EA.lh (tokenize p (log p) u) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hp.2.1
  have hR0 : v-1 < EA.lh (tokenize q (log q) v) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hq.2.1
  have hidx : v+(u-1) = m-1 := by
    unfold m; rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hp.2.1)]
  have hLp := ep.subtree _ hL0 (hp.2.2.2.symm ▸ (by simp : (1:V) ≠ 0))
  have hRp := eq.subtree _ hR0 (hq.2.2.2.symm ▸ (by simp : (1:V) ≠ 0))
  have hLs : sort bs (m-1) = 1 := by simpa [bs,b,m,hidx,hp.2.2.2] using hLp.1
  have hLe : endpoint bs (m-1) = v+1 := by simpa [bs,b,m,hidx,hp.2.2.1] using hLp.2
  have hRs : sort bs (v-1) = 1 := by simpa [bs,b,m,hq.2.2.2] using hRp.1
  have hm : 0 < m := zero_le.trans_lt (lt_add_of_pos_right u hq.2.1)
  have hLb : m-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hm
  have hRb : v-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]
    exact (pred_lt_self_of_pos hq.2.1).trans_le le_add_self
  have hEL := eb.subtree _ hLb (hLs.symm ▸ (by simp : (1:V) ≠ 0))
  have heL : endpoint cs (left cs m) = v+1 :=
    (by simpa only [zero_add,left] using hEL.2 : endpoint cs (left cs m) = endpoint bs (m-1)).trans hLe
  have hrowR : right cs m = v-1 := by unfold right; rw [heL,← one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  refine ⟨htag,by rw [heL,add_comm v 1]; exact lt_add_of_pos_right 1 hq.2.1,?_,?_⟩
  · have h₁ := (eb.termValue_typed e _ hLb hLs)
    have h₂ := (ep.termValue_typed e _ hL0 hp.2.2.2)
    exact (by simpa only [zero_add,left] using h₁ : value cs e (left cs m) = value bs e (m-1)).trans
      (by simpa only [hidx] using h₂)
  · rw [hrowR]
    have h₁ := (eb.termValue_typed e _ hRb hRs)
    have h₂ := (eq.termValue_typed e _ hR0 hq.2.2.2)
    exact (by simpa only [zero_add] using h₁ : value cs e (v-1) = value bs e (v-1)).trans
      (by simpa only [zero_add] using h₂)

end TruthLib.EATypedPrefix
