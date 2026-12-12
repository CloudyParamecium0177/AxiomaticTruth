import TruthLib.EATypedTokenEmbedding

/-! Typed parsing rules for actual raw prefix-word constructors. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Exactly one full typed tree covers all tokens of a complete packet. -/
def ParsedPacket (s n k : V) : Prop :=
  RawComplete s n ∧ 0 < n ∧
    endpoint (tokenize s (log s) n) (n-1) = 1 ∧ sort (tokenize s (log s) n) (n-1) = k

def HeadPacket (s a tagId : V) : Prop :=
  RawComplete s 1 ∧ arity (tokenize s (log s) 1) 0 = a ∧ tag (tokenize s (log s) 1) 0 = tagId

theorem parsed_leaf {s t : V} (h : HeadPacket s 0 t) : ParsedPacket s 1 1 := by
  refine ⟨h.1,by simp,?_,?_⟩
  · have he := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h.2.1
    simpa [endpoint] using he
  · simpa using sort_leaf h.2.1

/-- Exact unary-constructor parsing, with the same header and complete
body. A successor expects a term; all other unary tags expect formulas. -/
theorem parsed_unary {h s t n k : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k = if t=2 then 1 else 2) :
    ParsedPacket (append h s) (1+n) k := by
  have rootId : 1+n-1 = n := by rw [add_comm,add_tsub_cancel_right]
  let p := append h s
  let ts := tokenize p (log p) (1+n)
  obtain ⟨eh,es⟩ := rawConcat_embeddings hh.1 hs.1
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have har : arity ts n = 1 := by simpa [ts,p,add_zero] using (eh.arity_eq base0).trans hh.2.1
  have htag : tag ts n = t := by simpa [ts,p,add_zero] using (eh.tag_eq base0).trans hh.2.2
  have hb : n-1 < EA.lh (tokenize s (log s) n) := by
    rw [(tokenize_table _ _ _).2]
    exact pred_lt_self_of_pos hs.2.1
  have hk0 : k ≠ 0 := by rw [hk]; split <;> simp
  obtain ⟨hso,hep⟩ := es.subtree _ hb (hs.2.2.2.symm ▸ hk0)
  have hso' : sort ts (left ts n) = k := by
    simpa [ts,p,left,hs.2.2.2] using hso
  have hep' : endpoint ts (left ts n) = 1 := by
    simpa [ts,p,left,hs.2.2.1] using hep
  refine ⟨rawConcat_complete hh.1 hs.1,lt_of_lt_of_le hs.2.1 le_add_self, ?_,?_⟩
  · rw [rootId]
    change endpoint ts n = 1
    exact (EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 har hs.2.1).trans hep'
  · rw [rootId]
    change sort ts n = k
    rw [sort_recur,har,htag,hso']
    by_cases ht : t=2
    · simp [ht] at hk
      simp [sortStep,hs.2.1.ne',ht,hk]
    · simp [ht] at hk
      simp [sortStep,hs.2.1.ne',ht,hk]

/-- Expected child sort and resulting sort for a binary header. This
covers arithmetic +/×, equality, and the two Boolean connectives. -/
def BinarySorts (t child out : V) : Prop :=
  ((t=3 ∨ t=4) ∧ child=1 ∧ out=1) ∨
  (t=5 ∧ child=1 ∧ out=2) ∨
  ((t=7 ∨ t=8) ∧ child=2 ∧ out=2)

/-- An exact raw binary parsing rule; the rewrite preserves literal left
and right order, even for packets of nonstandard size. -/
theorem parsed_binary {h p q t u v k out : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u k) (hq : ParsedPacket q v k)
    (hs : BinarySorts t k out) :
    ParsedPacket (append h (append p q)) (1+(u+v)) out := by
  let m := u+v
  let b := append p q
  let bs := tokenize b (log b) m
  let cs := tokenize (append h b) (log (append h b)) (1+m)
  have hb := rawConcat_complete hp.1 hq.1
  obtain ⟨ep,eq⟩ := rawConcat_embeddings hp.1 hq.1
  obtain ⟨eh,eb⟩ := rawConcat_embeddings hh.1 hb
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have ha : arity cs m = 2 := by simpa [cs,add_zero] using (eh.arity_eq base0).trans hh.2.1
  have ht : tag cs m = t := by simpa [cs,add_zero] using (eh.tag_eq base0).trans hh.2.2
  have hk : k ≠ 0 := by rcases hs with h | h | h <;> simp [h.2.1]
  have hkL : sort (tokenize p (log p) u) (u-1) ≠ 0 := hp.2.2.2.symm ▸ hk
  have hkR : sort (tokenize q (log q) v) (v-1) ≠ 0 := hq.2.2.2.symm ▸ hk
  have hpLt : u-1 < EA.lh (tokenize p (log p) u) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hp.2.1
  have hqLt : v-1 < EA.lh (tokenize q (log q) v) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hq.2.1
  have hLpos : v+(u-1) = m-1 := by
    unfold m; rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hp.2.1)]
  obtain ⟨hLs,hLe⟩ := ep.subtree _ hpLt hkL
  obtain ⟨hRs,hRe⟩ := eq.subtree _ hqLt hkR
  have hLs' : sort bs (m-1) = k := by simpa [bs,b,m,hLpos,hp.2.2.2] using hLs
  have hLe' : endpoint bs (m-1) = v+1 := by simpa [bs,b,m,hLpos,hp.2.2.1] using hLe
  have hRs' : sort bs (v-1) = k := by simpa [bs,b,m,hq.2.2.2] using hRs
  have hRe' : endpoint bs (v-1) = 1 := by simpa [bs,b,m,hq.2.2.1] using hRe
  have hm0 : 0 < m := zero_le.trans_lt (lt_add_of_pos_right u hq.2.1)
  have hLb : m-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]
    exact pred_lt_self_of_pos hm0
  have hRb : v-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]
    exact (pred_lt_self_of_pos hq.2.1).trans_le le_add_self
  obtain ⟨hUL,hUE⟩ := eb.subtree _ hLb (hLs'.symm ▸ hk)
  obtain ⟨hVL,hVE⟩ := eb.subtree _ hRb (hRs'.symm ▸ hk)
  have hsL : sort cs (left cs m) = k := by exact (by simpa only [zero_add,left] using hUL : sort cs (left cs m) = sort bs (m-1)).trans hLs'
  have heL : endpoint cs (left cs m) = v+1 := by exact (by simpa only [zero_add,left] using hUE : endpoint cs (left cs m) = endpoint bs (m-1)).trans hLe'
  have huL : 1 < endpoint cs (left cs m) := by rw [heL]; exact lt_iff_succ_le.mpr (add_le_add_left (pos_iff_one_le.mp hq.2.1) _)
  have hrowR : right cs m = v-1 := by
    unfold right
    rw [heL,← one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  have hsR : sort cs (right cs m) = k := by rw [hrowR]; exact (by simpa only [zero_add] using hVL : sort cs (v-1) = sort bs (v-1)).trans hRs'
  have heR : endpoint cs (right cs m) = 1 := by rw [hrowR]; exact (by simpa only [zero_add] using hVE : endpoint cs (v-1) = endpoint bs (v-1)).trans hRe'
  have hroot : 1+m-1 = m := by rw [add_comm,add_tsub_cancel_right]
  refine ⟨rawConcat_complete hh.1 hb,lt_of_lt_of_le hm0 le_add_self,?_,?_⟩
  · rw [hroot]
    change endpoint cs m = 1
    exact (EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hm0 huL).trans heR
  · rw [hroot]
    change sort cs m = out
    rw [sort_recur,ha,ht,hsL,hsR]
    rcases hs with ⟨hs,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨hs,rfl,rfl⟩
    · rcases hs with rfl | rfl <;> simp [sortStep,hm0.ne',huL]
    · simp [sortStep,hm0.ne',huL]
    · rcases hs with rfl | rfl <;> simp [sortStep,hm0.ne',huL]

end TruthLib.EATypedPrefix
