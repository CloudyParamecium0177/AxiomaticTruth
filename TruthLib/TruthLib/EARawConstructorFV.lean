import TruthLib.EARawTypedConstructors
import TruthLib.EAFreeSlotReflection

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def RawFV (s n x : V) : Prop := FreeSlot (tokenize s (log s) n) (n-1) x

theorem freeSlot_unary_iff {s i x : V} (hi : 0 < i) (ha : arity s i = 1)
    (ht : tag s i ≠ 1) :
    FreeSlot s i x ↔ FreeSlot s (left s i) x ∧ ¬ BindsAt s i x := by
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨hf,hb⟩ := (freeOcc_unary hi ha ht).mp h
    exact ⟨⟨j,hf.1.1,hf⟩,hb⟩
  · rintro ⟨⟨j,hj,hf⟩,hb⟩
    exact ⟨j,hj.trans (left_lt hi).le,(freeOcc_unary hi ha ht).mpr ⟨hf,hb⟩⟩

theorem freeSlot_binary_iff {s i x : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) (ht : tag s i ≠ 1) (hb : ¬ BindsAt s i x)
    (hl : sort s (left s i) ≠ 0) (hr : sort s (right s i) ≠ 0) :
    FreeSlot s i x ↔ FreeSlot s (left s i) x ∨ FreeSlot s (right s i) x := by
  constructor
  · rintro ⟨j,_,h⟩
    rcases (freeOcc_binary hi ha hu ht hb hl hr).mp h with hL | hR
    · exact .inl ⟨j,hL.1.1,hL⟩
    · exact .inr ⟨j,hR.1.1,hR⟩
  · rintro (⟨j,hj,hL⟩ | ⟨j,hj,hR⟩)
    · exact ⟨j,hj.trans (left_lt hi).le,(freeOcc_binary hi ha hu ht hb hl hr).mpr (.inl hL)⟩
    · exact ⟨j,hj.trans (right_lt hi hu).le,(freeOcc_binary hi ha hu ht hb hl hr).mpr (.inr hR)⟩

theorem rawFV_leaf {s t x : V} (h : HeadPacket s 0 t) :
    RawFV s 1 x ↔ t=1 ∧ name (tokenize s (log s) 1) 0=x := by
  unfold RawFV FreeSlot
  rw [show (1:V)-1 = 0 by simp]
  constructor
  · rintro ⟨j,_,hj⟩
    have h' := (freeOcc_leaf h.2.1).mp hj
    exact ⟨h.2.2.symm.trans h'.2.1,h'.2.2⟩
  · intro hf
    exact ⟨0,le_rfl,(freeOcc_leaf h.2.1).mpr ⟨rfl,h.2.2.trans hf.1,hf.2⟩⟩

theorem rawFV_unary {h s t n k x : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k ≠ 0) (ht : t ≠ 1) :
    RawFV (append h s) (1+n) x ↔ RawFV s n x ∧ ¬ BindsAt (tokenize h (log h) 1) 0 x := by
  let cs := tokenize (append h s) (log (append h s)) (1+n)
  obtain ⟨eh,es⟩ := rawConcat_embeddings hh.1 hs.1
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have ha : arity cs n = 1 := by simpa only [add_zero] using (eh.arity_eq base0).trans hh.2.1
  have hTag : tag cs n ≠ 1 := by
    have eq : tag cs n = t := by simpa only [add_zero] using (eh.tag_eq base0).trans hh.2.2
    exact eq.symm ▸ ht
  have hb : n-1 < EA.lh (tokenize s (log s) n) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hs.2.1
  have hFV := es.freeSlot_iff hb (hs.2.2.2.symm ▸ hk) (x := x)
  have hB := eh.binds_eq base0 (x := x)
  unfold RawFV
  rw [show 1+n-1 = n by rw [add_comm,add_tsub_cancel_right], freeSlot_unary_iff hs.2.1 ha hTag]
  exact and_congr (by simpa only [zero_add,left] using hFV) (by simpa only [add_zero] using not_congr hB)

theorem rawFV_binary {h p q t u v k x : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u k) (hq : ParsedPacket q v k) (hk : k ≠ 0)
    (ht : t ≠ 1) (hB : t ≠ 9 ∧ t ≠ 10) :
    RawFV (append h (append p q)) (1+(u+v)) x ↔ RawFV p u x ∨ RawFV q v x := by
  let m := u+v
  let b := append p q
  let bs := tokenize b (log b) m
  let cs := tokenize (append h b) (log (append h b)) (1+m)
  obtain ⟨ep,eq⟩ := rawConcat_embeddings hp.1 hq.1
  obtain ⟨eh,eb⟩ := rawConcat_embeddings hh.1 (rawConcat_complete hp.1 hq.1)
  have base0 : (0:V) < EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have ha : arity cs m = 2 := by simpa only [add_zero] using (eh.arity_eq base0).trans hh.2.1
  have htag : tag cs m = t := by simpa only [add_zero] using (eh.tag_eq base0).trans hh.2.2
  have hL0 : u-1 < EA.lh (tokenize p (log p) u) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hp.2.1
  have hR0 : v-1 < EA.lh (tokenize q (log q) v) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hq.2.1
  have hidx : v+(u-1) = m-1 := by
    unfold m; rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hp.2.1)]
  have hLp := ep.subtree _ hL0 (hp.2.2.2.symm ▸ hk)
  have hRp := eq.subtree _ hR0 (hq.2.2.2.symm ▸ hk)
  have hLs : sort bs (m-1) = k := by simpa [bs,b,m,hidx,hp.2.2.2] using hLp.1
  have hLe : endpoint bs (m-1) = v+1 := by simpa [bs,b,m,hidx,hp.2.2.1] using hLp.2
  have hRs : sort bs (v-1) = k := by simpa [bs,b,m,hq.2.2.2] using hRp.1
  have hm : 0 < m := zero_le.trans_lt (lt_add_of_pos_right u hq.2.1)
  have hLb : m-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hm
  have hRb : v-1 < EA.lh bs := by
    rw [show EA.lh bs = m from (tokenize_table _ _ _).2]
    exact (pred_lt_self_of_pos hq.2.1).trans_le le_add_self
  have hEL := eb.subtree _ hLb (hLs.symm ▸ hk)
  have hER := eb.subtree _ hRb (hRs.symm ▸ hk)
  have heL : endpoint cs (left cs m) = v+1 :=
    (by simpa only [zero_add,left] using hEL.2 : endpoint cs (left cs m) = endpoint bs (m-1)).trans hLe
  have hsL : sort cs (left cs m) = k :=
    (by simpa only [zero_add,left] using hEL.1 : sort cs (left cs m) = sort bs (m-1)).trans hLs
  have hu : 1 < endpoint cs (left cs m) := by
    rw [heL]; exact lt_iff_succ_le.mpr (add_le_add_left (pos_iff_one_le.mp hq.2.1) _)
  have hrowR : right cs m = v-1 := by unfold right; rw [heL,← one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  have hsR : sort cs (right cs m) = k := by
    rw [hrowR]; exact (by simpa only [zero_add] using hER.1 : sort cs (v-1) = sort bs (v-1)).trans hRs
  have hLeft : FreeSlot cs (left cs m) x ↔ RawFV p u x := by
    have h₁ := eb.freeSlot_iff hLb (hLs.symm ▸ hk) (x := x)
    have h₂ := ep.freeSlot_iff hL0 (hp.2.2.2.symm ▸ hk) (x := x)
    exact (by simpa only [zero_add,left] using h₁ : FreeSlot cs (left cs m) x ↔ FreeSlot bs (m-1) x).trans
      (by simpa only [hidx,RawFV] using h₂)
  have hRight : FreeSlot cs (right cs m) x ↔ RawFV q v x := by
    rw [hrowR]
    have h₁ := eb.freeSlot_iff hRb (hRs.symm ▸ hk) (x := x)
    have h₂ := eq.freeSlot_iff hR0 (hq.2.2.2.symm ▸ hk) (x := x)
    exact (by simpa only [zero_add] using h₁ : FreeSlot cs (v-1) x ↔ FreeSlot bs (v-1) x).trans
      (by simpa only [zero_add,RawFV] using h₂)
  have hnd : ¬ BindsAt cs m x := by simp [BindsAt,htag,hB.1,hB.2]
  unfold RawFV
  rw [show 1+m-1 = m by rw [add_comm,add_tsub_cancel_right]]
  exact (freeSlot_binary_iff hm ha hu (htag.symm ▸ ht) hnd
    (hsL.symm ▸ hk) (hsR.symm ▸ hk)).trans (or_congr hLeft hRight)

end TruthLib.EATypedPrefix
