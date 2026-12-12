import TruthLib.EAPaperInstanceGraph
import TruthLib.EAFGTypedSplice
import TruthLib.EAFreeSplice

namespace TruthLib.EAPaperInstanceGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EAFieldLexer EATypedPrefix EALiteralSubstitution EAPaperLeafChildGraph
open EAFormulaTemplates EATypedFormulaTemplates EASuccessorNumeral
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem numeral_closedWitness (a : V) : ClosedWitness (numeralWord a) := by
  obtain ⟨h,_,hf⟩ := numeralWord_closed_value a 0
  have hl := (numeralWord_tokens a).2.1
  have he : EA.lh (rawTokens (numeralWord a))-1=a := by rw [hl,add_tsub_cancel_right]
  obtain ⟨_,_,hE,hS⟩ := h
  rw [he] at hE hS
  exact ⟨a,hl.symm,hS,hE,fun ⟨x,hx⟩ => hf x hx⟩

theorem substituteBody_closed_F (p : Templates V) {s i w : V}
    (hc : ClosedRoot s i) (ht : tag (rawTokens s) i=9 ∨ tag (rawTokens s) i=10)
    (hw : ClosedWitness w) :
    let z := substituteBody s i w
    ∃ j, ClosedRoot z j ∧
      F p skeleton (rawTokens z) j = F p skeleton (rawTokens s) (left (rawTokens s) i) := by
  let t := rawTokens s
  let n := EA.lh t
  let d := left t i
  let w' := substituteBody s i w
  have hs := complete_of_closedRoot hc
  have htok := rawTokens_of_complete hs
  have hLen : i+1=n := hc.1
  have hi : i<n := hLen ▸ lt_add_one i
  have ha : arity t i=1 := by
    have hseq : EA.Seq t := (rawTokens_spec hs).1
    have hit : i < EA.lh t := hi
    rcases ht with ht | ht
    · change tag t i=9 at ht
      simp [arity,hseq,hit.not_ge,ht,show ¬(9:V)≤1 from by exact_mod_cast (by decide : ¬(9:ℕ)≤1)]
    · change tag t i=10 at ht
      simp [arity,hseq,hit.not_ge,ht,show ¬(10:V)≤1 from by exact_mod_cast (by decide : ¬(10:ℕ)≤1)]
  have hne : sort t i≠0 := by rw [show sort t i=2 from hc.2.1]; simp
  have hp : 0<i := by
    rcases sort_branch hne with h | h | h
    · rw [ha] at h; simp at h
    · exact h.1
    · exact h.1
  have hd : d<n := (left_lt hp).trans hi
  have hds : sort t d=2 := (unary_sorts hp ha hne).2.symm.trans hc.2.1
  have hwidth : log s+1 ≤ width s w := le_self_add
  have hcap : ∀ x, single (name t i) w x ≤ Exp.exp (width s w) := by
    intro x
    unfold single
    split
    · by_cases h : 0 < w
      · exact (code_lt h).le.trans (EA.exp_monotone_le.mpr le_add_self)
      · have hz : w=0 := le_antisymm (le_of_not_gt h) zero_le
        simp [hz]
    · exact zero_le
  have hterm : ∀ x, 0 < single (name t i) w x →
      ∃ m, ParsedPacket (single (name t i) w x) m 1 ∧
        ∀ y, ¬ RawFV (single (name t i) w x) m y := by
    intro x hx
    have he : x=name t i := by by_contra hn; simp [single,hn] at hx
    rw [show single (name t i) w x = w by simp [single,he]]
    obtain ⟨k,hk,hkS,hkE,hkF⟩ := hw
    have hn : 0 < EA.lh (rawTokens w) := hk ▸ (zero_le.trans_lt (lt_add_one k))
    have hh := complete_of_nonempty hn
    have eq : EA.lh (rawTokens w)-1=k := by rw [← hk,add_tsub_cancel_right]
    refine ⟨_,⟨hh,hn,?_,?_⟩,?_⟩
    · rw [←rawTokens_of_complete hh,eq]; exact hkE
    · rw [←rawTokens_of_complete hh,eq]; exact hkS
    · intro y hy
      rw [RawFV,←rawTokens_of_complete hh,eq] at hy
      exact hkF ⟨y,hy⟩
  obtain ⟨m,_,hm,hfv⟩ := replacementWord_free_origin hs hd hwidth
    (single_local (name t i) w) hcap hterm (htok ▸ (show sort t d ≠ 0 by simp [hds]))
  rw [←htok] at hm hfv
  change ParsedPacket w' m (sort t d) at hm
  change ∀ x, RawFV w' m x → FreeSlot t d x ∧ single (name t i) w x=0 at hfv
  have hcl : ∀ x, ¬ RawFV w' m x := by
    intro x hx
    obtain ⟨hxf,h0⟩ := hfv x hx
    have hEq : x=name t i := by
      by_contra hNot
      exact hc.2.2.2 ⟨x,(freeSlot_binder hp ha ht).2 ⟨hxf,Ne.symm hNot⟩⟩
    have hwp : 0 < w := (complete_of_nonempty (by
      obtain ⟨k,hk,_,_,_⟩ := hw
      exact hk ▸ (zero_le.trans_lt (lt_add_one k)))).1
    exact hwp.ne' (by simpa [single,hEq] using h0)
  obtain ⟨q,_,hq,hF⟩ := reparse_replacementWord_F p hs hd hwidth
    (single_local (name t i) w) hcap (fun x hx => by obtain ⟨k,hk,_⟩ := hterm x hx; exact ⟨k,hk⟩)
    (htok ▸ (show sort t d ≠ 0 by simp [hds]))
  rw [←htok] at hq hF
  change ParsedPacket w' q (sort t d) at hq
  have heq : q=m := (rawTokens_spec hq.1).2.1.symm.trans (rawTokens_spec hm.1).2.1
  subst q
  have hout := rawTokens_of_complete hm.1
  refine ⟨m-1,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [(rawTokens_spec hm.1).2.1,tsub_add_cancel_of_le (pos_iff_one_le.mp hm.2.1)]
  · rw [hout,hm.2.2.2,hds]
  · rw [hout]; exact hm.2.2.1
  · rintro ⟨x,hx⟩
    apply hcl x
    unfold RawFV
    rwa [←hout]
  · rw [hout]; exact (hF hds).symm

theorem Jterm_closed_F (p : Templates V) (v : Fin 3 → V) (h : V ⊧/v Jterm) :
    ∃ i j, ClosedRoot (v 0) i ∧ ClosedRoot (v 2) j ∧
      F p skeleton (rawTokens (v 2)) j =
        F p skeleton (rawTokens (v 0)) (left (rawTokens (v 0)) i) := by
  obtain ⟨hw,i,hi,ht,hz⟩ := (Jterm_exact v).1 h
  obtain ⟨j,hc,hF⟩ := substituteBody_closed_F p hi ht hw
  exact ⟨i,j,hi,hz.symm ▸ hc,hz.symm ▸ hF⟩

theorem Jnum_closed_F (p : Templates V) (v : Fin 3 → V) (h : V ⊧/v Jnum) :
    ∃ i j, ClosedRoot (v 0) i ∧ ClosedRoot (v 2) j ∧
      F p skeleton (rawTokens (v 2)) j =
        F p skeleton (rawTokens (v 0)) (left (rawTokens (v 0)) i) := by
  obtain ⟨i,hi,ht,hz⟩ := (Jnum_exact v).1 h
  obtain ⟨j,hc,hF⟩ := substituteBody_closed_F p hi ht (numeral_closedWitness (v 1))
  exact ⟨i,j,hi,hz.symm ▸ hc,hz.symm ▸ hF⟩

end TruthLib.EAPaperInstanceGraph
