import TruthLib.EASyntax.Names
import TruthLib.EAClosingFusionWidth

/-! Closed substitutions on parsed internal words. All input restrictions on a
replacement table concern free names of THIS packet. Inactive entries need not
fit the width and may even be ill-formed. Zero means no replacement, not the
numeral zero. All operations below compare words, not term values. -/
namespace TruthLib.EASyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAClosingFusion
open TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EAPaperRawCT TruthLib.EAPaperInstanceGraph
open scoped Classical

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem replaceName_eq_act {p n k : V} (hp : ParsedPacket p n k) (x w : V) :
    replaceName x p w = act (width p w) p n (single x w) (single_local ..) := by
  unfold act replaceName root
  simp only [rawTokens_of_complete hp.1,(tokenize_table p (log p) n).2]

/-- The scan length and code bound use the internal token count n.
These bounds alone say nothing about validity or absence of truncation. -/
theorem act_bounds {p n k W : V} (hp : ParsedPacket p n k)
    {r : V → V} (hr : LocallyDelta0Function₁ r) :
    log (act W p n r hr) ≤ n*W ∧ act W p n r hr ≤ Exp.exp (n*W) := by
  have he := sub_add_self_of_le (pos_iff_one_le.mp hp.2.1)
  rw [← masked_act hp]
  unfold maskedScan scanPrefix
  rw [ite_eq_right hp.2.1.ne']
  have get (f : V → V) (hf : LocallyDelta0Function₁ f) :
      log (scan W f hf (n-1)) ≤ n*W ∧ scan W f hf (n-1) ≤ Exp.exp (n*W) := by
    have h := scan_le W f hf (n-1)
    rw [he] at h
    exact ⟨EA.exp_monotone_le.mp ((EA.exp_log_le_self (scan_pos ..)).trans h),h⟩
  exact get _ _

/-- Reparse a complete word after simultaneous closed substitution.
The output has the same sort. A free name in it must already have been
free and have been left alone. No assertion of REG occurs here. -/
theorem act_reparse {p n k W : V} (hp : ParsedPacket p n k) (hk : k ≠ 0)
    {r : V → V} (hr : LocallyDelta0Function₁ r) (hW : log p+1 ≤ W)
    (ok : ∀ y, RawFV p n y → r y ≤ Exp.exp W ∧ (0 < r y → ClosedWitness (r y))) :
    let b := act W p n r hr
    ∃ m ≤ log b, ParsedPacket b m k ∧ ∀ y, RawFV b m y → RawFV p n y ∧ r y=0 := by
  have h := replacementWord_free_origin_on_free hp.1 (pred_lt_self_of_pos hp.2.1) hW hr
    (fun y hy => (ok y hy).1)
    (fun y hy hu => EAPaperTruthRead.closedWitness_parsed ((ok y hy).2 hu))
    (hp.2.2.2.symm ▸ hk)
  dsimp only at h
  rw [hp.2.2.2] at h
  exact h

/-- If every free name except possibly x is supplied a closed word,
the result is a legal binder body, also when the binder is vacuous. -/
theorem act_oneFree {p n W x : V} (hp : ParsedPacket p n 2)
    {r : V → V} (hr : LocallyDelta0Function₁ r) (hW : log p+1 ≤ W)
    (ok : ∀ y, RawFV p n y → r y ≤ Exp.exp W ∧ (0 < r y → ClosedWitness (r y)))
    (total : ∀ y, RawFV p n y → y ≠ x → 0 < r y) :
    OneFree x (act W p n r hr) := by
  obtain ⟨m,_,hm,hfv⟩ := act_reparse hp (by simp) hr hW ok
  refine ⟨⟨m,hm⟩,?_⟩
  intro y hy
  obtain ⟨hf,hz⟩ := hfv y ((HasFree.atCount hm.1).mp hy)
  by_contra hne
  exact (total y hf hne).ne' hz

/-- Substitute in the reparsed output of an arbitrary partial closed substitution.
The first map must leave x alone only if x is free; the second may change
the scan width, and it must implement the update only on the original support.
The final word u is used literally. If u is not closed, the identity still
holds, but validity of the final packet is not asserted. -/
theorem replace_after_act {p n k W B x u : V} (hp : ParsedPacket p n k) (hk : k ≠ 0)
    {r q : V → V} (hr : LocallyDelta0Function₁ r) (hq : LocallyDelta0Function₁ q)
    (hW : log p+1 ≤ W) (hB : log p+1 ≤ B) (hu : 0 < u)
    (ok : ∀ y, RawFV p n y → r y ≤ Exp.exp W ∧ (0 < r y → ClosedWitness (r y)))
    (skip : RawFV p n x → r x=0)
    (update : ∀ y, RawFV p n y → q y ≤ Exp.exp B ∧ q y=put r x u y) :
    replaceName x (act W p n r hr) u = act B p n q hq := by
  have h := closed_fusion_on_free (x:=x) hp.1 (pred_lt_self_of_pos hp.2.1)
    (hp.2.2.2.symm ▸ hk) hW hu hr skip (fun y hy => (ok y hy).1)
    (fun y hy hv => EAPaperTruthRead.closedWitness_parsed ((ok y hy).2 hv))
  let b := act W p n r hr
  let C := budget n W u
  dsimp only at h
  rw [hp.2.2.2] at h
  change ∃ m ≤ log b, ParsedPacket b m k ∧
    act C b m (single x u) (single_local ..) = act C p n (put r x u) (put_local hr ..) at h
  obtain ⟨m,_,hm,eq⟩ := h
  have hWC : W ≤ C := le_self_add.trans le_self_add
  have huC : u ≤ Exp.exp C := (code_lt hu).le.trans (EA.exp_monotone_le.mpr le_add_self)
  have hbC : log b+1 ≤ C := by
    have hlg : log b ≤ n*W := (act_bounds hp hr).1
    have hl := hlg.trans (_root_.mul_le_mul_left (show n ≤ n+1 from le_self_add) W)
    exact (add_le_add_left hl 1).trans (le_add_self.trans le_self_add)
  rw [replaceName_eq_act hm,act_width hm (W:=width b u) (B:=C) le_self_add hbC
    ((code_lt hu).le.trans (EA.exp_monotone_le.mpr le_add_self)) huC,eq]
  apply act_congr_on_fv hp _ hq (hW.trans hWC) hB
  · intro y hy
    refine ⟨?_,(update y hy).1⟩
    unfold put
    split
    · exact huC
    · exact (ok y hy).1.trans (EA.exp_monotone_le.mpr hWC)
  · exact fun y hy => (update y hy).2.symm

end TruthLib.EASyntax

namespace TruthLib.EASyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EAClosingFusion TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The result of filling every free slot by a closed term has a closed,
typed root. At k=1 and k=2 these are definitionally the two old domains
ClosedWitness and SentenceWord. -/
theorem act_closed {p n k W : V} (hp : ParsedPacket p n k) (hk : k ≠ 0)
    {r : V → V} (hr : LocallyDelta0Function₁ r) (hW : log p+1 ≤ W)
    (ok : ∀ y, RawFV p n y → r y ≤ Exp.exp W ∧ ClosedWitness (r y)) :
    ∃ i, let t := rawTokens (act W p n r hr)
         i+1 = EA.lh t ∧ sort t i = k ∧ endpoint t i = 1 ∧ ¬∃ x, FreeSlot t i x := by
  obtain ⟨m,_,hm,hf⟩ := act_reparse hp hk hr hW
    (fun y hy => ⟨(ok y hy).1,fun _ => (ok y hy).2⟩)
  refine ⟨m-1,?_,?_,?_,?_⟩
  · rw [(rawTokens_spec hm.1).2.1,sub_add_self_of_le (pos_iff_one_le.mp hm.2.1)]
  · rw [rawTokens_of_complete hm.1]; exact hm.2.2.2
  · rw [rawTokens_of_complete hm.1]; exact hm.2.2.1
  · rw [rawTokens_of_complete hm.1]
    rintro ⟨x,hx⟩
    obtain ⟨h,hz⟩ := hf x hx
    obtain ⟨_,hw,_⟩ := EAPaperTruthRead.closedWitness_parsed (ok x h).2
    exact hw.1.1.ne' hz

end TruthLib.EASyntax

namespace TruthLib.EAPaperRawCT
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EATypedPrefix TruthLib.EAStrings TruthLib.EAFixedGraphWords
open TruthLib.EAPaperTruthRead TruthLib.EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem replaceName_sent {x p w : V} (hp : OneFree x p) (hw : ClosedWitness w) :
    SentenceWord (replaceName x p w) := by
  obtain ⟨⟨n,hp⟩,hf⟩ := hp
  rw [EASyntax.replaceName_eq_act hp]
  refine EASyntax.act_closed hp (by simp) (single_local ..) le_self_add ?_
  intro y hy
  rw [single,ite_eq_left (hf y ⟨n,hp.1,hy⟩)]
  have hpos : 0 < w := (closedWitness_parsed hw).choose_spec.1.1.1
  exact ⟨(code_lt hpos).le.trans (EA.exp_monotone_le.mpr le_add_self),hw⟩

end TruthLib.EAPaperRawCT
