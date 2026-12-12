import TruthLib.EAClosingFusionConcrete
import TruthLib.EASubtreeReplacement

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
open EAPaperInstanceGraph EAClosingRepresentations EAClosingTokenAssembly
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Changing the scan width and the replacement *off* FV does not
alter any emitted bit. The bounds need hold only on this source packet. -/
theorem replacement_congr {t root n : V} (hroot : root<n) {tok : V → V}
    (ht : LocallyDelta0Function₁ tok) {r r' : V → V} (hr : LocallyDelta0Function₁ r)
    (hr' : LocallyDelta0Function₁ r') {W W' : V}
    (raw : ∀ j<n, 0<tok j ∧ tok j≤Exp.exp W ∧ tok j≤Exp.exp W')
    (bc : ∀ y, FreeSlot t root y → r y≤Exp.exp W ∧ r' y≤Exp.exp W')
    (agree : ∀ y, FreeSlot t root y → r y=r' y) :
    replacementWord t root W tok r ht hr=replacementWord t root W' tok r' ht hr' := by
  let a := selected t root tok r
  let b := selected t root tok r'
  have eqWord (j : V) : a j=b j := by
    by_cases h : FreeOcc t root j (name t j)
    · unfold a b selected
      rw [agree _ ⟨j,h.1.1,h⟩]
    · simp [a,b,selected,h]
  have bound (j : V) (hj : j<n) : 0<a j ∧ a j≤Exp.exp W ∧ b j≤Exp.exp W' := by
    by_cases h : FreeOcc t root j (name t j) ∧ 0<r (name t j)
    · have hx : FreeSlot t root (name t j) := ⟨j,h.1.1.1,h.1⟩
      have ea : a j=r (name t j) := ite_eq_left h
      rw [←eqWord j,ea]
      exact ⟨h.2,(bc _ hx).1,(agree _ hx).symm ▸ (bc _ hx).2⟩
    · have ea : a j=tok j := ite_eq_right h
      rw [←eqWord j,ea]; exact raw j hj
  unfold replacementWord
  apply same_scan
  · intro j _; exact eqWord _
  · intro j hj
    have b := bound _ ((row_lt hj).trans_lt hroot)
    exact ⟨b.1,b.2.1⟩
  · intro j hj
    have b := bound _ ((row_lt hj).trans_lt hroot)
    exact ⟨lt_of_lt_of_eq b.1 (eqWord _),b.2.2⟩

/-- Re-scan a parsed packet at another width. The two replacement maps
need fit and agree only on names free in this packet. -/
theorem act_congr_on_fv {p n k W B : V} (hp : ParsedPacket p n k)
    {r q : V → V} (hr : LocallyDelta0Function₁ r) (hq : LocallyDelta0Function₁ q)
    (hW : log p+1≤W) (hB : log p+1≤B)
    (cap : ∀ x, RawFV p n x → r x≤Exp.exp W ∧ q x≤Exp.exp B)
    (agree : ∀ x, RawFV p n x → r x=q x) :
    act W p n r hr = act B p n q hq := by
  refine replacement_congr (pred_lt_self_of_pos hp.2.1) _ hr hq ?_ cap agree
  intro j hj
  obtain ⟨pos,bd⟩ := tokenWord_bound hp.1.2 hj
  exact ⟨pos,bd.trans (EA.exp_monotone_le.mpr hW),bd.trans (EA.exp_monotone_le.mpr hB)⟩

theorem act_width {p n k W B x u : V} (hp : ParsedPacket p n k)
    (hW : log p+1≤W) (hB : log p+1≤B) (uw : u≤Exp.exp W) (ub : u≤Exp.exp B) :
    act W p n (single x u) (single_local ..)=act B p n (single x u) (single_local ..) := by
  apply act_congr_on_fv hp (single_local ..) (single_local ..) hW hB
  · intro y _; unfold single; split
    · exact ⟨uw,ub⟩
    · exact ⟨zero_le,zero_le⟩
  · intros; rfl

theorem qWidth {s i w W : V} {tok : V → V} (ht : LocallyDelta0Function₁ tok)
    {r : V → V} (hr : LocallyDelta0Function₁ r) (hi : i<EA.lh s) :
    log (replacementWord s i W tok r ht hr)+1≤budget (EA.lh s) W w := by
  let p := selected s i tok r
  have h := chunk_width s i W (selected_local s i ht hr)
  have h' := h.trans (mul_le_mul_left (a:=W) (add_le_add_left hi.le 1))
  exact (add_le_add_left h' 1).trans (le_add_self.trans le_self_add)

end TruthLib.EAClosingFusion
