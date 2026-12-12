import TruthLib.EAClosingFusionInduction

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan EASuccessorNumeral
open EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def put (r : V → V) (x u y : V) : V := if y=x then u else r y
theorem put_local {r : V → V} (hr : LocallyDelta0Function₁ r) (x u : V) :
    LocallyDelta0Function₁ (put r x u) :=
  LocallyDelta0Function.ite (LocallyDelta0.eq (.var 0) (.const x)) (.const u) hr

theorem numeral_packet (j : V) :
    ParsedPacket (numeralWord j) (j+1) 1 ∧ ∀ x, ¬RawFV (numeralWord j) (j+1) x := by
  have hc := numeralWord_lex_complete j
  obtain ⟨⟨_,_,he,hs⟩,_,hf⟩ := numeralWord_closed_value j 0
  have hl := (rawTokens_spec hc).2.1
  rw [hl,rawTokens_of_complete hc] at he hs
  rw [rawTokens_of_complete hc] at hf
  exact ⟨⟨hc,zero_le.trans_lt (lt_add_one j),he,hs⟩,by simpa only [RawFV,add_tsub_cancel_right] using hf⟩

theorem selected_twice (s i j x u : V) (token r : V → V) (hu : 0<u) :
    selected s i (selected s i token r) (single x u) j = selected s i token (put r x u) j := by
  by_cases hf : FreeOcc s i j (name s j)
  · by_cases he : name s j=x
    · unfold selected
      rw [ite_eq_left ⟨hf, by simpa only [single,he,ite_true] using hu⟩,
        ite_eq_left ⟨hf, by simpa only [put,he,ite_true] using hu⟩]
      simp [single,put,he]
    · simp [selected,single,put,hf,he]
  · simp [selected,hf]

theorem chunk_width (s i W : V) {p : V → V} (hp : LocallyDelta0Function₁ p) :
    log (chunk s i W p hp) ≤ (i+1)*W := by
  have h := scan_le W (shiftedPiece (lowRow s i) p) (shiftedPiece_local _ hp) (i-lowRow s i)
  have eq : chunk s i W p hp = scan W (shiftedPiece (lowRow s i) p)
      (shiftedPiece_local _ hp) (i-lowRow s i) := by
    unfold chunk scanPrefix
    simp [show i-lowRow s i+1≠0 from (zero_le.trans_lt (lt_add_one _)).ne.symm]
  rw [eq]
  apply EA.exp_monotone_le.mp
  exact ((EA.exp_log_le_self (scan_pos ..)).trans h).trans (EA.exp_monotone_le.mpr
    (mul_le_mul_left (a:=W) (add_le_add_left tsub_le_self 1)))

noncomputable def budget (n W u : V) := W+((n+1)*W+1)+(log u+1)

/-- Literal two-pass fusion on *actual* source packets. The first
replacement leaves x untouched if it occurs freely, and inserts only closed
terms. All three requirements on r apply only to free names of row i.
The second pass can insert an arbitrary positive word at x. -/
theorem closed_fusion_on_free {s n i W x u : V} (hs : RawComplete s n) (hi : i<n)
    (htyped : sort (tokenize s (log s) n) i≠0) (hw : log s+1≤W) (hu : 0<u)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hx : FreeSlot (tokenize s (log s) n) i x → r x=0)
    (rcap : ∀ y, FreeSlot (tokenize s (log s) n) i y → r y≤Exp.exp W)
    (closed : ∀ y, FreeSlot (tokenize s (log s) n) i y →
      0<r y → ∃ m, ParsedPacket (r y) m 1 ∧ ∀ z, ¬RawFV (r y) m z) :
    let t := tokenize s (log s) n
    let tok := tokenWord s (log s) n
    let q := replacementWord t i W tok r (tokenWord_local ..) hr
    let B := budget n W u
    ∃ m≤log q, ParsedPacket q m (sort t i) ∧ act B q m (single x u) (single_local ..) =
      replacementWord t i B tok (put r x u) (tokenWord_local ..) (put_local hr ..) := by
  let t := tokenize s (log s) n
  let tok := tokenWord s (log s) n
  let p := selected t i tok r
  let hP := selected_local t i (tokenWord_local s (log s) n) hr
  let B := budget n W u
  have hW : W≤B := le_self_add.trans le_self_add
  have huB : u≤Exp.exp B := (code_lt hu).le.trans (EA.exp_monotone_le.mpr le_add_self)
  have hlen : EA.lh t=n := (tokenize_table ..).2
  have bounds := selected_size_on_free (root := i) (r := r) hs hw rcap
  have widths (j : V) (hj : j<EA.lh t) : log (chunk t j W p hP)+1≤B := by
    have a := (chunk_width t j W hP).trans
      (mul_le_mul_left (a:=W) (add_le_add_left (show j≤n from hlen ▸ hj.le) 1))
    exact (add_le_add_left a 1).trans (le_add_self.trans le_self_add)
  have heads := selected_head_name hs i r
  have leaves (j : V) (hj : j<EA.lh t) (ha : arity t j=0) :
      ∃ m, ParsedPacket (p j) m 1 ∧
        ((tag t j=1 ∧ name t j=x) → m=1 ∧ HeadPacket (p j) 0 1 ∧ name (tokenize (p j) (log (p j)) 1) 0=x) ∧
        (¬(tag t j=1 ∧ name t j=x) → ¬RawFV (p j) m x) := by
    by_cases use : FreeOcc t i j (name t j) ∧ 0<r (name t j)
    · have hp : p j=r (name t j) := ite_eq_left use
      have free : FreeSlot t i (name t j) := ⟨j,use.1.1.1,use.1⟩
      obtain ⟨m,hm,hc⟩ := closed _ free use.2
      rw [hp]
      refine ⟨m,hm,?_,fun _ => hc _⟩
      intro h
      have h0 := h.2 ▸ use.2
      rw [hx (h.2 ▸ free)] at h0
      exact (_root_.lt_irrefl _ h0).elim
    · have hp : p j=tok j := ite_eq_right use
      obtain ⟨hh,hname⟩ := tokenWord_head_name hs (hlen ▸ hj)
      change HeadPacket (tok j) (arity t j) (tag t j) at hh
      rw [ha] at hh
      rw [hp]
      refine ⟨1,parsed_leaf hh,fun h => ⟨rfl,h.1 ▸ hh,hname.trans h.2⟩,?_⟩
      intro h hFV
      exact h ⟨((rawFV_leaf hh).mp hFV).1,hname.symm.trans ((rawFV_leaf hh).mp hFV).2⟩
  obtain ⟨m,hm,hmP,eq⟩ := splice_single t W B x u hW ⟨hu,huB⟩ hP bounds widths heads leaves
    i (hlen.symm ▸ hi) htyped
  refine ⟨m,hm,hmP,eq.trans ?_⟩
  unfold replacementWord
  apply prefix_congr
  intro j _
  exact selected_twice t i _ x u tok r hu

/-- Total-table specialization. No rewriting of the table is involved. -/
theorem closed_fusion {s n i W x u : V} (hs : RawComplete s n) (hi : i<n)
    (htyped : sort (tokenize s (log s) n) i≠0) (hw : log s+1≤W) (hu : 0<u)
    {r : V → V} (hr : LocallyDelta0Function₁ r) (hx : r x=0)
    (rcap : ∀ y, r y≤Exp.exp W)
    (closed : ∀ y, 0<r y → ∃ m, ParsedPacket (r y) m 1 ∧ ∀ z, ¬RawFV (r y) m z) :
    let t := tokenize s (log s) n
    let tok := tokenWord s (log s) n
    let q := replacementWord t i W tok r (tokenWord_local ..) hr
    let B := budget n W u
    ∃ m≤log q, ParsedPacket q m (sort t i) ∧ act B q m (single x u) (single_local ..) =
      replacementWord t i B tok (put r x u) (tokenWord_local ..) (put_local hr ..) :=
  closed_fusion_on_free hs hi htyped hw hu hr (fun _ => hx)
    (fun y _ => rcap y) (fun y _ => closed y)

end TruthLib.EAClosingFusion
