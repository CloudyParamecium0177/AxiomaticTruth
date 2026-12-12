import TruthLib.EASyntax.Substitution
import TruthLib.EAClosingQuantifierDense
import TruthLib.EASyntax.Named

/-! Local boundedness for substitution with varying (internal) packet size,
word width, and replacement environment. On a bounded box, a common width
suffices because only the input's free slots matter. The graph includes the
parser guard; nothing about malformed inputs is inferred. -/
namespace TruthLib.EASyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EAClosingFusion TruthLib.EAPaperRawCT TruthLib.EAPaperInstanceGraph
open TruthLib.EASuccessorNumeral TruthLib.EAPaperNumeralSatisfaction
open TruthLib.EAPaperTruthRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Locally Δ₀ graph of simultaneous substitution on a typed packet.
The width need only be bounded on bounded arguments. No definability of the
width choice is needed: all admissible choices give the same code. -/
theorem act_graph_local {d : ℕ} {p n k a z W : (Fin d → V) → V}
    (hp : LocallyDelta0Function p) (hn : LocallyDelta0Function n)
    (hk : LocallyDelta0Function k) (ha : LocallyDelta0Function a)
    (hz : LocallyDelta0Function z)
    {R : V → V → V} (hR : LocallyDelta0Function₂ R)
    (hW : ∀ X : V, ∃ B, ∀ v, (∀ i, v i ≤ X) → W v ≤ B)
    (fits : ∀ v, ParsedPacket (p v) (n v) (k v) →
      log (p v)+1 ≤ W v ∧ ∀ y, RawFV (p v) (n v) y → R (a v) y ≤ Exp.exp (W v)) :
    LocallyDelta0 (fun v => ParsedPacket (p v) (n v) (k v) ∧
      z v = act (W v) (p v) (n v) (R (a v)) (hR.comp₂ (.const (a v)) (.var 0))) := by
  intro X
  obtain ⟨B,hB⟩ := hW X
  have h := (parsedPacket_local.comp₃ hp hn hk).and
    (LocallyDelta0.eq hz ((maskedScan_local B R hR).comp₃ hp hn ha))
  obtain ⟨Q,hQ,eq⟩ := h X
  refine ⟨Q,hQ,?_⟩
  intro v hv
  refine Iff.trans ?_ (eq v hv)
  apply and_congr_right
  intro legal
  let hr : LocallyDelta0Function₁ (R (a v)) := hR.comp₂ (.const (a v)) (.var 0)
  have he : maskedScan B R hR (p v) (n v) (a v) =
      act B (p v) (n v) (R (a v)) hr := masked_act legal (R (a v)) hr
  obtain ⟨hw,hcap⟩ := fits v legal
  have hlt := hB v hv
  have hh := act_congr_on_fv legal hr hr hw (hw.trans hlt)
    (fun y hy => ⟨hcap y hy,(hcap y hy).trans (EA.exp_monotone_le.mpr hlt)⟩)
    (fun _ _ => rfl)
  exact iff_of_eq (congrArg (fun q => z v = q) (hh.trans he.symm))

/-- Raw word p, token count n, sort k, variable x, literal w, output z.
No bound is fixed in the statement. In particular x and w are not standard
parameters. The equation uses the supplied word, not its numerical value. -/
theorem replaceName_graph_local :
    LocallyDelta0 (fun v : Fin 6 → V => ParsedPacket (v 0) (v 1) (v 2) ∧
      v 5 = replaceName (v 3) (v 0) (v 4)) := by
  let R (a y : V) := single (π₁ a) (π₂ a) y
  have hr : LocallyDelta0Function₂ R :=
    LocallyDelta0Function.ite
      (LocallyDelta0.eq (.var 1) (LocallyDelta0Function.pi₁.comp₁ (.var 0)))
      (LocallyDelta0Function.pi₂.comp₁ (.var 0)) (.const 0)
  let x (i : Fin 6) := LocallyDelta0Function.var (V:=V) i
  have hw : LocallyDelta0Function (fun v : Fin 6 → V => width (v 0) (v 4)) :=
    LocallyDelta0Function.add.comp₂ ((packetWidth_local.comp₁ (x 0)).add_one)
      ((packetWidth_local.comp₁ (x 4)).add_one)
  refine (act_graph_local (x 0) (x 1) (x 2) (LocallyDelta0Function.pairing.comp₂ (x 3) (x 4))
    (x 5) hr hw.bounded ?_).of_iff ?_
  · intro v _
    refine ⟨le_self_add,?_⟩
    intro y _
    change single (π₁ ⟪v 3,v 4⟫) (π₂ ⟪v 3,v 4⟫) y ≤ _
    simp only [pi₁_pair,pi₂_pair]
    unfold single; split
    · rcases eq_zero_or_pos (v 4) with h|h
      · exact h ▸ zero_le
      · exact (code_lt h).le.trans (EA.exp_monotone_le.mpr le_add_self)
    · exact zero_le
  · intro v
    apply and_congr_right
    intro h
    rw [replaceName_eq_act h]
    have he : R ⟪v 3,v 4⟫ = single (v 3) (v 4) := by
      funext y; simp [R]
    simp only [he]

/-- Graph of simultaneous numeral closure, with the original EA assignment. -/
theorem denseClose_graph_local :
    LocallyDelta0 (fun v : Fin 5 → V => ParsedPacket (v 0) (v 1) (v 2) ∧
      v 4 = denseClose (v 0) (v 3)) := by
  let x (i : Fin 5) := LocallyDelta0Function.var (V:=V) i
  have hw : LocallyDelta0Function (fun v : Fin 5 → V => EAClosingAssignment.width (v 0) (v 3)) :=
    LocallyDelta0Function.add.comp₂ ((packetWidth_local.comp₁ (x 0)).add_one)
      ((LocallyDelta0Function.mul.comp₂ (.const 4) (x 3).add_one).add_one)
  have hr : LocallyDelta0Function₂ (EAClosingAssignment.replacement (V:=V)) :=
    numeralWord_local.comp₁ LocallyDelta0Function.znth
  apply (act_graph_local (x 0) (x 1) (x 2) (x 3) (x 4) hr hw.bounded
    (fun _ _ => ⟨le_self_add,fun _ _ => EAClosingQuantifierDense.dense_cap ..⟩)).of_iff
  intro v
  apply and_congr_right
  intro h
  rw [EAClosingQuantifierDense.denseClose_is_act h]

/-- The name environment may contain arbitrary entries. The bound uses
the actual term codes; the graph describes the scan, not output legality. -/
theorem nameClose_graph_local :
    LocallyDelta0 (fun v : Fin 5 → V => ParsedPacket (v 0) (v 1) (v 2) ∧
      v 4 = EAPaperTruthRead.close (v 0) (v 3)) := by
  let x (i : Fin 5) := LocallyDelta0Function.var (V:=V) i
  have hw : LocallyDelta0Function (fun v : Fin 5 → V => closingWidth (v 0) (v 3)) :=
    LocallyDelta0Function.add.comp₂ ((packetWidth_local.comp₁ (x 0)).add_one)
      ((LocallyDelta0Function.add.comp₂ (x 3) (.const (numeralWord 0))).add_one)
  have hr : LocallyDelta0Function₂ (nameAt (V:=V)) :=
    LocallyDelta0Function.ite (LocallyDelta0.eq LocallyDelta0Function.znth (.const 0))
      (.const (numeralWord 0)) LocallyDelta0Function.znth
  refine (act_graph_local (x 0) (x 1) (x 2) (x 3) (x 4) hr hw.bounded ?_).of_iff ?_
  · intro v _
    refine ⟨le_self_add,?_⟩
    intro y _
    rcases eq_zero_or_pos (nameAt (v 3) y) with h|h
    · exact h ▸ zero_le
    · exact (code_lt h).le.trans (EA.exp_monotone_le.mpr
        ((add_le_add_left ((packetWidth_le _).trans (nameAt_le (v 3) y)) 1).trans le_add_self))
  · intro v
    apply and_congr_right
    intro h
    have he : EAPaperTruthRead.close (v 0) (v 3) =
        act (closingWidth (v 0) (v 3)) (v 0) (v 1) (nameAt (v 3)) (nameAt_local (v 3)) := by
      let r := nameAt (v 3)
      let hr := nameAt_local (v 3)
      let f (t n : V) := scanPrefix (closingWidth (v 0) (v 3))
        (selected t (n-1) (EALiteralSubstitution.tokenWord (v 0) (log (v 0)) n) r)
        (selected_local _ _ (EALiteralSubstitution.tokenWord_local ..) hr) n
      change f (rawTokens (v 0)) (EA.lh (rawTokens (v 0)))=_
      rw [(rawTokens_spec h.1).2.1,rawTokens_of_complete h.1]
      exact masked_act h r hr
    rw [he]

end TruthLib.EASyntax
