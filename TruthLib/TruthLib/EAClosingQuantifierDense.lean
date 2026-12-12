import TruthLib.EASyntax.Substitution
import TruthLib.EASyntax.DenseClose

namespace TruthLib.EAClosingQuantifierDense
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan EASuccessorNumeral
open EAClosingFusion EAFixedGraphDisquotation EAFixedGraphWords EAPaperRawCT EAPaperNumeralSatisfaction
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def semi (p x e : V) : V :=
  let n := EA.lh (rawTokens p)
  replacementWord (rawTokens p) (n-1) (EAClosingAssignment.width p e)
    (tokenWord p (log p) n) (suppress x (EAClosingAssignment.replacement e))
    (tokenWord_local ..) (suppress_local _ (EAClosingAssignment.replacement_local ..))

theorem semi_spec {p n : V} (hp : RawComplete p n) (x e : V) :
    semi p x e=act (EAClosingAssignment.width p e) p n
      (suppress x (EAClosingAssignment.replacement e)) (suppress_local _ (EAClosingAssignment.replacement_local ..)) := by
  let f (t n : V) := replacementWord t (n-1) (EAClosingAssignment.width p e)
    (tokenWord p (log p) n) (suppress x (EAClosingAssignment.replacement e))
    (tokenWord_local ..) (suppress_local _ (EAClosingAssignment.replacement_local ..))
  change f (rawTokens p) (EA.lh (rawTokens p))=f (tokenize p (log p) n) n
  rw [(rawTokens_spec hp).2.1,rawTokens_of_complete hp]

theorem dense_cap (s e y : V) : EAClosingAssignment.replacement e y≤Exp.exp (EAClosingAssignment.width s e) :=
  (numeralWord_bound _).le.trans (EA.exp_monotone_le.mpr ((add_le_add_left
    (Arithmetic.mul_le_mul_left (a:=4) (add_le_add_left (EA.znth_le e _) 1)) 1).trans le_add_self))

private theorem semi_cap (p x e y : V) :
    suppress x (EAClosingAssignment.replacement e) y≤Exp.exp (EAClosingAssignment.width p e) := by
  unfold suppress; split
  · exact zero_le
  · exact dense_cap .. 


private theorem semi_valid (p x e y : V) :
    let r := suppress x (EAClosingAssignment.replacement e)
    r y ≤ Exp.exp (EAClosingAssignment.width p e) ∧ (0 < r y → EAPaperInstanceGraph.ClosedWitness (r y)) := by
  refine ⟨semi_cap ..,?_⟩
  unfold suppress
  split
  · exact fun h => (_root_.lt_irrefl _ h).elim
  · exact fun _ => numeral_closed _

theorem semi_oneFree {p : V} (hp : FormulaWord p) (x e : V) : OneFree x (semi p x e) := by
  obtain ⟨n,hn⟩ := hp
  rw [semi_spec hn.1]
  apply EASyntax.act_oneFree hn _ le_self_add
  · exact fun y _ => semi_valid p x e y
  · intro y _ hy
    rw [suppress,ite_eq_right hy]
    exact numeralWord_pos _

theorem denseClose_is_act {p n k : V} (h : ParsedPacket p n k) (e : V) :
    denseClose p e=act (EAClosingAssignment.width p e) p n (EAClosingAssignment.replacement e)
      (EAClosingAssignment.replacement_local e) := by
  let r := EAClosingAssignment.replacement e
  let hr := EAClosingAssignment.replacement_local e
  let f (t n : V) := scanPrefix (EAClosingAssignment.width p e)
    (selected t (n-1) (tokenWord p (log p) n) r) (selected_local _ _ (tokenWord_local ..) hr) n
  change f (rawTokens p) (EA.lh (rawTokens p))=_
  rw [(rawTokens_spec h.1).2.1,rawTokens_of_complete h.1]
  exact masked_act h r hr

theorem replace_semi {p : V} (hp : FormulaWord p) (x e a : V) :
    replaceName x (semi p x e) (numeralWord a) = denseClose p (densePut e x a) := by
  obtain ⟨n,hn⟩ := hp

  rw [semi_spec hn.1,denseClose_is_act hn]
  apply EASyntax.replace_after_act hn (by simp) _ _ le_self_add le_self_add (numeralWord_pos a)
  · exact fun y _ => semi_valid p x e y
  · simp [suppress]
  · intro y _
    refine ⟨dense_cap ..,?_⟩
    unfold EAClosingAssignment.replacement
    rw [densePut_read]
    by_cases he : y=x <;> simp [he,suppress,put]

end TruthLib.EAClosingQuantifierDense
