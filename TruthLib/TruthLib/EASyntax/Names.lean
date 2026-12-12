import TruthLib.EASyntax.Words
import TruthLib.EAPaperInstanceGraph
import TruthLib.EARawChildClosed

/-! Closed term codes and literal substitution. Numeric witnesses are
successor words; arbitrary closed-term witnesses are retained as written. -/

namespace TruthLib.EAPaperRawCT
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAPaperInstanceGraph
open TruthLib.EATypedPrefix TruthLib.EAFieldLexer
open TruthLib.EASuccessorNumeral TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EALiteralSubstitution TruthLib.EAWordScan

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def SentenceWord (s : V) : Prop := ∃ i, ClosedRoot s i

noncomputable def root (s : V) : V := EA.lh (rawTokens s)-1

theorem root_eq {s i : V} (h : ClosedRoot s i) : root s = i := by
  unfold root
  rw [← h.1,add_tsub_cancel_right]

theorem closedRoot_root {s : V} (h : SentenceWord s) : ClosedRoot s (root s) := by
  obtain ⟨i,hi⟩ := h
  rw [root_eq hi]
  exact hi

noncomputable def value (w : V) : V :=
  EATypedTermValues.value (rawTokens w) 0 (root w)

theorem numeral_closed (a : V) : ClosedWitness (numeralWord a) := by
  have hl := (rawTokens_spec (numeralWord_lex_complete a)).2.1
  obtain ⟨ht,_,hf⟩ := numeralWord_closed_value a (0:V)
  have hs := ht.2.2.2
  have he := ht.2.2.1
  rw [hl,add_tsub_cancel_right] at hs he
  exact ⟨a,hl.symm,hs,he,fun ⟨x,hx⟩ => hf x hx⟩

theorem numeral_value (a : V) : value (numeralWord a) = a := by
  have hl := (rawTokens_spec (numeralWord_lex_complete a)).2.1
  rw [value,root,hl,add_tsub_cancel_right]
  exact (numeralWord_closed_value a 0).2.1

/-- Source conventions count actual syntactic names. Numeral source mode
takes only literal successor numerals, not arbitrary terms with that value. -/
def NameAllowed (closed : Bool) (w : V) : Prop :=
  ClosedWitness w ∧ (closed=true ∨ ∃ a, w = numeralWord a)

theorem names_cover (closed : Bool) (a : V) :
    ∃ w, NameAllowed closed w ∧ value w = a :=
  ⟨numeralWord a,⟨numeral_closed a,.inr ⟨a,rfl⟩⟩,numeral_value a⟩

/-- Arithmetic argument of J is a raw term code in term mode and a
number in numeral mode. Translate it to the actual literal name in both. -/
noncomputable def witnessWord (closed : Bool) (a : V) : V :=
  if closed then a else numeralWord a

theorem allowed_for_witnessWord (closed : Bool) {a : V}
    (h : closed=true → ClosedWitness a) : NameAllowed closed (witnessWord closed a) := by
  cases closed
  · exact ⟨numeral_closed a,.inr ⟨a,rfl⟩⟩
  · exact ⟨h rfl,.inl rfl⟩

/-- A legitimately bindable body need not actually contain its binder. -/
def OneFree (x p : V) : Prop := FormulaWord p ∧ ∀ y, HasFree p y → y=x

/-- Literal body substitution on our raw code. This is not value-level
substitution or a normal form; w is a code of the exact name inserted. -/
noncomputable def replaceName (x p w : V) : V :=
  let n := EA.lh (rawTokens p)
  replacementWord (rawTokens p) (root p) (width p w)
    (tokenWord p (log p) n) (single x w)
    (tokenWord_local ..) (single_local ..)

end TruthLib.EAPaperRawCT

namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem closedWitness_parsed {w : V} (h : ClosedWitness w) :
    ∃ n, ParsedPacket w n 1 ∧ ∀ y, ¬RawFV w n y := by
  obtain ⟨i,hi,hs,he,hf⟩ := h
  have hn : 0 < EA.lh (rawTokens w) := hi ▸ zero_le.trans_lt (lt_add_one i)
  have hc := complete_of_nonempty hn
  let n := EA.lh (rawTokens w)
  have hr : n-1=i := by change EA.lh (rawTokens w)-1=i; rw [← hi,add_tsub_cancel_right]
  refine ⟨n,⟨hc,hn,?_,?_⟩,?_⟩
  · rw [← rawTokens_of_complete hc,hr]; exact he
  · rw [← rawTokens_of_complete hc,hr]; exact hs
  · intro y hy
    apply hf
    refine ⟨y,?_⟩
    unfold RawFV at hy
    rwa [← rawTokens_of_complete hc,hr] at hy

end TruthLib.EAPaperTruthRead
