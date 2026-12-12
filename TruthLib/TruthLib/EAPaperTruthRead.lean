import TruthLib.EAPaperRawCT
import TruthLib.EASatisfactionTransferWitness
import TruthLib.EASyntax.Named
import TruthLib.EAPaperTransferNodes

/-! Concrete witness readout for a source truth predicate. Environments are
internal arithmetic sequences; a missing (zero) slot uses the literal zero
numeral, not an externally provided or merely extensionally equal name. -/
namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral
open TruthLib.EAFixedGraphDisquotation TruthLib.EAFixedGraphWords
open TruthLib.EAPaperTransferSyntax TruthLib.EASatisfactionTransfer
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAStrings TruthLib.EAWordScan
open TruthLib.EAPaperInstanceGraph TruthLib.EATypedPrefix
open TruthLib.EAPaperLeafChildGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def read (T : V → Prop) {closed : Bool} (p : LegalFormula V)
    (e : NameEnv (V := V) closed) : Prop := T (close p.1 e.1)

end TruthLib.EAPaperTruthRead

namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral
open TruthLib.EAFixedGraphDisquotation TruthLib.EAFixedGraphWords
open TruthLib.EAPaperTransferSyntax TruthLib.EASatisfactionTransfer
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Remaining code equations, with absence of any truth predicate in the
statement. In the last field one can first close all free slots of p
other than x. Then the image is a one-free body b, and literal insertion
of a source-witness name must equal the one-pass fully closed word. -/
structure CloseEquations (closed : Bool) : Prop where
  eql : ∀ (e : NameEnv (V := V) closed) x y,
    close (eql (var x) (var y)) e.1 = eql (name e x).1 (name e y).1
  neg : ∀ (e : NameEnv (V := V) closed) (p : LegalFormula V),
    close (neg p.1) e.1 = neg (close p.1 e.1)
  meet : ∀ (e : NameEnv (V := V) closed) (p q : LegalFormula V),
    close (meet p.1 q.1) e.1 = meet (close p.1 e.1) (close q.1 e.1)
  join : ∀ (e : NameEnv (V := V) closed) (p q : LegalFormula V),
    close (join p.1 q.1) e.1 = join (close p.1 e.1) (close q.1 e.1)
  exs : ∀ (e : NameEnv (V := V) closed) (x : V) (p : LegalFormula V),
    ∃ b, OneFree x b ∧ close (ex x p.1) e.1 = ex x b ∧
      ∀ a (ha : closed=true → ClosedWitness a),
        replaceName x b (witnessWord closed a) =
          close p.1 (put e x ⟨witnessWord closed a,allowed_for_witnessWord closed (a := a) ha⟩).1

/-- Conditional only on the five indicated literal syntax equations.
The source theorem assumes compositionality solely on well-typed raw
sentences; all recursive subterms passed to T are proved legal. -/
theorem witnessRead {closed : Bool} {T : V → Prop} (ct : RawCT closed T)
    (codes : CloseEquations (V := V) closed) :
    WitnessRead paperSyntax (read T) name (fun w : Name (V := V) closed => value w.1)
      put (fun _ => True) := by
  constructor
  · intro e x y
    change T (close (eql (var x) (var y)) e.1) ↔ _
    rw [codes.eql]
    exact ct.atom _ _ (name e x).2.1 (name e y).2.1
  · intro e p
    change T (close (neg p.1) e.1) ↔ ¬T (close p.1 e.1)
    rw [codes.neg e p]
    exact ct.neg _ (close_sent p.2 e)
  · intro e p q
    change T (close (meet p.1 q.1) e.1) ↔ T (close p.1 e.1) ∧ T (close q.1 e.1)
    rw [codes.meet e p q]
    exact ct.conj _ _ (close_sent p.2 e) (close_sent q.2 e)
  · intro e p q
    change T (close (join p.1 q.1) e.1) ↔ T (close p.1 e.1) ∨ T (close q.1 e.1)
    rw [codes.join e p q]
    exact ct.disj _ _ (close_sent p.2 e) (close_sent q.2 e)
  · intro e x p
    change T (close (ex x p.1) e.1) ↔ ∃ t, True ∧ T (close p.1 (put e x t).1)
    obtain ⟨b,hb,he,hw⟩ := codes.exs e x p
    rw [he]
    change T ((rawTarget closed).ex x b) ↔ _
    rw [ct.ex _ _ hb]
    constructor
    · rintro ⟨a,ha,hT⟩
      change T (replaceName x b (witnessWord closed a)) at hT
      rw [hw a ha] at hT
      exact ⟨_,trivial,hT⟩
    · rintro ⟨w,_,hT⟩
      cases closed
      · obtain ⟨a,ha⟩ := w.2.2.resolve_left (by decide)
        have ew : w = ⟨witnessWord false a,allowed_for_witnessWord false
            (a := a) (by simp)⟩ := Subtype.ext ha
        have hz : (rawTarget (V := V) false).witness a := by
          change (false = true → ClosedWitness a)
          simp
        refine ⟨a,hz,?_⟩
        change T (replaceName x b (witnessWord false a))
        rw [hw a (by simp),← ew]
        exact hT
      · refine ⟨w.1,fun _ => w.2.1,?_⟩
        change T (replaceName x b (witnessWord true w.1))
        rw [hw w.1 (fun _ => w.2.1)]
        exact hT

theorem Gname_support {closed : Bool} {T : V → Prop} {p : LegalFormula V}
    (hp : ∀ x, HasFree p.1 x → x=1) (e f : NameEnv (V := V) closed)
    (h : name e 1 = name f 1) :
    read T p e ↔ read T p f := by
  obtain ⟨n,hn⟩ := p.2
  have hh : RawComplete p.1 (EA.lh (rawTokens p.1)) := by
    rw [(rawTokens_spec hn.1).2.1]
    exact hn.1
  rw [read,read,close_eq_on_free hh (fun x hx => hp x hx ▸ h)]

end TruthLib.EAPaperTruthRead

namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.EAPaperRawCT TruthLib.EAPaperTransferFixedGraphs
open TruthLib.EAPaperTransferSyntax TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperTransferNodes TruthLib.EAFixedGraphWords TruthLib.EAPaperLeafChildGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The source-name profile uses the actual constant 0 slot, canonical
term evaluation, and F/G codes. The only non-compositional hypotheses
are the specified literal closing equations and fixed standard disquotation. -/
theorem witness_profile {closed : Bool} {T : V → Prop} (ct : RawCT closed T)
    (codes : CloseEquations (V := V) closed) (targetClosed : Bool)
    (fg : FixedGraphs paperSyntax (paperGraphs targetClosed) (read T)
      (fun e x => value (name (closed:=closed) e x).1)) :
    ∀ (i : FormulaNode V) (a : V),
    H (Fword targetClosed) (read T) (seed closed) i a ↔ match nodeTag i with
    | .leaf => (paperGraphs targetClosed).eqVal a
    | .neg p => ¬∃ b, (paperGraphs targetClosed).negChild a b ∧ H (Fword targetClosed) (read T) (seed closed) p b
    | .conj p q => (∃ b, (paperGraphs targetClosed).leftChild a b ∧ H (Fword targetClosed) (read T) (seed closed) p b) ∧
                    (∃ b, (paperGraphs targetClosed).rightChild a b ∧ H (Fword targetClosed) (read T) (seed closed) q b)
    | .disj p q => (∃ b, (paperGraphs targetClosed).leftChild a b ∧ H (Fword targetClosed) (read T) (seed closed) p b) ∨
                    (∃ b, (paperGraphs targetClosed).rightChild a b ∧ H (Fword targetClosed) (read T) (seed closed) q b)
    | .ex p => ∃ n b, (paperGraphs targetClosed).instanceOf a n b ∧ H (Fword targetClosed) (read T) (seed closed) p b
    | .all p => ∀ n b, (paperGraphs targetClosed).instanceOf a n b → H (Fword targetClosed) (read T) (seed closed) p b := by
  have gs (i : FormulaNode V) (e e' : NameEnv (V := V) closed)
      (he : name e 1 = name e' 1) : read T (Gword targetClosed i) e ↔ read T (Gword targetClosed i) e' :=
    Gname_support (p := Gword targetClosed i)
      (fun _ => G_free closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph
        (J targetClosed) i.2) e e' he
  have cover (a : V) : ∃ w : Name (V := V) closed, True ∧ value w.1 = a :=
    ⟨numeralName closed a,trivial,numeral_value a⟩
  intro i a
  have out := ct_one_node (witnessRead ct codes) fg (actualTemplates targetClosed) gs
    (seed closed) seed_reads read_put keep_put cover
    (by norm_num [paperSyntax]) (by norm_num [paperSyntax]) (by norm_num [paperSyntax]) i a
  cases h : nodeTag i <;> simpa only [h] using out

end TruthLib.EAPaperTruthRead

namespace TruthLib.EAPaperRawCT
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAPaperTruthRead TruthLib.EAPaperInstanceGraph TruthLib.EAPaperLeafChildGraph
open TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EAFieldLexer TruthLib.EASuccessorNumeral TruthLib.EATypedPrefix TruthLib.EAStrings
open TruthLib.EASatisfactionTransfer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem rawTarget_instSent (closed : Bool) {x p a : V}
    (hp : (rawTarget closed).quantified x p) (ha : (rawTarget closed).witness a) :
    (rawTarget closed).sent ((rawTarget closed).inst x p a) :=
  replaceName_sent hp (allowed_for_witnessWord closed ha).1

end TruthLib.EAPaperRawCT
