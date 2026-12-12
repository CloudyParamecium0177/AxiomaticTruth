import TruthLib.EASyntax.Names
import TruthLib.EASatisfactionTransfer

/-! The two witness conventions on the same concrete language,
independent of a choice of interpretation or disquotation graphs. -/

namespace TruthLib.EAPaperRawCT
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAPaperInstanceGraph
open TruthLib.EASatisfactionTransfer TruthLib.EATypedPrefix TruthLib.EAFieldLexer
open TruthLib.EASuccessorNumeral TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EALiteralSubstitution TruthLib.EAWordScan

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Exact raw constructor presentation for either of the two CT⁻ theories. -/
noncomputable def rawTarget (closed : Bool) : Target V where
  sent := SentenceWord
  closedTerm := ClosedWitness
  termValue := value
  quantified := OneFree
  witness := fun a => closed=true → ClosedWitness a
  inst x p a := replaceName x p (witnessWord closed a)
  eq := eql
  neg := neg
  conj := meet
  disj := join
  ex := ex
  all := all

abbrev RawCT (closed : Bool) (T : V → Prop) := CTClauses (rawTarget closed) T

end TruthLib.EAPaperRawCT
