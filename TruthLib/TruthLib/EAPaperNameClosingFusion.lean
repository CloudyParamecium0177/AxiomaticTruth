import TruthLib.EASyntax.NameExchange
import TruthLib.EAPaperTruthDisquotation

namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAClosingFusion
open TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation TruthLib.EAWordConstructors
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem arithmeticClosing (closed : Bool) : EAPaperTruthDisquotation.ArithmeticClosing (V := V) closed where
  eql := fun e x y => by rw [close_eql (legal_var x) (legal_var y) e,close_var,close_var]
  neg := fun e p => close_neg p.2 e
  meet := fun e p q => close_meet p.2 q.2 e
  join := fun e p q => close_join p.2 q.2 e
  exs := fun e x p => by
    obtain ⟨b,hb,h,he⟩ := binder_exchange (x:=x) p.2 (.inl rfl) e
    exact ⟨b,hb,h,fun a ha => he ⟨witnessWord closed a,allowed_for_witnessWord closed ha⟩⟩
  term_closed := fun e _ hp => close_term_closed hp e
  term_eql := fun e _ _ hp hq => close_eql hp hq e
  valuation := closure_valuation closed
  all := fun e x p hp => by
    obtain ⟨b,hb,h,he⟩ := binder_exchange (x:=x) hp (.inr rfl) e
    exact ⟨b,hb,h,fun a ha => he ⟨witnessWord closed a,allowed_for_witnessWord closed ha⟩⟩

end TruthLib.EAPaperTruthRead
