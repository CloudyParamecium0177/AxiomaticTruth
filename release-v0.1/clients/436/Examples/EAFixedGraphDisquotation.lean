import TruthLib.EAFixedGraphDisquotation

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EAFixedGraphDisquotation EAFixedGraphWords EATypedPrefix EAFieldLexer
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem external_template_agreement {R S : V → V → Prop}
    (r : RawCS R wordValue densePut) (s : RawCS S wordValue densePut)
    {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ)
    (h : ∀ i, v i < f) (e : V) :
    R (code p v f) e ↔ S (code p v f) e :=
  (actual_code_disquotation r p v f h e).trans (actual_code_disquotation s p v f h e).symm

#print axioms external_template_agreement
end TruthLib.PublicExamples
