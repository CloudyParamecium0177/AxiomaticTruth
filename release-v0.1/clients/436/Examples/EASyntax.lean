import TruthLib.EASyntax

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EASyntax EAPaperRawCT EAPaperTruthRead
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem close_independent {p x : V} (hp : OneFree x p)
    (e : NameEnv (V := V) false) (f : NameEnv (V := V) true)
    (h : nameAt e.1 x = nameAt f.1 x) : close p e.1 = close p f.1 := by
  fail_if_success
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  rw [close_oneFree hp e, close_oneFree hp f, h]

#print axioms close_independent
end TruthLib.PublicExamples
