import TruthLib.RigidityReflectionRawStage

/-! A specified graph for the fixed native macro compiler. Its formula
is constructed by the actual macro tree, not by choosing a program
which agrees with it in the standard model. -/
namespace TruthLib.RigidityFullReflection.Macro
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def graph : Macro k → 𝚺ᴬ₁.Semisentence 3
  | .const f => .mkSigma “z s p. z = ↑(Encodable.encode f)”
  | .sigma => .mkSigma “z s p. z = s”
  | .pi => .mkSigma “z s p. z = p”
  | .subst f v => .mkSigma “z s p. ∃ a, !f.graph a s p ∧
      !(substsGraph ℒₒᵣ) z ↑(matrixToVec (fun i => (⌜v i⌝ : ℕ))) a”
  | .conj f g => .mkSigma “z s p. ∃ u, ∃ v, !f.graph u s p ∧ !g.graph v s p ∧ !qqAndDef z u v”
  | .disj f g => .mkSigma “z s p. ∃ u, ∃ v, !f.graph u s p ∧ !g.graph v s p ∧ !qqOrDef z u v”
  | .neg f => .mkSigma “z s p. ∃ u, !f.graph u s p ∧ !(negGraph ℒₒᵣ) z u”
  | .all f => .mkSigma “z s p. ∃ u, !f.graph u s p ∧ !qqAllDef z u”
  | .exs f => .mkSigma “z s p. ∃ u, !f.graph u s p ∧ !qqExsDef z u”

noncomputable def modelRaw {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (s p : V) : Macro k → V
  | .const f => (Encodable.encode f : V)
  | .sigma => s
  | .pi => p
  | .subst f v => Bootstrapping.subst ℒₒᵣ (matrixToVec (fun i => (⌜v i⌝ : ℕ)) : ℕ) (f.modelRaw s p)
  | .conj f g => (f.modelRaw s p) ^⋏ (g.modelRaw s p)
  | .disj f g => (f.modelRaw s p) ^⋎ (g.modelRaw s p)
  | .neg f => Bootstrapping.neg ℒₒᵣ (f.modelRaw s p)
  | .all f => ^∀ (f.modelRaw s p)
  | .exs f => ^∃ (f.modelRaw s p)

theorem graph_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (f : Macro k) (z s p : V) :
    (V ⊧/![z,s,p] f.graph.val) ↔ z = f.modelRaw s p := by
  induction f generalizing z with
  | const f => simp [graph,modelRaw,numeral_eq_natCast]
  | sigma | pi => simp [graph,modelRaw]
  | subst f v ih => simp [graph,modelRaw,Semiformula.Evalb,numeral_eq_natCast,ih]
  | conj f g ihf ihg | disj f g ihf ihg =>
    simp [graph,modelRaw,Semiformula.Evalb,ihf,ihg]
  | neg f ih | all f ih | exs f ih =>
    simp [graph,modelRaw,Semiformula.Evalb,ih]

theorem modelRaw_nat (f : Macro k) (s p : ℕ) :
    f.modelRaw s p = f.raw s p := by
  induction f with
  | const f => simp [modelRaw,raw,Sentence.quote_eq_encode_nat]
  | sigma | pi => rfl
  | subst f v ih | neg f ih | all f ih | exs f ih => simp [modelRaw,raw,ih]
  | conj f g ihf ihg | disj f g ihf ihg => simp [modelRaw,raw,ihf,ihg]

end TruthLib.RigidityFullReflection.Macro
