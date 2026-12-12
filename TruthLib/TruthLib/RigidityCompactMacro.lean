import TruthLib.RigidityCompactLiteral
import TruthLib.RigidityReflectionNativeStageTrace

namespace TruthLib.RigidityCompactLiteral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def vectorTree : {k : Nat} → (Fin k → CodeTree) → CodeTree
  | 0, _ => .lit 0
  | _+1, v => .succ (.pair (v 0) (vectorTree (fun i => v i.succ)))

def quoteVectorGraph (v : Fin k → ClosedSemiterm ℒₒᵣ n) : 𝚺ᴬ₀.Semisentence 1 :=
  (vectorTree (termTree ∘ v)).graph

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem vectorTree_value (v : Fin k → CodeTree) :
    (vectorTree v).value = (matrixToVec (fun i => (v i).value) : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vectorTree, CodeTree.value, CodeTree.value, ih]
    simp [matrixToVec_succ,Matrix.vecHead,Matrix.vecTail,adjoin_def,Function.comp_def]

theorem quoteVectorGraph_exact (v : Fin k → ClosedSemiterm ℒₒᵣ n) (x : V) :
    (V ⊧/![x] (quoteVectorGraph v).val) ↔
       x = (↑(matrixToVec (V := ℕ) (fun i => (⌜v i⌝ : ℕ))) : V) := by
  rw [quoteVectorGraph,CodeTree.graph_exact,vectorTree_value,RigidityFullReflection.macro_matrix_cast]
  simp only [Function.comp_def,termTree_value,Semiterm.empty_quote_eq_encode,natCast_nat]

end
end TruthLib.RigidityCompactLiteral

namespace TruthLib.RigidityFullReflection.Macro
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral
attribute [local irreducible] substCertificate negCertificate quoteGraph quoteVectorGraph

def compactBoundedGraph : Macro k → 𝚺ᴬ₀.Semisentence 4
  | .const f => .mkSigma “K z s p. !(quoteGraph f) z”
  | .sigma => .mkSigma “K z s p. z = s”
  | .pi => .mkSigma “K z s p. z = p”
  | .subst f v => .mkSigma “K z s p. ∃ a < K, ∃ C < K, ∃ B < K, ∃ w < C,
      !f.compactBoundedGraph K a s p ∧ !(quoteVectorGraph v) w ∧ !substCertificate C B w a z”
  | .conj f g => .mkSigma “K z s p. ∃ u < K, ∃ v < K,
      !f.compactBoundedGraph K u s p ∧ !g.compactBoundedGraph K v s p ∧ !qqAndDef z u v”
  | .disj f g => .mkSigma “K z s p. ∃ u < K, ∃ v < K,
      !f.compactBoundedGraph K u s p ∧ !g.compactBoundedGraph K v s p ∧ !qqOrDef z u v”
  | .neg f => .mkSigma “K z s p. ∃ u < K, ∃ C < K,
      !f.compactBoundedGraph K u s p ∧ !negCertificate C u z”
  | .all f => .mkSigma “K z s p. ∃ u < K, !f.compactBoundedGraph K u s p ∧ !qqAllDef z u”
  | .exs f => .mkSigma “K z s p. ∃ u < K, !f.compactBoundedGraph K u s p ∧ !qqExsDef z u”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem compactBoundedGraph_exact (f : Macro k) (K z s p : V) :
    (V ⊧/![K,z,s,p] f.compactBoundedGraph.val) ↔ (V ⊧/![K,z,s,p] f.boundedGraph.val) := by
  induction f generalizing z with
  | const f =>
    simp [compactBoundedGraph,boundedGraph,Semiformula.Evalb,quoteGraph_exact,Sentence.quote_eq_encode,
      numeral_eq_natCast]
  | sigma | pi => simp [compactBoundedGraph,boundedGraph]
  | subst f v ih =>
    simp [compactBoundedGraph,boundedGraph,Semiformula.Evalb,ih,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq,numeral_eq_natCast,quoteVectorGraph_exact]
    constructor
    · rintro ⟨a,ha,C,hC,B,hB,_,hf,h⟩
      exact ⟨a,ha,C,hC,B,hB,hf,h⟩
    · rintro ⟨a,ha,C,hC,B,hB,hf,h⟩
      have hr := (substCertificate_eval C B _ _ _).mp h |>.1
      exact ⟨a,ha,C,hC,B,hB,(le_pair_left _ _).trans_lt (lt_of_mem hr),hf,h⟩
  | conj f g ihf ihg | disj f g ihf ihg =>
    simp [compactBoundedGraph,boundedGraph,Semiformula.Evalb,ihf,ihg,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def]
  | neg f ih | all f ih | exs f ih =>
    simp [compactBoundedGraph,boundedGraph,Semiformula.Evalb,ih,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def]

#print axioms compactBoundedGraph_exact
end
end TruthLib.RigidityFullReflection.Macro
