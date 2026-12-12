import TruthLib.RigidityArithmeticUpperNormalizerTyping
import TruthLib.RigidityArithmeticUpperNormalizerDataSemantics

/-! The local correctness laws of the actual two-polarity native compiler.
The source-model induction is kept separate from the local derivation. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

def Agrees (n a p : M) : Prop :=
  ∀ s, (Sat (viewCode (π₁ a)) n s ↔ Sat p n s) ∧
    (Sat (viewCode (π₂ a)) n s ↔ Sat p n s)

theorem leaf_agrees (n p : M) : Agrees T ι hι ind oracle n (leaf p) p := by
  simp [Agrees,leaf,viewCode]

theorem favorBounded_agrees {n p r : M} (h : Agrees T ι hι ind oracle n r p) :
    Agrees T ι hι ind oracle n (favorBounded p r) p := by
  by_cases hb : IsBounded p
  · simpa [favorBounded,hb] using leaf_agrees T ι hι ind oracle n p
  · simpa [favorBounded,hb] using h

include hT hA h0 in
theorem joins_agrees (d : Bool) {n a b p q : M}
    (hap : Agrees T ι hι ind oracle n a p) (hbq : Agrees T ι hι ind oracle n b q)
    (ha : StateView n a) (hb : StateView n b)
    (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) :
    Agrees T ι hι ind oracle n (joins d n a b) (if d then p ^⋏ q else p ^⋎ q) := by
  intro s
  simp only [joins,pi₁_pair,pi₂_pair]
  rw [sigJoin_satisfaction T ι hι ind oracle hT hA h0 d ha.1 hb.1,
    piJoin_satisfaction T ι hι ind oracle hT hA h0 d ha.2.1 hb.2.1,
    (hap s).1,(hap s).2,(hbq s).1,(hbq s).2]
  cases d
  · simp [connective,relativeHenkinSatisfies_or_iff T ι hι ind oracle hT hA h0
      (CutLanguage.old_semiformula hp) (CutLanguage.old_semiformula hq)]
  · simp [connective,relativeHenkinSatisfies_and_iff T ι hι ind oracle hT hA h0
      (CutLanguage.old_semiformula hp) (CutLanguage.old_semiformula hq)]

include hT hA h0 in
theorem bindPi_agrees {n a p : M}
    (ha : StateView (n+1) a) (hp : IsSemiformula ℒₒᵣ (n+1) p)
    (h : Agrees T ι hι ind oracle (n+1) a p) :
    Agrees T ι hι ind oracle n (bindPi n a) (^∀ p) := by
  intro s
  simp only [bindPi,pi₁_pair,pi₂_pair]
  rw [canon_satisfaction T ι hι ind oracle hT hA h0 (prepend_view ha.2.1 (Or.inr rfl)),
    prepend_satisfaction T ι hι ind oracle hT hA h0 1 ha.2.1,
    relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 (CutLanguage.old_semiformula hp)]
  have he := forall_congr' (fun u => (h (ppair u s)).2)
  simpa [quant] using And.intro he he

include hT hA h0 in
theorem bindSig_agrees {n a p : M}
    (ha : StateView (n+1) a) (hp : IsSemiformula ℒₒᵣ (n+1) p)
    (h : Agrees T ι hι ind oracle (n+1) a p) :
    Agrees T ι hι ind oracle n (bindSig n a) (^∃ p) := by
  intro s
  let x := prepend 0 (π₁ a)
  have hx : View n x := prepend_view ha.1 (Or.inl rfl)
  simp only [bindSig,pi₁_pair,pi₂_pair]
  change (Sat (viewCode x) n s ↔ Sat (^∃ p) n s) ∧
    (Sat (viewCode (dual (canon n (dual x)))) n s ↔ Sat (^∃ p) n s)
  rw [dual_satisfaction T ι hι ind oracle hT hA h0 (canon_view (dual_view hx)),
    canon_satisfaction T ι hι ind oracle hT hA h0 (dual_view hx),
    dual_satisfaction T ι hι ind oracle hT hA h0 hx,not_not]
  unfold x
  rw [prepend_satisfaction T ι hι ind oracle hT hA h0 0 ha.1,
    relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 (CutLanguage.old_semiformula hp)]
  have he := exists_congr (fun u => (h (ppair u s)).1)
  simpa [quant] using And.intro he he

include hT hA h0 in
theorem compiler_agrees_step {n p : M} (hOld : IsSemiformula ℒₒᵣ n p)
    (h : ∀ q < p, ∀ j, IsSemiformula ℒₒᵣ j q → Agrees T ι hι ind oracle j (compile j q) q) :
    Agrees T ι hι ind oracle n (compile n p) p := by
  rcases IsSemiformula.case_iff.mp hOld with ⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
    ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · rw [compile_atom hr hv.isUTerm]; exact leaf_agrees T ι hι ind oracle _ _
  · rw [compile_natom hr hv.isUTerm]; exact leaf_agrees T ι hι ind oracle _ _
  · simpa using leaf_agrees T ι hι ind oracle n (^⊤)
  · simpa using leaf_agrees T ι hι ind oracle n (^⊥)
  · rw [compile_and hp.isUFormula hq.isUFormula]
    apply favorBounded_agrees
    exact joins_agrees T ι hι ind oracle hT hA h0 true (h p (by simp) n hp)
      (h q (by simp) n hq) (compile_stateView hp) (compile_stateView hq) hp hq
  · rw [compile_or hp.isUFormula hq.isUFormula]
    apply favorBounded_agrees
    exact joins_agrees T ι hι ind oracle hT hA h0 false (h p (by simp) n hp)
      (h q (by simp) n hq) (compile_stateView hp) (compile_stateView hq) hp hq
  · rw [compile_all hp.isUFormula]
    exact favorBounded_agrees T ι hι ind oracle
      (bindPi_agrees T ι hι ind oracle hT hA h0 (compile_stateView hp) hp (h p (by simp) _ hp))
  · rw [compile_exs hp.isUFormula]
    exact favorBounded_agrees T ι hι ind oracle
      (bindSig_agrees T ι hι ind oracle hT hA h0 (compile_stateView hp) hp (h p (by simp) _ hp))

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
