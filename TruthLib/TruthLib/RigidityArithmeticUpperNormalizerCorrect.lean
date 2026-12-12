import TruthLib.RigidityArithmeticUpperNormalizerLocalCorrect

/-! Full source-model induction over the arbitrary native arithmetic code,
with truth available only by the genuine relative Cut readout. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def sigmaCode (n p : M) : M := viewCode (π₁ (compile n p))
noncomputable def piCode (n p : M) : M := viewCode (π₂ (compile n p))

noncomputable def sigmaCodeGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y n p. ∃ a z v b, !compileGraph a n p ∧ !pi₁Def z a ∧ !pi₁Def v z ∧ !pi₂Def b z ∧ !wrapGraph y v b”

noncomputable def piCodeGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y n p. ∃ a z v b, !compileGraph a n p ∧ !pi₂Def z a ∧ !pi₁Def v z ∧ !pi₂Def b z ∧ !wrapGraph y v b”

theorem sigmaCodeGraph_iff (y n p : M) :
    sigmaCodeGraph.val.Eval ![y,n,p] Empty.elim ↔ y = sigmaCode n p := by
  simp [sigmaCodeGraph,compileGraph_iff,wrapGraph_iff,sigmaCode,viewCode]

theorem piCodeGraph_iff (y n p : M) :
    piCodeGraph.val.Eval ![y,n,p] Empty.elim ↔ y = piCode n p := by
  simp [piCodeGraph,compileGraph_iff,wrapGraph_iff,piCode,viewCode]

variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

private noncomputable def compiledSatFormula (G : ArithmeticSemisentence 3) : Semisentence K 3 :=
  ∃¹ (((Semiformula.lMap ι G)/[#0,#1,#2]) ⋏
    (relativeHenkinSatisfiesFormula T ι oracle)/[#0,#1,#3])

include hι ind in
private theorem eval_compiledSatFormula (G : ArithmeticSemisentence 3) (n p s r : M)
    (h : ∀ y, G.Eval ![y,n,p] Empty.elim ↔ y = r) :
    (compiledSatFormula T ι oracle G).Evalb ![n,p,s] ↔ Sat r n s := by
  simp [compiledSatFormula,Semiformula.eval_substs,eval_lift ι hι,h,
    eval_relativeHenkinSatisfiesFormula T ι hι ind oracle,Semiformula.Evalb]

private noncomputable def agreesFormula : Semisentence K 2 :=
  let L := (compiledSatFormula T ι oracle sigmaCodeGraph.val)/[#1,#2,#0]
  let R := (compiledSatFormula T ι oracle piCodeGraph.val)/[#1,#2,#0]
  let P := (relativeHenkinSatisfiesFormula T ι oracle)/[#2,#1,#0]
  ∀¹ ((L 🡘 P) ⋏ (R 🡘 P))

include hι ind in
private theorem eval_agreesFormula (n p : M) :
    (agreesFormula T ι oracle).Evalb ![n,p] ↔ Agrees T ι hι ind oracle n (compile n p) p := by
  have hL (s : M) : (compiledSatFormula T ι oracle sigmaCodeGraph.val).Eval ![n,p,s] Empty.elim ↔
      Sat (sigmaCode n p) n s :=
    eval_compiledSatFormula T ι hι ind oracle _ n p s _ (fun y => sigmaCodeGraph_iff y n p)
  have hR (s : M) : (compiledSatFormula T ι oracle piCodeGraph.val).Eval ![n,p,s] Empty.elim ↔
      Sat (piCode n p) n s :=
    eval_compiledSatFormula T ι hι ind oracle _ n p s _ (fun y => piCodeGraph_iff y n p)
  simp [agreesFormula,Semiformula.Evalb,Semiformula.eval_substs,hL,hR,
    eval_relativeHenkinSatisfiesFormula T ι hι ind oracle,Agrees,sigmaCode,piCode]

private noncomputable def boundedCorrectFormula : Semisentence K 1 :=
  let lt := Semiformula.lMap ι (“p t. p < t” : ArithmeticSemisentence 2)
  let good := Semiformula.lMap ι (isSemiformula ℒₒᵣ).val
  ∀¹ ∀¹ ((lt/[#1,#2] ⋏ good/[#0,#1]) 🡒 (agreesFormula T ι oracle)/[#0,#1])

include hι ind in
private theorem eval_boundedCorrectFormula (t : M) :
    (boundedCorrectFormula T ι oracle).Evalb ![t] ↔
      ∀ p < t, ∀ n, IsSemiformula ℒₒᵣ n p → Agrees T ι hι ind oracle n (compile n p) p := by
  have hg (p n : M) : (isSemiformula ℒₒᵣ).val.Evalb ![n,p] ↔ IsSemiformula ℒₒᵣ n p :=
    (IsSemiformula.defined (L := ℒₒᵣ) (V := M)).iff
  simp [boundedCorrectFormula,Semiformula.Evalb,Semiformula.eval_substs,eval_lift ι hι,hg,
    eval_agreesFormula T ι hι ind oracle]
  exact ⟨fun h p hp n ht => h p n hp ht,fun h p n hp ht => h p hp n ht⟩

variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

include hT hA h0 in
theorem compile_agrees_internal {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    Agrees T ι hι ind oracle n (compile n p) p := by
  let F := boundedCorrectFormula T ι oracle
  have hh (t : M) : F.Evalb ![t] ↔
      ∀ p < t, ∀ n, IsSemiformula ℒₒᵣ n p → Agrees T ι hι ind oracle n (compile n p) p :=
    eval_boundedCorrectFormula T ι hι ind oracle t
  have hi : F.Evalb ![p+1] := expandedInduct ind F ((hh 0).mpr (by simp)) (fun t ht => (hh (t+1)).mpr (by
    intro q hq j hu
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hq) with he | he
    · exact (hh t).mp ht q he j hu
    · subst q
      exact compiler_agrees_step T ι hι ind oracle hT hA h0 hu ((hh t).mp ht))) (p+1)
  exact (hh (p+1)).mp hi p (lt_add_one _) n hp

include hT hA h0 in
theorem compile_sigma_satisfaction {n p s : M} (hp : IsSemiformula ℒₒᵣ n p) :
    Sat (sigmaCode n p) n s ↔ Sat p n s :=
  (compile_agrees_internal T ι hι ind oracle hT hA h0 hp s).1

include hT hA h0 in
theorem compile_pi_satisfaction {n p s : M} (hp : IsSemiformula ℒₒᵣ n p) :
    Sat (piCode n p) n s ↔ Sat p n s :=
  (compile_agrees_internal T ι hι ind oracle hT hA h0 hp s).2

/-- The fixed-cutoff pullback of this particular native compiler.
This is not identified with an independently chosen normalizer's pullback. -/
def SigmaPullback (c n p : M) : Prop :=
  IsSemiformula ℒₒᵣ n p ∧ sigmaRank (π₁ (π₁ (compile n p))) ≤ c

private def sigmaRankGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y v. ∃ h m, !nthDef h v 0 ∧ !blocksGraph m v ∧
    (((v = 0 ∨ h = 0) ∧ y = m) ∨ (v ≠ 0 ∧ h ≠ 0 ∧ y = m + 1))”

private theorem sigmaRankGraph_iff (r v : M) :
    sigmaRankGraph.val.Eval ![r,v] Empty.elim ↔ r = sigmaRank v := by
  by_cases h : v = 0 ∨ v.[0] = 0
  · simp [sigmaRankGraph,blocks_graph_iff,sigmaRank,h]
    tauto
  · simp [sigmaRankGraph,blocks_graph_iff,sigmaRank,h]
    tauto

noncomputable def sigmaPullbackGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c n p. !(isSemiformula ℒₒᵣ).sigma n p ∧ ∃ a z v r,
    !compileGraph a n p ∧ !pi₁Def z a ∧ !pi₁Def v z ∧ !sigmaRankGraph r v ∧ r ≤ c”

theorem sigmaPullbackGraph_iff (c n p : M) :
    sigmaPullbackGraph.val.Eval ![c,n,p] Empty.elim ↔ SigmaPullback c n p := by
  have hg : (isSemiformula ℒₒᵣ).sigma.val.Evalb ![n,p] ↔ IsSemiformula ℒₒᵣ n p :=
    (IsSemiformula.defined (L := ℒₒᵣ) (V := M)).iff_delta_sigma
  simp [sigmaPullbackGraph,hg,compileGraph_iff,sigmaRankGraph_iff,SigmaPullback]

theorem sigmaCode_below {c n p : M} (hp : SigmaPullback c n p) :
    PrenexBelow c n (sigmaCode n p) := by
  have h := (compile_stateView hp.1).1
  exact ⟨π₁ (π₁ (compile n p)),π₂ (π₁ (compile n p)),h.1,h.2.1,h.2.2,rfl,hp.2⟩

include hT hA h0 in
theorem sigmaPullback_lower_with_satisfaction {c n p : M} (hp : SigmaPullback c n p) :
    PrenexBelow c n (sigmaCode n p) ∧
      ∀ s, Sat (sigmaCode n p) n s ↔ Sat p n s :=
  ⟨sigmaCode_below hp,fun _ => compile_sigma_satisfaction T ι hι ind oracle hT hA h0 hp.1⟩

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
