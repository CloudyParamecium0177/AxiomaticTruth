import TruthLib.RigidityArithmeticUpperSatFixedOracleLanguage

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

instance : FixedSatLanguage.ORing where
  eq := .inl Language.Eq.eq
  lt := .inl Language.LT.lt
  zero := .inl Language.Zero.zero
  one := .inl Language.One.one
  add := .inl Language.Add.add
  mul := .inl Language.Mul.mul

def fixedSatInclusion : ℒₒᵣ →ᵥ FixedSatLanguage := Language.Hom.add₁ _ _

theorem fixedSatStructure_reduct {X : Type*} [Tarski.Structure ℒₒᵣ X] (Q : X → X → Prop) :
    (fixedSatStructure Q).lMap fixedSatInclusion = (inferInstance : Tarski.Structure ℒₒᵣ X) := by
  ext <;> rfl

theorem fixedSatStructure_oring {X : Type*} [ORingStructure X] (Q : X → X → Prop) :
    letI := fixedSatStructure Q
    Tarski.Structure.ORing FixedSatLanguage X := by
  letI := fixedSatStructure Q
  letI : Tarski.Structure.Zero FixedSatLanguage X := ⟨rfl⟩
  letI : Tarski.Structure.One FixedSatLanguage X := ⟨rfl⟩
  letI : Tarski.Structure.Add FixedSatLanguage X := ⟨fun _ _ => rfl⟩
  letI : Tarski.Structure.Mul FixedSatLanguage X := ⟨fun _ _ => rfl⟩
  letI : Tarski.Structure.Eq FixedSatLanguage X := ⟨fun _ _ => Iff.rfl⟩
  letI : Tarski.Structure.LT FixedSatLanguage X := ⟨fun _ _ => Iff.rfl⟩
  infer_instance

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0


local notation "Lc" => literalCutSat U ι hι ind oracle
include ax hU hA h0 in
/-- Full external first-order induction with arbitrary target parameters
in the actual expansion by the *fixed* binary reader Sat_a. -/
theorem literalCutSat_expanded_induction (a : M) :
    letI := Ar
    letI := fixedSatStructure (Lc a)
    D↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True) := by
  letI := Ar
  letI := fixedSatStructure (Lc a)
  apply models_theory_iff.mpr
  rintro s ⟨φ,-,rfl⟩
  rw [models_iff,FirstOrder.Semiformula.eval_univCl]
  intro w
  let φ₀ : Semisentence FixedSatLanguage (φ.fvSup+1) :=
    (fixedSatBindParameters φ.fvSup) ▹ φ
  let Ψ := FixedSatSyntax.ofFormula φ₀
  have hr (x : D) : Ψ.eval (Lc a) (x :> fun i : Fin φ.fvSup => w i.val) ↔
      FirstOrder.Semiformula.Eval (s := fixedSatStructure (Lc a)) ![x] w φ :=
    (FixedSatSyntax.ofFormula_eval (Lc a) φ₀ _).trans (fixedSatBindParameters_eval (Lc a) φ x w)
  have hi := fixedSat_parameters_induction U ax ι hι ind oracle hU hA h0 a Ψ
    (fun i : Fin φ.fvSup => w i.val)
  have himp : (FirstOrder.Semiformula.Eval (s := fixedSatStructure (Lc a)) ![(0:D)] w φ) →
    (∀ y : D, FirstOrder.Semiformula.Eval (s := fixedSatStructure (Lc a)) ![y] w φ →
      FirstOrder.Semiformula.Eval (s := fixedSatStructure (Lc a)) ![y+1] w φ) →
    ∀ x : D, FirstOrder.Semiformula.Eval (s := fixedSatStructure (Lc a)) ![x] w φ := by
    intro h0 hs x
    exact (hr x).mp (hi ((hr 0).mpr h0) (fun i hii => (hr (i+1)).mpr (hs i ((hr i).mp hii))) x)
  have h0term : ∀ q : Fin 0 → D,
      FirstOrder.Semiterm.val (s := fixedSatStructure (Lc a)) q w (‘0’ : Semiterm FixedSatLanguage ℕ 0) = (0:D) := by
    intro q; rfl
  have hsTerm (x : D) :
      FirstOrder.Semiterm.val (s := fixedSatStructure (Lc a)) ![x] w
      (‘#0 + 1’ : Semiterm FixedSatLanguage ℕ 1) = x+1 := by
    rfl
  simpa [succInd,FirstOrder.Semiformula.eval_substs,Matrix.comp_vecCons'',h0term,hsTerm] using himp

#print axioms fixedSatStructure_reduct
#print axioms fixedSatStructure_oring
#print axioms literalCutSat_expanded_induction
end TruthLib.RigidityArithmeticUpper.SatBlock
