import TruthLib.RigidityArithmeticUpperSatFixedOracleRewrite
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

noncomputable def replaceHeadZero (m : ℕ) : Rew ℒₒᵣ Empty (m+1) Empty (m+1) :=
  Rew.subst (Fin.cases ‘0’ (fun i => #i.succ))
noncomputable def stepHead (m : ℕ) (suc : Bool) : Rew ℒₒᵣ Empty (m+1) Empty (m+1+1) :=
  Rew.subst (Fin.cases (if suc then ‘#0 + 1’ else #0) (fun i => #i.succ.succ))

noncomputable def FixedSatSyntax.indAnte {m : ℕ} (φ : FixedSatSyntax (m+1)) :=
  FixedSatSyntax.and (φ.rew (replaceHeadZero m))
     (.all ((φ.rew (stepHead m false)).impl (φ.rew (stepHead m true))))

section Arithmetic
variable {X : Type*} [ORingStructure X] (Q : X → X → Prop)

theorem FixedSatSyntax.eval_indAnte {m : ℕ} (φ : FixedSatSyntax (m+1)) (x : X) (v : Fin m → X) :
    φ.indAnte.eval Q (x :> v) ↔
      φ.eval Q (0 :> v) ∧ (∀ y : X, φ.eval Q (y :> v) → φ.eval Q ((y+1) :> v)) := by
  have hb : (fun j => (replaceHeadZero m (#j)).val (x :> v) Empty.elim) = (0 :> v) := by
    funext j
    cases j using Fin.cases <;> simp [replaceHeadZero]
  have hstep (y : X) (suc : Bool) : (fun j => (stepHead m suc (#j)).val (y :> x :> v) Empty.elim) =
      ((if suc then y+1 else y) :> v) := by
    funext j
    cases j using Fin.cases
    · cases suc
      · simp [stepHead]
      · simp [stepHead, FirstOrder.Semiterm.Operator.val,
          FirstOrder.Semiterm.Operator.Add.add,FirstOrder.Semiterm.val_func]
        change y + Tarski.Structure.func (L := ℒₒᵣ) Language.One.one (![] : Fin 0 → X) = y+1
        simp
    · cases suc <;> simp [stepHead]
  change ((φ.rew (replaceHeadZero m)).eval Q (x :> v) ∧ (∀ y,
    ((φ.rew (stepHead m false)).impl (φ.rew (stepHead m true))).eval Q (y :> x :> v))) ↔ _
  simp only [FixedSatSyntax.eval_impl,FixedSatSyntax.eval_rew Q,hb,hstep,Bool.false_eq_true,
    ite_false,ite_true]

end Arithmetic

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


local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hU hA h0 in
theorem fixedSat_parameters_induction (a : M) {m : ℕ} (φ : FixedSatSyntax (m+1))
    (v : Fin m → D) :
    letI := Ar
    let A : D → Prop := fun x => φ.eval (Lc a) (x :> v)
    A 0 → (∀ x, A x → A (x+1)) → ∀ x, A x := by
  dsimp only
  letI := Ar
  intro hz hs x
  let ψ : FixedSatSyntax 1 := (φ.indAnte.impl φ).closeParams
  have hψ (t : D) : ψ.eval (Lc a) ![t] ↔
      ∀ w : Fin m → D, (φ.eval (Lc a) (0 :> w) ∧ (∀ y : D, φ.eval (Lc a) (y :> w) →
        φ.eval (Lc a) ((y+1) :> w))) → φ.eval (Lc a) (t :> w) := by
    simp [ψ,FixedSatSyntax.eval_closeParams,FixedSatSyntax.eval_impl,FixedSatSyntax.eval_indAnte]
  have hbase : ψ.eval (Lc a) ![(0:D)] := (hψ 0).mpr (fun _ h => h.1)
  have hstep (t : D) (h : ψ.eval (Lc a) ![t]) : ψ.eval (Lc a) ![t+1] :=
    (hψ (t+1)).mpr (fun w hw => hw.2 t ((hψ t).mp h w hw))
  have hi := fixedSat_parameterFree_induction U ax ι hι ind oracle hU hA h0 a ψ
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hi
  exact (hψ x).mp (hi hbase hstep x) v ⟨hz,hs⟩

#print axioms FixedSatSyntax.eval_indAnte
#print axioms fixedSat_parameters_induction
end TruthLib.RigidityArithmeticUpper.SatBlock
