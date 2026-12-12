import TruthLib.RigidityArithmeticUpperCutTableSeedDiagram
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false

def seedAtom : Semisentence FixedSatLanguage 1 :=
  FirstOrder.Semiformula.rel (.inr FixedSatRel.sat) ![#0,‘0’]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem seedAtom_iff (Q : M → M → Prop) (p : M) :
    letI := fixedSatStructure Q
    seedAtom.Evalb ![p] ↔ Q p 0 := Iff.rfl

noncomputable def seedErase (k : ℕ) : {n : ℕ} → FixedSatSyntax n → ArithmeticSemisentence n
  | _, .arithmetic φ => φ
  | _, .sat t _ => (seedPredicate k)/[t]
  | _, .neg φ => ∼(seedErase k φ)
  | _, .and φ ψ => seedErase k φ ⋏ seedErase k ψ
  | _, .or φ ψ => seedErase k φ ⋎ seedErase k ψ
  | _, .all φ => ∀¹ (seedErase k φ)
  | _, .exs φ => ∃¹ (seedErase k φ)

def seedRelation (k : ℕ) (p _ : M) : Prop := seedAccepted k p

theorem seedErase_iff (k : ℕ) {n : ℕ} (φ : FixedSatSyntax n) (v : Fin n → M) :
    φ.eval (seedRelation k) v ↔ (M ⊧/v (seedErase k φ)) := by
  induction φ with
  | arithmetic => rfl
  | sat t u =>
    have h := (seedPredicate_iff k (t.val v Empty.elim)).symm
    simpa [seedRelation,FixedSatSyntax.eval,seedErase,FirstOrder.Semiformula.Evalb,
      FirstOrder.Semiformula.eval_substs,Matrix.comp_vecCons''] using h
  | neg φ ih => simpa [seedErase,FixedSatSyntax.eval,FirstOrder.Semiformula.Evalb] using not_congr (ih v)
  | and φ ψ ih ig => exact and_congr (ih v) (ig v)
  | or φ ψ ih ig => exact or_congr (ih v) (ig v)
  | all φ ih => exact forall_congr' (fun x => ih (x :> v))
  | exs φ ih => exact exists_congr (fun x => ih (x :> v))

theorem seed_parameters_induction (k : ℕ) {n : ℕ} (φ : FixedSatSyntax (n+1)) (v : Fin n → M) :
    φ.eval (seedRelation k) (0 :> v) →
    (∀ y : M, φ.eval (seedRelation k) (y :> v) → φ.eval (seedRelation k) ((y+1) :> v)) →
    ∀ x : M, φ.eval (seedRelation k) (x :> v) := by
  simp only [seedErase_iff]
  exact expandedInduct_params
    (Semantics.ModelsSet.union_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) |>.2)
    (seedErase k φ) v

/-- At a fixed standard cutoff the expansion is definitional. -/
theorem seed_induction (k : ℕ) :
    letI := fixedSatStructure (seedRelation (M:=M) k)
    M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True) := by
  letI := fixedSatStructure (seedRelation (M:=M) k)
  apply models_theory_iff.mpr
  rintro s ⟨φ,-,rfl⟩
  rw [models_iff,FirstOrder.Semiformula.eval_univCl]
  intro w
  let φ₀ : Semisentence FixedSatLanguage (φ.fvSup+1) :=
    (fixedSatBindParameters φ.fvSup) ▹ φ
  let Ψ := FixedSatSyntax.ofFormula φ₀
  have hr (x : M) : Ψ.eval (seedRelation k) (x :> fun i : Fin φ.fvSup => w i.val) ↔
      FirstOrder.Semiformula.Eval (s := fixedSatStructure (seedRelation k)) ![x] w φ :=
    (FixedSatSyntax.ofFormula_eval (seedRelation k) φ₀ _).trans (fixedSatBindParameters_eval (seedRelation k) φ x w)
  have hi := seed_parameters_induction k Ψ
    (fun i : Fin φ.fvSup => w i.val)
  have himp : (FirstOrder.Semiformula.Eval (s := fixedSatStructure (seedRelation k)) ![(0:M)] w φ) →
    (∀ y : M, FirstOrder.Semiformula.Eval (s := fixedSatStructure (seedRelation k)) ![y] w φ →
      FirstOrder.Semiformula.Eval (s := fixedSatStructure (seedRelation k)) ![y+1] w φ) →
    ∀ x : M, FirstOrder.Semiformula.Eval (s := fixedSatStructure (seedRelation k)) ![x] w φ := by
    intro h0 hs x
    exact (hr x).mp (hi ((hr 0).mpr h0) (fun i hii => (hr (i+1)).mpr (hs i ((hr i).mp hii))) x)
  have h0term : ∀ q : Fin 0 → M,
      FirstOrder.Semiterm.val (s := fixedSatStructure (seedRelation k)) q w (‘0’ : Semiterm FixedSatLanguage ℕ 0) = (0:M) := by
    intro q; rfl
  have hsTerm (x : M) :
      FirstOrder.Semiterm.val (s := fixedSatStructure (seedRelation k)) ![x] w
      (‘#0 + 1’ : Semiterm FixedSatLanguage ℕ 1) = x+1 := by
    rfl
  simpa [succInd,FirstOrder.Semiformula.eval_substs,Matrix.comp_vecCons'',h0term,hsTerm] using himp
end TruthLib.RigidityArithmeticUpper.CutLanguage
