import TruthLib.RigidityArithmeticUpperCutTableSeedInduction
import Foundation.FirstOrder.Tarski.Ultraproduct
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
open Filter
local notation "𝒰" => hyperfilter ℕ

abbrev SeedRaw (M : Type) := Tarski.Structure.Uprod (fun _ : ℕ => M) 𝒰

@[instance_reducible] noncomputable def seedRawStr (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Tarski.Structure FixedSatLanguage (SeedRaw M) :=
  @Tarski.Structure.UprodStruc FixedSatLanguage ℕ (fun _ => M)
    (fun k => fixedSatStructure (seedRelation k)) 𝒰

attribute [local instance] seedRawStr

theorem seedRawEq (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    (SeedRaw M)↓[FixedSatLanguage] ⊧* 𝗘𝗤 FixedSatLanguage := by
  refine ⟨?_⟩
  intro σ hσ
  apply (@models_Uprod FixedSatLanguage ℕ (fun _ => M)
    (fun k => fixedSatStructure (seedRelation k)) 𝒰 _ _ σ).mpr
  apply Eventually.of_forall
  intro k
  letI := fixedSatStructure (seedRelation (M:=M) k)
  letI := fixedSatStructure_oring (seedRelation (M:=M) k)
  exact (models_theory_iff.mp (inferInstance : M↓[FixedSatLanguage] ⊧* 𝗘𝗤 FixedSatLanguage)) σ hσ

attribute [local instance] seedRawEq

abbrev SeedExt (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  Tarski.Structure.Eq.QuotEq FixedSatLanguage (SeedRaw M)

@[instance_reducible] noncomputable def seedOps (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ORingStructure (SeedExt M) where
  zero := Tarski.Structure.func (L := FixedSatLanguage) Language.Zero.zero ![]
  one := Tarski.Structure.func (L := FixedSatLanguage) Language.One.one ![]
  add a b := Tarski.Structure.func (L := FixedSatLanguage) Language.Add.add ![a,b]
  mul a b := Tarski.Structure.func (L := FixedSatLanguage) Language.Mul.mul ![a,b]
  lt a b := Tarski.Structure.rel (L := FixedSatLanguage) Language.LT.lt ![a,b]

noncomputable def seedQ (p e : SeedExt M) : Prop :=
  Tarski.Structure.rel (L:=FixedSatLanguage) (.inr FixedSatRel.sat) ![p,e]

attribute [local instance] seedOps

theorem seed_canonical (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    fixedSatStructure (seedQ (M:=M)) = (inferInstance : Tarski.Structure FixedSatLanguage (SeedExt M)) := by
  apply Tarski.Structure.ext
  · funext k f v
    rcases f with f|f
    · cases f <;> rfl
    · exact nomatch f
  · funext k r v
    rcases r with r|r
    · cases r with
      | eq =>
        change ((v 0 = v 1) : Prop) = Tarski.Structure.rel (L := FixedSatLanguage) Language.Eq.eq v
        rw [Matrix.fun_eq_vec_two (v := v)]
        exact propext (Tarski.Structure.Eq.QuotEq.rel_eq (v 0) (v 1)).symm
      | lt => rfl
    · cases r
      rw [Matrix.fun_eq_vec_two (v:=v)]
      rfl

noncomputable def seedMk (x : ℕ → M) : SeedExt M := Quotient.mk _ (⟨x⟩ : SeedRaw M)

theorem seed_surjective : Function.Surjective (seedMk (M:=M)) := by
  intro x
  induction x using Quotient.ind with
  | _ x => exact ⟨x.val,rfl⟩

theorem seed_los {n : ℕ} (φ : Semisentence FixedSatLanguage n) (v : Fin n → ℕ → M) :
    FirstOrder.Semiformula.Evalb (s:=fixedSatStructure (seedQ (M:=M))) (seedMk ∘ v) φ ↔
    ∀ᶠ k in 𝒰, FirstOrder.Semiformula.Evalb (s:=fixedSatStructure (seedRelation (M:=M) k))
      (fun i => v i k) φ := by
  rw [seed_canonical]
  have h := Tarski.Structure.Eq.QuotEq.eval_mk (M:=SeedRaw M) (φ:=φ)
    (bv:=fun i => (⟨v i⟩ : SeedRaw M)) (fv:=Empty.elim)
  simp only [Empty.eq_elim] at h
  refine h.trans ?_
  rw [seedRawStr,FirstOrder.Semiformula.eval_Uprod
    (s:=fun k : ℕ => fixedSatStructure (seedRelation (M:=M) k))]
  simp only [Empty.eq_elim]
  rfl

end TruthLib.RigidityArithmeticUpper.CutLanguage
