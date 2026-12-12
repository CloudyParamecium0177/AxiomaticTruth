import Foundation.FirstOrder.Arithmetic.Basic.Model
import Foundation.FirstOrder.Tarski.Model

/-! Expansion of the native arithmetic language by one relation of arity k.
The existing names are retained for Paper III. The public arithmetic
namespace re-exports these very declarations, not a second language. -/

namespace TruthLib.EAPaperDefinitionFormulas
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

inductive PredSymbol (arity : ℕ) : ℕ → Type where
  | pred : PredSymbol arity arity

def PredLang (k : ℕ) : Language where
  Func _ := Empty
  Rel := PredSymbol k

abbrev Expanded (k : ℕ) : Language := (ℒₒᵣ).add (PredLang k)

variable {V : Type} [ORingStructure V]

@[instance_reducible] def predicateStructure {k : ℕ} (P : (Fin k → V) → Prop) :
    Tarski.Structure (PredLang k) V where
  func := fun _ f => Empty.elim f
  rel := fun _ r => match r with | .pred => P

abbrev expandedStructure {k : ℕ} (P : (Fin k → V) → Prop) :
    Tarski.Structure (Expanded k) V :=
  @Tarski.Structure.add ℒₒᵣ (PredLang k) V inferInstance (predicateStructure P)

def liftAr {k n : ℕ} (φ : ArithmeticSemisentence n) :
    Semisentence (Expanded k) n :=
  Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ (PredLang k)) φ

def sourceAtom (k : ℕ) : Semisentence (Expanded k) k :=
  Semiformula.rel (Sum.inr PredSymbol.pred) Semiterm.bvar

theorem liftAr_eval {k n : ℕ} (P : (Fin k → V) → Prop)
    (v : Fin n → V) (φ : ArithmeticSemisentence n) :
    (liftAr (k := k) φ).Eval (s := expandedStructure P) v Empty.elim ↔ V ⊧/v φ := by
  let _ : Tarski.Structure (PredLang k) V := predicateStructure P
  exact Tarski.Structure.eval_lMap_add₁ φ v Empty.elim

theorem sourceAtom_eval {k : ℕ} (P : (Fin k → V) → Prop) (v : Fin k → V) :
    (sourceAtom k).Eval (s := expandedStructure P) v Empty.elim ↔ P v := by
  rfl

end TruthLib.EAPaperDefinitionFormulas

namespace TruthLib.Arithmetic.PredicateLanguage
export TruthLib.EAPaperDefinitionFormulas (PredSymbol PredLang Expanded predicateStructure expandedStructure
  liftAr sourceAtom liftAr_eval sourceAtom_eval)
namespace PredSymbol
export TruthLib.EAPaperDefinitionFormulas.PredSymbol (pred)
end PredSymbol

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

instance languageORing (k : ℕ) : (Expanded k).ORing := Language.ORing.mk

variable {V : Type} [ORingStructure V] {k : ℕ}

theorem reduct (P : (Fin k → V) → Prop) :
    (expandedStructure P).lMap (Language.Hom.add₁ ℒₒᵣ (PredLang k)) = standardModel V := rfl

theorem expandedStructure_oring (P : (Fin k → V) → Prop) :
    letI := expandedStructure P
    Tarski.Structure.ORing (Expanded k) V := by
  let _ := expandedStructure P
  let _ : Tarski.Structure.Zero (Expanded k) V := ⟨rfl⟩
  let _ : Tarski.Structure.One (Expanded k) V := ⟨rfl⟩
  let _ : Tarski.Structure.Add (Expanded k) V := ⟨fun _ _ => rfl⟩
  let _ : Tarski.Structure.Mul (Expanded k) V := ⟨fun _ _ => rfl⟩
  let _ : Tarski.Structure.Eq (Expanded k) V := ⟨fun _ _ => Iff.rfl⟩
  let _ : Tarski.Structure.LT (Expanded k) V := ⟨fun _ _ => Iff.rfl⟩
  infer_instance

end TruthLib.Arithmetic.PredicateLanguage
