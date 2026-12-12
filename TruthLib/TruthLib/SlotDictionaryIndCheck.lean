import TruthLib.SlotDictionaryIndAtoms

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open RigidityCompactStages

attribute [local irreducible] bvCertificate concatCertificate concatRow nativeBVMax nativeFormulaBVRow nativeFvarVecCertificate nativeImpCertificate nativeInductionArgs nativeInductionBodyCertificate nativePAInductionCertificate nativeTermBVRow nativeTermBVTable universalIterationCertificate

attribute [local irreducible] dnativeImpCertificate dnativeInductionArgs dnativeSingleTermSubst
  dqqAllDef nativeSingleTermSubst

local notation "Ev" => Semiformula.Evalb

private theorem body_native (B p y : V) :
    (V ⊧/![B,p,y] nativeInductionBodyCertificate.val) ↔
    ∃ z < B, ∃ s < B, Ev ![B,z,s] nativeInductionArgs.val ∧
    ∃ a < B, ∃ c < B, ∃ A < B, ∃ E < B, ∃ F < B, ∃ H < B,
      Ev ![A,E,z,p,a] nativeSingleTermSubst.val ∧ Ev ![F,H,s,p,c] nativeSingleTermSubst.val ∧
    ∃ i < B, ∃ I < B, Ev ![I,p,c,i] nativeImpCertificate.val ∧
    ∃ u < B, ∃ v < B, Ev ![u,i] qqAllDef.val ∧ Ev ![v,p] qqAllDef.val ∧
    ∃ j < B, ∃ J < B, ∃ L < B, Ev ![J,u,v,j] nativeImpCertificate.val ∧
      Ev ![L,a,j,y] nativeImpCertificate.val := by
  simp only [nativeInductionBodyCertificate,Bounding.HierarchySymbol.Semiformula.val_mkSigma,Semiformula.Evalb,
    Semiformula.eval_bexsLT, Semiformula.eval_substs,LogicalConnective.HomClass.map_and,
    FirstOrder.Semiterm.val_bvar, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Matrix.empty_eq,Function.comp_def]
  all_goals rfl

#print axioms body_native

private theorem ex_eval {n : Nat} {t : ATPortableBounded.Term n} {f : MacroFormula (n+1)}
    {e : Fin n → V} {x : V} {q : V → Prop} (ht : t.val e = x)
    (h : ∀ a, f.holds (Fin.cases a e) ↔ q a) :
    (MacroFormula.exLt t f).holds e ↔ ∃ a < x, q a := by
  subst x
  exact exists_congr (fun a => and_congr Iff.rfl (h a))

private theorem ex_le_eval {n : Nat} {t : ATPortableBounded.Term n} {f : MacroFormula (n+1)}
    {e : Fin n → V} {x : V} {q : V → Prop} (ht : t.val e = x+1)
    (h : ∀ a, f.holds (Fin.cases a e) ↔ q a) :
    (MacroFormula.exLt t f).holds e ↔ ∃ a ≤ x, q a := by
  exact exists_congr (fun a => and_congr (by rw [ht,← le_iff_lt_succ]) (h a))

private theorem conj_eval {n : Nat} {f g : MacroFormula n} {e : Fin n → V} {p q : Prop}
    (h : f.holds e ↔ p) (k : g.holds e ↔ q) :
    (MacroFormula.conj f g).holds e ↔ p ∧ q := and_congr h k

private theorem body_portable (B p y : V) :
    (dnativeInductionBodyCertificate.holds ![B,p,y]) ↔
    ∃ z < B, ∃ s < B, dnativeInductionArgs.holds ![B,z,s] ∧
    ∃ a < B, ∃ c < B, ∃ A < B, ∃ E < B, ∃ F < B, ∃ H < B,
      dnativeSingleTermSubst.holds ![A,E,z,p,a] ∧ dnativeSingleTermSubst.holds ![F,H,s,p,c] ∧
    ∃ i < B, ∃ I < B, dnativeImpCertificate.holds ![I,p,c,i] ∧
    ∃ u < B, ∃ v < B, dqqAllDef.holds ![u,i] ∧ dqqAllDef.holds ![v,p] ∧
    ∃ j < B, ∃ J < B, ∃ L < B, dnativeImpCertificate.holds ![J,u,v,j] ∧
      dnativeImpCertificate.holds ![L,a,j,y] := by
  unfold dnativeInductionBodyCertificate
  refine ex_eval rfl (fun z => ?_)
  refine ex_eval rfl (fun s => ?_)
  refine conj_eval (call3_eval _ _ _ _ _) ?_
  refine ex_eval rfl (fun a => ?_)
  refine ex_eval rfl (fun c => ?_)
  refine ex_eval rfl (fun A => ?_)
  refine ex_eval rfl (fun E => ?_)
  refine ex_eval rfl (fun F => ?_)
  refine ex_eval rfl (fun H => ?_)
  refine conj_eval (call5_eval _ _ _ _ _ _ _) ?_
  refine conj_eval (call5_eval _ _ _ _ _ _ _) ?_
  refine ex_eval rfl (fun i => ?_)
  refine ex_eval rfl (fun I => ?_)
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  refine ex_eval rfl (fun u => ?_)
  refine ex_eval rfl (fun v => ?_)
  refine conj_eval (call2_eval _ _ _ _) ?_
  refine conj_eval (call2_eval _ _ _ _) ?_
  refine ex_eval rfl (fun j => ?_)
  refine ex_eval rfl (fun J => ?_)
  refine ex_eval rfl (fun L => ?_)
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  exact call4_eval _ _ _ _ _ _


#print axioms body_portable

theorem dnativeInductionBodyCertificate_exact (B p y : V) :
    dnativeInductionBodyCertificate.holds ![B,p,y] ↔ V ⊧/![B,p,y] nativeInductionBodyCertificate.val := by
  rw [body_portable,body_native]
  simp only [dnativeInductionArgs_exact,dnativeSingleTermSubst_exact,dnativeImpCertificate_exact,dqqAllDef_exact]

#print axioms dnativeInductionBodyCertificate_exact

attribute [local irreducible] dbvCertificate dfreeShiftFormulaCertificate dnativeFvarVecCertificate
  dnativeInductionBodyCertificate dscopedFormulaCertificate dsubstCertificate duniversalIterationCertificate
  scopedFormulaCertificate freeShiftFormulaCertificate substCertificate

private theorem pa_native (R p : V) :
    (V ⊧/![R,p] nativePAInductionCertificate.val) ↔
    ∃ m ≤ p, ∃ b ≤ p, ∃ P < R, ∃ C < R, ∃ D < R, ∃ W < R, ∃ X < R, ∃ Y < R,
      Ev ![P,b,m,p] universalIterationCertificate.val ∧
      Ev ![C,D,m,b] scopedFormulaCertificate.val ∧ Ev ![W,b,m] bvCertificate.val ∧
      Ev ![X,Y,b,b] freeShiftFormulaCertificate.val ∧
      ∃ fv < R, ∃ H < R, ∃ J < R, Ev ![H,J,m,fv] nativeFvarVecCertificate.val ∧
      ∃ s < R, ∃ K < R, ∃ L < R, Ev ![K,L,fv,b,s] substCertificate.val ∧
      ∃ k ≤ s, ∃ E < R, ∃ F < R, ∃ Z < R,
        Ev ![E,F,1,k] scopedFormulaCertificate.val ∧ Ev ![Z,k,s] nativeInductionBodyCertificate.val := by
  have n1 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl
  simp [nativePAInductionCertificate,Semiformula.Evalb,Semiterm.Operator.val,n1,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

#print axioms pa_native

private theorem pa_portable (R p : V) :
    dnativePAInductionCertificate.holds ![R,p] ↔
    ∃ m ≤ p, ∃ b ≤ p, ∃ P < R, ∃ C < R, ∃ D < R, ∃ W < R, ∃ X < R, ∃ Y < R,
      duniversalIterationCertificate.holds ![P,b,m,p] ∧
      dscopedFormulaCertificate.holds ![C,D,m,b] ∧ dbvCertificate.holds ![W,b,m] ∧
      dfreeShiftFormulaCertificate.holds ![X,Y,b,b] ∧
      ∃ fv < R, ∃ H < R, ∃ J < R, dnativeFvarVecCertificate.holds ![H,J,m,fv] ∧
      ∃ s < R, ∃ K < R, ∃ L < R, dsubstCertificate.holds ![K,L,fv,b,s] ∧
      ∃ k ≤ s, ∃ E < R, ∃ F < R, ∃ Z < R,
        dscopedFormulaCertificate.holds ![E,F,1,k] ∧ dnativeInductionBodyCertificate.holds ![Z,k,s] := by
  unfold dnativePAInductionCertificate
  refine ex_le_eval rfl (fun m => ?_)
  refine ex_le_eval rfl (fun b => ?_)
  refine ex_eval rfl (fun P => ?_)
  refine ex_eval rfl (fun C => ?_)
  refine ex_eval rfl (fun D => ?_)
  refine ex_eval rfl (fun W => ?_)
  refine ex_eval rfl (fun X => ?_)
  refine ex_eval rfl (fun Y => ?_)
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  refine conj_eval (call3_eval _ _ _ _ _) ?_
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  refine ex_eval rfl (fun fv => ?_)
  refine ex_eval rfl (fun H => ?_)
  refine ex_eval rfl (fun J => ?_)
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  refine ex_eval rfl (fun s => ?_)
  refine ex_eval rfl (fun K => ?_)
  refine ex_eval rfl (fun L => ?_)
  refine conj_eval (call5_eval _ _ _ _ _ _ _) ?_
  refine ex_le_eval rfl (fun k => ?_)
  refine ex_eval rfl (fun E => ?_)
  refine ex_eval rfl (fun F => ?_)
  refine ex_eval rfl (fun Z => ?_)
  refine conj_eval (call4_eval _ _ _ _ _ _) ?_
  exact call3_eval _ _ _ _ _


#print axioms pa_portable

theorem dnativePAInductionCertificate_exact (R p : V) :
    dnativePAInductionCertificate.holds ![R,p] ↔ V ⊧/![R,p] nativePAInductionCertificate.val := by
  rw [pa_portable,pa_native]
  simp only [dbvCertificate_exact,dfreeShiftFormulaCertificate_exact,dnativeFvarVecCertificate_exact,
    dnativeInductionBodyCertificate_exact,dscopedFormulaCertificate_exact,dsubstCertificate_exact,
    duniversalIterationCertificate_exact]

#print axioms dnativePAInductionCertificate_exact

end TruthLib.RigidityFullReflection.SlotDictionary
