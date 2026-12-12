import TruthLib.RigidityArithmeticUpperCutTableTermReadout
import TruthLib.RigidityArithmeticUpperCutInternalTableReadout

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

noncomputable def cutInterpTermValue (a : M) (t : Term M L) : Dh :=
  ((cutTableTermGraph_unique U ax ι hι ind oracle hU hA h0 a t).exists).choose

include ax hU hA h0 in
theorem cutInterpTermValue_iff (a : M) (t : Term M L) (x : Dh) :
    Hh ((cutTableTermGraph a t).subst ![Semiterm.fvar x.val] : Formula M ℒₒᵣ).val ↔
      x = cutInterpTermValue U ax ι hι ind oracle hU hA h0 a t := by
  let hu := cutTableTermGraph_unique U ax ι hι ind oracle hU hA h0 a t
  exact ⟨fun hx => hu.unique hx hu.exists.choose_spec,fun h => h ▸ hu.exists.choose_spec⟩

include hU hA h0 in
private theorem cutHeap_all₂ (P : Bootstrapping.Semiformula M ℒₒᵣ 2) :
    Hh (∀¹ (∀¹ P)).val ↔ ∀ y x : Dh,
      Hh (P.subst ![Semiterm.fvar x.val,Semiterm.fvar y.val] : Formula M ℒₒᵣ).val := by
  have h₁ : IsSemiformula L (0+1:M) (^∀ P.val) := by simpa using old_semiformula (∀¹ P).isSemiformula
  have h₂ : IsSemiformula L ((0+1)+1:M) P.val := by
    simpa only [zero_add,one_add_one_eq_two,Nat.cast_ofNat] using old_semiformula P.isSemiformula
  rw [←relativeHenkinSatisfies_zero_iff U ι hι ind oracle (old_semiformula (∀¹ (∀¹ P)).isSemiformula) 0]
  change Sh (^∀ (^∀ P.val)) 0 0 ↔ _
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h₁]
  apply forall_congr'
  intro y
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h₂]
  apply forall_congr'
  intro x
  have h := relative_packed_native U ι hι ind oracle P ![x.val,y.val]
  have eq : (fun i : Fin 2 => (Bootstrapping.Semiterm.fvar (![x.val,y.val] i) : Term M ℒₒᵣ)) =
      ![Bootstrapping.Semiterm.fvar x.val,Bootstrapping.Semiterm.fvar y.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => have h : j = 0 := Subsingleton.elim _ _; subst j; rfl
  rw [eq] at h
  simpa [packNames,Matrix.vecTail,one_add_one_eq_two] using h

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
private theorem cutHeap_and (P Q : Formula M ℒₒᵣ) :
    Hh (P ⋏ Q).val ↔ Hh P.val ∧ Hh Q.val := by
  exact relativeHenkinSet_and_iff U ι hι ind oracle hU hA h0 (p := oldFormulaInto P) (q := oldFormulaInto Q)

include hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
private theorem cutHeap_imp (P Q : Formula M ℒₒᵣ) :
    Hh (P 🡒 Q).val ↔ (Hh P.val → Hh Q.val) := by
  rw [←relativeHenkinSatisfies_zero_iff U ι hι ind oracle (old_semiformula (P 🡒 Q).isSemiformula) 0,
    ←relativeHenkinSatisfies_zero_iff U ι hι ind oracle (old_semiformula P.isSemiformula) 0,
    ←relativeHenkinSatisfies_zero_iff U ι hι ind oracle (old_semiformula Q.isSemiformula) 0]
  exact relative_sat_old_imp U ι hι ind oracle hU hA h0 P.isSemiformula Q.isSemiformula 0

local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0

include ax hU hA h0 in
theorem cutTable_binary_closed (a : M) (R : L.Rel 2) (v : Fin 2 → Term M L) :
    Hh (cutTableTranslate a (Semiformula.rel R v : Formula M L).val) ↔
      Hh (((cutInterpretationTable_typed a).relT R).subst
        ![Semiterm.fvar (vv a (v 0)).val,Semiterm.fvar (vv a (v 1)).val] : Formula M ℒₒᵣ).val := by
  let hT := cutInterpretationTable_typed a
  let B := hT.relT R
  let A := fun i => cutTableTermGraph a (v i)
  let guard : Fin 2 → Bootstrapping.Semiformula M ℒₒᵣ 2 := fun i =>
    hT.domT.subst ![Semiterm.bvar (i.addCast 0)] ⋏
      (A i).subst ![Semiterm.bvar (i.addCast 0)]
  let P : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
    Matrix.conj guard 🡒 B.subst (fun i => Semiterm.bvar (i.addCast 0))
  rw [cutTableTranslate,translate_rel_typed hT R]
  change Hh (∀¹ (∀¹ P)).val ↔ _
  rw [cutHeap_all₂ U ι hι ind oracle hU hA h0]
  let inst (x y : Dh) : Bootstrapping.SemitermVec M ℒₒᵣ 2 0 :=
    ![Semiterm.fvar x.val,Semiterm.fvar y.val]
  have ed : hT.domT = (⊤ : Bootstrapping.Semiformula M ℒₒᵣ 1) := by
    ext
    change tableDomain (cutInterpretationTable a) = ^⊤
    rw [tableDomain,cutInterpretationTable_domain]
    rfl
  have top : Hh (⊤ : Formula M ℒₒᵣ).val :=
    relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by simp)
  have coil (x y : Dh) : Hh (P.subst (inst x y)).val ↔
      (x = vv a (v 0) → y = vv a (v 1) → Hh (B.subst (inst x y)).val) := by
    have pe : P.subst (inst x y) =
        (((⊤ ⋏ (A 0).subst ![Semiterm.fvar x.val]) ⋏
          (⊤ ⋏ (A 1).subst ![Semiterm.fvar y.val]) ⋏ ⊤) 🡒 B.subst (inst x y)) := by
      have hf (i : Fin 2) : i.addCast 0 = i := Fin.ext rfl
      simp [P,guard,ed,hf,Matrix.conj,inst,Bootstrapping.Semiformula.substs_substs,
        Matrix.vecTail,Matrix.vecHead]
    rw [pe,cutHeap_imp U ι hι ind oracle hU hA h0]
    simp only [cutHeap_and U ι hι ind oracle hU hA h0,top,true_and,and_true,A,
      cutInterpTermValue_iff U ax ι hι ind oracle hU hA h0,and_imp]
  constructor
  · intro hh
    exact (coil _ _).1 (hh _ _) rfl rfl
  · intro hh y x
    apply (coil x y).2
    rintro rfl rfl
    exact hh

/- Actual assignment substitution commutes with this mixed translation for
arbitrary internal source arity (the substitution itself is a vector of names). -/
omit [𝗘𝗤 L ⪯ U] in
theorem cutTable_assignment (a n p s : M) (hp : IsSemiformula L n p) :
    Sh (cutTableTranslate a p) n s ↔
      Hh (cutTableTranslate a (subst L (henkinFvarVec n s) p)) := by
  unfold RelativeHenkinSatisfies cutTableTranslate
  rw [old_subst (cutInterpretationTable_translate_typed a hp)
      (isSemitermVec_henkinFvarVec ℒₒᵣ n s),
    translate_subst (cutInterpretationTable_typed a) (isSemitermVec_henkinFvarVec L n s)
      (fun i hi => Or.inr ⟨_,nth_henkinFvarVec n s i hi⟩) hp]

private theorem cutTable_vector_inst {n : M} {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) (s : M) :
    termSubstVec L ((2:ℕ):M) (henkinFvarVec n s) (matrixToVec v) =
      SemitermVec.val (fun i => termInstance (ht i) s) := by
  have hv := (isSemitermVec_matrixToVec ht).isUTerm
  apply nth_ext' ((2 : ℕ) : M) (by rw [len_termSubstVec hv]) (by simp [one_add_one_eq_two])
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat (show i < ((2:ℕ):M) by simpa using hi)
  have hj : j < 2 := by exact_mod_cast hi
  rw [nth_termSubstVec hv hi]
  have he := SemitermVec.val_nth_eq (fun j => termInstance (ht j) s) ⟨j,hj⟩
  beta_reduce at he
  rw [he,matrixToVec_nth v ⟨j,hj⟩]
  rfl

include ax hU hA h0 in
theorem cutTable_binary_assignment (a n s : M) (R : L.Rel 2) {v : Fin 2 → M}
    (ht : ∀ i, IsSemiterm L n (v i)) :
    Sh (cutTableTranslate a (^rel ((2:ℕ):M) ⌜R⌝ (matrixToVec v))) n s ↔
      Sh (tableRel (cutInterpretationTable a) ((2:ℕ):M) ⌜R⌝) 2
        (packNames 2 ![(vv a (termInstance (ht 0) s)).val,(vv a (termInstance (ht 1) s)).val]) := by
  let ts := fun i => termInstance (ht i) s
  have hR : L.IsRel (((2:ℕ):M)) (⌜R⌝ : M) := codeIn_rel_quote R
  have hp : IsSemiformula L n (^rel ((2:ℕ):M) ⌜R⌝ (matrixToVec v)) :=
    IsSemiformula.rel.mpr ⟨hR,isSemitermVec_matrixToVec ht⟩
  have hb := cutTable_binary_closed U ax ι hι ind oracle hU hA h0 a R ts
  rw [cutTable_assignment U ι hι ind oracle a n _ s hp,substs_rel hR
    (isSemitermVec_matrixToVec ht).isUTerm,cutTable_vector_inst ht s]
  have e : ((Semiformula.rel R ts : Formula M L).val) =
      ^rel ((2:ℕ):M) ⌜R⌝ (SemitermVec.val ts) := by simp
  rw [←e,hb]
  let B := (cutInterpretationTable_typed a).relT R
  let x := vv a (ts 0)
  let y := vv a (ts 1)
  have h := relative_packed_native U ι hι ind oracle B ![x.val,y.val]
  have hv : (fun i : Fin 2 => (Semiterm.fvar (![x.val,y.val] i) : Term M ℒₒᵣ)) =
      ![Bootstrapping.Semiterm.fvar x.val,Bootstrapping.Semiterm.fvar y.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => have h : j = 0 := Subsingleton.elim _ _; subst j; rfl
  rw [hv] at h
  simpa only [B,IsTable.relT_val,Nat.cast_ofNat,x,y,ts] using h.symm

end TruthLib.RigidityArithmeticUpper.CutLanguage
