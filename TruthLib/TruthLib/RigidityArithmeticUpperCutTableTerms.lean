import TruthLib.RigidityArithmeticUpperCutTableIdentity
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

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "tr" => cutTableTranslate

include ax hU hA h0 in
theorem cutTable_atom_closed (a : M) (R : L.Rel 2) (x y : Term M L) :
    Hh (tr a (Semiformula.rel R ![x,y] : Formula M L).val) ↔
      mixedRelation U ι hι ind oracle hU hA h0 a R (vv a x) (vv a y) := by
  rw [cutTable_binary_closed U ax ι hι ind oracle hU hA h0]
  have he := relative_packed_native U ι hι ind oracle ((cutInterpretationTable_typed a).relT R)
    ![(vv a x).val,(vv a y).val]
  have hh : (fun i : Fin 2 => (Semiterm.fvar (![(vv a x).val,(vv a y).val] i) : Term M ℒₒᵣ)) =
      ![Bootstrapping.Semiterm.fvar (vv a x).val,Bootstrapping.Semiterm.fvar (vv a y).val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => have h : j = 0 := Subsingleton.elim _ _; subst j; rfl
  rw [hh] at he
  refine he.symm.trans ?_
  simpa only [IsTable.relT_val,Nat.cast_ofNat] using
    cutTable_row_real U ι hι ind oracle hU hA h0 a R (vv a x) (vv a y)

include ax hU hA h0 in
theorem cutTable_eq_closed (a : M) (x y : Term M L) :
    Hh (tr a (Semiformula.equal x y).val) ↔ vv a x = vv a y :=
  cutTable_atom_closed U ax ι hι ind oracle hU hA h0 a (show L.Rel 2 from .inl .eq) x y

include ax hU hA h0 in
theorem cutTable_fvar (a : M) (x : Dh) :
    vv a (Semiterm.fvar x.val) = x := by
  symm
  apply (cutInterpTermValue_iff U ax ι hι ind oracle hU hA h0 a _ x).mp
  rw [cutTableTermGraph,varEqualT_fvar]
  have he : (Semiformula.rel (Language.Eq.eq : (ℒₒᵣ).Rel 2)
      ![Semiterm.bvar 0,Semiterm.fvar x.val] : Bootstrapping.Semiformula M ℒₒᵣ 1).subst
      ![Semiterm.fvar x.val] =
      (Semiformula.equal (Semiterm.fvar x.val) (Semiterm.fvar x.val) : Formula M ℒₒᵣ) := by
    simp [Semiformula.equal]
  rw [he]
  exact relative_accepts_PA U ax ι hι ind oracle hU hA h0 (tprovable_equal_refl 𝗣𝗔 _)

include ax hU hA h0 in
theorem cutTable_old_value (a : M) (t : Term M L) (ht : IsTerm ℒₒᵣ t.val) :
    vv a t = Rv t := by
  let x := Rv t
  have h : Hh (Semiformula.equal t (Semiterm.fvar x.val)).val :=
    relativeTermValue_spec U ι hι ind oracle hU hA h0 t
  have hq : IsFormula ℒₒᵣ (Semiformula.equal t (Semiterm.fvar x.val)).val := by
    let u : Term M ℒₒᵣ := ⟨t.val,ht⟩
    have hh := (Semiformula.equal u (Semiterm.fvar x.val)).isSemiformula
    have he : (Semiformula.equal t (Semiterm.fvar x.val)).val =
        (Semiformula.equal u (Semiterm.fvar x.val)).val := by
      simp [Semiformula.equal,quote_rel_def,u]
      rfl
    rw [he]; exact hh
  have hz := (cutTable_old_readout U ax ι hι ind oracle hU hA h0 a hq).mpr h
  rw [cutTable_eq_closed U ax ι hι ind oracle hU hA h0,
    cutTable_fvar U ax ι hι ind oracle hU hA h0] at hz
  exact hz

include ax hU hA h0 in
theorem cutTable_numeral (a b : M) : vv a (cutNumeral b) = point b :=
  cutTable_old_value U ax ι hι ind oracle hU hA h0 a (cutNumeral b) (by simp [cutNumeral])

include ax hU hA h0 in
theorem cutTable_cutoff (a : M) : vv a cutName = point a := by
  let x := point a
  symm
  apply (cutInterpTermValue_iff U ax ι hι ind oracle hU hA h0 a _ x).mp
  have hn : cutName (M := M) = Bootstrapping.Semiterm.func (show L.Func 0 from .inr .cutoff) ![] := by
    ext
    simp [cutName,cutoffTerm]
    rfl
  have hf : (cutInterpretationTable_typed a).funcT (show L.Func 0 from .inr .cutoff) =
      cutConstantGraph a := by
    ext
    rw [IsTable.funcT_val,tableFunc,quote_func_def]
    change (cutInterpretationTable a).[2].[⟪(0:M),2⟫] = _
    exact cutInterpretationTable_cutoff a
  rw [hn,cutTableTermGraph,varEqualT_func,funcGraph_subst_fvar,hf]
  have he := relativeTermValue_spec U ι hι ind oracle hU hA h0 (cutNumeral a)
  have hx := relative_equal_symm U ι hι ind oracle hU hA h0 he
  have h₁ : Hh ((cutConstantGraph a).subst ![Semiterm.fvar x.val] : Formula M ℒₒᵣ).val := by
    have h₂ : ((cutConstantGraph a).subst ![Semiterm.fvar x.val] : Formula M ℒₒᵣ).val =
        (Semiformula.equal (Semiterm.fvar x.val) (cutNumeral a)).val := by
      simp [cutConstantGraph,Semiformula.equal,cutNumeral,quote_rel_def]
      rfl
    rw [h₂]
    exact hx
  let Q : Formula M ℒₒᵣ := (cutConstantGraph a).subst ![Semiterm.fvar x.val]
  have hi : Hh (⊤ 🡒 Q).val :=
    relative_old_mp U ι hι ind oracle hU hA h0 (p := Q) h₁
      (relative_accepts_PA U ax ι hι ind oracle hU hA h0 (by cl_prover))
  simpa [relativizedImp,Q,Matrix.conj] using hi

include ax hU hA h0 in
theorem cutTable_aboveOld (hd : ArithmeticDiagramAccepted (M := M) oracle) (a b : M) :
    Hh (tr a (aboveOld b)) ↔ b < a := by
  rw [←aboveOld_literal,cutTable_atom_closed U ax ι hι ind oracle hU hA h0,
    cutTable_numeral U ax ι hι ind oracle hU hA h0,cutTable_cutoff U ax ι hι ind oracle hU hA h0]
  have h := relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hd
    cutLtFormula ![b,a]
  simp [cutLtFormula,Semiformula.Operator.val,Semiformula.Operator.LT.sentence_eq,
    Function.comp_def] at h
  exact h

end TruthLib.RigidityArithmeticUpper.CutLanguage

