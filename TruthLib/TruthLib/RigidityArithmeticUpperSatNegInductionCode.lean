import TruthLib.RigidityArithmeticUpperSatNegLocal
import TruthLib.RigidityArithmeticUpperSatInductionReindex

/-! A single literal arithmetic induction matrix asserts agreement
for every smaller target code at the actual cutoff, on both actual
occurrences of the same internally long numeral-indexed Sat code. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def negIndGuard : ArithmeticSemisentence 5 :=
  “a q e p t. p < t ∧ !(negGraph ℒₒᵣ) q p ∧
    ∃ n, !lenDef n e ∧ !sigmaPullbackGraph a n p ∧ !sigmaPullbackGraph a n q”

theorem negIndGuard_iff (a q e p t : M) :
    negIndGuard.Eval ![a,q,e,p,t] Empty.elim ↔
      p < t ∧ q = neg ℒₒᵣ p ∧ SigmaPullback a (len e) p ∧ SigmaPullback a (len e) q := by
  simp [negIndGuard,sigmaPullbackGraph_iff,Matrix.comp_vecCons'']

noncomputable def instNegGuard (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 4 :=
  (⌜negIndGuard⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5).subst
    (Fin.cases (𝕹 a) (fun i => Bootstrapping.Semiterm.bvar i))

noncomputable def instNegSat (a : M) (i : Fin 4) : Bootstrapping.Semiformula M ℒₒᵣ 4 :=
  (satSemiformula a).subst (fun j => Bootstrapping.Semiterm.bvar (![i,1] j))

noncomputable def negIndBody (a : M) : M :=
  imp ℒₒᵣ (instNegGuard a).val
    (Bootstrapping.iff ℒₒᵣ (instNegSat a 2).val (neg ℒₒᵣ (instNegSat a 0).val))

noncomputable def negIndCode (a : M) : M := ^∀ (^∀ (^∀ (negIndBody a)))

theorem instNegGuard_closed (a : M) : (ℒₒᵣ).IsSemisentence (4:M) (instNegGuard a).val := by
  simpa only [Nat.cast_ofNat,instNegGuard,id] using numeral_reindex_no_free_names
    (⌜negIndGuard⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5)
    (Language.IsSemisentence.quote (V := M) negIndGuard) a (id : Fin 4 → Fin 4)

theorem instNegSat_closed (a : M) (i : Fin 4) : (ℒₒᵣ).IsSemisentence (4:M) (instNegSat a i).val := by
  simpa only [Nat.cast_ofNat,instNegSat] using reindex_no_free_names (satSemiformula a) (satCode_closed a) ![i,1]

theorem negIndBody_closed (a : M) : (ℒₒᵣ).IsSemisentence (4:M) (negIndBody a) := by
  have h := instNegSat_closed a 2
  have h' := (Language.IsSemisentence.neg_iff.mpr (instNegSat_closed a 0))
  exact Language.IsSemisentence.imp_iff.mpr
    ⟨instNegGuard_closed a,Language.IsSemisentence.and_iff.mpr
    ⟨Language.IsSemisentence.imp_iff.mpr ⟨h,h'⟩,Language.IsSemisentence.imp_iff.mpr ⟨h',h⟩⟩⟩

theorem negIndCode_closed (a : M) : (ℒₒᵣ).IsSemisentence (1:M) (negIndCode a) := by
  rw [negIndCode]
  apply Language.IsSemisentence.all_iff.mpr
  apply Language.IsSemisentence.all_iff.mpr
  apply Language.IsSemisentence.all_iff.mpr
  simpa only [show (1:M)+1+1+1=4 by norm_num] using negIndBody_closed a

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
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include hU hA h0 in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_sat_old_iff {n p q : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) (s : M) :
    S (Bootstrapping.iff ℒₒᵣ p q) n s ↔ (S p n s ↔ S q n s) := by
  rw [Bootstrapping.iff, relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0
    (old_semiformula (IsSemiformula.imp.mpr ⟨hp,hq⟩))
    (old_semiformula (IsSemiformula.imp.mpr ⟨hq,hp⟩)),
    relative_sat_old_imp U ι hι ind oracle hU hA h0 hp hq,
    relative_sat_old_imp U ι hι ind oracle hU hA h0 hq hp]
  exact iff_def.symm

include ax hDiag in
theorem instNegGuard_readout (a : M) (q e p t : D) :
    letI := Ar
    letI := Pm
    S (instNegGuard a).val 4 (packNames 4 ![q.val,e.val,p.val,t.val]) ↔
      @LT.lt D (Ar).toLT p t ∧ q = neg ℒₒᵣ p ∧ SigmaPullback (point a) (len e) p ∧ SigmaPullback (point a) (len e) q := by
  letI := Ar
  letI := Pm
  let xs : Fin 4 → D := ![q,e,p,t]
  let ys : Fin 5 → D := ![point a,q,e,p,t]
  have h := relative_numeral_reindex U ax ι hι ind oracle hU hA h0
    (⌜negIndGuard⌝ : Bootstrapping.Semiformula M ℒₒᵣ 5) a id xs
  have hx : (fun i => (xs i).val) = ![q.val,e.val,p.val,t.val] := by
    apply funext; simp [Fin.forall_fin_succ,xs]
  have hy : Fin.cases (point a).val (fun i : Fin 4 => (xs (id i)).val) =
      (fun i : Fin 5 => (ys i).val) := by
    apply funext; simp [Fin.forall_fin_succ,xs,ys]
  rw [hy] at h
  have h' : S (instNegGuard a).val 4 (packNames 4 ![q.val,e.val,p.val,t.val]) ↔
      S (⌜negIndGuard⌝ : M) (5:M) (packNames 5 (fun i => (ys i).val)) := by
    simpa only [hx,show ((4+1:ℕ):M) = 5 by norm_num,Nat.cast_ofNat,instNegGuard,id,Sentence.quote_eq] using h
  refine h'.trans ((relative_packed_old_quote U ι hι ind oracle hU hA h0 negIndGuard ys).trans ?_)
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact negIndGuard_iff (point a) q e p t

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem instNegSat_left_readout (a : M) (q e p t : D) :
    S (instNegSat a 2).val 4 (packNames 4 ![q.val,e.val,p.val,t.val]) ↔ Lc a p e := by
  have h := relative_bound_reindex U ι hι ind oracle (satSemiformula a) ![(2:Fin 4),1] ![q.val,e.val,p.val,t.val]
  have he : (![q.val,e.val,p.val,t.val] : Fin 4 → M) ∘ ![(2:Fin 4),1] = ![p.val,e.val] := by
    apply funext; simp [Fin.forall_fin_succ]
  simpa only [he,instNegSat,satSemiformula_val,Nat.cast_ofNat,literalCutSat] using h

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem instNegSat_right_readout (a : M) (q e p t : D) :
    S (instNegSat a 0).val 4 (packNames 4 ![q.val,e.val,p.val,t.val]) ↔ Lc a q e := by
  have h := relative_bound_reindex U ι hι ind oracle (satSemiformula a) ![(0:Fin 4),1] ![q.val,e.val,p.val,t.val]
  have he : (![q.val,e.val,p.val,t.val] : Fin 4 → M) ∘ ![(0:Fin 4),1] = ![q.val,e.val] := by
    apply funext; simp [Fin.forall_fin_succ]
  simpa only [he,instNegSat,satSemiformula_val,Nat.cast_ofNat,literalCutSat] using h

include ax hDiag in
theorem negIndBody_readout (a : M) (q e p t : D) :
    letI := Ar
    letI := Pm
    S (negIndBody a) 4 (packNames 4 ![q.val,e.val,p.val,t.val]) ↔
      (@LT.lt D (Ar).toLT p t ∧ q = neg ℒₒᵣ p ∧ SigmaPullback (point a) (len e) p ∧ SigmaPullback (point a) (len e) q →
        (Lc a p e ↔ ¬ Lc a q e)) := by
  letI := Ar
  letI := Pm
  have h := (instNegSat_closed a 2).isSemiformula
  have h' := (instNegSat_closed a 0).isSemiformula
  have hI : IsSemiformula ℒₒᵣ (4:M) (Bootstrapping.iff ℒₒᵣ (instNegSat a 2).val (neg ℒₒᵣ (instNegSat a 0).val)) := by
    exact (Language.IsSemisentence.and_iff.mpr
      ⟨Language.IsSemisentence.imp_iff.mpr ⟨instNegSat_closed a 2, Language.IsSemisentence.neg_iff.mpr (instNegSat_closed a 0)⟩,
       Language.IsSemisentence.imp_iff.mpr ⟨Language.IsSemisentence.neg_iff.mpr (instNegSat_closed a 0),instNegSat_closed a 2⟩⟩).isSemiformula
  rw [negIndBody,relative_sat_old_imp U ι hι ind oracle hU hA h0 (instNegGuard_closed a).isSemiformula hI,
    relative_sat_old_iff U ι hι ind oracle hU hA h0 h h'.neg,←old_formula_neg h',
    relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0 (old_semiformula h'),
    instNegGuard_readout U ax ι hι ind oracle hU hA h0 hDiag,
    instNegSat_left_readout U ι hι ind oracle,instNegSat_right_readout U ι hι ind oracle]

include ax hDiag in
theorem negIndCode_readout (a : M) (t : D) :
    letI := Ar
    letI := Pm
    S (negIndCode a) 1 (ppair t.val 0) ↔
      ∀ p e : D, @LT.lt D (Ar).toLT p t → SigmaPullback (point a) (len e) p → SigmaPullback (point a) (len e) (neg ℒₒᵣ p) →
        (Lc a p e ↔ ¬ Lc a (neg ℒₒᵣ p) e) := by
  letI := Ar
  letI := Pm
  have he : (1:M)+1+1+1 = 4 := by norm_num
  have hb : IsSemiformula CutLanguage.L ((1:M)+1+1+1) (negIndBody a) := by
    rw [he]
    exact old_semiformula (negIndBody_closed a).isSemiformula
  have h₁ : IsSemiformula CutLanguage.L ((1:M)+1+1) (^∀ (negIndBody a)) := by simp [hb]
  have h₂ : IsSemiformula CutLanguage.L ((1:M)+1) (^∀ (^∀ (negIndBody a))) := by simp [h₁]
  rw [negIndCode,relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h₂]
  apply forall_congr'
  intro p
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h₁]
  apply forall_congr'
  intro e
  have h (q : D) : S (negIndBody a) ((1:M)+1+1+1) (ppair q.val (ppair e.val (ppair p.val (ppair t.val 0)))) ↔
      (@LT.lt D (Ar).toLT p t ∧ q = neg ℒₒᵣ p ∧ SigmaPullback (point a) (len e) p ∧ SigmaPullback (point a) (len e) q →
        (Lc a p e ↔ ¬ Lc a q e)) := by
    rw [he]
    exact negIndBody_readout U ax ι hι ind oracle hU hA h0 hDiag a q e p t
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hb]
  simp_rw [h]
  constructor
  · intro hyp hlt hp hq
    exact hyp _ ⟨hlt,rfl,hp,hq⟩
  · rintro hyp q ⟨hlt,rfl,hp,hq⟩
    exact hyp hlt hp hq

end TruthLib.RigidityArithmeticUpper.SatBlock
