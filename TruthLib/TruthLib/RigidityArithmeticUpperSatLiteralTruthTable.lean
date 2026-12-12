import TruthLib.RigidityArithmeticUpperSatTruthTable
import TruthLib.RigidityArithmeticUpperTrace

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def emptyAssignGuard : ArithmeticSemisentence 2 := “e p. e = 0”
noncomputable def emptyAssignSwap (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (satSemiformula a).subst (fun j => Bootstrapping.Semiterm.bvar (![1,0] j))
noncomputable def emptyAssignBody (a : M) : M :=
  (⌜emptyAssignGuard⌝ : M) ^⋏ (emptyAssignSwap a).val

theorem emptyAssignSwap_closed (a : M) : (ℒₒᵣ).IsSemisentence (2:M) (emptyAssignSwap a).val := by
  have h := reindex_no_free_names (m:=2) (satSemiformula a)
    (by simpa only [Nat.cast_ofNat,satSemiformula_val] using satCode_closed a) ![1,0]
  change (ℒₒᵣ).IsSemisentence (2:M)
    ((satSemiformula a).subst (fun j => Bootstrapping.Semiterm.bvar (![1,0] j))).val
  convert h using 1

theorem emptyAssignBody_closed (a : M) : (ℒₒᵣ).IsSemisentence (2:M) (emptyAssignBody a) :=
  Language.IsSemisentence.and_iff.mpr
    ⟨Language.IsSemisentence.quote _ ,emptyAssignSwap_closed a⟩

noncomputable def emptyAssignSat (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  ⟨^∃ (emptyAssignBody a),by
    apply IsSemiformula.exs.mpr
    simpa only [show ((1:ℕ):M)+1=2 by norm_num] using (emptyAssignBody_closed a).isSemiformula⟩

theorem emptyAssignSat_closed (a : M) : (ℒₒᵣ).IsSemisentence (1:M) (emptyAssignSat a).val := by
  apply Language.IsSemisentence.exs_iff.mpr
  simpa only [show (1:M)+1=2 by norm_num] using emptyAssignBody_closed a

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
theorem emptyAssignGuard_readout (e p : D) :
    letI := Ar
    S (⌜emptyAssignGuard⌝ : M) 2 (ppair e.val (ppair p.val 0)) ↔ e = (0:D) := by
  letI := Ar
  have hz := relative_packed_old_quote U ι hι ind oracle hU hA h0 emptyAssignGuard ![e,p]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hz
  simpa [emptyAssignGuard,Semiformula.Evalb,packNames,Matrix.vecTail] using hz

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem emptyAssignSwap_readout (a : M) (e p : D) :
    S (emptyAssignSwap a).val 2 (ppair e.val (ppair p.val 0)) ↔ Lc a p e := by
  have he : (![e.val,p.val] : Fin 2 → M) ∘ ![1,0] = ![p.val,e.val] := by
    apply funext; simp [Fin.forall_fin_succ]
  have hr := relative_bound_reindex U ι hι ind oracle (satSemiformula a) ![1,0] ![e.val,p.val]
  rw [he] at hr
  simpa [emptyAssignSwap,satSemiformula_val,literalCutSat,packNames,Matrix.vecTail] using hr

include hU hA h0 in
theorem emptyAssignBody_readout (a : M) (e p : D) :
    letI := Ar
    S (emptyAssignBody a) 2 (ppair e.val (ppair p.val 0)) ↔ e = (0:D) ∧ Lc a p e := by
  letI := Ar
  have hg : IsSemiformula ℒₒᵣ (2:M) (⌜emptyAssignGuard⌝ : M) := by
    simpa only [Nat.cast_ofNat] using (Language.IsSemisentence.quote (V:=M) emptyAssignGuard).isSemiformula
  rw [emptyAssignBody,relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0
    (old_semiformula hg) (old_semiformula (emptyAssignSwap_closed a).isSemiformula),
    emptyAssignGuard_readout U ι hι ind oracle hU hA h0,
    emptyAssignSwap_readout U ι hι ind oracle]

include hU hA h0 in
theorem emptyAssignSat_readout (a : M) (p : D) :
    letI := Ar
    S (emptyAssignSat a).val 1 (ppair p.val 0) ↔ Lc a p (0 : D) := by
  letI := Ar
  have hb : IsSemiformula CutLanguage.L ((1:M)+1) (emptyAssignBody a) := by
    rw [show (1:M)+1=2 by norm_num]
    exact old_semiformula (emptyAssignBody_closed a).isSemiformula
  rw [emptyAssignSat,relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hb]
  simp only [show (1:M)+1=2 by norm_num]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨rfl,he'⟩ := (emptyAssignBody_readout U ι hι ind oracle hU hA h0 a e p).mp he
    exact he'
  · intro hp
    exact ⟨0,(emptyAssignBody_readout U ι hι ind oracle hU hA h0 a 0 p).mpr ⟨rfl,hp⟩⟩

include ax hU hA h0 hDiag in
theorem literalCutSat_coded_restriction (a : M) (n : D) :
    letI := Ar
    letI := Pm
    ∃ s : D, @LT.lt D (Ar).toLT s (Exp.exp n) ∧ ∀ i : D, i ∈ s ↔ @LT.lt D (Ar).toLT i n ∧ Lc a i (0 : D) := by
  letI := Ar
  letI := Pm
  obtain ⟨s,hs⟩ := relative_coded_unary_truth U ax ι hι ind oracle hU hA h0 hDiag
    (emptyAssignSat a) (emptyAssignSat_closed a) n
  refine ⟨s,lt_exp_iff.mpr (fun i hi => ((hs i).mp hi).1),?_⟩
  intro i
  exact (hs i).trans (and_congr_right (fun _ =>
    emptyAssignSat_readout U ι hι ind oracle hU hA h0 a i))

include ax hU hA h0 hDiag in
/-- Coding below each old bound survives a genuine end extension because
the actual binary code is strictly below the image of the old exponential. -/
theorem literalCutSat_coded_in_source (a b : M) :
    letI := Ar
    letI := Pm
    ∀ e : M ⊆ₑ D, ∃ s : M, s < Exp.exp b ∧
      ∀ i < b, i ∈ s ↔ Lc a (e i) (0 : D) := by
  letI := Ar
  letI := Pm
  intro e
  obtain ⟨s,hs,ht⟩ := literalCutSat_coded_restriction U ax ι hι ind oracle hU hA h0 hDiag a (e b)
  rw [←endExtension_exp e b] at hs
  obtain ⟨d,rfl⟩ := e.mem_range_of_lt hs
  refine ⟨d,e.emb_lt_emb.mp hs,?_⟩
  intro i hi
  exact (e.emb_mem_emb_iff (i:=i) (a:=d)).symm.trans
    (((ht (e i)).trans (and_iff_right (e.emb_lt_emb.mpr hi))))

include ax hU hA h0 hDiag in
/-- Use the actual later Sat code on an earlier bounded slice. No assumption
that the source-internal Sat code is a standard arithmetic formula. -/
theorem literalCutSat_coded_slice_at_limit {L' : Type*} [ORingStructure L']
    [L'↓[ℒₒᵣ] ⊧* 𝗣𝗔] (T : L' → Prop) (a b : M) :
    letI := Ar
    letI := Pm
    ∀ (later : M ⊆ₑ D) (limit : M ⊆ₑ L'),
      (∀ i < b, Lc a (later i) (0 : D) ↔ T (limit i)) →
      ∃ s : L', ∀ y < limit b, y ∈ s ↔ T y := by
  letI := Ar
  letI := Pm
  intro later limit agree
  obtain ⟨s,-,hs⟩ := literalCutSat_coded_in_source U ax ι hι ind oracle hU hA h0 hDiag a b later
  refine ⟨limit s,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := limit.mem_range_of_lt hy
  have h := limit.emb_lt_emb.mp hy
  exact (limit.emb_mem_emb_iff (i:=i) (a:=s)).trans ((hs i h).trans (agree i h))

#print axioms emptyAssignSat_closed
#print axioms emptyAssignSat_readout
#print axioms literalCutSat_coded_restriction
#print axioms literalCutSat_coded_in_source
#print axioms literalCutSat_coded_slice_at_limit
end TruthLib.RigidityArithmeticUpper.SatBlock
