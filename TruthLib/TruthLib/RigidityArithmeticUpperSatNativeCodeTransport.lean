import TruthLib.RigidityArithmeticUpperSatNativeRFN

/-! The literal source Sat code is transported unchanged as syntax
by the real arithmetic embedding, in the precise numeric sense
that evaluating the same code constructor in D commutes with point.
This bridges the target's reflected proof-checker input, rather
than identifying source codes with target domain elements by fiat. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def satCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y a. ∃ v b i j k l m f r s q h u t,
    !numeralGraph v a ∧ !qqBvarDef b 0 ∧ !qqBvarDef i 1 ∧ !qqBvarDef j 2 ∧ !qqBvarDef k 3 ∧
    !adjoinDef l k 0 ∧ !adjoinDef m j l ∧ !adjoinDef f b m ∧ !adjoinDef r i f ∧
    !adjoinDef s v r ∧
    !(substsGraph ℒₒᵣ) q s ↑(Encodable.encode frontGraph.val) ∧
    !makeReaderGraph h ↑(Encodable.encode baseReader) ↑(Encodable.encode sigmaGuard)
      ↑(Encodable.encode piGuardNeg) a ∧
    ∃ z w d c, !pi₁Def z h ∧ !adjoinDef w b 0 ∧ !adjoinDef d k w ∧ !adjoinDef c i d ∧
    !(substsGraph ℒₒᵣ) u c z ∧ !qqAndDef t q u ∧ ∃ g, !qqExsDef g t ∧ !qqExsDef y g”

theorem satCodeGraph_iff (y a : M) :
    satCodeGraph.val.Eval ![y,a] Empty.elim ↔ y = satCode a := by
  simp [satCodeGraph,satCode,frontArgs,readerArgs,makeReaderGraph_iff,sigmaReaderCode,readerPair,
    Sentence.quote_eq_encode,Arithmetic.numeral_eq_natCast,Matrix.comp_vecCons'']

noncomputable def satSwapTwo (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (satSemiformula a).subst ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]

/-- A single unary formula code for literal Sat_a on closed sentences. -/
noncomputable def satUnary (a : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (satSwapTwo a).subst ![𝕹 0,Bootstrapping.Semiterm.bvar 0]

theorem satUnary_val (a : M) :
    (satUnary a).val = subst ℒₒᵣ ?[^#0,numeral 0] (satCode a) := by
  rw [satUnary,satSwapTwo,Bootstrapping.Semiformula.substs_substs]
  have e : ((Bootstrapping.Semiterm.subst (![𝕹 0,Bootstrapping.Semiterm.bvar 0] :
        Bootstrapping.SemitermVec M ℒₒᵣ 2 1)) ⨟
      (![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0] : Bootstrapping.SemitermVec M ℒₒᵣ 2 2)) =
      ![Bootstrapping.Semiterm.bvar 0,𝕹 0] := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Matrix.vecHead,Matrix.vecTail]
    | succ j =>
      have h : j=0 := Subsingleton.elim _ _
      subst j
      simp [Matrix.vecHead,Matrix.vecTail]
  rw [e]
  simp [Bootstrapping.Semiformula.val_substs,satSemiformula_val,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Arithmetic.val_numeral]

theorem satUnary_closed (a : M) : (ℒₒᵣ).IsSemisentence (1:M) (satUnary a).val := by
  rw [satUnary_val]
  refine (satCode_closed a).subst (by simp) ?_
  rw [termShiftVec_cons₂ (by simp) (numeral_uterm (0:M)),termShift_bvar,numeral_shift]

noncomputable def satUnaryGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y a. ∃ c b z w u, !satCodeGraph c a ∧ !qqBvarDef b 0 ∧ !numeralGraph z 0 ∧
    !adjoinDef w z 0 ∧ !adjoinDef u b w ∧ !(substsGraph ℒₒᵣ) y u c”

theorem satUnaryGraph_iff (y a : M) :
    satUnaryGraph.val.Eval ![y,a] Empty.elim ↔ y = (satUnary a).val := by
  simp [satUnaryGraph,satCodeGraph_iff,satUnary_val,Matrix.comp_vecCons'']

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
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
theorem satUnary_point (a : M) :
    letI := Ar
    letI := Pm
    point (satUnary a).val = (satUnary (point a)).val := by
  letI := Ar
  letI := Pm
  have h := (satUnaryGraph_iff (satUnary a).val a).mpr rfl
  have hx := (relative_cut_elementary_semantics U ax ι hι ind oracle hU hA h0 hDiag satUnaryGraph.val
    ![(satUnary a).val,a]).mpr h
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0] at hx
  have he : point ∘ ![(satUnary a).val,a] = ![point (satUnary a).val,point a] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => have e : j=0 := Subsingleton.elim _ _; subst j; rfl
  rw [he] at hx
  exact (satUnaryGraph_iff (point (satUnary a).val) (point a)).mp hx

include ax hDiag in
theorem satUnary_readout (a : M) (x : D) :
    letI := Ar
    letI := Pm
    S (satUnary a).val 1 (ppair x.val 0) ↔ Lc a x 0 := by
  letI := Ar
  letI := Pm
  have h := relative_numeral_reindex U ax ι hι ind oracle hU hA h0
    (satSwapTwo a) (0:M) id (![x] : Fin 1 → D)
  have h' := relative_bound_reindex U ι hι ind oracle (satSemiformula a) ![(1:Fin 2),0]
    ![(point (0:M)).val,x.val]
  have h1 : Fin.cases (point (0:M)).val (fun i : Fin 1 => ((![x] (id i)) : D).val) =
      ![(point (0:M)).val,x.val] := by
    apply funext
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have e : j=0 := Subsingleton.elim _ _
      subst j
      rfl
  have h2 : (![ (point (0:M)).val,x.val] : Fin 2 → M) ∘ ![(1:Fin 2),0] =
      ![x.val,(point (0:M)).val] := by
    apply funext; simp [Fin.forall_fin_succ]
  have h3 : (Fin.cases (𝕹 (0:M)) (fun i : Fin 1 => Bootstrapping.Semiterm.bvar (id i)) :
      Bootstrapping.SemitermVec M ℒₒᵣ 2 1) = ![𝕹 0,Bootstrapping.Semiterm.bvar 0] := by
    apply funext
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have e : j=0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [h1,h3] at h
  rw [h2] at h'
  have h4 : (fun i => ((![x] i) : D).val) = ![x.val] := by funext i; have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  simp only [h4,Nat.cast_zero,Nat.cast_succ] at h h'
  rw [relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag] at h h'
  have eOne : packNames 1 ![x.val] = ppair x.val 0 := by simp [packNames]
  have eTwo : (1:M)+1=2 := by norm_num
  simp only [eOne,zero_add,eTwo] at h
  change S (satUnary a).val 1 (ppair x.val 0) ↔
    S (satSwapTwo a).val 2 (packNames 2 ![(0:D).val,x.val]) at h
  simp only [zero_add,eTwo] at h'
  change S (satSwapTwo a).val 2 (packNames 2 ![(0:D).val,x.val]) ↔ Lc a x 0 at h'
  exact h.trans h'

include ax hDiag in
theorem relative_nativeRFN_Sat (T : ArithmeticTheory) [T.Δ₁] (a : M)
    (hRFN : uniformReflectionCode T 1 (satUnary a).val ∈ U.Δ₁Class) (p : D) :
    letI := Ar
    letI := Pm
    Provable T (substNumerals (satUnary (point a)).val ![p]) → Lc a p 0 := by
  letI := Ar
  letI := Pm
  intro h
  have hR := relative_nativeRFN_one U ax ι hι ind oracle hU hA h0 hDiag T (satUnary a) hRFN p
  rw [satUnary_point U ax ι hι ind oracle hU hA h0 hDiag a] at hR
  exact (satUnary_readout U ax ι hι ind oracle hU hA h0 hDiag a p).mp (hR h)

end TruthLib.RigidityArithmeticUpper.SatBlock
