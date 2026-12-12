import TruthLib.RigidityArithmeticUpperSatCSInherit
import TruthLib.RigidityArithmeticUpperSatUniversalFull
import TruthLib.RigidityArithmeticUpperSatNegInduction
import TruthLib.RigidityArithmeticUpperCutQuotes

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin SatBlock InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

/-- Interpret both fresh symbols in the actual first-stage arithmetic
structure; the reduction along the literal inclusion is the original
arithmetic structure, not another abstract copy. -/
@[instance_reducible] noncomputable def cutFirstInterpretation {D : Type*}
    (A : Tarski.Structure ℒₒᵣ D) (c : D) (Sat : D → D → Prop) : Tarski.Structure L D where
  func := fun _ f x => match f with
    | .inl f => A.func f x
    | .inr .cutoff => c
  rel := fun _ r x => match r with
    | .inl r => A.rel r x
    | .inr .sat => Sat (x 0) (x 1)

@[simp] theorem cutFirstInterpretation_lMap {D : Type*}
    (A : Tarski.Structure ℒₒᵣ D) (c : D) (Sat : D → D → Prop) :
    (cutFirstInterpretation A c Sat).lMap inclusion = A := by
  cases A
  rfl

abbrev csCutTerm {n : ℕ} : ClosedSemiterm L n :=
  FirstOrder.Semiterm.func (.inr .cutoff) ![]

def csSat {n : ℕ} (i j : Fin n) : Semisentence L n :=
  FirstOrder.Semiformula.rel (.inr .sat) ![#i,#j]

noncomputable def csScope {n : ℕ} (p e : Fin n) : Semisentence L n :=
  ∃¹ ((FirstOrder.Semiformula.lMap inclusion lenDef.val)/[#0,#e.succ] ⋏
    (FirstOrder.Semiformula.lMap inclusion sigmaPullbackGraph.val)/[csCutTerm,#0,#p.succ])

noncomputable def csConnectiveGraph (meet : Bool) : ArithmeticSemisentence 3 :=
  if meet then qqAndDef.val else qqOrDef.val

noncomputable def csBooleanClause (meet : Bool) : Sentence L :=
  ∀¹ ∀¹ ∀¹ ∀¹ (((FirstOrder.Semiformula.lMap inclusion (csConnectiveGraph meet))/[#2,#1,#0] ⋏
      csScope 2 3) 🡒
      (csSat 2 3 🡘 (if meet then csSat 1 3 ⋏ csSat 0 3 else csSat 1 3 ⋎ csSat 0 3)))

noncomputable def csExistentialClause : Sentence L :=
  ∀¹ ∀¹ ∀¹ (((FirstOrder.Semiformula.lMap inclusion qqExsDef.val)/[#1,#0] ⋏ csScope 1 2) 🡒
    (csSat 1 2 🡘 ∃¹ ∃¹
      ((FirstOrder.Semiformula.lMap inclusion adjoinDef.val)/[#0,#1,#4] ⋏ csSat 2 0)))

noncomputable def csUniversalClause : Sentence L :=
  ∀¹ ∀¹ ∀¹ (((FirstOrder.Semiformula.lMap inclusion qqAllDef.val)/[#1,#0] ⋏ csScope 1 2) 🡒
    (csSat 1 2 🡘 ∀¹ ∀¹
      ((FirstOrder.Semiformula.lMap inclusion adjoinDef.val)/[#0,#1,#4] 🡒 csSat 2 0)))

noncomputable def csNegationClause : Sentence L :=
  ∀¹ ∀¹ ∀¹ ((((FirstOrder.Semiformula.lMap inclusion (negGraph ℒₒᵣ).val)/[#1,#0] ⋏ csScope 1 2)
      ⋏ csScope 0 2) 🡒 (csSat 0 2 🡘 ∼ csSat 1 2))

noncomputable def csBoundedClause : Sentence L :=
  ∀¹ ∀¹ (((FirstOrder.Semiformula.lMap inclusion isBounded.val)/[#0] ⋏ csScope 0 1) 🡒
    (csSat 0 1 🡘 (FirstOrder.Semiformula.lMap inclusion boundedSatisfied.val)/[#1,#0]))

section Readout

variable {D : Type*} [ORingStructure D] [D↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (c : D) (sat : D → D → Prop)

local notation "A" => (inferInstance : Tarski.Structure ℒₒᵣ D)
local notation "I" => cutFirstInterpretation A c sat

omit [D↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem csCutTerm_val {n : ℕ} (v : Fin n → D) :
    letI : Tarski.Structure L D := I
    (csCutTerm : ClosedSemiterm L n).val v Empty.elim = c := by
  rfl

omit [D↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem csSat_eval {n : ℕ} (p e : Fin n) (v : Fin n → D) :
    @FirstOrder.Semiformula.Evalb L D n I v (csSat p e) ↔ sat (v p) (v e) := by
  change sat (v p) (v e) ↔ sat (v p) (v e)
  rfl

private theorem csScope_eval {n : ℕ} (p e : Fin n) (v : Fin n → D) :
    @FirstOrder.Semiformula.Evalb L D n I v (csScope p e) ↔
      SigmaPullback c (len (v e)) (v p) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  simp [csScope,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_substs,
    eval_lift inclusion hh,sigmaPullbackGraph_iff,csCutTerm_val c sat,Matrix.comp_vecCons'']

theorem csBooleanClause_eval (meet : Bool) :
    @FirstOrder.Semiformula.Evalb L D 0 I ![] (csBooleanClause meet) ↔
      ∀ e r p q : D, r = boolCode meet p q → SigmaPullback c (len e) r →
        (sat r e ↔ TruthOp meet (sat p e) (sat q e)) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  cases meet <;> simp [csBooleanClause,csConnectiveGraph,FirstOrder.Semiformula.Evalb,
    FirstOrder.Semiformula.eval_substs,eval_lift inclusion hh,csScope_eval c sat,csSat_eval c sat,
    boolCode,TruthOp,Matrix.comp_vecCons'']

theorem csExistentialClause_eval :
    @FirstOrder.Semiformula.Evalb L D 0 I ![] csExistentialClause ↔
      ∀ e r p : D, r = (^∃ p : D) → SigmaPullback c (len e) r →
        (sat r e ↔ ∃ x : D, sat p (x ∷ e)) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  simp [csExistentialClause,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_substs,
    eval_lift inclusion hh,csScope_eval c sat,csSat_eval c sat,Matrix.comp_vecCons'']

theorem csUniversalClause_eval :
    @FirstOrder.Semiformula.Evalb L D 0 I ![] csUniversalClause ↔
      ∀ e r p : D, r = (^∀ p : D) → SigmaPullback c (len e) r →
        (sat r e ↔ ∀ x : D, sat p (x ∷ e)) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  simp [csUniversalClause,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_substs,
    eval_lift inclusion hh,csScope_eval c sat,csSat_eval c sat,Matrix.comp_vecCons'']

theorem csNegationClause_eval :
    @FirstOrder.Semiformula.Evalb L D 0 I ![] csNegationClause ↔
      ∀ e r p : D, r = neg ℒₒᵣ p → SigmaPullback c (len e) r → SigmaPullback c (len e) p →
        (sat p e ↔ ¬ sat r e) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  simp [csNegationClause,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_substs,
    eval_lift inclusion hh,csScope_eval c sat,csSat_eval c sat,Matrix.comp_vecCons'']

theorem csBoundedClause_eval :
    @FirstOrder.Semiformula.Evalb L D 0 I ![] csBoundedClause ↔
      ∀ e p : D, IsBounded p → SigmaPullback c (len e) p →
        (sat p e ↔ BoundedSatisfied e p) := by
  letI : Tarski.Structure L D := I
  have hh : (inferInstance : Tarski.Structure L D).lMap inclusion = A :=
    cutFirstInterpretation_lMap A c sat
  simp [csBoundedClause,FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_substs,
    eval_lift inclusion hh,csScope_eval c sat,csSat_eval c sat,Matrix.comp_vecCons'']

end Readout

noncomputable def cutoffCSLeafCodes : List (Sentence L) :=
  [csBooleanClause false,csBooleanClause true,csExistentialClause,csUniversalClause,
   csNegationClause,csBoundedClause]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def cutoffCSLeafAxiom (p : M) : Prop :=
  ∃ φ ∈ cutoffCSLeafCodes, p = (⌜φ⌝ : M)

theorem cutoffCSLeafAxiom_sentence {p : M} (h : cutoffCSLeafAxiom p) : L.IsSentence p := by
  obtain ⟨φ,_,rfl⟩ := h
  exact Language.IsSemisentence.quote (V := M) φ

section FirstStage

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
local notation "Lc" => literalCutSat U ι hι ind oracle



include ax hU hA h0 hDiag in
theorem firstStage_models_boolean_leaf (a : M) (meet : Bool) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] (csBooleanClause meet) := by
  letI := Ar
  letI := Pm
  apply (csBooleanClause_eval (point a) (Lc a) meet).mpr
  intro e r p q hr hp
  subst r
  exact literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag meet a p q e hp

include ax hU hA h0 hDiag in
theorem firstStage_models_existential_leaf (a : M) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] csExistentialClause := by
  letI := Ar
  letI := Pm
  apply (csExistentialClause_eval (point a) (Lc a)).mpr
  intro e r p hr hp
  subst r
  exact literalCutSat_exists_of_parent U ax ι hι ind oracle hU hA h0 hDiag a p e hp

include ax hU hA h0 hDiag in
theorem firstStage_models_universal_leaf (a : M) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] csUniversalClause := by
  letI := Ar
  letI := Pm
  apply (csUniversalClause_eval (point a) (Lc a)).mpr
  intro e r p hr hp
  subst r
  exact literalCutSat_all_of_parent U ax ι hι ind oracle hU hA h0 hDiag a p e hp

include ax hU hA h0 hDiag in
theorem firstStage_models_negation_leaf (a : M) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] csNegationClause := by
  letI := Ar
  letI := Pm
  apply (csNegationClause_eval (point a) (Lc a)).mpr
  intro e r p hr hneg hpos
  subst r
  exact literalCutSat_neg_of_both_admitted U ax ι hι ind oracle hU hA h0 hDiag a p e hpos hneg

include ax hU hA h0 hDiag in
theorem firstStage_models_bounded_leaf (a : M) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] csBoundedClause := by
  letI := Ar
  letI := Pm
  apply (csBoundedClause_eval (point a) (Lc a)).mpr
  intro e p hb hp
  exact literalCutSat_bounded U ax ι hι ind oracle hU hA h0 hDiag a p e hp.1 hb

include ax hU hA h0 hDiag in
theorem firstStage_models_CSLeafCodes (a : M) (φ : Sentence L)
    (hφ : φ ∈ cutoffCSLeafCodes) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L D 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] φ := by
  simp only [cutoffCSLeafCodes,List.mem_cons,List.not_mem_nil,or_false] at hφ
  rcases hφ with h|h|h|h|h|h <;> subst φ
  · exact firstStage_models_boolean_leaf U ax ι hι ind oracle hU hA h0 hDiag a false
  · exact firstStage_models_boolean_leaf U ax ι hι ind oracle hU hA h0 hDiag a true
  · exact firstStage_models_existential_leaf U ax ι hι ind oracle hU hA h0 hDiag a
  · exact firstStage_models_universal_leaf U ax ι hι ind oracle hU hA h0 hDiag a
  · exact firstStage_models_negation_leaf U ax ι hι ind oracle hU hA h0 hDiag a
  · exact firstStage_models_bounded_leaf U ax ι hι ind oracle hU hA h0 hDiag a

end FirstStage

end TruthLib.RigidityArithmeticUpper.CutLanguage
