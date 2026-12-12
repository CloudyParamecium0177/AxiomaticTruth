import TruthLib.RigidityReflectionTransportPremises

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

abbrev compactFull {k : ℕ} (_ : ArithmeticSemisentence k) : Prop := True

def compactTruthCond : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ⊤”) (.mkPi “x. ⊤”)

@[instance_reducible] noncomputable def compactFullDelta (T : ArithmeticTheory) [T.Δ₁] :
    Theory.Δ₁ (𝗥𝗙𝗡[compactFull] T) :=
  Theory.uniformReflectionOn.delta1_of T (cond := compactTruthCond)
    (S := fun _ _ _ _ ↦ True)
    (fun _ _ _ ↦ .mk (by constructor <;> intro v <;> simp [compactTruthCond]))
    (fun _ _ ↦ Iff.rfl)

noncomputable abbrev fullNext (T : ArithmeticTheory) [T.Δ₁] : ArithmeticTheory :=
  T ∪ 𝗥𝗙𝗡[compactFull] T

@[instance_reducible] noncomputable instance fullNext.delta (T : ArithmeticTheory) [T.Δ₁] :
    (fullNext T).Δ₁ :=
  letI := compactFullDelta T
  inferInstance

theorem fullNext_weaker (T : ArithmeticTheory) [T.Δ₁] : T ⪯ fullNext T :=
  WeakerThan.ofSubset Set.subset_union_left

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : ArithmeticTheory) [T.Δ₁]

theorem fullNextClass_exact (p : V) :
    p ∈ (fullNext T).Δ₁Class ↔ p ∈ T.Δ₁Class ∨ UniformReflectionR T (fun _ => True) p := by
  let : Theory.Δ₁ (𝗥𝗙𝗡[compactFull] T) := compactFullDelta T
  have h : 𝚫ᴬ₁-Predicate[V] (fun (_ : V) => True) via compactTruthCond := .mk (by
    constructor <;> intro v <;> simp [compactTruthCond])
  exact Theory.Δ₁Class.mem_union.trans (.or .rfl ((UniformReflectionR.defined T (hcond := h)).df ![p]))

private theorem nativeAcceptedAxiom {p : V} (hf : IsFormula ℒₒᵣ p) (h : p ∈ T.Δ₁Class) :
    Provable T p :=
  (Derivable.by_axm (s := insert p ∅) (IsFormulaSet.insert_iff.mpr ⟨hf,by simp⟩) p (by simp) h).toProvable

end

def ProvableInAllModels (A B : ArithmeticTheory) [A.Δ₁] [B.Δ₁] : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V), Provable A p ↔ Provable B p

theorem fullNext_congr (A B : ArithmeticTheory) [A.Δ₁] [B.Δ₁]
    [𝗜𝚺₁ ⪯ A] [𝗜𝚺₁ ⪯ B] (h : ProvableInAllModels A B) :
    ProvableInAllModels (fullNext A) (fullNext B) := by
  have dir (A B : ArithmeticTheory) [A.Δ₁] [B.Δ₁]
      [𝗜𝚺₁ ⪯ B] (h : ProvableInAllModels A B)
      (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
      Provable (fullNext A) p → Provable (fullNext B) p := by
    intro hp
    apply nativeProvable_replaceTypedAxioms (T := fullNext A) (U := fullNext B) ?_ hp
    intro x hF hx
    rcases (fullNextClass_exact A _).mp hx with ha | hR
    · have hax := (h V x).mp (nativeAcceptedAxiom A hF ha)
      obtain ⟨d,e,hD⟩ := hax
      exact ⟨d,e,Derivation.of_ss (fun y hy => (fullNextClass_exact B y).mpr (Or.inl hy)) hD⟩
    · obtain ⟨k,_,b,_,q,_,hq,_,rfl⟩ := hR
      have hp : (uniformReflectionCode B k q) ∈ (fullNext B).Δ₁Class :=
        (fullNextClass_exact B _).mpr (Or.inr (nativeFullReflection_all B k q hq))
      have hb : IsFormula ℒₒᵣ (uniformReflectionCode B k q) := by
        rw [uniformReflectionCode,← qqAlls_succ']
        change IsFormula ℒₒᵣ (qqAlls (nativeReflectionMatrix B k q) (k+1))
        exact IsSemiformula.qqAlls (by simpa using (nativeReflectionMatrix_typed B hq).isSemiformula)
      let : 𝗜𝚺₁ ⪯ fullNext B := WeakerThan.trans (𝓣 := B) inferInstance (fullNext_weaker B)
      have he := nativeProvabilityAtZero_of_allModelImp B A (fullNext B)
        (V := V) (fun W _ _ z hz => (h W z).mp hz)
      exact nativeReflection_transport B A (fullNext B) hq he (nativeAcceptedAxiom _ hb hp)
  intro V _ _ p
  exact ⟨dir A B h V p,dir B A (fun W _ _ q => (h W q).symm) V p⟩

noncomputable def compactStageData : ℕ → Σ' T : ArithmeticTheory, T.Δ₁
  | 0 => ⟨𝗣𝗔,compactPA⟩
  | n+1 => match compactStageData n with
    | ⟨T,hT⟩ => letI := hT; ⟨fullNext T,inferInstance⟩

noncomputable def compactStage (n : ℕ) : ArithmeticTheory := (compactStageData n).1

@[instance_reducible] noncomputable instance (n : ℕ) : (compactStage n).Δ₁ := (compactStageData n).2

theorem compatibleStage_succ (n : ℕ) : ProvableInAllModels (stage (n+1)) (fullNext (stage n)) := by
  cases e : stageData n
  intro V _ _ p
  simp [stage,stageData,fullNext]
  rfl

theorem compatibleCompactStage_succ (n : ℕ) :
    ProvableInAllModels (compactStage (n+1)) (fullNext (compactStage n)) := by
  cases e : compactStageData n
  intro V _ _ p
  simp [compactStage,compactStageData]
  rfl

theorem compactStage_succ (n : ℕ) : compactStage (n+1) = fullNext (compactStage n) := by
  cases e : compactStageData n
  simp [compactStage,compactStageData]

theorem compactStage_mono : Monotone compactStage :=
  monotone_nat_of_le_succ fun n => (compactStage_succ n).symm ▸ Set.subset_union_left

theorem compactStage_containsPA (n : ℕ) : 𝗣𝗔 ⊆ compactStage n := compactStage_mono (Nat.zero_le n)

theorem compactStage_equiv (n : ℕ) : ProvableInAllModels (stage n) (compactStage n) := by
  induction n with
  | zero =>
    intro V _ _ p
    constructor
    · rintro ⟨d,h⟩
      exact ⟨d,h.1,@Derivation.of_ss V _ _ ℒₒᵣ _ _ 𝗣𝗔 inferInstance 𝗣𝗔 compactPA
        (fun q hq => (compactPA_class q).mpr hq) d h.2⟩
    · rintro ⟨d,h⟩
      exact ⟨d,h.1,@Derivation.of_ss V _ _ ℒₒᵣ _ _ 𝗣𝗔 compactPA 𝗣𝗔 inferInstance
        (fun q hq => (compactPA_class q).mp hq) d h.2⟩
  | succ n ih =>
    let : 𝗜𝚺₁ ⪯ stage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
      (WeakerThan.ofSubset (stage_mono (Nat.zero_le n)))
    let : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
      (WeakerThan.ofSubset (compactStage_containsPA n))
    have h := fullNext_congr (stage n) (compactStage n) ih
    intro V _ _ p
    exact ((compatibleStage_succ n) V p).trans ((h V p).trans ((compatibleCompactStage_succ n) V p).symm)


noncomputable def compactOmega : ArithmeticTheory := ⋃ n : ℕ, compactStage n

private theorem compactFiniteStage {S : ArithmeticTheory} (hf : S.Finite)
    (hs : S ⊆ compactOmega) : ∃ n : ℕ, S ⊆ compactStage n := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert s S hs' hfin ih =>
    obtain ⟨n,hn⟩ := ih (Set.insert_subset_iff.mp hs).2
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hs (Set.mem_insert s S))
    exact ⟨max n m,Set.insert_subset (compactStage_mono (le_max_right n m) hm)
      (Set.Subset.trans hn (compactStage_mono (le_max_left n m)))⟩

theorem compactStage_proves_equiv (n : ℕ) (φ : ArithmeticSentence) :
    compactStage n ⊢ φ ↔ stage n ⊢ φ := by
  simpa using (compactStage_equiv n ℕ (⌜φ⌝ : ℕ)).symm

theorem compactOmega_equiv (φ : ArithmeticSentence) : compactOmega ⊢ φ ↔ omega ⊢ φ := by
  rw [proves_omega_iff φ]
  constructor
  · intro h
    obtain ⟨S,hS,hfin,hp⟩ := Compact.finite_provable h
    obtain ⟨n,hn⟩ := compactFiniteStage ((Set.adjunctiveSet_finite_iff S).mp hfin) hS
    exact ⟨n,(compactStage_proves_equiv n φ).mp (wk hn hp)⟩
  · rintro ⟨n,hn⟩
    exact wk (show compactStage n ⊆ compactOmega from fun q hq => Set.mem_iUnion.mpr ⟨n,hq⟩)
      ((compactStage_proves_equiv n φ).mpr hn)

#print axioms compactOmega_equiv
#print axioms fullNext_congr
#print axioms compactStage_equiv
end TruthLib.RigidityFullReflection
