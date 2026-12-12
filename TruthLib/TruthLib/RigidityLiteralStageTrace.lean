import TruthLib.RigidityLiteralStageStep
import TruthLib.RigidityCompactStageCompiler

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
attribute [local irreducible] literalStep

attribute [local irreducible] compactStartTree RigidityCompactLiteral.CodeTree.graph
noncomputable def literalTraceRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K i y. (i = 0 ∧ !compactStartTree.graph y) ∨
    (∃ j < i, i = j+1 ∧ ∃ v < C, :⟪j,v⟫:∈ C ∧ !literalStep K y v)”

attribute [local irreducible] literalTraceRow
noncomputable def literalTrace : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K n c. (∃ z < C, :⟪n,z⟫:∈ C ∧ !pi₁Def c z) ∧
    (∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ y <⁺ r, !pairDef r i y ∧ !literalTraceRow C K i y)”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem literalTraceRow_eval (C K i y : V) :
    (V ⊧/![C,K,i,y] literalTraceRow.val) ↔
      (i = 0 ∧ y = (compactStartTree.value : V)) ∨
      ∃ j < i, i = j+1 ∧ ∃ v < C, ⟪j,v⟫ ∈ C ∧ V ⊧/![K,y,v] literalStep.val := by
  simp [literalTraceRow,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,RigidityCompactLiteral.CodeTree.graph_exact]

private theorem literalTrace_eval (C K n c : V) :
    (V ⊧/![C,K,n,c] literalTrace.val) ↔
    (∃ z < C, ⟪n,z⟫ ∈ C ∧ c = π₁ z) ∧
    (∀ i z : V, ⟪i,z⟫ ∈ C → V ⊧/![C,K,i,z] literalTraceRow.val) ∧
    (∀ r ∈ C, ∃ i z : V, r = ⟪i,z⟫) := by
  simp [literalTrace,Semiformula.Evalb]
  intro _ _ _ _
  constructor
  · intro hr
    refine ⟨fun i z h => ?_,fun r h => ?_⟩
    · obtain ⟨a,_,b,_,e,h⟩ := hr _ (lt_of_mem h) h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      simpa [Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def] using h
    · obtain ⟨a,_,b,_,e,_⟩ := hr r (lt_of_mem h) h
      exact ⟨a,b,e⟩
  · rintro ⟨hr,hm⟩ r _ h
    obtain ⟨a,b,rfl⟩ := hm r h
    exact ⟨a,by simp,b,by simp,rfl,
      by simpa [Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def] using hr a b h⟩

private theorem compactRows_sound (C K : V)
    (hr : ∀ i z : V, ⟪i,z⟫ ∈ C → V ⊧/![C,K,i,z] literalTraceRow.val) :
    ∀ i z : V, ⟪i,z⟫ ∈ C → z = nativeCompactStage i := by
  intro i
  induction i using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro z hz
    have h := (literalTraceRow_eval _ _ _ _).mp (hr _ _ hz)
    rw [nativeCompactStage_zero]
    simpa using h
  case succ i ih =>
    intro z hz
    have h := (literalTraceRow_eval _ _ _ _).mp (hr _ _ hz)
    rcases h with (⟨h,_⟩ | ⟨j,_,e,v,_,hv,h⟩)
    · simp at h
    · have e' : i = j := add_right_cancel e
      subst j
      rw [ih _ hv] at h
      obtain ⟨hs,hp⟩ := nativeCompactStage_legal i
      exact (literalStep_sound _ _ _ hs hp h).trans (nativeCompactStage_succ i).symm

theorem literalTrace_sound (C K n c : V)
    (h : V ⊧/![C,K,n,c] literalTrace.val) :
    c = π₁ (nativeCompactStage n) := by
  obtain ⟨⟨z,_,hm,e⟩,hr,_⟩ := (literalTrace_eval _ _ _ _).mp h
  exact e.trans (congrArg (fun v : V => π₁ v) (compactRows_sound C K hr n z hm))

noncomputable def literalWitnessBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “i K. ∃ x, !nativeCompactStageDef x i ∧
    ∃ y, !nativeCompactStageDef y (i+1) ∧ !literalStep K y x”

private theorem literalWitnessBound_eval (i K : V) :
    (V ⊧/![i,K] literalWitnessBoundDef.val) ↔
    (V ⊧/![K,nativeCompactStage (i+1),nativeCompactStage i] literalStep.val) := by
  simp [literalWitnessBoundDef,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def ,Matrix.empty_eq]

private theorem literalStageBounds (n : V) :
    ∃ K : V, ∀ i < n, V ⊧/![K,nativeCompactStage (i+1),nativeCompactStage i] literalStep.val := by
  let R := fun i K : V => V ⊧/![K,nativeCompactStage (i+1),nativeCompactStage i] literalStep.val
  have hR : 𝚺ᴬ₁.DefinableRel R :=
    (show 𝚺ᴬ₁-Relation[V] R via literalWitnessBoundDef from .mk fun v => by
      change (V ⊧/v literalWitnessBoundDef.val) ↔ R (v 0) (v 1)
      simpa only [← Matrix.fun_eq_vec_two v] using literalWitnessBound_eval (v 0) (v 1)).to_definable
  obtain ⟨K,hK⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR n (by
    intro i _
    obtain ⟨hs,hp⟩ := nativeCompactStage_legal i
    change ∃ K : V, V ⊧/![K,nativeCompactStage (i+1),nativeCompactStage i] literalStep.val
    rw [nativeCompactStage_succ]
    exact literalStep_complete _ hs hp)
  refine ⟨K,?_⟩
  intro i hi
  obtain ⟨b,hb,e⟩ := hK i hi
  exact literalStep_mono hb.le e

theorem literalTrace_complete (n : V) :
    ∃ C K : V, V ⊧/![C,K,n,π₁ (nativeCompactStage n)] literalTrace.val := by
  obtain ⟨K,hK⟩ := literalStageBounds n
  let R := fun i y : V => y = ⟪i,nativeCompactStage i⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR (n+1)
    (fun _ _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ i ≤ n, r = ⟪i,nativeCompactStage i⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D,by
    rintro r ⟨i,hi,rfl⟩
    obtain ⟨b,hb,e⟩ := hD i (lt_succ_iff_le.mpr hi)
    exact e ▸ hb⟩).exists
  have enters (i : V) (hi : i ≤ n) : ⟪i,nativeCompactStage i⟫ ∈ C :=
    (hC _).mpr ⟨i,hi,rfl⟩
  have hm := enters n le_rfl
  refine ⟨C,K,(literalTrace_eval _ _ _ _).mpr
    ⟨⟨_,(le_pair_right _ _).trans_lt (lt_of_mem hm),hm,rfl⟩,?_,?_⟩⟩
  · intro i z h
    obtain ⟨j,hj,e⟩ := (hC _).mp h
    obtain ⟨ei,ez⟩ := pair_ext_iff.mp e
    subst i
    subst z
    apply (literalTraceRow_eval _ _ _ _).mpr
    rcases zero_or_succ j with (rfl | ⟨i,rfl⟩)
    · exact Or.inl ⟨rfl,nativeCompactStage_zero⟩
    · have hi := (lt_add_one i).trans_le hj
      have hm := enters i hi.le
      exact Or.inr ⟨i,lt_add_one i,rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem hm),hm,hK i hi⟩
  · intro r hr
    obtain ⟨i,_,e⟩ := (hC _).mp hr
    exact ⟨i,nativeCompactStage i,e⟩

theorem literalTrace_exact (n c : V) :
    (∃ C K : V, V ⊧/![C,K,n,c] literalTrace.val) ↔ c = π₁ (nativeCompactStage n) := by
  constructor
  · rintro ⟨C,K,h⟩
    exact literalTrace_sound C K n c h
  · rintro rfl
    exact literalTrace_complete n


noncomputable def literalTracePacked : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “t n c. ∃ C <⁺ t, ∃ K <⁺ t, !pairDef t C K ∧ !literalTrace C K n c”

attribute [local irreducible] literalTrace

theorem literalTracePacked_eval (t n c : V) :
    (V ⊧/![t,n,c] literalTracePacked.val) ↔
      ∃ C K : V, t = ⟪C,K⟫ ∧ V ⊧/![C,K,n,c] literalTrace.val := by
  simp [literalTracePacked,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  constructor
  · rintro ⟨C,_,K,_,e,h⟩
    exact ⟨C,K,e,h⟩
  · rintro ⟨C,K,rfl,h⟩
    exact ⟨C,le_pair_left _ _,K,le_pair_right _ _,rfl,h⟩

theorem literalTracePacked_exact (n c : V) :
    (∃ t : V, V ⊧/![t,n,c] literalTracePacked.val) ↔ c = π₁ (nativeCompactStage n) := by
  rw [← literalTrace_exact n c]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨C,K,_,h⟩ := (literalTracePacked_eval _ _ _).mp h
    exact ⟨C,K,h⟩
  · rintro ⟨C,K,h⟩
    exact ⟨⟪C,K⟫,(literalTracePacked_eval _ _ _).mpr ⟨C,K,rfl,h⟩⟩

#print axioms literalTrace_sound
#print axioms literalTracePacked_exact
#print axioms literalTrace_exact
end
end TruthLib.RigidityFullReflection.RigidityCompactStages
