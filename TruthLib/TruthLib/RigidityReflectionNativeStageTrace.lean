import TruthLib.RigidityReflectionStageStepBounded

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
attribute [local irreducible] stageStepBounded

noncomputable def nativeStageStart : ℕ := ⟪(stageCodes 0).1,(stageCodes 0).2⟫

attribute [local irreducible] nativeStageStart
noncomputable def nativeStageTraceRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K i y. (i = 0 ∧ y = ↑nativeStageStart) ∨
    (∃ j < i, i = j+1 ∧ ∃ v < C, :⟪j,v⟫:∈ C ∧ !stageStepBounded K y v)”

attribute [local irreducible] nativeStageTraceRow
noncomputable def nativeStageTrace : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K n c. (∃ z < C, :⟪n,z⟫:∈ C ∧ !pi₁Def c z) ∧
    (∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ y <⁺ r, !pairDef r i y ∧ !nativeStageTraceRow C K i y)”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem nativeStageTraceRow_eval (C K i y : V) :
    (V ⊧/![C,K,i,y] nativeStageTraceRow.val) ↔
      (i = 0 ∧ y = (↑nativeStageStart : V)) ∨
      ∃ j < i, i = j+1 ∧ ∃ v < C, ⟪j,v⟫ ∈ C ∧ V ⊧/![K,y,v] stageStepBounded.val := by
  simp [nativeStageTraceRow,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,numeral_eq_natCast]

private theorem nativeStageTrace_eval (C K n c : V) :
    (V ⊧/![C,K,n,c] nativeStageTrace.val) ↔
    (∃ z < C, ⟪n,z⟫ ∈ C ∧ c = π₁ z) ∧
    (∀ i z : V, ⟪i,z⟫ ∈ C → V ⊧/![C,K,i,z] nativeStageTraceRow.val) ∧
    (∀ r ∈ C, ∃ i z : V, r = ⟪i,z⟫) := by
  simp [nativeStageTrace,Semiformula.Evalb]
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

private theorem nativeStageRows_sound (C K : V)
    (hr : ∀ i z : V, ⟪i,z⟫ ∈ C → V ⊧/![C,K,i,z] nativeStageTraceRow.val) :
    ∀ i z : V, ⟪i,z⟫ ∈ C → z = specifiedStage i := by
  intro i
  induction i using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro z hz
    have h := (nativeStageTraceRow_eval _ _ _ _).mp (hr _ _ hz)
    rw [specifiedStage_zero]
    have e : z = (↑nativeStageStart : V) := by simpa using h
    unfold nativeStageStart at e
    exact e
  case succ i ih =>
    intro z hz
    have h := (nativeStageTraceRow_eval _ _ _ _).mp (hr _ _ hz)
    rcases h with (⟨h,_⟩ | ⟨j,_,e,v,_,hv,h⟩)
    · simp at h
    · have e' : i = j := add_right_cancel e
      subst j
      rw [ih _ hv] at h
      obtain ⟨hs,hp⟩ := specifiedStage_legal i
      exact (stageStepBounded_sound _ _ _ hs hp h).trans (specifiedStage_succ i).symm

theorem nativeStageTrace_sound (C K n c : V)
    (h : V ⊧/![C,K,n,c] nativeStageTrace.val) :
    c = π₁ (specifiedStage n) := by
  obtain ⟨⟨z,_,hm,e⟩,hr,_⟩ := (nativeStageTrace_eval _ _ _ _).mp h
  exact e.trans (congrArg (fun v : V => π₁ v) (nativeStageRows_sound C K hr n z hm))

noncomputable def stageWitnessBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “i K. ∃ x, !stageBlueprint.resultDef x i ∧
    ∃ y, !stageBlueprint.resultDef y (i+1) ∧ !stageStepBounded K y x”

private theorem stageWitnessBound_eval (i K : V) :
    (V ⊧/![i,K] stageWitnessBoundDef.val) ↔
    (V ⊧/![K,specifiedStage (i+1),specifiedStage i] stageStepBounded.val) := by
  simp [stageWitnessBoundDef,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,(stageConstruction (V := V)).result_defined_iff,specifiedStage]

private theorem nativeStageBounds (n : V) :
    ∃ K : V, ∀ i < n, V ⊧/![K,specifiedStage (i+1),specifiedStage i] stageStepBounded.val := by
  let R := fun i K : V => V ⊧/![K,specifiedStage (i+1),specifiedStage i] stageStepBounded.val
  have hR : 𝚺ᴬ₁.DefinableRel R :=
    (show 𝚺ᴬ₁-Relation[V] R via stageWitnessBoundDef from .mk fun v => by
      change (V ⊧/v stageWitnessBoundDef.val) ↔ R (v 0) (v 1)
      simpa only [← Matrix.fun_eq_vec_two v] using stageWitnessBound_eval (v 0) (v 1)).to_definable
  obtain ⟨K,hK⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR n (by
    intro i _
    obtain ⟨hs,hp⟩ := specifiedStage_legal i
    change ∃ K : V, V ⊧/![K,specifiedStage (i+1),specifiedStage i] stageStepBounded.val
    rw [specifiedStage_succ]
    exact stageStepBounded_complete _ hs hp)
  refine ⟨K,?_⟩
  intro i hi
  obtain ⟨b,hb,e⟩ := hK i hi
  exact stageStepBounded_mono hb.le e

theorem nativeStageTrace_complete (n : V) :
    ∃ C K : V, V ⊧/![C,K,n,π₁ (specifiedStage n)] nativeStageTrace.val := by
  obtain ⟨K,hK⟩ := nativeStageBounds n
  let R := fun i y : V => y = ⟪i,specifiedStage i⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR (n+1)
    (fun _ _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ i ≤ n, r = ⟪i,specifiedStage i⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D,by
    rintro r ⟨i,hi,rfl⟩
    obtain ⟨b,hb,e⟩ := hD i (lt_succ_iff_le.mpr hi)
    exact e ▸ hb⟩).exists
  have enters (i : V) (hi : i ≤ n) : ⟪i,specifiedStage i⟫ ∈ C :=
    (hC _).mpr ⟨i,hi,rfl⟩
  have hm := enters n le_rfl
  refine ⟨C,K,(nativeStageTrace_eval _ _ _ _).mpr
    ⟨⟨_,(le_pair_right _ _).trans_lt (lt_of_mem hm),hm,rfl⟩,?_,?_⟩⟩
  · intro i z h
    obtain ⟨j,hj,e⟩ := (hC _).mp h
    obtain ⟨ei,ez⟩ := pair_ext_iff.mp e
    subst i
    subst z
    apply (nativeStageTraceRow_eval _ _ _ _).mpr
    rcases zero_or_succ j with (rfl | ⟨i,rfl⟩)
    · exact Or.inl ⟨rfl,by unfold nativeStageStart; exact specifiedStage_zero⟩
    · have hi := (lt_add_one i).trans_le hj
      have hm := enters i hi.le
      exact Or.inr ⟨i,lt_add_one i,rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem hm),hm,hK i hi⟩
  · intro r hr
    obtain ⟨i,_,e⟩ := (hC _).mp hr
    exact ⟨i,specifiedStage i,e⟩

theorem nativeStageTrace_exact (n c : V) :
    (∃ C K : V, V ⊧/![C,K,n,c] nativeStageTrace.val) ↔ c = π₁ (specifiedStage n) := by
  constructor
  · rintro ⟨C,K,h⟩
    exact nativeStageTrace_sound C K n c h
  · rintro rfl
    exact nativeStageTrace_complete n


noncomputable def nativeStageTracePacked : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “t n c. ∃ C <⁺ t, ∃ K <⁺ t, !pairDef t C K ∧ !nativeStageTrace C K n c”

attribute [local irreducible] nativeStageTrace

theorem nativeStageTracePacked_eval (t n c : V) :
    (V ⊧/![t,n,c] nativeStageTracePacked.val) ↔
      ∃ C K : V, t = ⟪C,K⟫ ∧ V ⊧/![C,K,n,c] nativeStageTrace.val := by
  simp [nativeStageTracePacked,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  constructor
  · rintro ⟨C,_,K,_,e,h⟩
    exact ⟨C,K,e,h⟩
  · rintro ⟨C,K,rfl,h⟩
    exact ⟨C,le_pair_left _ _,K,le_pair_right _ _,rfl,h⟩

theorem nativeStageTracePacked_exact (n c : V) :
    (∃ t : V, V ⊧/![t,n,c] nativeStageTracePacked.val) ↔ c = π₁ (specifiedStage n) := by
  rw [← nativeStageTrace_exact n c]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨C,K,_,h⟩ := (nativeStageTracePacked_eval _ _ _).mp h
    exact ⟨C,K,h⟩
  · rintro ⟨C,K,h⟩
    exact ⟨⟪C,K⟫,(nativeStageTracePacked_eval _ _ _).mpr ⟨C,K,rfl,h⟩⟩

#print axioms nativeStageTrace_sound
#print axioms nativeStageTracePacked_exact
#print axioms nativeStageTrace_exact
end
end TruthLib.RigidityFullReflection
