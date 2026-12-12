import TruthLib.RigidityTermOperationCertificate

/-! Direct Δ₀ certificates for native term-vector substitution and the
binder lift qVec. Chart entries use raw HFS cons codes, not a different
list or de Bruijn representation. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 1600000

attribute [local irreducible] termOpCertificate

def vectorRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C H v y. (v = 0 ∧ y = 0) ∨
    (∃ a < v, ∃ u < v, ∃ b < y, ∃ z < y,
      !adjoinDef v a u ∧ !adjoinDef y b z ∧ :⟪a,b⟫:∈ C ∧ :⟪u,z⟫:∈ H)”

-- The head chart is checked once (not rebuilt at every vector entry).
def termChartReady : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K m w. ∀ r < C, r ∈ C →
    ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !termOpRow C K m w s z”

def vectorCertificate : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “C K H m w v y. !termChartReady C K m w ∧ :⟪v,y⟫:∈ H ∧
    ∀ r < H, r ∈ H → ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !vectorRow C H s z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def vectorOp (m w v : V) : V := by
  classical
  exact if m = 0 then termSubstVec ℒₒᵣ (len v) w v else termBShiftVec ℒₒᵣ (len v) v

private theorem vectorOp_definable (m w : V) : 𝚺ᴬ₁-Function₁ (vectorOp m w : V → V) := by
  by_cases h : m = 0
  · have e : (vectorOp m w : V → V) = fun v => termSubstVec ℒₒᵣ (len v) w v := by
      funext t; simp [vectorOp,h]
    rw [e]; definability
  · have e : (vectorOp m w : V → V) = fun v => termBShiftVec ℒₒᵣ (len v) v := by
      funext t; simp [vectorOp,h]
    rw [e]; definability

@[simp] private theorem vectorOp_zero (m w : V) : vectorOp m w 0 = 0 := by
  by_cases h : m = 0 <;> simp [vectorOp,h]

private theorem vectorOp_cons (m w a u : V) (ha : IsUTerm ℒₒᵣ a)
    (hu : IsUTermVec ℒₒᵣ (len u) u) :
    vectorOp m w (a ∷ u) = termOp m w a ∷ vectorOp m w u := by
  by_cases h : m = 0
  · simp [vectorOp,termOp,h,termSubstVec_cons ha hu]
  · simp [vectorOp,termOp,h,termBShiftVec_cons ha hu]

private theorem vecLeg_cons (a u : V) (h : IsUTermVec ℒₒᵣ (len (a ∷ u)) (a ∷ u)) :
    IsUTerm ℒₒᵣ a ∧ IsUTermVec ℒₒᵣ (len u) u := by
  exact ⟨by simpa using h.nth (i := 0) (by simp),
    ⟨rfl,fun i hi => by simpa using h.nth (i := i+1) (by simpa using hi)⟩⟩

private theorem readPairTable (C : V) (F : V → V → Prop) :
    (∀ r < C, r ∈ C → ∃ s ≤ r, ∃ z ≤ r, r = ⟪s,z⟫ ∧ F s z) ↔
      (∀ s z : V, ⟪s,z⟫ ∈ C → F s z) ∧ (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  constructor
  · intro h
    refine ⟨fun s z hz => ?_,fun r hr => ?_⟩
    · obtain ⟨a,_,b,_,he,hf⟩ := h _ (lt_of_mem hz) hz
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      exact hf
    · obtain ⟨a,_,b,_,he,_⟩ := h _ (lt_of_mem hr) hr
      exact ⟨a,b,he⟩
  · rintro ⟨h,h'⟩ r _ hr
    obtain ⟨a,b,rfl⟩ := h' _ hr
    exact ⟨a,by simp,b,by simp,rfl,h _ _ hr⟩

theorem vectorCertificate_eval (C K H m w v y : V) :
    (V ⊧/![C,K,H,m,w,v,y] vectorCertificate.val) ↔
      ((∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,K,m,w,s,z] termOpRow.val) ∧
        (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫)) ∧
      ⟪v,y⟫ ∈ H ∧
      ((∀ s z : V, ⟪s,z⟫ ∈ H → V ⊧/![C,H,s,z] vectorRow.val) ∧
        (∀ r ∈ H, ∃ s z : V, r = ⟪s,z⟫)) := by
  simp [vectorCertificate,termChartReady,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,readPairTable]

private theorem vectorRow_eval (C H v y : V) :
    (V ⊧/![C,H,v,y] vectorRow.val) ↔ (v = 0 ∧ y = 0) ∨
      ∃ a < v, ∃ u < v, ∃ b < y, ∃ z < y,
        v = a ∷ u ∧ y = b ∷ z ∧ ⟪a,b⟫ ∈ C ∧ ⟪u,z⟫ ∈ H := by
  simp [vectorRow,Semiformula.Evalb]

theorem vectorRows_sound (C K H m w : V)
    (hT : ∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,K,m,w,s,z] termOpRow.val)
    (hV : ∀ s z : V, ⟪s,z⟫ ∈ H → V ⊧/![C,H,s,z] vectorRow.val) :
    ∀ v : V, IsUTermVec ℒₒᵣ (len v) v → ∀ y : V, ⟪v,y⟫ ∈ H → y = vectorOp m w v := by
  let := vectorOp_definable m w
  apply adjoin_ISigma1.pi1_succ_induction (P := fun v : V =>
    IsUTermVec ℒₒᵣ (len v) v → ∀ y : V, ⟪v,y⟫ ∈ H → y = vectorOp m w v) (by definability)
  · intro _ y hy
    simpa using (vectorRow_eval _ _ _ _).mp (hV _ _ hy)
  · intro a u ih hwv y hy
    obtain ⟨ha,hu⟩ := vecLeg_cons a u hwv
    have h := (vectorRow_eval _ _ _ _).mp (hV _ _ hy)
    simp at h
    obtain ⟨b,_,z,_,rfl,hb,hz⟩ := h
    rw [vectorOp_cons _ _ _ _ ha hu, termOpRows_sound _ _ _ _ hT _ ha _ hb,ih hu _ hz]

theorem vectorCertificate_complete (m w v : V) (hv : IsUTermVec ℒₒᵣ (len v) v) :
    ∃ C K H : V, V ⊧/![C,K,H,m,w,v,vectorOp m w v] vectorCertificate.val := by
  let := vectorOp_definable m w
  obtain ⟨C,K,hCoverage,hT,hShape⟩ := termOpChart_complete m w v
  let R := fun u r : V => r = ⟪u,vectorOp m w u⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (v+1) (fun _ _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ u ≤ v, IsUTermVec ℒₒᵣ (len u) u ∧ r = ⟪u,vectorOp m w u⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨H,hH⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D,by
    rintro r ⟨u,hu,_,rfl⟩
    obtain ⟨z,hz,e⟩ := hD u (lt_succ_iff_le.mpr hu)
    exact e ▸ hz⟩).exists
  have enters (u : V) (h : u ≤ v) (hu : IsUTermVec ℒₒᵣ (len u) u) :
      ⟪u,vectorOp m w u⟫ ∈ H := (hH _).mpr ⟨u,h,hu,rfl⟩
  refine ⟨C,K,H,(vectorCertificate_eval _ _ _ _ _ _ _).mpr
    ⟨⟨hT,hShape⟩,enters _ le_rfl hv,?_,?_⟩⟩
  · intro u y h
    obtain ⟨u',hu,hl,e⟩ := (hH _).mp h
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
    apply (vectorRow_eval _ _ _ _).mpr
    rcases nil_or_adjoin u with rfl | ⟨a,b,rfl⟩
    · simp
    · obtain ⟨ha,hb⟩ := vecLeg_cons a b hl
      rw [vectorOp_cons _ _ _ _ ha hb]
      exact Or.inr ⟨a,by simp,b,by simp,_,by simp,_,by simp,rfl,rfl,
        hCoverage a ((lt_adjoin a b).le.trans hu) ha,
        enters b ((lt_adjoin' a b).le.trans hu) hb⟩
  · intro r hr
    obtain ⟨u,_,_,e⟩ := (hH _).mp hr
    exact ⟨u,vectorOp m w u,e⟩

theorem vectorCertificate_iff (m w v y : V) (hv : IsUTermVec ℒₒᵣ (len v) v) :
    (∃ C K H : V, V ⊧/![C,K,H,m,w,v,y] vectorCertificate.val) ↔ y = vectorOp m w v := by
  constructor
  · rintro ⟨C,K,H,h⟩
    obtain ⟨⟨ht,_⟩,hp,hr,_⟩ := (vectorCertificate_eval _ _ _ _ _ _ _).mp h
    exact vectorRows_sound _ _ _ _ _ ht hr _ hv _ hp
  · rintro rfl
    exact vectorCertificate_complete m w v hv

attribute [local irreducible] vectorCertificate

def binderLiftCertificate : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C K H w y. ∃ u < y, ∃ b < y, ∃ m <⁺ 1, ∃ e <⁺ 1,
    m = 1 ∧ e = 0 ∧ !qqBvarDef b e ∧ !adjoinDef y b u ∧
    !vectorCertificate C K H m e w u”

private theorem binderLiftCertificate_eval (C K H w y : V) :
    (V ⊧/![C,K,H,w,y] binderLiftCertificate.val) ↔
      ∃ u < y, ^#(0 : V) < y ∧ y = ^#0 ∷ u ∧ V ⊧/![C,K,H,1,0,w,u] vectorCertificate.val := by
  simp [binderLiftCertificate,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  change (∃ u < y, ∃ m e : V,
      ^#e < y ∧ m ≤ 1 ∧ e ≤ 1 ∧ m = 1 ∧ e = 0 ∧ y = ^#e ∷ u ∧
        V ⊧/![C,K,H,m,e,w,u] vectorCertificate.val) ↔ _
  simp

theorem binderLiftCertificate_iff (w y : V) (hw : IsUTermVec ℒₒᵣ (len w) w) :
    (∃ C K H : V, V ⊧/![C,K,H,w,y] binderLiftCertificate.val) ↔ y = qVec ℒₒᵣ w := by
  constructor
  · rintro ⟨C,K,H,h⟩
    obtain ⟨u,_,_,e,he⟩ := (binderLiftCertificate_eval _ _ _ _ _).mp h
    have hu := (vectorCertificate_iff 1 0 w u hw).mp ⟨C,K,H,he⟩
    simpa [qVec,hu,vectorOp] using e
  · rintro rfl
    obtain ⟨C,K,H,h⟩ := vectorCertificate_complete 1 0 w hw
    refine ⟨C,K,H,(binderLiftCertificate_eval _ _ _ _ _).mpr ?_⟩
    exact ⟨_,by simp [qVec],by simp [qVec],rfl,by simpa [vectorOp] using h⟩

theorem termSubstVecCertificate_iff (k w v y : V) (hv : IsUTermVec ℒₒᵣ k v) :
    (∃ C K H : V, V ⊧/![C,K,H,0,w,v,y] vectorCertificate.val) ↔
      y = termSubstVec ℒₒᵣ k w v := by
  simpa [vectorOp, ← hv.lh] using vectorCertificate_iff 0 w v y (hv.lh ▸ hv)

end TruthLib.RigidityFullReflection
