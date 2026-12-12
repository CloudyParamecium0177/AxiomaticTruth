import TruthLib.RigidityReflectionSpecifiedStage

/-! A direct bounded certificate for a native negation edge on legally
parsed input. The finite table contains only local constructor equations. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def negRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C p y.
    (∃ k < p, ∃ R < p, ∃ w < p, !qqRelDef p k R w ∧ !qqNRelDef y k R w) ∨
    (∃ k < p, ∃ R < p, ∃ w < p, !qqNRelDef p k R w ∧ !qqRelDef y k R w) ∨
    (!qqVerumDef p ∧ !qqFalsumDef y) ∨
    (!qqFalsumDef p ∧ !qqVerumDef y) ∨
    (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqAndDef p a b ∧
      :⟪a,u⟫:∈ C ∧ :⟪b,v⟫:∈ C ∧ !qqOrDef y u v) ∨
    (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqOrDef p a b ∧
      :⟪a,u⟫:∈ C ∧ :⟪b,v⟫:∈ C ∧ !qqAndDef y u v) ∨
    (∃ a < p, ∃ u < C, !qqAllDef p a ∧ :⟪a,u⟫:∈ C ∧ !qqExsDef y u) ∨
    (∃ a < p, ∃ u < C, !qqExsDef p a ∧ :⟪a,u⟫:∈ C ∧ !qqAllDef y u)”

def negCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C p y. :⟪p,y⟫:∈ C ∧
    ∀ i < C, i ∈ C → ∃ a <⁺ i, ∃ u <⁺ i, !pairDef i a u ∧ !negRow C a u”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem negCertificate_eval (C p y : V) :
    (V ⊧/![C,p,y] negCertificate.val) ↔
    ⟪p,y⟫ ∈ C ∧ (∀ a u : V, ⟪a,u⟫ ∈ C → V ⊧/![C,a,u] negRow.val) ∧
       (∀ i ∈ C, ∃ b v : V, i = ⟪b,v⟫) := by
  simp [negCertificate, Semiformula.Evalb]
  intro _
  constructor
  · intro hr
    refine ⟨fun a u hu => ?_,fun i hi => ?_⟩
    · obtain ⟨b,_,v,_,he,hb⟩ := hr _ (lt_of_mem hu) hu
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      exact hb
    · obtain ⟨b,_,v,_,he,_⟩ := hr i (lt_of_mem hi) hi
      exact ⟨b,v,he⟩
  · rintro ⟨hr,hm⟩ i _ hi
    obtain ⟨b,v,rfl⟩ := hm i hi
    exact ⟨b,by simp,v,by simp,rfl,hr b v hi⟩

theorem negRows_sound (C : V)
    (hC : ∀ a u : V, ⟪a,u⟫ ∈ C → V ⊧/![C,a,u] negRow.val) :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ y : V, ⟪p,y⟫ ∈ C → y = neg ℒₒᵣ p := by
  apply IsUFormula.induction1 (L := ℒₒᵣ) 𝚷
    (P := fun p : V => ∀ y : V, ⟪p,y⟫ ∈ C → y = neg ℒₒᵣ p) (by definability)
  · intro k r v hk hv y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    simpa [neg_rel hk hv, qqNRel] using h.2.2.2
  · intro k r v hk hv y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    simpa [neg_nrel hk hv, qqRel] using h.2.2.2
  · intro y hy
    have h := hC _ _ hy
    rw [neg_verum]
    simpa [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] using h
  · intro y hy
    have h := hC _ _ hy
    rw [neg_falsum]
    simpa [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] using h
  · intro a b ha hb ih₁ ih₂ y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    simp [neg_and ha hb, ih₁ _ hu, ih₂ _ hv, qqOr]
  · intro a b ha hb ih₁ ih₂ y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    simp [neg_or ha hb, ih₁ _ hu, ih₂ _ hv, qqAnd]
  · intro a ha ih y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,hu,rfl⟩ := h
    simp [neg_all ha, ih _ hu, qqExs]
  · intro a ha ih y hy
    have h := hC _ _ hy
    simp [negRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,hu,rfl⟩ := h
    simp [neg_ex ha, ih _ hu, qqAll]

private theorem atomBounds (tag k R w : V) :
    k < ⟪tag,k,R,w⟫ + 1 ∧ R < ⟪tag,k,R,w⟫ + 1 ∧ w < ⟪tag,k,R,w⟫ + 1 := by
  have h₁ := le_pair_right tag (⟪k,R,w⟫ : V)
  have h₂ := le_pair_right k (⟪R,w⟫ : V)
  exact ⟨(le_pair_left k _).trans_lt (h₁.trans_lt (lt_add_one _)),
    (le_pair_left R w).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _))),
    (le_pair_right R w).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _)))⟩

/-- All required rows are collected before the finite table is coded.
Collection is over internal formula codes, never over external syntax. -/
theorem negCertificate_complete (p : V) (hp : IsUFormula ℒₒᵣ p) :
    ∃ C : V, V ⊧/![C,p,neg ℒₒᵣ p] negCertificate.val := by
  let R := fun a i : V => i = ⟪a,neg ℒₒᵣ a⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (p+1) (fun a _ => ⟨_,rfl⟩)
  let P := fun i : V => ∃ a ≤ p, IsUFormula ℒₒᵣ a ∧ i = ⟪a,neg ℒₒᵣ a⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B, by
    rintro i ⟨a,ha,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hB a (lt_succ_iff_le.mpr ha)
    exact h ▸ hj⟩).exists
  have enters (a : V) (ha : a ≤ p) (h : IsUFormula ℒₒᵣ a) : ⟪a,neg ℒₒᵣ a⟫ ∈ C :=
    (hC _).mpr ⟨a,ha,h,rfl⟩
  refine ⟨C,(negCertificate_eval _ _ _).mpr ⟨enters _ le_rfl hp,?_,?_⟩⟩
  · intro a y h
    obtain ⟨q,hq,hvalid,hpair⟩ := (hC _).mp h
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp hpair
    simp [negRow, Semiformula.Evalb]
    rcases hvalid.case with (⟨k,R,w,hR,hw,rfl⟩ | ⟨k,R,w,hR,hw,rfl⟩ | rfl | rfl |
      ⟨x,y,hx,hy,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · obtain ⟨hk,hr,hw'⟩ := atomBounds 0 k R w
      exact Or.inl ⟨k,hk,R,hr,w,hw',rfl,neg_rel hR hw⟩
    · obtain ⟨hk,hr,hw'⟩ := atomBounds 1 k R w
      exact Or.inr <| Or.inl ⟨k,hk,R,hr,w,hw',rfl,neg_nrel hR hw⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨rfl,neg_verum⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,neg_falsum⟩
    · have hx' : x < x ^⋏ y := by simp
      have hy' : y < x ^⋏ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',y,hy',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),
         _,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ey),rfl,ex,ey,neg_and hx hy⟩
    · have hx' : x < x ^⋎ y := by simp
      have hy' : y < x ^⋎ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',y,hy',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),
         _,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ey),rfl,ex,ey,neg_or hx hy⟩
    · have hx' : x < ^∀ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),rfl,ex,neg_all hx⟩
    · have hx' : x < ^∃ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨x,hx',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),rfl,ex,neg_ex hx⟩
  · intro i hi
    obtain ⟨q,_,_,hq⟩ := (hC i).mp hi
    exact ⟨q,neg ℒₒᵣ q,hq⟩

theorem negCertificate_iff (p y : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ C : V, V ⊧/![C,p,y] negCertificate.val) ↔ y = neg ℒₒᵣ p := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hmem,hrows,_⟩ := (negCertificate_eval _ _ _).mp hC
    exact negRows_sound C hrows p hp y hmem
  · rintro rfl
    exact negCertificate_complete p hp

end
end TruthLib.RigidityFullReflection
