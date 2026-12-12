import TruthLib.RigidityNativeFreeVecShift
import TruthLib.RigidityNegationCertificate

/-! A direct bounded certificate for free-variable shift of any legal
native formula, including arbitrary internally coded syntax trees. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def freeShiftFormulaRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K p y.
    (∃ k < p, ∃ R < p, ∃ w < p, !qqRelDef p k R w ∧ ∃ z < K, ∃ b < K, ∃ e < K, !(freeShiftVecCertificate.val) b e w z ∧ !qqRelDef y k R z) ∨
    (∃ k < p, ∃ R < p, ∃ w < p, !qqNRelDef p k R w ∧ ∃ z < K, ∃ b < K, ∃ e < K, !(freeShiftVecCertificate.val) b e w z ∧ !qqNRelDef y k R z) ∨
    (!qqVerumDef p ∧ !qqVerumDef y) ∨
    (!qqFalsumDef p ∧ !qqFalsumDef y) ∨
    (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqAndDef p a b ∧
      :⟪a,u⟫:∈ C ∧ :⟪b,v⟫:∈ C ∧ !qqAndDef y u v) ∨
    (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqOrDef p a b ∧
      :⟪a,u⟫:∈ C ∧ :⟪b,v⟫:∈ C ∧ !qqOrDef y u v) ∨
    (∃ a < p, ∃ u < C, !qqAllDef p a ∧ :⟪a,u⟫:∈ C ∧ !qqAllDef y u) ∨
    (∃ a < p, ∃ u < C, !qqExsDef p a ∧ :⟪a,u⟫:∈ C ∧ !qqExsDef y u)”

def freeShiftFormulaCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C K p y. :⟪p,y⟫:∈ C ∧
    ∀ i < C, i ∈ C → ∃ a <⁺ i, ∃ u <⁺ i, !pairDef i a u ∧ !freeShiftFormulaRow C K a u”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeShiftFormulaCertificate_eval (C K p y : V) :
    (V ⊧/![C,K,p,y] freeShiftFormulaCertificate.val) ↔
    ⟪p,y⟫ ∈ C ∧ (∀ a u : V, ⟪a,u⟫ ∈ C → V ⊧/![C,K,a,u] freeShiftFormulaRow.val) ∧
       (∀ i ∈ C, ∃ b v : V, i = ⟪b,v⟫) := by
  simp [freeShiftFormulaCertificate, Semiformula.Evalb]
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

theorem freeShiftFormulaRows_sound (C K : V)
    (hC : ∀ a u : V, ⟪a,u⟫ ∈ C → V ⊧/![C,K,a,u] freeShiftFormulaRow.val) :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ y : V, ⟪p,y⟫ ∈ C → y = shift ℒₒᵣ p := by
  apply IsUFormula.induction1 (L := ℒₒᵣ) 𝚷
    (P := fun p : V => ∀ y : V, ⟪p,y⟫ ∈ C → y = shift ℒₒᵣ p) (by definability)
  · intro k r v hk hv y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,_,z,_,b,_,e,_,hz,rfl⟩ := h
    have hvlen := hv.lh
    have hz := (freeShiftVecCertificate_iff v z (hvlen ▸ hv)).mp ⟨b,e,hz⟩
    change qqRel k r z = shift ℒₒᵣ (qqRel k r v)
    rw [shift_rel hk hv, hz]
    simp only [freeShiftVec, hvlen]
  · intro k r v hk hv y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,_,z,_,b,_,e,_,hz,rfl⟩ := h
    have hvlen := hv.lh
    have hz := (freeShiftVecCertificate_iff v z (hvlen ▸ hv)).mp ⟨b,e,hz⟩
    change qqNRel k r z = shift ℒₒᵣ (qqNRel k r v)
    rw [shift_nrel hk hv, hz]
    simp only [freeShiftVec, hvlen]
  · intro y hy
    have h := hC _ _ hy
    rw [shift_verum]
    simpa [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] using h
  · intro y hy
    have h := hC _ _ hy
    rw [shift_falsum]
    simpa [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] using h
  · intro a b ha hb ih₁ ih₂ y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    change qqAnd u v = shift ℒₒᵣ (qqAnd a b)
    rw [shift_and ha hb, ih₁ _ hu, ih₂ _ hv]
  · intro a b ha hb ih₁ ih₂ y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    change qqOr u v = shift ℒₒᵣ (qqOr a b)
    rw [shift_or ha hb, ih₁ _ hu, ih₂ _ hv]
  · intro a ha ih y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,hu,rfl⟩ := h
    change qqAll u = shift ℒₒᵣ (qqAll a)
    rw [shift_all ha, ih _ hu]
  · intro a ha ih y hy
    have h := hC _ _ hy
    simp [freeShiftFormulaRow, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,hu,rfl⟩ := h
    change qqExs u = shift ℒₒᵣ (qqExs a)
    rw [shift_exs ha, ih _ hu]

attribute [local irreducible] freeShiftVecCertificate freeShiftVec
noncomputable def shiftVecBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w K. ∃ n, !lenDef n w ∧ (!(isUTermVec ℒₒᵣ).pi n w →
    ∃ z < K, !(termShiftVecGraph ℒₒᵣ) z n w ∧
      ∃ b < K, ∃ e < K, !freeShiftVecCertificate b e w z)”

private theorem shiftVecBound_eval (w K : V) :
  (V ⊧/![w,K] shiftVecBoundDef.val) ↔
    (IsUTermVec ℒₒᵣ (len w) w → ∃ z < K, ∃ b < K, ∃ e < K,
      z = freeShiftVec w ∧ V ⊧/![b,e,w,z] freeShiftVecCertificate.val) := by
  simp [shiftVecBoundDef, freeShiftVec, Semiformula.Evalb, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def]
  
private theorem shiftAtomBounds (tag k R w : V) :
    k < ⟪tag,k,R,w⟫ + 1 ∧ R < ⟪tag,k,R,w⟫ + 1 ∧ w < ⟪tag,k,R,w⟫ + 1 := by
  have h₁ := le_pair_right tag (⟪k,R,w⟫ : V)
  have h₂ := le_pair_right k (⟪R,w⟫ : V)
  exact ⟨(le_pair_left k _).trans_lt (h₁.trans_lt (lt_add_one _)),
    (le_pair_left R w).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _))),
    (le_pair_right R w).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _)))⟩

/-- All required rows are collected before the finite table is coded.
Collection is over internal formula codes, never over external syntax. -/
theorem freeShiftFormulaCertificate_complete (p : V) (hp : IsUFormula ℒₒᵣ p) :
    ∃ C K : V, V ⊧/![C,K,p,shift ℒₒᵣ p] freeShiftFormulaCertificate.val := by
  have KL : ∃ K : V, ∀ w ≤ p, IsUTermVec ℒₒᵣ (len w) w → ∃ b < K, ∃ e < K,
      freeShiftVec w < K ∧ V ⊧/![b,e,w,freeShiftVec w] freeShiftVecCertificate.val := by
    let R := fun w K : V => IsUTermVec ℒₒᵣ (len w) w → ∃ z < K, ∃ b < K, ∃ e < K,
      z = freeShiftVec w ∧ V ⊧/![b,e,w,z] freeShiftVecCertificate.val
    have hR : 𝚺ᴬ₁.DefinableRel R :=
      (show 𝚺ᴬ₁-Relation[V] R via shiftVecBoundDef from .mk fun x => by
        simpa only [R, ← Matrix.fun_eq_vec_two x] using shiftVecBound_eval (x 0) (x 1)).to_definable
    obtain ⟨K,hK⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
      (p+1) (fun w _ => by
        by_cases hw : IsUTermVec ℒₒᵣ (len w) w
        · obtain ⟨b,e,h⟩ := freeShiftVecCertificate_complete w hw
          let K := max (freeShiftVec w) (max b e) + 1
          refine ⟨K,fun _ => ⟨_,?_,b,?_,e,?_,rfl,h⟩⟩
          · exact (le_max_left ..).trans_lt (lt_add_one _)
          · exact ((le_max_left ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
          · exact ((le_max_right ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
        · exact ⟨0,fun h => (hw h).elim⟩)
    refine ⟨K,fun w hw hv => ?_⟩
    obtain ⟨J,hJ,h⟩ := hK w (lt_succ_iff_le.mpr hw)
    obtain ⟨z,hz,b,hb,e,he,rfl,h⟩ := h hv
    exact ⟨b,hb.trans hJ,e,he.trans hJ,hz.trans hJ,h⟩
  obtain ⟨K,hK⟩ := KL
  let R := fun a i : V => i = ⟪a,shift ℒₒᵣ a⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (p+1) (fun a _ => ⟨_,rfl⟩)
  let P := fun i : V => ∃ a ≤ p, IsUFormula ℒₒᵣ a ∧ i = ⟪a,shift ℒₒᵣ a⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B, by
    rintro i ⟨a,ha,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hB a (lt_succ_iff_le.mpr ha)
    exact h ▸ hj⟩).exists
  have enters (a : V) (ha : a ≤ p) (h : IsUFormula ℒₒᵣ a) : ⟪a,shift ℒₒᵣ a⟫ ∈ C :=
    (hC _).mpr ⟨a,ha,h,rfl⟩
  refine ⟨C,K,(freeShiftFormulaCertificate_eval _ _ _ _).mpr ⟨enters _ le_rfl hp,?_,?_⟩⟩
  · intro a y h
    obtain ⟨q,hq,hvalid,hpair⟩ := (hC _).mp h
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp hpair
    simp [freeShiftFormulaRow, Semiformula.Evalb]
    rcases hvalid.case with (⟨k,R,w,hR,hw,rfl⟩ | ⟨k,R,w,hR,hw,rfl⟩ | rfl | rfl |
      ⟨x,y,hx,hy,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · obtain ⟨hk,hr,hw'⟩ := shiftAtomBounds 0 k R w
      have hlen := hw.lh
      obtain ⟨b,hb,e,he,hz,hh⟩ := hK w ((show w < _ from hw').le.trans hq) (hlen ▸ hw)
      exact Or.inl ⟨k,hk,R,hr,w,hw',rfl,_,hz,b,hb,e,he,hh,by rw [shift_rel hR hw]; simp only [freeShiftVec, hlen]⟩
    · obtain ⟨hk,hr,hw'⟩ := shiftAtomBounds 1 k R w
      have hlen := hw.lh
      obtain ⟨b,hb,e,he,hz,hh⟩ := hK w ((show w < _ from hw').le.trans hq) (hlen ▸ hw)
      exact Or.inr <| Or.inl ⟨k,hk,R,hr,w,hw',rfl,_,hz,b,hb,e,he,hh,by rw [shift_nrel hR hw]; simp only [freeShiftVec, hlen]⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨rfl,shift_verum⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl,shift_falsum⟩
    · have hx' : x < x ^⋏ y := by simp
      have hy' : y < x ^⋏ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',y,hy',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),
         _,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ey),rfl,ex,ey,shift_and hx hy⟩
    · have hx' : x < x ^⋎ y := by simp
      have hy' : y < x ^⋎ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',y,hy',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),
         _,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ey),rfl,ex,ey,shift_or hx hy⟩
    · have hx' : x < ^∀ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨x,hx',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),rfl,ex,shift_all hx⟩
    · have hx' : x < ^∃ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨x,hx',_,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ex),rfl,ex,shift_exs hx⟩
  · intro i hi
    obtain ⟨q,_,_,hq⟩ := (hC i).mp hi
    exact ⟨q,shift ℒₒᵣ q,hq⟩

theorem freeShiftFormulaCertificate_iff (p y : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ C K : V, V ⊧/![C,K,p,y] freeShiftFormulaCertificate.val) ↔ y = shift ℒₒᵣ p := by
  constructor
  · rintro ⟨C,K,hC⟩
    obtain ⟨hmem,hrows,_⟩ := (freeShiftFormulaCertificate_eval _ _ _ _).mp hC
    exact freeShiftFormulaRows_sound C K hrows p hp y hmem
  · rintro rfl
    exact freeShiftFormulaCertificate_complete p hp

#print axioms freeShiftFormulaCertificate_iff

end
end TruthLib.RigidityFullReflection
