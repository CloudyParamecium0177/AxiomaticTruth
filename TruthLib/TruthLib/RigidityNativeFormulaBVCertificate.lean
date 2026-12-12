import TruthLib.RigidityNativeTermBVCertificate
import TruthLib.RigidityNativeScopedFormula

/-! Literal direct chart for the least legal binder scope of a native NNF formula. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativeFormulaBVRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C T p y.
    (∃ r < p, ∃ v < p, ∃ a < v, ∃ d < v, ∃ b < d,
      (!qqRelDef p 2 r v ∨ !qqNRelDef p 2 r v) ∧ !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
        ∃ x < T, ∃ z < T, :⟪a,x⟫:∈ T ∧ :⟪b,z⟫:∈ T ∧ !nativeBVMax y x z) ∨
    ((!qqVerumDef p ∨ !qqFalsumDef p) ∧ y = 0) ∨
    (∃ a < p, ∃ b < p, (!qqAndDef p a b ∨ !qqOrDef p a b) ∧
      ∃ x < C, ∃ z < C, :⟪a,x⟫:∈ C ∧ :⟪b,z⟫:∈ C ∧ !nativeBVMax y x z) ∨
    (∃ a < p, (!qqAllDef p a ∨ !qqExsDef p a) ∧ ∃ z < C, :⟪a,z⟫:∈ C ∧
      ((z = 0 ∧ y = 0) ∨ z = y+1))”

attribute [local irreducible] nativeFormulaBVRow nativeTermBVTable

def bvCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “W p y. ∃ C <⁺ W, ∃ T <⁺ W, !pairDef W C T ∧ !nativeTermBVTable T ∧
     :⟪p,y⟫:∈ C ∧ ∀ r < C, r ∈ C → ∃ a <⁺ r, ∃ u <⁺ r,
       !pairDef r a u ∧ !nativeFormulaBVRow C T a u”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem pred_iff (y z : V) : ((z = 0 ∧ y = 0) ∨ z = y+1) ↔ y = z-1 := by
  constructor
  · rintro (⟨rfl,rfl⟩ | rfl) <;> simp
  · rintro rfl
    rcases eq_or_ne z 0 with rfl | h
    · exact Or.inl ⟨rfl,by simp⟩
    · exact Or.inr (tsub_add_cancel_of_le (ne_zero_iff_one_le.mp h)).symm

private theorem nativeFormulaBVRow_eval (C T p y : V) :
    (V ⊧/![C,T,p,y] nativeFormulaBVRow.val) ↔
    (∃ r < p, ∃ v < p, ∃ a < v, ∃ d < v, ∃ b < d,
      (p = ^rel 2 r v ∨ p = ^nrel 2 r v) ∧ v = a ∷ d ∧ d = b ∷ 0 ∧
        ∃ x < T, ∃ z < T, ⟪a,x⟫ ∈ T ∧ ⟪b,z⟫ ∈ T ∧ y = max x z) ∨
    ((p = ^⊤ ∨ p = ^⊥) ∧ y = 0) ∨
    (∃ a < p, ∃ b < p, (p = a ^⋏ b ∨ p = a ^⋎ b) ∧
      ∃ x < C, ∃ z < C, ⟪a,x⟫ ∈ C ∧ ⟪b,z⟫ ∈ C ∧ y = max x z) ∨
    (∃ a < p, (p = ^∀ a ∨ p = ^∃ a) ∧ ∃ z < C, ⟪a,z⟫ ∈ C ∧ y = z-1) := by
  have num0 (v : Fin 0 → V) (x : Empty → V) :
      FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  have num1 (v : Fin 0 → V) (x : Empty → V) :
      FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl
  have num2 (v : Fin 0 → V) (x : Empty → V) :
      FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 2).term = 2 := by
    change (1 : V) + 1 = 2
    exact one_add_one_eq_two
  simp [nativeFormulaBVRow,Semiformula.Evalb,nativeBVMax_eval,pred_iff,
    Semiterm.Operator.val,Semiterm.Operator.Add.term_eq,FirstOrder.Semiterm.val_func,num0,num1,num2,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private theorem bvCert_eval (C T p y : V) :
    (V ⊧/![⟪C,T⟫,p,y] bvCertificate.val) ↔
      (V ⊧/![T] nativeTermBVTable.val) ∧ ⟪p,y⟫ ∈ C ∧
      (∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,T,s,z] nativeFormulaBVRow.val) ∧
      (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  simp [bvCertificate,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  intro _ _
  constructor
  · intro hr
    refine ⟨fun a u hu => ?_,fun i hi => ?_⟩
    · obtain ⟨b,_,v,_,he,hb⟩ := hr _ (lt_of_mem hu) hu
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      exact hb
    · obtain ⟨b,_,v,_,he,_⟩ := hr i (lt_of_mem hi) hi
      exact ⟨b,v,he⟩
  · rintro ⟨hr,hs⟩ i _ hi
    obtain ⟨b,v,rfl⟩ := hs i hi
    exact ⟨b,by simp,v,by simp,rfl,hr b v hi⟩

private theorem rel_arity {k r : V} (h : (ℒₒᵣ).IsRel k r) : k = 2 := by
  rcases isRel_iff_LOR.mp h with hc | hc <;> exact hc.1

private theorem bvVec2_split (v : V) (hv : IsUTermVec ℒₒᵣ 2 v) :
    ∃ a b : V, v = ?[a,b] ∧ IsUTerm ℒₒᵣ a ∧ IsUTerm ℒₒᵣ b := by
  obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
  exact ⟨a,b,rfl,by simpa using hv.nth (show (0 : V) < 2 by simp),
                    by simpa using hv.nth (show (1 : V) < 2 by simp)⟩

private theorem atomRow_sound (C T r a b y : V)
    (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b)
    (ht : V ⊧/![T] nativeTermBVTable.val)
    (hv : (V ⊧/![C,T,(^rel 2 r ?[a,b]),y] nativeFormulaBVRow.val) ∨
          (V ⊧/![C,T,(^nrel 2 r ?[a,b]),y] nativeFormulaBVRow.val)) :
    y = listMax (termBVVec ℒₒᵣ (2 : V) ?[a,b]) := by
  have hh : ∃ x z : V, ⟪a,x⟫ ∈ T ∧ ⟪b,z⟫ ∈ T ∧ y = max x z := by
    rcases hv with hl | hr
    · have h := (nativeFormulaBVRow_eval _ _ _ _).mp hl
      simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
      obtain ⟨x,_,z,_,hx,hz,hy⟩ := h.2.2
      exact ⟨x,z,hx,hz,hy⟩
    · have h := (nativeFormulaBVRow_eval _ _ _ _).mp hr
      simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
      obtain ⟨x,_,z,_,hx,hz,hy⟩ := h.2.2
      exact ⟨x,z,hx,hz,hy⟩
  obtain ⟨x,z,hx,hz,rfl⟩ := hh
  have hT := nativeTermBVRows_sound T ((nativeTermBVTable_eval _).mp ht).1
  rw [hT _ ha _ hx,hT _ hb _ hz,nativeBVVec2 a b ha hb]

theorem nativeFormulaBVRows_sound (C T : V)
    (ht : V ⊧/![T] nativeTermBVTable.val)
    (hC : ∀ p y : V, ⟪p,y⟫ ∈ C → V ⊧/![C,T,p,y] nativeFormulaBVRow.val) :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ y : V, ⟪p,y⟫ ∈ C → y = bv ℒₒᵣ p := by
  apply IsUFormula.induction1 (L := ℒₒᵣ) 𝚷
    (P := fun p : V => ∀ y : V, ⟪p,y⟫ ∈ C → y = bv ℒₒᵣ p) (by definability)
  · intro k r v hk hv y hy
    obtain rfl := rel_arity hk
    obtain ⟨a,b,rfl,ha,hb⟩ := bvVec2_split _ hv
    rw [bv_rel hk hv]
    exact atomRow_sound C T r a b y ha hb ht (Or.inl (hC _ _ hy))
  · intro k r v hk hv y hy
    obtain rfl := rel_arity hk
    obtain ⟨a,b,rfl,ha,hb⟩ := bvVec2_split _ hv
    rw [bv_nrel hk hv]
    exact atomRow_sound C T r a b y ha hb ht (Or.inr (hC _ _ hy))
  · intro y hy
    rw [bv_verum]
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simpa [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] using h
  · intro y hy
    rw [bv_falsum]
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simpa [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] using h
  · intro a b ha hb ia ib y hy
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
    obtain ⟨_,_,x,_,z,_,hx,hz,rfl⟩ := h
    rw [ia _ hx,ib _ hz,bv_and ha hb]
  · intro a b ha hb ia ib y hy
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
    obtain ⟨_,_,x,_,z,_,hx,hz,rfl⟩ := h
    rw [ia _ hx,ib _ hz,bv_or ha hb]
  · intro a ha ih y hy
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
    obtain ⟨_,z,_,hz,rfl⟩ := h
    rw [ih _ hz,bv_all ha]
  · intro a ha ih y hy
    have h := (nativeFormulaBVRow_eval _ _ _ _).mp (hC _ _ hy)
    simp [qqRel,qqNRel,qqVerum,qqFalsum,qqAnd,qqOr,qqAll,qqExs] at h
    obtain ⟨_,z,_,hz,rfl⟩ := h
    rw [ih _ hz,bv_ex ha]

private theorem atomRow_complete (C T p r v y w : V)
    (hp : p ≤ w) (hv : IsUTermVec ℒₒᵣ 2 v)
    (he : p = ^rel 2 r v ∨ p = ^nrel 2 r v)
    (hy : y = listMax (termBVVec ℒₒᵣ (2 : V) v))
    (enters : ∀ q ≤ w, IsUTerm ℒₒᵣ q → ⟪q,termBV ℒₒᵣ q⟫ ∈ T) :
    V ⊧/![C,T,p,y] nativeFormulaBVRow.val := by
  have hr : r < p := by rcases he with rfl | rfl <;> simp
  have hn : v < p := by rcases he with rfl | rfl <;> simp
  obtain ⟨a,b,rfl,ha,hb⟩ := bvVec2_split _ hv
  have aa : a < (?[a,b] : V) := by simp
  have bb : b < (?[b] : V) := by simp
  have dd : (?[b] : V) < ?[a,b] := by simp
  have ea := enters a ((aa.trans hn).le.trans hp) ha
  have eb := enters b ((bb.trans (dd.trans hn)).le.trans hp) hb
  exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inl
    ⟨r,hr,?[a,b],hn,a,aa,?[b],dd,b,bb,he,rfl,rfl,
     _,(le_pair_right _ _).trans_lt (lt_of_mem ea),_,(le_pair_right _ _).trans_lt (lt_of_mem eb),
     ea,eb,hy.trans (nativeBVVec2 a b ha hb)⟩)

theorem bvCertificate_complete (p : V) (hp : IsUFormula ℒₒᵣ p) :
    ∃ W : V, V ⊧/![W,p,bv ℒₒᵣ p] bvCertificate.val := by
  obtain ⟨T,ht,hTerm⟩ := nativeTermBVTable_complete p
  let R := fun a i : V => i = ⟪a,bv ℒₒᵣ a⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (p+1) (fun a _ => ⟨_,rfl⟩)
  let P := fun i : V => ∃ a ≤ p, IsUFormula ℒₒᵣ a ∧ i = ⟪a,bv ℒₒᵣ a⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B, by
    rintro i ⟨a,ha,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hB a (lt_succ_iff_le.mpr ha)
    exact h ▸ hj⟩).exists
  have enters (a : V) (ha : a ≤ p) (h : IsUFormula ℒₒᵣ a) : ⟪a,bv ℒₒᵣ a⟫ ∈ C :=
    (hC _).mpr ⟨a,ha,h,rfl⟩
  refine ⟨⟪C,T⟫,(bvCert_eval _ _ _ _).mpr ⟨ht,enters _ le_rfl hp,?_,?_⟩⟩
  · intro a y h
    obtain ⟨q,hq,hvalid,hpair⟩ := (hC _).mp h
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp hpair
    rcases hvalid.case with (⟨k,R,w,hR,hw,rfl⟩ | ⟨k,R,w,hR,hw,rfl⟩ | rfl | rfl |
      ⟨x,y,hx,hy,rfl⟩ | ⟨x,y,hx,hy,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · obtain rfl := rel_arity hR
      exact atomRow_complete C T _ _ _ _ p hq hw (Or.inl rfl) (bv_rel hR hw) hTerm
    · obtain rfl := rel_arity hR
      exact atomRow_complete C T _ _ _ _ p hq hw (Or.inr rfl) (bv_nrel hR hw) hTerm
    · exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inl ⟨Or.inl rfl,bv_verum⟩))
    · exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inl ⟨Or.inr rfl,bv_falsum⟩))
    · have hx' : x < x ^⋏ y := by simp
      have hy' : y < x ^⋏ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inl
        ⟨x,hx',y,hy',Or.inl rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem ex),
          _,(le_pair_right _ _).trans_lt (lt_of_mem ey),ex,ey,bv_and hx hy⟩)))
    · have hx' : x < x ^⋎ y := by simp
      have hy' : y < x ^⋎ y := by simp
      have ex := enters x (hx'.le.trans hq) hx
      have ey := enters y (hy'.le.trans hq) hy
      exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inl
        ⟨x,hx',y,hy',Or.inr rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem ex),
          _,(le_pair_right _ _).trans_lt (lt_of_mem ey),ex,ey,bv_or hx hy⟩)))
    · have hx' : x < ^∀ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr
        ⟨x,hx',Or.inl rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem ex),ex,bv_all hx⟩)))
    · have hx' : x < ^∃ x := by simp
      have ex := enters x (hx'.le.trans hq) hx
      exact (nativeFormulaBVRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr
        ⟨x,hx',Or.inr rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem ex),ex,bv_ex hx⟩)))
  · intro i hi
    obtain ⟨q,_,_,hq⟩ := (hC i).mp hi
    exact ⟨q,bv ℒₒᵣ q,hq⟩

theorem bvCertificate_exact (p n : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ W : V, V ⊧/![W,p,n] bvCertificate.val) ↔ bv ℒₒᵣ p = n := by
  constructor
  · rintro ⟨W,h⟩
    have hh := h
    simp [bvCertificate,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def] at hh
    obtain ⟨C,_,T,_,rfl,_⟩ := hh
    obtain ⟨ht,hp₀,hrows,_⟩ := (bvCert_eval C T p n).mp h
    exact (nativeFormulaBVRows_sound C T ht hrows p hp n hp₀).symm
  · rintro rfl
    exact bvCertificate_complete p hp

#print axioms nativeFormulaBVRows_sound
#print axioms bvCertificate_exact
end TruthLib.RigidityFullReflection
