import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativeNumeralAddOne : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y v. ∃ u < y, ∃ d < u,
    !qqFuncDef y 2 ↑addIndex u ∧ !adjoinDef u v d ∧ !adjoinDef d ↑Arithmetic.one 0”

def nativeNumeralRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C x y. (x = 0 ∧ y = ↑Arithmetic.zero) ∨ (x = 1 ∧ y = ↑Arithmetic.one) ∨
    (∃ i < x, i ≠ 0 ∧ x = i+1 ∧ ∃ v < C, :⟪i,v⟫:∈ C ∧ !nativeNumeralAddOne y v)”

attribute [local irreducible] nativeNumeralRow
def nativeNumeralCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C x y. :⟪x,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ j <⁺ r, !pairDef r i j ∧ !nativeNumeralRow C i j”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem nativeNumeralAddOne_eval (y v : V) :
    (V ⊧/![y,v] nativeNumeralAddOne.val) ↔ y = v ^+ (𝟏 : V) := by
  simp [nativeNumeralAddOne, Semiformula.Evalb, numeral_eq_natCast, qqAdd]
  intro h
  subst y
  exact lt_succ_iff_le.mpr ((le_pair_right (↑addIndex : V) _).trans
    ((le_pair_right (2 : V) _).trans (le_pair_right (2 : V) _)))

theorem nativeNumeralRow_eval (C x y : V) :
    (V ⊧/![C,x,y] nativeNumeralRow.val) ↔
      (x = 0 ∧ y = (𝟎 : V)) ∨ (x = 1 ∧ y = (𝟏 : V)) ∨
      (∃ i < x, i ≠ 0 ∧ x = i+1 ∧ ∃ v < C, ⟪i,v⟫ ∈ C ∧ y = v ^+ (𝟏 : V)) := by
  simp [nativeNumeralRow, Semiformula.Evalb, nativeNumeralAddOne_eval,
    Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def, Matrix.empty_eq,
    numeral_eq_natCast]

theorem nativeNumeralCertificate_eval (C x y : V) :
    (V ⊧/![C,x,y] nativeNumeralCertificate.val) ↔
    ⟪x,y⟫ ∈ C ∧ (∀ i j : V, ⟪i,j⟫ ∈ C → V ⊧/![C,i,j] nativeNumeralRow.val) ∧
    (∀ r ∈ C, ∃ i j : V, r = ⟪i,j⟫) := by
  simp [nativeNumeralCertificate, Semiformula.Evalb]
  intro _
  constructor
  · intro hr
    refine ⟨fun i j h => ?_,fun r h => ?_⟩
    · obtain ⟨a,_,b,_,e,h⟩ := hr _ (lt_of_mem h) h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using h
    · obtain ⟨a,_,b,_,e,_⟩ := hr r (lt_of_mem h) h
      exact ⟨a,b,e⟩
  · rintro ⟨hr,hm⟩ r _ h
    obtain ⟨a,b,rfl⟩ := hm r h
    exact ⟨a,by simp,b,by simp,rfl,
      by simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using hr a b h⟩

theorem nativeNumeralRows_sound (C : V)
    (hr : ∀ i j : V, ⟪i,j⟫ ∈ C → V ⊧/![C,i,j] nativeNumeralRow.val) :
    ∀ x y : V, ⟪x,y⟫ ∈ C → y = numeral x := by
  intro x
  induction x using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro y hy
    simpa [nativeNumeralRow_eval] using hr 0 y hy
  case succ x ih =>
    intro y hy
    have r := (nativeNumeralRow_eval C (x+1) y).mp (hr _ _ hy)
    rcases r with (⟨r, _⟩ | ⟨r, e⟩ | ⟨i,_,hi,r,v,_,hv,e⟩)
    · simp at r
    · simpa [r] using e
    · have eq : i = x := (add_right_cancel r).symm
      subst i
      have hx : 0 < x := lt_of_le_of_ne (by simp) (Ne.symm hi)
      rw [e, ih _ hv, numeral_succ_pos hx]

theorem nativeNumeralCertificate_complete (x : V) :
    ∃ C : V, V ⊧/![C,x,numeral x] nativeNumeralCertificate.val := by
  let R := fun i a : V => a = ⟪i,numeral i⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (x+1) (fun _ _ => ⟨_,rfl⟩)
  let P := fun y : V => ∃ i ≤ x, y = ⟪i,numeral i⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B, by
    rintro i ⟨a,ha,rfl⟩
    obtain ⟨j,hj,h⟩ := hB a (lt_succ_iff_le.mpr ha)
    exact h ▸ hj⟩).exists
  have enters (i : V) (hi : i ≤ x) : ⟪i,numeral i⟫ ∈ C :=
    (hC _).mpr ⟨i,hi,rfl⟩
  refine ⟨C,(nativeNumeralCertificate_eval _ _ _).mpr ⟨enters _ le_rfl,?_,?_⟩⟩
  · intro a y h
    obtain ⟨i,hi,e⟩ := (hC _).mp h
    obtain ⟨ea,ey⟩ := pair_ext_iff.mp e
    subst a
    subst y
    apply (nativeNumeralRow_eval _ _ _).mpr
    rcases zero_or_succ i with (rfl | ⟨i,rfl⟩)
    · exact Or.inl ⟨rfl,numeral_zero⟩
    · by_cases hz : i = 0
      · subst i
        exact Or.inr (Or.inl ⟨by simp,by simp⟩)
      · have hm := enters i ((lt_add_one i).le.trans hi)
        exact Or.inr (Or.inr ⟨i,lt_add_one i,hz,rfl,numeral i,
          (le_pair_right i _).trans_lt (lt_of_mem hm),hm,
          numeral_succ_pos (lt_of_le_of_ne (by simp) (Ne.symm hz))⟩)
  · intro r hr
    obtain ⟨i,_,e⟩ := (hC r).mp hr
    exact ⟨i,numeral i,e⟩

theorem nativeNumeralCertificate_iff (x y : V) :
    (∃ C : V, V ⊧/![C,x,y] nativeNumeralCertificate.val) ↔ y = numeral x := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hm,hr,_⟩ := (nativeNumeralCertificate_eval _ _ _).mp hC
    exact nativeNumeralRows_sound C hr x y hm
  · rintro rfl
    exact nativeNumeralCertificate_complete x

#print axioms nativeNumeralCertificate_iff
end TruthLib.RigidityFullReflection
