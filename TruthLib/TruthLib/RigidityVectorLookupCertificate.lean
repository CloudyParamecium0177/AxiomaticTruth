import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-! Direct Δ₀ finite-chart certificate for the very same native HFS
vector access function used by substitution. The certificate checks the
literal cons code and is exact even on arbitrary inputs. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def lookupRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C v j y. (v = 0 ∧ y = 0) ∨
    ∃ a < v, ∃ u < v, !adjoinDef v a u ∧
      ((j = 0 ∧ y = a) ∨ ∃ i < j, j = i + 1 ∧ :⟪u,i,y⟫:∈ C)”

def lookupCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C v j y. :⟪v,j,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ t <⁺ r, ∃ i <⁺ r, ∃ z <⁺ r,
      !pair₃Def r t i z ∧ !lookupRow C t i z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem lookupCertificate_eval (C v j y : V) :
    (V ⊧/![C,v,j,y] lookupCertificate.val) ↔
    ⟪v,j,y⟫ ∈ C ∧ (∀ t i z : V, ⟪t,i,z⟫ ∈ C → V ⊧/![C,t,i,z] lookupRow.val) ∧
      (∀ r ∈ C, ∃ t i z : V, r = ⟪t,i,z⟫) := by
  simp [lookupCertificate,Semiformula.Evalb]
  intro _
  constructor
  · intro h
    refine ⟨fun t i z hr => ?_, fun r hr => ?_⟩
    · obtain ⟨t',_,i',_,z',_,e,he⟩ := h _ (lt_of_mem hr) hr
      rcases (pair_ext_iff.mp e) with ⟨rfl,e'⟩
      rcases (pair_ext_iff.mp e') with ⟨rfl,rfl⟩
      exact he
    · obtain ⟨t,_,i,_,z,_,e,_⟩ := h _ (lt_of_mem hr) hr
      exact ⟨t,i,z,e⟩
  · rintro ⟨h1,h2⟩ r _ hr
    obtain ⟨t,i,z,rfl⟩ := h2 r hr
    exact ⟨t,le_pair_left _ _,i,(le_pair_left i z).trans (le_pair_right _ _),
      z,(le_pair_right i z).trans (le_pair_right _ _),rfl,h1 t i z hr⟩

theorem lookupRows_sound (C : V)
    (hC : ∀ t i z : V, ⟪t,i,z⟫ ∈ C → V ⊧/![C,t,i,z] lookupRow.val) :
    ∀ v j y : V, ⟪v,j,y⟫ ∈ C → y = v.[j] := by
  apply adjoin_ISigma1.pi1_succ_induction
    (P := fun v : V => ∀ j y : V, ⟪v,j,y⟫ ∈ C → y = v.[j]) (by definability)
  · intro j y h
    have h' := hC _ _ _ h
    simpa [lookupRow,Semiformula.Evalb] using h'
  · intro a u ih j y h
    have h' := hC _ _ _ h
    simp [lookupRow,Semiformula.Evalb] at h'
    rcases h' with ⟨rfl,rfl⟩ | ⟨i,_,rfl,hi⟩
    · simp
    · simpa using ih _ _ hi

/-- All rows in the finite rectangle are coded at once by model-internal
finite comprehension. Values are bounded by the input packet. -/
theorem lookupCertificate_complete (v j : V) :
    ∃ C : V, V ⊧/![C,v,j,v.[j]] lookupCertificate.val := by
  let P := fun r : V => ∃ t ≤ v, ∃ i ≤ j, r = ⟪t,i,t.[i]⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  have value_bound (t i : V) : t.[i] ≤ t := by
    by_cases h : t = 0
    · simp [h]
    · exact (nth_lt_of_pos (pos_iff_ne_zero.mpr h) i).le
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨⟪v,j,v⟫+1, by
    rintro r ⟨t,ht,i,hi,rfl⟩
    exact (pair_le_pair ht (pair_le_pair hi ((value_bound t i).trans ht))).trans_lt (lt_add_one _)⟩).exists
  have enters (t : V) (ht : t ≤ v) (i : V) (hi : i ≤ j) : ⟪t,i,t.[i]⟫ ∈ C :=
    (hC _).mpr ⟨t,ht,i,hi,rfl⟩
  refine ⟨C,(lookupCertificate_eval _ _ _ _).mpr ⟨enters _ le_rfl _ le_rfl,?_,?_⟩⟩
  · intro t i z h
    obtain ⟨t',ht,i',hi,e⟩ := (hC _).mp h
    rcases pair_ext_iff.mp e with ⟨rfl,e'⟩
    rcases pair_ext_iff.mp e' with ⟨rfl,rfl⟩
    rcases nil_or_adjoin t with rfl | ⟨a,u,rfl⟩
    · simp [lookupRow,Semiformula.Evalb]
    · simp [lookupRow,Semiformula.Evalb]
      rcases zero_or_succ i with rfl | ⟨k,rfl⟩
      · simp
      · exact Or.inr ⟨k,by simp,rfl,by
          simpa using enters u ((lt_adjoin' a u).le.trans ht) k ((lt_add_one k).le.trans hi)⟩
  · intro r hr
    obtain ⟨t,_,i,_,e⟩ := (hC _).mp hr
    exact ⟨t,i,t.[i],e⟩

theorem lookupCertificate_iff (v j y : V) :
    (∃ C : V, V ⊧/![C,v,j,y] lookupCertificate.val) ↔ y = v.[j] := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨hroot,hrows,_⟩ := (lookupCertificate_eval _ _ _ _).mp h
    exact lookupRows_sound C hrows v j y hroot
  · rintro rfl
    exact lookupCertificate_complete v j

end TruthLib.RigidityFullReflection
