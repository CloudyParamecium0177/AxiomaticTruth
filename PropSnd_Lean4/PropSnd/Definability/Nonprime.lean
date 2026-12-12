import PropSnd.Definability.Minimal

namespace PropSnd.Definability.Nonprime
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {K M : Type*} [ORingStructure K] [ORingStructure M]

/-- Preservation and reflection of every standard arithmetic formula with parameters. -/
def ElementaryMap (e : K → M) : Prop :=
  ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (v : Fin n → K),
    Semiformula.Evalbm M (e ∘ v) φ ↔ Semiformula.Evalbm K v φ

private def singles (φ : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 1 :=
  ∀' ((φ ⇜ ![#0]) ⭤ (“y x. y = x” : Semisentence ℒₒᵣ 2))

private theorem eval_singles (φ : Semisentence ℒₒᵣ 1) (x : M) :
    Semiformula.Evalbm M ![x] (singles φ) ↔ Defines φ x := by
  simp [singles, Defines, Matrix.constant_eq_singleton]

private theorem one (e : K → M) (he : ElementaryMap e)
    (φ : Semisentence ℒₒᵣ 1) (x : K) :
    Semiformula.Evalbm M ![e x] φ ↔ Semiformula.Evalbm K ![x] φ := by
  have eqn : e ∘ ![x] = ![e x] := by ext i; have h : i = 0 := Subsingleton.elim _ _; subst i; rfl
  simpa only [eqn] using he φ ![x]

theorem defines_image (e : K → M) (he : ElementaryMap e)
    (φ : Semisentence ℒₒᵣ 1) (x : K) : Defines φ (e x) ↔ Defines φ x :=
  (eval_singles φ _).symm.trans ((one e he (singles φ) x).trans (eval_singles φ x))

/-- Even without pointwise definability, every parameter-free definable element
in the extension descends to a parameter-free definable element of the source. -/
theorem dcl_image (e : K → M) (he : ElementaryMap e) (y : M) :
    DclEmpty y ↔ ∃ x : K, DclEmpty x ∧ e x = y := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hy := (hφ y).mpr rfl
    have hxM : Semiformula.Evalbm M (e ∘ (![] : Fin 0 → K)) (∃' φ) := by
      refine ⟨y, ?_⟩
      change Semiformula.Evalbm M (y :> (e ∘ (![] : Fin 0 → K))) φ
      have h0 : e ∘ (![] : Fin 0 → K) = (![] : Fin 0 → M) := Subsingleton.elim _ _
      rw [h0]; exact hy
    obtain ⟨x, hx⟩ := (he (∃' φ) ![]).mp hxM
    have hx' : Semiformula.Evalbm K ![x] φ := by
      convert hx using 1
    have eqn := (hφ _).mp ((one e he φ x).mpr hx')
    exact ⟨x, ⟨φ, (defines_image e he φ x).mp (eqn.symm ▸ hφ)⟩, eqn⟩
  · rintro ⟨x, ⟨φ, hx⟩, rfl⟩
    exact ⟨φ, (defines_image e he φ x).mpr hx⟩

theorem dcl_cofinal_proper (e : K → M) (he : ElementaryMap e)
    (pointwise : ∀ x : K, DclEmpty x) (cofinal : ∀ y : M, ∃ x : K, y < e x)
    {a : M} (newPoint : ∀ x, e x ≠ a) :
    (∀ y : M, ∃ z, y < z ∧ DclEmpty z) ∧ ¬DclEmpty a := by
  constructor
  · intro y
    obtain ⟨x, hx⟩ := cofinal y
    exact ⟨e x, hx, (dcl_image e he _).mpr ⟨x, pointwise x, rfl⟩⟩
  · intro ha
    obtain ⟨x, _, hx⟩ := (dcl_image e he _).mp ha
    exact newPoint x hx

end PropSnd.Definability.Nonprime
