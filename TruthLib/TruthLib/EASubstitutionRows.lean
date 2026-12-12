import TruthLib.EAWordScan

/-! Literal one-row agreements between substitution in a parent and in
its children. The proofs are on token positions, not on truth. -/
namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EATypedPrefix Classical

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def suppress (b : V) (replacement : V → V) (x : V) : V :=
  if x = b then 0 else replacement x

theorem suppress_local (b : V) {r : V → V} (hr : LocallyDelta0Function₁ r) :
    LocallyDelta0Function₁ (suppress b r) :=
  LocallyDelta0Function.ite (LocallyDelta0.eq (.var 0) (.const b)) (.const 0) hr

/-- A binder keeps its own text and disables substitution for its name
on every row of its body. Deeper binders with that name need no freshening. -/
theorem selected_binder_body {s i j : V} (hi : 0 < i) (ha : arity s i = 1)
    (ht : tag s i = 9 ∨ tag s i = 10) (token r : V → V) :
    selected s i token r j =
      selected s (left s i) token (suppress (name s i) r) j := by
  have ht1 : tag s i ≠ 1 := by rcases ht with h | h <;> simp [h]
  unfold selected suppress
  rw [freeOcc_unary hi ha ht1]
  by_cases he : name s j = name s i
  · simp [BindsAt, he, ht]
  · simp [BindsAt, he, Ne.symm he, ht]

theorem selected_nonvariable {s i j : V} (h : tag s j ≠ 1) (token r : V → V) :
    selected s i token r j = token j := by
  unfold selected
  exact ite_eq_right (fun h' => h h'.1.2.1)

theorem selected_unary_body {s i j : V} (hi : 0 < i) (ha : arity s i = 1)
    (ht : tag s i ≠ 1) (hb : tag s i ≠ 9 ∧ tag s i ≠ 10) (token r : V → V) :
    selected s i token r j = selected s (left s i) token r j := by
  unfold selected
  rw [freeOcc_unary hi ha ht]
  simp [BindsAt,hb.1,hb.2]

theorem selected_binary_left {s i j : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) (ht : tag s i ≠ 1)
    (hb : tag s i ≠ 9 ∧ tag s i ≠ 10)
    (hl : sort s (left s i) ≠ 0) (hr : sort s (right s i) ≠ 0)
    (hj : InTree s (left s i) j) (token r : V → V) :
    selected s i token r j = selected s (left s i) token r j := by
  have hR : ¬FreeOcc s (right s i) j (name s j) :=
    fun h => inTree_binary_disjoint hu hj h.1
  have hB : ¬ BindsAt s i (name s j) := by simp [BindsAt,hb.1,hb.2]
  unfold selected
  rw [freeOcc_binary hi ha hu ht hB hl hr]
  simp [hR]

theorem selected_binary_right {s i j : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) (ht : tag s i ≠ 1)
    (hb : tag s i ≠ 9 ∧ tag s i ≠ 10)
    (hl : sort s (left s i) ≠ 0) (hr : sort s (right s i) ≠ 0)
    (hj : InTree s (right s i) j) (token r : V → V) :
    selected s i token r j = selected s (right s i) token r j := by
  have hL : ¬FreeOcc s (left s i) j (name s j) :=
    fun h => inTree_binary_disjoint hu h.1 hj
  have hB : ¬ BindsAt s i (name s j) := by simp [BindsAt,hb.1,hb.2]
  unfold selected
  rw [freeOcc_binary hi ha hu ht hB hl hr]
  simp [hL]

end TruthLib.EAWordScan
