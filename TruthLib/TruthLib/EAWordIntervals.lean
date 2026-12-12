import TruthLib.EASubstitutionRows

/-! Exact concatenation of adjacent row intervals within EA. -/
namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem scan_local (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) :
    LocallyDelta0Function₁ (scan width piece hp) := by
  have h := (construction width piece hp).result_locallyDelta0
  convert h using 3
  exact congrArg (fun u : Fin 0 → V => (construction width piece hp).result u _) (funext finZeroElim)

noncomputable def scanPrefix (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (n : V) : V :=
  if n=0 then 1 else scan width piece hp (n-1)

theorem prefix_local (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) :
    LocallyDelta0Function₁ (scanPrefix width piece hp) :=
  LocallyDelta0Function.ite (LocallyDelta0.eq (.var 0) (.const 0)) (.const 1)
    ((scan_local width piece hp).comp₁ (LocallyDelta0Function.sub.comp₂ (.var 0) (.const 1)))

theorem prefix_zero (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) :
    scanPrefix width piece hp 0 = 1 := by simp [scanPrefix]

theorem prefix_pos (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (n : V) :
    0 < scanPrefix width piece hp n := by unfold scanPrefix; split <;> simp [scan_pos]

theorem prefix_succ (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (n : V) :
    scanPrefix width piece hp (n+1) =
      append (norm (piece n) (Exp.exp width)) (scanPrefix width piece hp n) := by
  have hn : n+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one n)).ne.symm
  unfold scanPrefix
  rw [ite_eq_right hn,add_tsub_cancel_right,scan_recur]
  by_cases h : n=0
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h]
    have hB : scan width piece hp (n-1) ≤ Exp.exp (n*width) := by
      simpa only [sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h))] using
        scan_le width piece hp (n-1)
    have he : norm (scan width piece hp (n-1)) (Exp.exp (n*width)) = scan width piece hp (n-1) :=
      ite_eq_left ⟨scan_pos width piece hp _,hB⟩
    rw [he]

def shiftedPiece (d : V) (piece : V → V) (i : V) : V := piece (i+d)

theorem shiftedPiece_local (d : V) {piece : V → V} (hp : LocallyDelta0Function₁ piece) :
    LocallyDelta0Function₁ (shiftedPiece d piece) :=
  hp.comp₁ (LocallyDelta0Function.add.comp₂ (.var 0) (.const d))

/-- Literal append equation for two adjacent source intervals. This
uses EA induction on a locally Δ₀ equality of bounded coded words. -/
theorem prefix_concat (width d : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) : ∀ n,
    scanPrefix width piece hp (n+d) =
      append (scanPrefix width (shiftedPiece d piece) (shiftedPiece_local d hp) n) (scanPrefix width piece hp d) := by
  let hR := prefix_local width (shiftedPiece d piece) (shiftedPiece_local d hp)
  let hL := prefix_local width piece hp
  have hP : LocallyDelta0Pred fun n =>
      scanPrefix width piece hp (n+d) =
        append (scanPrefix width (shiftedPiece d piece) (shiftedPiece_local d hp) n) (scanPrefix width piece hp d) :=
    LocallyDelta0.eq (hL.comp₁ (LocallyDelta0Function.add.comp₂ (.var 0) (.const d)))
      (append_local.comp₂ hR (.const _))
  apply LocallyDelta0Pred.succ_induction hP
  · simp [prefix_zero,one_append,prefix_pos]
  · intro n ih
    rw [add_right_comm,prefix_succ,prefix_succ,ih]
    rw [append_assoc (norm_pos _ _) (prefix_pos _ _ _ _) (prefix_pos _ _ _ _)]
    rfl

theorem prefix_congr (width : V) {p q : V → V} (hp : LocallyDelta0Function₁ p)
    (hq : LocallyDelta0Function₁ q) :
    ∀ n, (∀ i < n, p i = q i) → scanPrefix width p hp n = scanPrefix width q hq n := by
  let a := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let b := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  have hP : LocallyDelta0Pred fun n =>
      (∀ i < n, p i = q i) → scanPrefix width p hp n = scanPrefix width q hq n :=
    (LocallyDelta0.ball_lt_function a (LocallyDelta0.eq (hp.comp₁ b) (hq.comp₁ b))).imp
      (LocallyDelta0.eq (prefix_local width p hp) (prefix_local width q hq))
  apply LocallyDelta0Pred.succ_induction hP
  · simp [prefix_zero]
  · intro n ih h
    rw [prefix_succ,prefix_succ,h n (lt_add_one n),ih (fun j hj => h j (hj.trans (lt_add_one _)))]

end TruthLib.EAWordScan
