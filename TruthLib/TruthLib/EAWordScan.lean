import TruthLib.EAStrings
import TruthLib.EAFreeSlots

namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem append_local : LocallyDelta0Function₂ (append (V := V)) := by
  have hb : LocallyDelta0Function₂ (binaryAppend (V := V)) :=
    LocallyDelta0Function.of_definableBoundedFunction ⟨inferInstance, binaryAppend_definable⟩
  exact LocallyDelta0Function.add_one <| hb.comp₂
    (LocallyDelta0Function.sub.comp₂ (.var 0) (.const 1))
    (LocallyDelta0Function.sub.comp₂ (.var 1) (.const 1))

theorem append_le_mul {x y : V} (hx : 0 < x) (hy : 0 < y) : append x y ≤ x*y := by
  obtain ⟨a,rfl⟩ := eq_succ_of_pos hx
  obtain ⟨b,rfl⟩ := eq_succ_of_pos hy
  rw [append_succ]
  exact (add_le_add_left (binaryAppend_le a b) 1).trans (by simp [add_mul,add_assoc])

noncomputable def norm (x cap : V) : V := if 0 < x ∧ x ≤ cap then x else 1

theorem norm_pos (x cap : V) : 0 < norm x cap := by
  unfold norm
  split <;> simp_all

theorem norm_le {x cap : V} (h : 1 ≤ cap) : norm x cap ≤ cap := by
  unfold norm
  split <;> simp_all

private theorem norm_local : LocallyDelta0Function₂ (norm (V := V)) :=
  LocallyDelta0Function.ite ((LocallyDelta0.lt (.const 0) (.var 0)).and (LocallyDelta0.le (.var 0) (.var 1)))
    (.var 0) (.const 1)

/-- Fixed bit width per row, and a locally Δ₀ row reader. -/
noncomputable def construction (width : V) (piece : V → V)
    (hp : LocallyDelta0Function₁ piece) : CourseOfValues.Construction V 0 where
  val _ i T := append (norm (piece i) (Exp.exp width))
    (if i = 0 then 1 else norm (znth T (i-1)) (Exp.exp (i*width)))
  val_locallyDelta0 := by
    let p (i : Fin 2) := LocallyDelta0Function.var (V := V) i
    let c (v : V) := LocallyDelta0Function.const (k := 2) v
    have hprev := LocallyDelta0Function.znth.comp₂ (p 0)
      (LocallyDelta0Function.sub.comp₂ (p 1) (c 1))
    have hcap := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.mul.comp₂ (p 1) (c width))
    exact append_local.comp₂ (norm_local.comp₂ (hp.comp₁ (p 1)) (c (Exp.exp width)))
      (LocallyDelta0Function.ite (LocallyDelta0.eq (p 1) (c 0)) (c 1) (norm_local.comp₂ hprev hcap))
  bound _ i := Exp.exp ((i+1)*width)
  bound_monotone := by
    intro _ _ _ h
    exact EA.exp_monotone_le.mpr (mul_le_mul_left (a := width) (add_le_add_left h 1))
  bound_locallyDelta0 :=
    LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.mul.comp₂
      (LocallyDelta0Function.add_one (.var 0)) (.const width))

private theorem total_step_le (width p i r : V) :
    append (norm p (Exp.exp width)) (if i=0 then 1 else norm r (Exp.exp (i*width))) ≤
      Exp.exp ((i+1)*width) := by
  let y := if i=0 then 1 else norm r (Exp.exp (i*width))
  have hy : 0 < y := by unfold y; split <;> simp [norm_pos]
  have hyb : y ≤ Exp.exp (i*width) := by unfold y; split <;> simp [norm_le]
  rw [add_mul,one_mul,EA.exp_add,mul_comm (Exp.exp (i*width))]
  exact (append_le_mul (norm_pos _ _) hy).trans
    (mul_le_mul' (norm_le (EA.one_le_exp _)) hyb)

noncomputable def scan (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (i : V) : V :=
  (construction width piece hp).result ![] i

theorem scan_le (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (i : V) :
    scan width piece hp i ≤ Exp.exp ((i+1)*width) :=
  (construction width piece hp).result_le_bound (v := ![]) i

theorem scan_recur (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (i : V) :
    scan width piece hp i = append (norm (piece i) (Exp.exp width))
      (if i=0 then 1 else norm (scan width piece hp (i-1)) (Exp.exp (i*width))) := by
  let c := construction width piece hp
  have h := c.result_eq_val (v := ![]) (n := i) (total_step_le width (piece i) i _)
  change scan width piece hp i = append _ _ at h
  rw [h]
  by_cases hi : i=0
  · simp [hi]
  · rw [ite_eq_right hi,ite_eq_right hi,c.znth_table (v := ![]) (pred_lt_self_of_pos (pos_iff_ne_zero.mpr hi))]
    rfl

theorem scan_pos (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (i : V) :
    0 < scan width piece hp i := by rw [scan_recur]; apply append_pos

theorem scan_zero (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece)
    (h : 0 < piece 0 ∧ piece 0 ≤ Exp.exp width) : scan width piece hp 0 = piece 0 := by
  rw [scan_recur]
  simp [norm,h,append_one]

theorem scan_succ (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (i : V)
    (h : 0 < piece (i+1) ∧ piece (i+1) ≤ Exp.exp width) :
    scan width piece hp (i+1) = append (piece (i+1)) (scan width piece hp i) := by
  rw [scan_recur]
  simp [norm,h,scan_pos,scan_le]

open TruthLib.EATypedPrefix Classical

/-- At free variables only, a positive replacement overrides the original
token text. The replacement is used literally, never re-scanned. -/
noncomputable def selected (s root : V) (token replacement : V → V) (i : V) : V :=
  if FreeOcc s root i (name s i) ∧ 0 < replacement (name s i)
    then replacement (name s i) else token i

theorem selected_local (s root : V) {token replacement : V → V}
    (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ replacement) :
    LocallyDelta0Function₁ (selected s root token replacement) := by
  let hN := name_locallyDelta0.comp₂ (.const s) (.var (0 : Fin 1))
  let hR := hr.comp₁ hN
  exact LocallyDelta0Function.ite
    ((freeOcc_comp (.const s) (.const root) (.var 0) hN).and (LocallyDelta0.lt (.const 0) hR))
    hR ht

theorem scan_table (width : V) (piece : V → V) (hp : LocallyDelta0Function₁ piece) (m : V) :
    ∃ T : V, Seq T ∧ lh T = m ∧ ∀ i < m, znth T i = scan width piece hp i := by
  let c := construction width piece hp
  exact ⟨c.table ![] m,(c.table_seq m).1,(c.table_seq m).2,
    fun _ hi => c.znth_table hi⟩

/-- Bound and exact one-row equations for the simultaneous substitution
chart, assuming the original token and supplied replacement words fit
the displayed width. Neither inserted words nor binders are rewritten. -/
theorem substitution_chart (s root width : V) {token replacement : V → V}
    (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ replacement)
    (hToken : ∀ i ≤ root, 0 < token i ∧ token i ≤ Exp.exp width)
    (hReplacement : ∀ x, replacement x ≤ Exp.exp width) :
    ∃ T : V, Seq T ∧ lh T = root+1 ∧
      znth T 0 = selected s root token replacement 0 ∧
      (∀ i < root, znth T (i+1) = append (selected s root token replacement (i+1)) (znth T i)) ∧
      (∀ i ≤ root, znth T i ≤ Exp.exp ((i+1)*width)) := by
  let f := selected s root token replacement
  have hF : ∀ i ≤ root, 0 < f i ∧ f i ≤ Exp.exp width := by
    intro i hi
    unfold f selected
    split
    · rename_i h
      exact ⟨h.2,hReplacement _⟩
    · exact hToken i hi
  let hp := selected_local s root ht hr
  obtain ⟨T,hSeq,hL,hT⟩ := scan_table width f hp (root+1)
  refine ⟨T,hSeq,hL,?_,?_,?_⟩
  · rw [hT _ (lt_of_le_of_lt zero_le (lt_add_one _)), scan_zero _ _ _ (hF _ zero_le)]
  · intro i hi
    rw [hT _ (by simpa using hi : i+1 < root+1),
      hT _ (hi.trans (lt_add_one _)), scan_succ _ _ _ _ (hF _ (lt_iff_succ_le.mp hi))]
  · intro i hi
    rw [hT _ (lt_succ_iff_le.mpr hi)]
    exact scan_le _ _ _ _

end TruthLib.EAWordScan
