import TruthLib.EABinderWord

/-! The bounded literal word chart is locally Δ₀ uniformly in the
root and offset of the decoded source subtree. -/
namespace TruthLib.EAWordScan
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings TruthLib.EATypedPrefix
open Classical

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem normC {k : ℕ} {f g : (Fin k → V) → V}
    (hf : LocallyDelta0Function f) (hg : LocallyDelta0Function g) :
    LocallyDelta0Function fun v => norm (f v) (g v) :=
  LocallyDelta0Function.ite ((LocallyDelta0.lt (.const 0) hf).and (LocallyDelta0.le hf hg)) hf (.const 1)

private theorem scanStepBound (width piece i old : V) :
    append (norm piece (Exp.exp width)) (if i=0 then 1 else norm old (Exp.exp (i*width))) ≤
      Exp.exp ((i+1)*width) := by
  let y := if i=0 then 1 else norm old (Exp.exp (i*width))
  have hy : 0 < y := by unfold y; split <;> simp [norm_pos]
  have hyb : y ≤ Exp.exp (i*width) := by unfold y; split <;> simp [norm_le]
  rw [add_mul,one_mul,EA.exp_add,mul_comm (Exp.exp (i*width))]
  exact (append_le_mul (norm_pos _ _) hy).trans
    (mul_le_mul' (norm_le (pos_iff_one_le.mp (EA.exp_pos _))) hyb)

/-- Family of word charts, all with one bit bound per row, parameterized
by arbitrary internally chosen data. -/
noncomputable def family (width : V) {k : ℕ} (f : (Fin k → V) → V → V)
    (hf : LocallyDelta0Function (fun v : Fin (k+1) → V => f (v ·.succ) (v 0))) :
    CourseOfValues.Construction V k where
  val p i T := append (norm (f p i) (Exp.exp width))
    (if i = 0 then 1 else norm (znth T (i-1)) (Exp.exp (i*width)))
  val_locallyDelta0 := by
    let x (j : Fin (k+2)) := LocallyDelta0Function.var (V := V) j
    let c (z : V) := LocallyDelta0Function.const (k := k+2) z
    have hf' := hf.retraction (fun j : Fin (k+1) => j.succ)
    have hprev := LocallyDelta0Function.znth.comp₂ (x 0) (LocallyDelta0Function.sub.comp₂ (x 1) (c 1))
    have hcap := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.mul.comp₂ (x 1) (c width))
    exact append_local.comp₂ (normC hf' (c (Exp.exp width)))
      (LocallyDelta0Function.ite (LocallyDelta0.eq (x 1) (c 0)) (c 1) (normC hprev hcap))
  bound _ i := Exp.exp ((i+1)*width)
  bound_monotone := by
    intro _ _ _ h
    exact EA.exp_monotone_le.mpr (mul_le_mul_left (a := width) (add_le_add_left h 1))
  bound_locallyDelta0 :=
    LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.mul.comp₂
      (LocallyDelta0Function.add_one (.var 0)) (.const width))

private theorem family_recur (width : V) {k : ℕ} (f : (Fin k → V) → V → V)
    (hf : LocallyDelta0Function (fun v : Fin (k+1) → V => f (v ·.succ) (v 0))) (p : Fin k → V) (i : V) :
    (family width f hf).result p i = append (norm (f p i) (Exp.exp width))
      (if i = 0 then 1 else norm ((family width f hf).result p (i-1)) (Exp.exp (i*width))) := by
  let c := family width f hf
  have he := c.result_eq_val (v := p) (n := i) (scanStepBound width (f p i) i _)
  change c.result p i = append _ _ at he
  rw [he]
  by_cases h : i=0
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,c.znth_table (v:=p) (pred_lt_self_of_pos (pos_iff_ne_zero.mpr h))]

theorem specialize_scan {k : ℕ} (width : V) (f : (Fin k → V) → V → V)
    (hf : LocallyDelta0Function (fun v : Fin (k+1) → V => f (v ·.succ) (v 0)))
    (p : Fin k → V) (hp : LocallyDelta0Function₁ (f p)) :
    ∀ i : V, (family width f hf).result p i = scan width (f p) hp i := by
  let hC := (family width f hf).result_locallyDelta0.comp_cons
    (LocallyDelta0Function.var (V := V) (0 : Fin 1)) (fun j => LocallyDelta0Function.const (p j))
  let h0 := (construction width (f p) hp).result_locallyDelta0
  have hP : LocallyDelta0Pred fun i : V =>
      (family width f hf).result p i = scan width (f p) hp i := by
    have h := LocallyDelta0.eq hC h0
    apply h.of_iff
    intro v
    have hx : (fun j : Fin 0 => v j.succ) = (![] : Fin 0 → V) := funext finZeroElim
    rw [hx]
    rfl
  apply LocallyDelta0Pred.order_induction hP
  intro i ih
  rw [family_recur,scan_recur]
  by_cases h : i=0
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,ih _ (pred_lt_self_of_pos (pos_iff_ne_zero.mpr h))]

theorem replacementWord_local (s width : V) {token r : V → V}
    (ht : LocallyDelta0Function₁ token) (hr : LocallyDelta0Function₁ r) :
    LocallyDelta0Function₁ (fun i => replacementWord s i width token r ht hr) := by
  let f := fun (p : Fin 1 → V) => shiftedPiece (lowRow s (p 0)) (selected s (p 0) token r)
  have hl : LocallyDelta0Function₁ (lowRow s) :=
    LocallyDelta0Function.sub.comp₂ (endpoint_locallyDelta0.comp₂ (.const s) (.var 0)) (.const 1)
  have hF : LocallyDelta0Function (fun v : Fin 2 → V => f (v ·.succ) (v 0)) := by
    let x (j : Fin 2) := LocallyDelta0Function.var (V := V) j
    let idx := LocallyDelta0Function.add.comp₂ (x 0) (hl.comp₁ (x 1))
    let hName := name_locallyDelta0.comp₂ (.const s) idx
    let hR := hr.comp₁ hName
    exact LocallyDelta0Function.ite
      ((freeOcc_comp (.const s) (x 1) idx hName).and (LocallyDelta0.lt (.const 0) hR))
      hR (ht.comp₁ idx)
  have hD := LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.var (V := V) (0 : Fin 1)) hl
  have hT := (family width f hF).result_locallyDelta0.comp_cons hD
    (fun _ => LocallyDelta0Function.var (V := V) (0 : Fin 1))
  have he : (fun v : Fin 1 → V =>
      (family width f hF).result (fun _ => v 0) (v 0-lowRow s (v 0))) =
      fun v => replacementWord s (v 0) width token r ht hr := by
    funext v
    have hh := specialize_scan width f hF (fun _ => v 0)
      (shiftedPiece_local (lowRow s (v 0)) (selected_local s (v 0) ht hr)) (v 0-lowRow s (v 0))
    rw [hh]
    unfold replacementWord scanPrefix
    simp [f]
  change LocallyDelta0Function (fun v : Fin 1 → V =>
    (family width f hF).result (fun _ => v 0) (v 0-lowRow s (v 0))) at hT
  change LocallyDelta0Function (fun v : Fin 1 → V => replacementWord s (v 0) width token r ht hr)
  rw [← he]
  exact hT

end TruthLib.EAWordScan
