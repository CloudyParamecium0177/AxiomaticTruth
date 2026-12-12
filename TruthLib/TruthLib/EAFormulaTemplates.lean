import TruthLib.EAStrings
import TruthLib.EAPrefixEndpoints

/-! The paper's F/G compiler for an internally parsed logical skeleton.
Every template hole receives its child exactly once. The different slots
contain the fixed code for E, the three L graphs, and J for the chosen
witness convention, together with the binders/connectives in the paper. -/
namespace TruthLib.EAFormulaTemplates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding
open TruthLib.EAStrings

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Nine leading-one words, in order: F wrapper; E leaf; negated child
prefix; conjunction left/middle; disjunction left/middle; existential
prefix; universal prefix (including the negation immediately at its hole).
These are literals when the five arithmetic graph formulas are fixed. -/
structure Templates (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] where
  text : Fin 9 → V
  width : V
  pos : ∀ k, 0 < text k
  bounded : ∀ k, log (text k) ≤ width

/-- Child offsets count from the right of the leading-one prefix word.
Width of a node is its entire subtree's token span, not its root index. -/
structure Skeleton (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] where
  tag : V → V → V
  left : V → V → V
  right : V → V → V
  span : V → V → V
  tag_def : LocallyDelta0Function₂ tag
  left_def : LocallyDelta0Function₂ left
  right_def : LocallyDelta0Function₂ right
  span_def : LocallyDelta0Function₂ span
  span_le : ∀ s i, span s i ≤ i+1

/-- Graph bytes plugged into the displayed constructors of the paper.
0 leaf, 1 negation, 2 conjunction, 3 disjunction, 4 existential,
5 universal. Every binary row has precisely two holes. -/
noncomputable def emitG (p : Templates V) (tag x y : V) : V :=
  if tag = 1 then append (p.text 2) x
  else if tag = 2 then append (append (append (p.text 3) x) (p.text 4)) y
  else if tag = 3 then append (append (append (p.text 5) x) (p.text 6)) y
  else if tag = 4 then append (p.text 7) x
  else if tag = 5 then append (p.text 8) x
  else p.text 1

noncomputable def emitF (p : Templates V) (tag x y : V) : V :=
  append (p.text 0) (emitG p tag x y)

theorem emitF_pos (p : Templates V) (tag x y : V) : 0 < emitF p tag x y :=
  append_pos _ _

theorem emitG_pos (p : Templates V) (tag x y : V) : 0 < emitG p tag x y := by
  unfold emitG
  split
  · exact append_pos _ _
  split
  · exact append_pos _ _
  split
  · exact append_pos _ _
  split
  · exact append_pos _ _
  split
  · exact append_pos _ _
  · exact p.pos 1

theorem log_emitF_leaf (p : Templates V) (x y : V) :
    log (emitF p 0 x y) ≤ p.width*3 := by
  have h := add_le_add (p.bounded 0) (p.bounded 1)
  rw [emitF, log_append (p.pos 0) (emitG_pos p _ _ _)]
  simp [emitG]
  calc
    _ ≤ p.width+p.width := h
    _ ≤ p.width*3 := by
      rw [show p.width*3 = p.width+p.width+p.width by ring]
      exact le_self_add

private theorem log_emitF_one (p : Templates V) (k : Fin 9) {x : V} (hx : 0 < x) :
    log (append (p.text 0) (append (p.text k) x)) ≤ p.width*3 + log x := by
  rw [log_append (p.pos 0) (append_pos _ _), log_append (p.pos k) hx, ← add_assoc]
  apply add_le_add_left _ _
  calc
    _ ≤ p.width+p.width := add_le_add (p.bounded 0) (p.bounded k)
    _ ≤ p.width*3 := by
      rw [show p.width*3 = p.width+p.width+p.width by ring]
      exact le_self_add

private theorem log_emitF_two (p : Templates V) (k l : Fin 9) {x y : V} (hx : 0 < x) (hy : 0 < y) :
    log (append (p.text 0) (append (append (append (p.text k) x) (p.text l)) y)) ≤
      p.width*3 + (log x + log y) := by
  rw [log_append (p.pos 0) (append_pos _ _), log_append (append_pos _ _) hy,
    log_append (append_pos _ _) (p.pos l), log_append (p.pos k) hx]
  calc
    _ ≤ p.width + ((p.width + log x + p.width) + log y) :=
      add_le_add (p.bounded 0) (add_le_add_left
        (add_le_add (add_le_add_left (p.bounded k) _) (p.bounded l)) _)
    _ = _ := by ring

theorem log_emitF_unary (p : Templates V) {tag x y : V}
    (h : tag = 1 ∨ tag = 4 ∨ tag = 5) (hx : 0 < x) :
    log (emitF p tag x y) ≤ p.width*3 + log x := by
  rcases h with rfl | rfl | rfl
  · simpa [emitF,emitG] using log_emitF_one p 2 hx
  · simpa [emitF,emitG] using log_emitF_one p 7 hx
  · simpa [emitF,emitG] using log_emitF_one p 8 hx

theorem log_emitF_binary (p : Templates V) {tag x y : V} (h : tag = 2 ∨ tag = 3)
    (hx : 0 < x) (hy : 0 < y) :
    log (emitF p tag x y) ≤ p.width*3 + (log x + log y) := by
  rcases h with rfl | rfl
  · simpa [emitF,emitG] using log_emitF_two p 3 4 hx hy
  · simpa [emitF,emitG] using log_emitF_two p 5 6 hx hy


theorem append_locallyDelta0 : LocallyDelta0Function₂ (append (V := V)) where
  graph := LocallyDelta0.of_definable (by unfold append; definability)
  bounded X := by
    refine ⟨Exp.exp ((X+1)+(X+1)+1), ?_⟩
    intro v hv
    let x := max (v 0) 1
    let y := max (v 1) 1
    have px : 0 < x := (show (0:V) < 1 from by simp).trans_le (le_max_right _ _)
    have py : 0 < y := (show (0:V) < 1 from by simp).trans_le (le_max_right _ _)
    have hxy : append (v 0) (v 1) = append x y := by
      have h (z : V) : max z 1 - 1 = z-1 := by
        by_cases hz : 1 ≤ z
        · simp [max_eq_left hz]
        · rw [max_eq_right (le_of_not_ge hz), Arithmetic.sub_self, Arithmetic.sub_eq_zero_iff_le.mpr (le_of_not_ge hz)]
      unfold append
      rw [show x-1 = v 0-1 from h _, show y-1 = v 1-1 from h _]
    have hx : log x ≤ X+1 :=
      (EA.lt_exp _).le.trans ((EA.exp_log_le_self px).trans
        (max_le (le_trans (hv 0) le_self_add) le_add_self))
    have hy : log y ≤ X+1 :=
      (EA.lt_exp _).le.trans ((EA.exp_log_le_self py).trans
        (max_le (le_trans (hv 1) le_self_add) le_add_self))
    rw [hxy]
    exact (code_lt (append_pos x y)).le.trans (EA.exp_monotone_le.mpr
      (add_le_add_left (by rw [log_append px py]; exact add_le_add hx hy) _))

theorem emitF_locallyDelta0 (p : Templates V) :
    LocallyDelta0Function fun v : Fin 3 → V => emitF p (v 0) (v 1) (v 2) := by
  let a := LocallyDelta0Function.var (V := V) (0 : Fin 3)
  let x := LocallyDelta0Function.var (V := V) (1 : Fin 3)
  let y := LocallyDelta0Function.var (V := V) (2 : Fin 3)
  let c (i : Fin 9) := LocallyDelta0Function.const (V := V) (k := 3) (p.text i)
  let eq (i : V) := LocallyDelta0.eq a (LocallyDelta0Function.const i)
  let cat := append_locallyDelta0 (V := V)
  simpa only [emitF,emitG] using cat.comp₂ (c 0)
    (LocallyDelta0Function.ite (eq 1) (cat.comp₂ (c 2) x) <|
     LocallyDelta0Function.ite (eq 2)
       (cat.comp₂ (cat.comp₂ (cat.comp₂ (c 3) x) (c 4)) y) <|
     LocallyDelta0Function.ite (eq 3)
       (cat.comp₂ (cat.comp₂ (cat.comp₂ (c 5) x) (c 6)) y) <|
     LocallyDelta0Function.ite (eq 4) (cat.comp₂ (c 7) x) <|
     LocallyDelta0Function.ite (eq 5) (cat.comp₂ (c 8) x) (c 1))

private noncomputable def spanBudget (p : Templates V) (sk : Skeleton V) (s i : V) : V :=
  p.width*3 * sk.span s i

private noncomputable def rowCap (p : Templates V) (sk : Skeleton V) (s i : V) : V :=
  Exp.exp (spanBudget p sk s i+1)

private noncomputable def fullCap (p : Templates V) (i : V) : V :=
  Exp.exp (p.width*3*(i+1)+1)

private theorem rowCap_pos (p : Templates V) (sk : Skeleton V) (s i : V) :
    1 < rowCap p sk s i := by
  unfold rowCap
  simpa only [EA.exp_zero] using
    (EA.exp_monotone (a := (0:V)) (b := spanBudget p sk s i+1)).mpr
      (lt_of_le_of_lt zero_le (lt_add_one _))

private theorem rowCap_le_full (p : Templates V) (sk : Skeleton V) (s i : V) :
    rowCap p sk s i ≤ fullCap p i := by
  unfold rowCap fullCap spanBudget
  exact EA.exp_monotone_le.mpr (add_le_add_left (Arithmetic.mul_le_mul_left (sk.span_le s i)) _)

private noncomputable def clip (x cap : V) : V :=
  if x < cap then x else 1

private theorem clip_def : LocallyDelta0Function₂ (clip (V := V)) := by
  let x := LocallyDelta0Function.var (V := V) (0:Fin 2)
  let c := LocallyDelta0Function.var (V := V) (1:Fin 2)
  have h := LocallyDelta0Function.ite (LocallyDelta0.lt x c) x (LocallyDelta0Function.const 1)
  convert h using 2
  rfl

private theorem clip_lt {x cap : V} (h : 1 < cap) : clip x cap < cap := by
  unfold clip
  split
  · assumption
  · exact h

private theorem clip_pos {x cap : V} (h : 0 < x) : 0 < clip x cap := by
  unfold clip
  split
  · exact h
  · simp

noncomputable def construction (p : Templates V) (sk : Skeleton V) :
    CourseOfValues.Construction V 1 where
  val args i t := clip
    (emitF p (sk.tag (args 0) i) (znth t (sk.left (args 0) i)) (znth t (sk.right (args 0) i)))
    (rowCap p sk (args 0) i)
  val_locallyDelta0 := by
    let w (i : Fin 3) := LocallyDelta0Function.var (V := V) i
    have tag := sk.tag_def.comp₂ (w 2) (w 1)
    have l := LocallyDelta0Function.znth.comp₂ (w 0) (sk.left_def.comp₂ (w 2) (w 1))
    have r := LocallyDelta0Function.znth.comp₂ (w 0) (sk.right_def.comp₂ (w 2) (w 1))
    have emit := LocallyDelta0Function.comp₃ (g := emitF p) (emitF_locallyDelta0 p) tag l r
    have bud := LocallyDelta0Function.mul.comp₂ (LocallyDelta0Function.const (p.width*3))
      (sk.span_def.comp₂ (w 2) (w 1))
    have cp := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.add_one bud)
    change LocallyDelta0Function fun v : Fin 3 → V =>
      clip (emitF p (sk.tag (v 2) (v 1))
        (znth (v 0) (sk.left (v 2) (v 1))) (znth (v 0) (sk.right (v 2) (v 1))))
        (rowCap p sk (v 2) (v 1))
    simpa only [rowCap,spanBudget] using clip_def.comp₂ emit cp
  bound _ i := fullCap p i
  bound_monotone := by
    intro _ _ _ h
    exact EA.exp_monotone_le.mpr (add_le_add_left (mul_le_mul_left (add_le_add_left h _)) _)
  bound_locallyDelta0 := by
    simpa only [fullCap] using
      LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.add_one
        (LocallyDelta0Function.mul.comp₂ (LocallyDelta0Function.const (p.width*3))
          (LocallyDelta0Function.add_one (LocallyDelta0Function.var (V := V) (0:Fin 2)))))

noncomputable def F (p : Templates V) (sk : Skeleton V) (s i : V) : V :=
  (construction p sk).result (fun _ => s) i

noncomputable def G (p : Templates V) (sk : Skeleton V) (s i : V) : V :=
  emitG p (sk.tag s i) (F p sk s (sk.left s i)) (F p sk s (sk.right s i))

private theorem F_recur_min (p : Templates V) (sk : Skeleton V) (s i : V) :
    F p sk s i = clip
      (emitF p (sk.tag s i)
        (znth ((construction p sk).table (fun _ => s) i) (sk.left s i))
        (znth ((construction p sk).table (fun _ => s) i) (sk.right s i)))
      (rowCap p sk s i) := by
  apply CourseOfValues.Construction.result_eq_val
  exact (clip_lt (rowCap_pos p sk s i)).le.trans (rowCap_le_full p sk s i)

/-- Read only entries strictly earlier than the row under construction.
The original recursion gives zero at a missing entry. -/
noncomputable def causalRead (i j : V) (read : V → V) : V :=
  if j < i then read j else 0

noncomputable def causalStep (p : Templates V) (sk : Skeleton V)
    (s i : V) (read : V → V) : V :=
  clip (emitF p (sk.tag s i) (causalRead i (sk.left s i) read)
    (causalRead i (sk.right s i) read)) (rowCap p sk s i)

/-- The same recursion, not a second or shifted formula sequence. -/
theorem F_recur (p : Templates V) (sk : Skeleton V) (s i : V) :
    F p sk s i = causalStep p sk s i (F p sk s) := by
  rw [F_recur_min]
  let c := construction p sk
  let v : Fin 1 → V := fun _ => s
  have h (j : V) : znth (c.table v i) j = causalRead i j (F p sk s) := by
    by_cases hj : j < i
    · simpa only [causalRead,ite_eq_left hj,F,c,v] using c.znth_table (v := v) hj
    · rw [causalRead,ite_eq_right hj]
      exact EA.znth_prop_not (Or.inr ((c.table_seq (v := v) i).2.le.trans (le_of_not_gt hj)))
  simp only [causalStep]
  rw [←h,←h]

theorem causalStep_eq_of_earlier {p : Templates V} {sk : Skeleton V}
    {s i : V} {f g : V → V} (h : ∀ j < i, f j = g j) :
    causalStep p sk s i f = causalStep p sk s i g := by
  have h' (j : V) : causalRead i j f = causalRead i j g := by
    by_cases hj : j < i <;> simp [causalRead,hj,h]
  simp only [causalStep,h']

theorem causalStep_code (p : Templates V) (sk : Skeleton V)
    (s i : V) (read : V → V) :
    causalStep p sk s i read =
      if emitF p (sk.tag s i) (causalRead i (sk.left s i) read)
          (causalRead i (sk.right s i) read) < Exp.exp (p.width * 3 * sk.span s i+1)
      then emitF p (sk.tag s i) (causalRead i (sk.left s i) read)
          (causalRead i (sk.right s i) read)
      else 1 := rfl

theorem F_pos (p : Templates V) (sk : Skeleton V) (s i : V) : 0 < F p sk s i := by
  rw [F_recur_min]
  exact clip_pos (emitF_pos _ _ _ _)

theorem F_log_le (p : Templates V) (sk : Skeleton V) (s i : V) :
    log (F p sk s i) ≤ p.width*3 * sk.span s i := by
  have hcap : F p sk s i < Exp.exp (spanBudget p sk s i+1) := by
    rw [F_recur_min]
    exact clip_lt (rowCap_pos p sk s i)
  apply lt_succ_iff_le.mp
  exact EA.exp_monotone.mp ((EA.exp_log_le_self (F_pos p sk s i)).trans_lt hcap)

/-- These are precisely the local subtree facts established by a typed
prefix parser. The two child intervals contribute additively, which is
what prevents an exponential blowup in the emitted formula length. -/
def GoodRow (sk : Skeleton V) (s i : V) : Prop :=
  (sk.tag s i = 0 ∧ 1 ≤ sk.span s i) ∨
  ((sk.tag s i = 1 ∨ sk.tag s i = 4 ∨ sk.tag s i = 5) ∧ sk.left s i < i ∧
    sk.span s (sk.left s i)+1 ≤ sk.span s i) ∨
  ((sk.tag s i = 2 ∨ sk.tag s i = 3) ∧ sk.left s i < i ∧ sk.right s i < i ∧
    sk.span s (sk.left s i)+sk.span s (sk.right s i)+1 ≤ sk.span s i)

private theorem uncapped {p : Templates V} {sk : Skeleton V} {s i x : V}
    (hp : 0 < x) (h : log x ≤ p.width*3*sk.span s i) :
    clip x (rowCap p sk s i) = x := by
  unfold clip
  apply ite_eq_left
  unfold rowCap spanBudget
  exact (code_lt hp).trans_le (EA.exp_monotone_le.mpr (add_le_add_left h 1))

/-- Exact F wrapper and one-copy G recursion on every parsed logical node. -/
theorem F_G (p : Templates V) (sk : Skeleton V) {s i : V} (h : GoodRow sk s i) :
    F p sk s i = append (p.text 0) (G p sk s i) := by
  rw [F_recur_min]
  rcases h with h | h | h
  · rw [uncapped (emitF_pos _ _ _ _)]
    · simp [G, emitF, emitG,h.1]
    · rw [h.1]
      have hh : p.width*3*(1:V) ≤ p.width*3*sk.span s i := Arithmetic.mul_le_mul_left h.2
      exact (log_emitF_leaf _ _ _).trans (by simpa using hh)
  · rw [(construction p sk).znth_table h.2.1]
    rw [uncapped (emitF_pos _ _ _ _)]
    · rcases h.1 with ht | ht | ht <;> simp [G, emitF,emitG,ht,F]
    · calc
        _ ≤ p.width*3 + log (F p sk s (sk.left s i)) :=
          log_emitF_unary _ h.1 (F_pos _ _ _ _)
        _ ≤ p.width*3 + p.width*3 * sk.span s (sk.left s i) :=
          add_le_add_right (F_log_le _ _ _ _) _
        _ = p.width*3 * (sk.span s (sk.left s i)+1) := by ring
        _ ≤ _ := mul_le_mul_left h.2.2
  · rw [(construction p sk).znth_table h.2.1,
      (construction p sk).znth_table h.2.2.1]
    rw [uncapped (emitF_pos _ _ _ _)]
    · rfl
    · calc
        _ ≤ p.width*3 + (log (F p sk s (sk.left s i)) + log (F p sk s (sk.right s i))) :=
          log_emitF_binary _ h.1 (F_pos _ _ _ _) (F_pos _ _ _ _)
        _ ≤ p.width*3 + (p.width*3 * sk.span s (sk.left s i) + p.width*3 * sk.span s (sk.right s i)) :=
          add_le_add_right (add_le_add (F_log_le _ _ _ _) (F_log_le _ _ _ _)) _
        _ = p.width*3 * (sk.span s (sk.left s i)+sk.span s (sk.right s i)+1) := by ring
        _ ≤ _ := mul_le_mul_left h.2.2.2

end TruthLib.EAFormulaTemplates
