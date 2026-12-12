import TruthLib.EATypedPrefix

/-! Fixed arithmetic graphs for the concrete token registry. Endpoint
evaluation is serialized through a bounded, uniquely determined table. -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def tagGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ u ≤ s, !znthDef u s i ∧ !pi₁Def z u”

def nameGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ u ≤ s, !znthDef u s i ∧ !pi₂Def z u”

def leftGraph : ArithmeticSemisentence 3 :=
  “z s i. !subDef z i 1”

theorem tagGraph_spec (v : Fin 3 → V) :
    (V ⊧/v tagGraph) ↔ v 0 = tag (v 1) (v 2) := by
  simp [tagGraph, EA.znth_defined.iff, pi₁_defined.iff, tag, EA.znth_le]

theorem nameGraph_spec (v : Fin 3 → V) :
    (V ⊧/v nameGraph) ↔ v 0 = name (v 1) (v 2) := by
  simp [nameGraph, EA.znth_defined.iff, pi₂_defined.iff, name, EA.znth_le]

theorem leftGraph_spec (v : Fin 3 → V) :
    (V ⊧/v leftGraph) ↔ v 0 = left (v 1) (v 2) := by
  simp [leftGraph, sub_defined.iff, left]

private def unaryTest : ArithmeticSemisentence 1 :=
  “t. t = 2 ∨ t = 6 ∨ t = 9 ∨ t = 10”

private def binaryTest : ArithmeticSemisentence 1 :=
  “t. t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8”

private def arityLive : ArithmeticSemisentence 2 :=
  “a t. (t ≤ 1 → a = 0) ∧
    (¬ t ≤ 1 ∧ !unaryTest t → a = 1) ∧
    (¬ t ≤ 1 ∧ ¬ !unaryTest t ∧ !binaryTest t → a = 2) ∧
    (¬ t ≤ 1 ∧ ¬ !unaryTest t ∧ ¬ !binaryTest t → a = 3)”

private theorem arityLive_spec (v : Fin 2 → V) :
    (V ⊧/v arityLive) ↔ v 0 =
      (if v 1 ≤ 1 then 0 else if v 1 = 2 ∨ v 1 = 6 ∨ v 1 = 9 ∨ v 1 = 10 then 1
       else if v 1 = 3 ∨ v 1 = 4 ∨ v 1 = 5 ∨ v 1 = 7 ∨ v 1 = 8 then 2 else 3) := by
  by_cases h0 : v 1 ≤ 1
  · simp [numeral_eq_natCast, arityLive,h0]
  · by_cases h1 : v 1 = 2 ∨ v 1 = 6 ∨ v 1 = 9 ∨ v 1 = 10
    · simp [numeral_eq_natCast, arityLive,unaryTest,binaryTest,h0,h1] ; tauto
    · by_cases h2 : v 1 = 3 ∨ v 1 = 4 ∨ v 1 = 5 ∨ v 1 = 7 ∨ v 1 = 8
      · simp [numeral_eq_natCast, arityLive,unaryTest,binaryTest,h0,h1,h2] ; tauto
      · simp [numeral_eq_natCast, arityLive,unaryTest,binaryTest,h0,h1,h2] ; tauto

private def arityHead : ArithmeticSemisentence 4 :=
  “s i t z. ∃ n, !lhDef n s ∧ !seqDef s ∧ i < n ∧
    (t = 1 ∨ t = 9 ∨ t = 10 ∨ z = 0)”

private theorem arityHead_spec (v : Fin 4 → V) :
    (V ⊧/v arityHead) ↔ Seq (v 0) ∧ v 1 < lh (v 0) ∧
      (v 2 = 1 ∨ v 2 = 9 ∨ v 2 = 10 ∨ v 3 = 0) := by
  simp [arityHead, EA.lh_defined.iff, EA.seq_defined.iff, numeral_eq_natCast]

def arityGraph : ArithmeticSemisentence 3 :=
  “a s i. ∃ t, ∃ z, !tagGraph t s i ∧ !nameGraph z s i ∧
    (!arityHead s i t z → !arityLive a t) ∧ (¬ !arityHead s i t z → a = 3)”

theorem arityGraph_spec (v : Fin 3 → V) :
    (V ⊧/v arityGraph) ↔ v 0 = arity (v 1) (v 2) := by
  simp [arityGraph, tagGraph_spec, nameGraph_spec, arityHead_spec, arityLive_spec]
  unfold arity
  by_cases hs : Seq (v 1)
  · by_cases hi : v 2 < lh (v 1)
    · by_cases h : tag (v 1) (v 2) = 1 ∨ tag (v 1) (v 2) = 9 ∨
          tag (v 1) (v 2) = 10 ∨ name (v 1) (v 2) = 0
      · have hn : ¬ ((tag (v 1) (v 2) ≠ 1 ∧ tag (v 1) (v 2) ≠ 9 ∧
            tag (v 1) (v 2) ≠ 10) ∧ name (v 1) (v 2) ≠ 0) := by tauto
        simp [hs,hi,hi.not_ge,h,hn] ; tauto
      · simp_all
    · simp_all [le_of_not_gt hi]
  · simp_all


private def minGraph : ArithmeticSemisentence 3 :=
  “z x y. (x ≤ y ∧ z = x) ∨ (y ≤ x ∧ z = y)”

private theorem minGraph_spec (v : Fin 3 → V) :
    (V ⊧/v minGraph) ↔ v 0 = min (v 1) (v 2) := by
  simp only [minGraph]
  change ((v 1 ≤ v 2 ∧ v 0 = v 1) ∨ (v 2 ≤ v 1 ∧ v 0 = v 2)) ↔ _
  constructor
  · rintro (⟨h,hz⟩ | ⟨h,hz⟩)
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · intro h
    rcases le_total (v 1) (v 2) with h' | h'
    · exact .inl ⟨h', by rwa [min_eq_left h'] at h⟩
    · exact .inr ⟨h', by rwa [min_eq_right h'] at h⟩

/-- Output, tag arity, row, predecessor endpoint, and the endpoint
at the second-child index. -/
private def stepChoice : ArithmeticSemisentence 5 :=
  “y a i u w. (a = 0 → y = i+1) ∧
    (a ≠ 0 ∧ i = 0 → y = 0) ∧
    (a ≠ 0 ∧ i ≠ 0 ∧ a = 1 → !minGraph y u i) ∧
    (a ≠ 0 ∧ i ≠ 0 ∧ a ≠ 1 ∧ a = 2 ∧ 1 < u ∧ u ≤ i → !minGraph y w i) ∧
    (a ≠ 0 ∧ i ≠ 0 ∧ a ≠ 1 ∧ ¬ (a = 2 ∧ 1 < u ∧ u ≤ i) → y = 0)”

private theorem stepChoice_spec (v : Fin 5 → V) :
    (V ⊧/v stepChoice) ↔ v 0 = EAPrefixEndpoints.step (v 1) (v 2) (v 3) (fun _ => v 4) := by
  by_cases h0 : v 1 = 0
  · simp [stepChoice, minGraph_spec, EAPrefixEndpoints.step,h0]
  · by_cases hi : v 2 = 0
    · simp [stepChoice, minGraph_spec, EAPrefixEndpoints.step,h0,hi]
    · by_cases h1 : v 1 = 1
      · simp [stepChoice, minGraph_spec, EAPrefixEndpoints.step,h0,hi,h1]
      · by_cases hb : v 1 = 2 ∧ 1 < v 3 ∧ v 3 ≤ v 2
        · simp [stepChoice, minGraph_spec, EAPrefixEndpoints.step,h0,hi,h1,hb,hb.1,hb.2.1,hb.2.2]
        · have hn : ¬v 1 = 2 ∨ v 3 ≤ 1 ∨ v 2 < v 3 := by
            simpa only [not_and_or, not_lt, not_le] using hb
          simp [stepChoice, minGraph_spec, EAPrefixEndpoints.step,h0,hi,h1,hb,hn]

def endpointStepGraph : ArithmeticSemisentence 4 :=
  “z s i t. ∃ a, ∃ d, ∃ u, ∃ j, ∃ w,
     !arityGraph a s i ∧ !subDef d i 1 ∧ !znthDef u t d ∧
     !subDef j u 2 ∧ !znthDef w t j ∧ !stepChoice z a i u w”

theorem endpointStepGraph_spec (v : Fin 4 → V) :
    (V ⊧/v endpointStepGraph) ↔
      v 0 = EAPrefixEndpoints.step (arity (v 1) (v 2)) (v 2)
        (znth (v 3) (v 2-1)) (znth (v 3)) := by
  have hs : ∀ a i u : V, EAPrefixEndpoints.step a i u (fun _ => znth (v 3) (u-2)) =
      EAPrefixEndpoints.step a i u (znth (v 3)) := by simp [EAPrefixEndpoints.step]
  simp [endpointStepGraph, arityGraph_spec, sub_defined.iff, EA.znth_defined.iff,
    stepChoice_spec, hs]

def endpointGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ t, !seqDef t ∧ !lhDef (i+1) t ∧ !znthDef z t i ∧
      ∀ j < i+1, ∃ y, !znthDef y t j ∧ !endpointStepGraph y s j t”

private theorem canonical_endpoint_equations (s m : V) :
    ∃ t, EA.Seq t ∧ EA.lh t = m ∧ ∀ i < m,
      znth t i = endpoint s i ∧ znth t i =
        EAPrefixEndpoints.step (arity s i) i (znth t (i-1)) (znth t) := by
  let c := EAPrefixEndpoints.construction (V := V) arity arity_locallyDelta0
  let v : Fin 1 → V := fun _ => s
  refine ⟨c.table v m, (c.table_seq m).1, (c.table_seq m).2, ?_⟩
  · intro i hi
    have hval : znth (c.table v m) i = endpoint s i := c.znth_table hi
    refine ⟨hval, ?_⟩
    rw [hval, endpoint, EAPrefixEndpoints.endpoint_recur]
    by_cases h0 : arity s i = 0
    · simp [EAPrefixEndpoints.step,h0]
    by_cases hz : i = 0
    · simp [EAPrefixEndpoints.step,h0,hz]
    rw [c.znth_table (v := v) ((pred_lt_self_of_pos (pos_iff_ne_zero.mpr hz)).trans hi)]
    change EAPrefixEndpoints.step (arity s i) i (endpoint s (i-1)) (endpoint s) =
      EAPrefixEndpoints.step (arity s i) i (endpoint s (i-1)) (znth (c.table v m))
    by_cases h1 : arity s i = 1
    · simp [EAPrefixEndpoints.step,h0,hz,h1]
    by_cases hB : arity s i = 2 ∧ 1 < endpoint s (i-1) ∧ endpoint s (i-1) ≤ i
    · have hr := right_lt (s := s) (pos_iff_ne_zero.mpr hz) hB.2.1
      have hread : znth (c.table v m) (endpoint s (i-1)-2) = endpoint s (endpoint s (i-1)-2) :=
        c.znth_table (hr.trans hi)
      simp [EAPrefixEndpoints.step,h0,hz,h1,hB,hread]
    · simp [EAPrefixEndpoints.step,h0,hz,h1,hB]

private theorem endpoint_unique (s m t : V)
    (ht : ∀ i < m, znth t i =
      EAPrefixEndpoints.step (arity s i) i (znth t (i-1)) (znth t)) :
    ∀ i < m, znth t i = endpoint s i := by
  obtain ⟨u, _, _, hu⟩ := canonical_endpoint_equations s m
  let P (n : V) := ∀ i < n, i < m → znth t i = znth u i
  have hP : LocallyDelta0Pred P := by
    let f := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    let g := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    have zt := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const t) f
    have zu := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const u) f
    exact (LocallyDelta0.ball_lt_function g
      ((LocallyDelta0.lt f (LocallyDelta0Function.const m)).imp
        (LocallyDelta0.eq zt zu))).of_iff (fun _ => Iff.rfl)
  have hh : ∀ n, P n := by
    apply LocallyDelta0Pred.succ_induction hP
    · intro i hi; simp at hi
    · intro n hn i hi him
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
      · exact hn i hlt him
      · rw [ht i him, (hu i him).2]
        by_cases h0 : arity s i = 0
        · simp [EAPrefixEndpoints.step,h0]
        by_cases hz : i = 0
        · simp [EAPrefixEndpoints.step,h0,hz]
        have hp : i-1 < i := pred_lt_self_of_pos (pos_iff_ne_zero.mpr hz)
        rw [hn _ hp (hp.trans him)]
        by_cases h1 : arity s i = 1
        · simp [EAPrefixEndpoints.step,h0,hz,h1]
        by_cases hb : arity s i = 2 ∧ 1 < znth u (i-1) ∧ znth u (i-1) ≤ i
        · have h₂ : (2:V) ≤ znth u (i-1) := by
            rw [← one_add_one_eq_two]
            exact lt_iff_succ_le.mp hb.2.1
          have hr : znth u (i-1)-2 < i :=
            (Arithmetic.tsub_lt_iff_left h₂).mpr (hb.2.2.trans_lt (lt_of_lt_of_le (lt_add_one i) (by simp)))
          simp [EAPrefixEndpoints.step,h0,hz,h1,hb,hn _ hr (hr.trans him)]
        · simp [EAPrefixEndpoints.step,h0,hz,h1,hb]
  exact fun i hi => (hh m i hi hi).trans (hu i hi).1

theorem endpointGraph_spec (v : Fin 3 → V) :
    (V ⊧/v endpointGraph) ↔ v 0 = endpoint (v 1) (v 2) := by
  have h : (V ⊧/v endpointGraph) ↔
      ∃ t, EA.Seq t ∧ EA.lh t = v 2+1 ∧
      v 0 = znth t (v 2) ∧ ∀ i < v 2+1,
        znth t i = EAPrefixEndpoints.step (arity (v 1) i) i
          (znth t (i-1)) (znth t) := by
    simp [endpointGraph, EA.seq_defined.iff,
      EA.lh_defined.iff, EA.znth_defined.iff, endpointStepGraph_spec, EA.znth_le, eq_comm]
  rw [h]
  constructor
  · rintro ⟨t,_,_,hval,ht⟩
    exact hval.trans (endpoint_unique _ _ t ht _ (lt_add_one _))
  · intro hval
    obtain ⟨t,hseq,hl,hh⟩ := canonical_endpoint_equations (v 1) (v 2+1)
    exact ⟨t, hseq, hl, hval.trans ((hh _ (lt_add_one _)).1.symm), fun i hi => (hh i hi).2⟩

def rightGraph : ArithmeticSemisentence 3 :=
  “z s i. ∃ d ≤ i, ∃ u ≤ d+1, !subDef d i 1 ∧ !endpointGraph u s d ∧ !subDef z u 2”

theorem rightGraph_spec (v : Fin 3 → V) :
    (V ⊧/v rightGraph) ↔ v 0 = right (v 1) (v 2) := by
  simp [rightGraph, endpointGraph_spec, sub_defined.iff, left,right,endpoint_le]

end TruthLib.EATypedPrefix
