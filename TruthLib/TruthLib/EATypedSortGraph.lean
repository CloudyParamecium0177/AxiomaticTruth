import TruthLib.EATypedEndpointGraph

/-! Uniform arithmetic recognition on the concrete internal typed prefix registry. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open scoped Classical

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private def select (p q r : ArithmeticSemisentence n) : ArithmeticSemisentence n :=
  (∼p ⋎ q) ⋏ (p ⋎ r)

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
private theorem select_spec (p q r : ArithmeticSemisentence n) (v : Fin n → V) :
    (V ⊧/v (select p q r)) ↔ (if (V ⊧/v p) then (V ⊧/v q) else (V ⊧/v r)) := by
  by_cases h : V ⊧/v p <;> simp [select,h]

def sortChoice : ArithmeticSemisentence 7 :=
  select “y t a i u l r. a = 0” “y t a i u l r. y = 1” <|
  select “y t a i u l r. i = 0” “y t a i u l r. y = 0” <|
  select “y t a i u l r. a = 1”
    (select “y t a i u l r. t = 2”
      (select “y t a i u l r. l = 1” “y t a i u l r. y = 1” “y t a i u l r. y = 0”)
      (select “y t a i u l r. l = 2” “y t a i u l r. y = 2” “y t a i u l r. y = 0”)) <|
  select “y t a i u l r. a = 2 ∧ 1 < u”
    (select “y t a i u l r. t = 3 ∨ t = 4 ∨ t = 5”
      (select “y t a i u l r. l = 1 ∧ r = 1”
        (select “y t a i u l r. t = 5” “y t a i u l r. y = 2” “y t a i u l r. y = 1”)
        “y t a i u l r. y = 0”)
      (select “y t a i u l r. l = 2 ∧ r = 2” “y t a i u l r. y = 2” “y t a i u l r. y = 0”))
    “y t a i u l r. y = 0”

theorem sortChoice_spec (v : Fin 7 → V) :
    (V ⊧/v sortChoice) ↔ v 0 = sortStep (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  simp [sortChoice, select_spec, sortStep, numeral_eq_natCast]
  split_ifs <;> rfl

def sortGraphStep : ArithmeticSemisentence 4 :=
  “y s i T. ∃ t, ∃ a, ∃ l, ∃ r, ∃ u, ∃ x, ∃ z,
    !tagGraph t s i ∧ !arityGraph a s i ∧ !leftGraph l s i ∧ !rightGraph r s i ∧
    !endpointGraph u s l ∧ !znthDef x T l ∧ !znthDef z T r ∧ !sortChoice y t a i u x z”

theorem sortGraphStep_spec (v : Fin 4 → V) :
    (V ⊧/v sortGraphStep) ↔
    v 0 = sortStep (tag (v 1) (v 2)) (arity (v 1) (v 2)) (v 2)
      (endpoint (v 1) (left (v 1) (v 2))) (znth (v 3) (left (v 1) (v 2)))
      (znth (v 3) (right (v 1) (v 2))) := by
  simp [sortGraphStep, tagGraph_spec, arityGraph_spec, leftGraph_spec,
    rightGraph_spec, endpointGraph_spec, EA.znth_defined.iff, sortChoice_spec]

private theorem sortStep_agree (s i : V) (t u : V → V)
    (h : ∀ j < i, t j = u j) :
    sortStep (tag s i) (arity s i) i (endpoint s (left s i)) (t (left s i)) (t (right s i)) =
    sortStep (tag s i) (arity s i) i (endpoint s (left s i)) (u (left s i)) (u (right s i)) := by
  by_cases h0 : arity s i = 0
  · simp [sortStep,h0]
  by_cases hz : i = 0
  · simp [sortStep,hz]
  rw [h _ (left_lt (s := s) (pos_iff_ne_zero.mpr hz))]
  by_cases h1 : arity s i = 1
  · simp [sortStep,hz,h1]
  by_cases hb : arity s i = 2 ∧ 1 < endpoint s (left s i)
  · rw [h _ (right_lt (pos_iff_ne_zero.mpr hz) hb.2)]
  · simp [sortStep,h0,hz,h1,hb]

private theorem canonicalSort (s m : V) : ∃ t, EA.Seq t ∧ EA.lh t = m ∧ ∀ i < m,
    znth t i = sort s i ∧
    znth t i = sortStep (tag s i) (arity s i) i (endpoint s (left s i))
      (znth t (left s i)) (znth t (right s i)) := by
  obtain ⟨t,hs,hl,ht⟩ := sort_table s m
  refine ⟨t,hs,hl,fun i hi => ⟨ht i hi,?_⟩⟩
  exact (ht i hi).trans ((sort_recur s i).trans ((sortStep_agree s i
    (znth t) (sort s) (fun j hj => ht j (hj.trans hi))).symm))

private theorem sortTableUnique (s m t : V)
    (ht : ∀ i < m, znth t i = sortStep (tag s i) (arity s i) i (endpoint s (left s i))
      (znth t (left s i)) (znth t (right s i))) :
    ∀ i < m, znth t i = sort s i := by
  obtain ⟨u, _, _, hu⟩ := canonicalSort s m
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
        exact sortStep_agree s i _ _ (fun j hj => hn j hj (hj.trans him))
  exact fun i hi => (hh m i hi hi).trans (hu i hi).1

def sortGraph : ArithmeticSemisentence 3 :=
  “y s i. ∃ T, !seqDef T ∧ !lhDef (i+1) T ∧ !znthDef y T i ∧
    ∀ j < i+1, ∃ z, !znthDef z T j ∧ !sortGraphStep z s j T”

theorem sortGraph_spec (v : Fin 3 → V) :
    (V ⊧/v sortGraph) ↔ v 0 = sort (v 1) (v 2) := by
  have h : (V ⊧/v sortGraph) ↔ ∃ t, EA.Seq t ∧ EA.lh t = v 2+1 ∧ v 0 = znth t (v 2) ∧
     ∀ j < v 2+1, znth t j = sortStep (tag (v 1) j) (arity (v 1) j) j
       (endpoint (v 1) (left (v 1) j)) (znth t (left (v 1) j)) (znth t (right (v 1) j)) := by
    simp [sortGraph, EA.seq_defined.iff, EA.lh_defined.iff, EA.znth_defined.iff,
      sortGraphStep_spec, eq_comm]
  rw [h]
  constructor
  · rintro ⟨t,_,_,hz,ht⟩
    exact hz.trans (sortTableUnique _ _ t ht _ (lt_add_one _))
  · intro hz
    obtain ⟨t,hs,hl,ht⟩ := canonicalSort (v 1) (v 2+1)
    exact ⟨t,hs,hl,hz.trans (ht _ (lt_add_one _)).1.symm,fun j hj => (ht j hj).2⟩

end TruthLib.EATypedPrefix
