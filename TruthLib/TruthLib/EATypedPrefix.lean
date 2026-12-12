import TruthLib.EAPrefixGrammar

/-! Typed recognition of the concrete intermediate token registry for the
paper's weak-arithmetic syntax. All row scans run over a model of EA. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding Classical

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def tag (s i : V) : V := π₁ (znth s i)
noncomputable def name (s i : V) : V := π₂ (znth s i)

theorem tag_locallyDelta0 : LocallyDelta0Function₂ (tag (V := V)) :=
  LocallyDelta0Function.pi₁.comp₁ LocallyDelta0Function.znth

theorem name_locallyDelta0 : LocallyDelta0Function₂ (name (V := V)) :=
  LocallyDelta0Function.pi₂.comp₁ LocallyDelta0Function.znth

/-- The finite token alphabet: 0/1/2/3/4/5 are 0, var, S, +, ×, =;
6/7/8/9/10 are ¬, ∧, ∨, ∃, ∀. Only var and binders carry a name.
Arity 3 is the invalid marker; absent tokens do not count as zero. -/
noncomputable def arity (s i : V) : V :=
  let t := tag s i
  if ¬ Seq s ∨ lh s ≤ i then 3 else
  if (t ≠ 1 ∧ t ≠ 9 ∧ t ≠ 10) ∧ name s i ≠ 0 then 3 else
  if t ≤ 1 then 0 else
  if t = 2 ∨ t = 6 ∨ t = 9 ∨ t = 10 then 1 else
  if t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 then 2 else 3

theorem arity_locallyDelta0 : LocallyDelta0Function₂ (arity (V := V)) := by
  let t := tag_locallyDelta0 (V := V)
  let n := name_locallyDelta0 (V := V)
  let c (v : V) := LocallyDelta0Function.const (k := 2) v
  let is (v : V) := LocallyDelta0.eq t (c v)
  have hd : LocallyDelta0 (fun u : Fin 2 → V => ¬Seq (u 0) ∨ lh (u 0) ≤ u 1) :=
    LocallyDelta0.of_definable (by definability)
  change LocallyDelta0Function (fun u : Fin 2 → V => arity (u 0) (u 1))
  simpa [arity,t,n,c,is] using
    LocallyDelta0Function.ite hd (c 3) <|
    LocallyDelta0Function.ite
      (((is 1).or ((is 9).or (is 10))).not.and ((LocallyDelta0.eq n (c 0)).not)) (c 3) <|
    LocallyDelta0Function.ite (LocallyDelta0.le t (c 1)) (c 0) <|
    LocallyDelta0Function.ite ((is 2).or ((is 6).or ((is 9).or (is 10)))) (c 1) <|
    LocallyDelta0Function.ite ((is 3).or ((is 4).or ((is 5).or ((is 7).or (is 8))))) (c 2) (c 3)

noncomputable def endpoint (s i : V) : V :=
  EAPrefixEndpoints.endpoint arity arity_locallyDelta0 s i

theorem endpoint_locallyDelta0 : LocallyDelta0Function₂ (endpoint (V := V)) := by
  have he := (EAPrefixEndpoints.construction (V := V) arity arity_locallyDelta0).result_locallyDelta0
  convert he.retraction (![1,0] : Fin 2 → Fin 2) using 3
  simp [endpoint,EAPrefixEndpoints.endpoint]

theorem endpoint_le (s i : V) : endpoint s i ≤ i+1 :=
  EAPrefixEndpoints.endpoint_le arity arity_locallyDelta0 s i

noncomputable def left (_s i : V) : V := i-1

noncomputable def right (s i : V) : V := endpoint s (left s i)-2

theorem left_locallyDelta0 : LocallyDelta0Function₂ (left (V := V)) :=
  LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.var 1) (LocallyDelta0Function.const 1)

theorem right_locallyDelta0 : LocallyDelta0Function₂ (right (V := V)) :=
  LocallyDelta0Function.sub.comp₂ (endpoint_locallyDelta0.comp₂ (.var 0) left_locallyDelta0) (.const 2)

theorem left_lt {s i : V} (hi : 0 < i) : left s i < i := pred_lt_self_of_pos hi

theorem right_lt {s i : V} (hi : 0 < i) (hu : 1 < endpoint s (left s i)) : right s i < i := by
  have hb : endpoint s (left s i) ≤ i := by
    simpa [left,sub_add_self_of_le (pos_iff_one_le.mp hi)] using endpoint_le s (left s i)
  have ht : (2 : V) ≤ endpoint s (left s i) := by
    rw [← one_add_one_eq_two]
    exact lt_iff_succ_le.mp hu
  exact (Arithmetic.tsub_lt_iff_left ht).mpr (hb.trans_lt (by simp))

/-- Sort code: 0 rejects a malformed row, 1 is a term, 2 is a formula. -/
noncomputable def sortStep (t a i u l r : V) : V :=
  if a = 0 then 1 else
  if i = 0 then 0 else
  if a = 1 then
    if t = 2 then (if l = 1 then 1 else 0) else (if l = 2 then 2 else 0)
  else
    if a = 2 ∧ 1 < u then
      if t = 3 ∨ t = 4 ∨ t = 5 then
        if l = 1 ∧ r = 1 then (if t = 5 then 2 else 1) else 0
      else if l = 2 ∧ r = 2 then 2 else 0
    else 0

theorem sortStep_le (t a i u l r : V) : sortStep t a i u l r ≤ 2 := by
  unfold sortStep
  split <;> try simp
  split <;> try simp
  split
  · split <;> split <;> simp
  · split <;> try simp
    split
    · split <;> try simp
      split <;> simp
    · split <;> simp

noncomputable def sortConstruction : CourseOfValues.Construction V 1 where
  val p i T := sortStep (tag (p 0) i) (arity (p 0) i) i (endpoint (p 0) (left (p 0) i))
    (znth T (left (p 0) i)) (znth T (right (p 0) i))
  val_locallyDelta0 := by
    let p (i : Fin 3) := LocallyDelta0Function.var (V := V) i
    let c (v : V) := LocallyDelta0Function.const (k := 3) v
    let t := tag_locallyDelta0.comp₂ (p 2) (p 1)
    let a := arity_locallyDelta0.comp₂ (p 2) (p 1)
    let u := endpoint_locallyDelta0.comp₂ (p 2) (left_locallyDelta0.comp₂ (p 2) (p 1))
    let l := LocallyDelta0Function.znth.comp₂ (p 0) (left_locallyDelta0.comp₂ (p 2) (p 1))
    let r := LocallyDelta0Function.znth.comp₂ (p 0) (right_locallyDelta0.comp₂ (p 2) (p 1))
    let te (v : V) := LocallyDelta0.eq t (c v)
    let ae (v : V) := LocallyDelta0.eq a (c v)
    let leq (v : V) := LocallyDelta0.eq l (c v)
    let req (v : V) := LocallyDelta0.eq r (c v)
    simpa [sortStep,t,a,u,l,r,te,ae,leq,req,p,c] using
      LocallyDelta0Function.ite (ae 0) (c 1) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq (p 1) (c 0)) (c 0) <|
      LocallyDelta0Function.ite (ae 1)
        (LocallyDelta0Function.ite (te 2) (LocallyDelta0Function.ite (leq 1) (c 1) (c 0))
          (LocallyDelta0Function.ite (leq 2) (c 2) (c 0))) <|
      LocallyDelta0Function.ite ((ae 2).and (LocallyDelta0.lt (c 1) u))
        (LocallyDelta0Function.ite ((te 3).or ((te 4).or (te 5)))
          (LocallyDelta0Function.ite ((leq 1).and (req 1))
            (LocallyDelta0Function.ite (te 5) (c 2) (c 1)) (c 0))
          (LocallyDelta0Function.ite ((leq 2).and (req 2)) (c 2) (c 0))) (c 0)
  bound _ _ := 2
  bound_monotone := by intro v m n hm; exact le_rfl
  bound_locallyDelta0 := LocallyDelta0Function.const 2

noncomputable def sort (s i : V) : V := sortConstruction.result (fun _ => s) i

theorem sort_locallyDelta0 : LocallyDelta0Function₂ (sort (V := V)) := by
  have he := (sortConstruction (V := V)).result_locallyDelta0
  convert he.retraction (![1,0] : Fin 2 → Fin 2) using 3
  simp [sort]

theorem sort_le (s i : V) : sort s i ≤ 2 :=
  (sortConstruction (V := V)).result_le_bound (v := fun _ => s) i

theorem sort_step (s i : V) :
    let c : CourseOfValues.Construction V 1 := sortConstruction
    sort s i = sortStep (tag s i) (arity s i) i (endpoint s (left s i))
      (znth (c.table (fun _ => s) i) (left s i))
      (znth (c.table (fun _ => s) i) (right s i)) := by
  exact (sortConstruction (V := V)).result_eq_val (v := fun _ => s) (n := i) (sortStep_le _ _ _ _ _ _)

theorem sort_table (s m : V) :
    ∃ T : V, Seq T ∧ lh T = m ∧ ∀ i < m, znth T i = sort s i := by
  let c : CourseOfValues.Construction V 1 := sortConstruction
  exact ⟨c.table (fun _ => s) m, (c.table_seq m).1, (c.table_seq m).2,
    fun _ hi => c.znth_table hi⟩

theorem sort_recur (s i : V) :
    sort s i = sortStep (tag s i) (arity s i) i (endpoint s (left s i))
      (sort s (left s i)) (sort s (right s i)) := by
  rw [sort_step]
  by_cases ha : arity s i = 0
  · simp [sortStep,ha]
  by_cases hz : i = 0
  · simp [sortStep,hz]
  have h0 : 0 < i := pos_iff_ne_zero.mpr hz
  rw [(sortConstruction (V := V)).znth_table (v := fun _ => s) (left_lt (s := s) h0)]
  by_cases h1 : arity s i = 1
  · unfold sortStep
    rw [ite_eq_right ha,ite_eq_right hz,ite_eq_left h1,ite_eq_right ha,ite_eq_right hz,ite_eq_left h1]
    rfl
  by_cases h2 : arity s i = 2 ∧ 1 < endpoint s (left s i)
  · rw [(sortConstruction (V := V)).znth_table (v := fun _ => s) (right_lt h0 h2.2)]
    rfl
  · simp [sortStep,ha,hz,h1,h2]

theorem sort_leaf {s i : V} (h : arity s i = 0) : sort s i = 1 := by
  rw [sort_recur]
  simp [sortStep,h]

theorem sort_invalid {s i : V} (h : arity s i = 3) : sort s i = 0 := by
  rw [sort_recur]
  by_cases hi : i = 0
  · subst i; simp [sortStep,h]
  · simp [sortStep,h,hi]

theorem sort_succ_term {s i : V} (hi : 0 < i) (ha : arity s i = 1) (ht : tag s i = 2) :
    sort s i = 1 ↔ sort s (left s i) = 1 := by
  rw [sort_recur]
  simp only [sortStep,ha,hi.ne',ht,ite_false,ite_true]
  split <;> simp_all

theorem sort_unary_formula {s i : V} (hi : 0 < i) (ha : arity s i = 1) (ht : tag s i ≠ 2) :
    sort s i = 2 ↔ sort s (left s i) = 2 := by
  rw [sort_recur]
  simp only [sortStep,ha,hi.ne',ht,ite_false,ite_true]
  split <;> simp_all

theorem sort_equation {s i : V} (hi : 0 < i) (ha : arity s i = 2) (ht : tag s i = 5)
    (hu : 1 < endpoint s (left s i)) :
    sort s i = 2 ↔ sort s (left s i) = 1 ∧ sort s (right s i) = 1 := by
  rw [sort_recur]
  simp [sortStep,ha,hi.ne',ht,hu]

theorem sort_binary_term {s i : V} (hi : 0 < i) (ha : arity s i = 2)
    (ht : tag s i = 3 ∨ tag s i = 4) (hu : 1 < endpoint s (left s i)) :
    sort s i = 1 ↔ sort s (left s i) = 1 ∧ sort s (right s i) = 1 := by
  rw [sort_recur]
  rcases ht with ht | ht <;> simp [sortStep,ha,hi.ne',ht,hu]

theorem sort_binary_formula {s i : V} (hi : 0 < i) (ha : arity s i = 2)
    (ht : tag s i = 7 ∨ tag s i = 8) (hu : 1 < endpoint s (left s i)) :
    sort s i = 2 ↔ sort s (left s i) = 2 ∧ sort s (right s i) = 2 := by
  rw [sort_recur]
  rcases ht with ht | ht <;> simp [sortStep,ha,hi.ne',ht,hu]

theorem sort_branch {s i : V} (h : sort s i ≠ 0) :
    arity s i = 0 ∨
      (0 < i ∧ arity s i = 1 ∧ sort s (left s i) ≠ 0) ∨
      (0 < i ∧ arity s i = 2 ∧ 1 < endpoint s (left s i) ∧
        sort s (left s i) ≠ 0 ∧ sort s (right s i) ≠ 0) := by
  classical
  rw [sort_recur] at h
  unfold sortStep at h
  by_cases ha : arity s i = 0
  · exact .inl ha
  by_cases hz : i = 0
  · subst i; simp [ha] at h
  have hi := pos_iff_ne_zero.mpr hz
  by_cases ha1 : arity s i = 1
  · right; left
    refine ⟨hi,ha1,?_⟩
    intro h0
    by_cases ht : tag s i = 2 <;> simp [hz,ha1,ht,h0] at h
  · right; right
    have hk : arity s i = 2 ∧ 1 < endpoint s (left s i) := by
      by_contra hbad
      simp [ha,hz,ha1,hbad] at h
    refine ⟨hi,hk.1,hk.2,?_,?_⟩
    · intro h0
      by_cases ht : tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5 <;>
        simp [hz,hk.1,hk.2,ht,h0] at h
    · intro h0
      by_cases ht : tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5 <;>
        simp [hz,hk.1,hk.2,ht,h0] at h

/-- Every accepted subexpression has a genuine positive endpoint. -/
theorem endpoint_pos_of_sort (s : V) : ∀ i, sort s i ≠ 0 → 0 < endpoint s i := by
  have hp : LocallyDelta0Pred fun i : V => sort s i ≠ 0 → 0 < endpoint s i :=
    ((LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) (.var 0)) (.const 0)).not).imp
      (LocallyDelta0.lt (.const 0) (endpoint_locallyDelta0.comp₂ (.const s) (.var 0)))
  apply LocallyDelta0Pred.order_induction hp
  intro i ih hv
  rcases sort_branch hv with h | h | h
  · rw [show endpoint s i = i+1 from EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h]
    simp
  · obtain ⟨hi,ha,hs⟩ := h
    rw [show endpoint s i = endpoint s (left s i) from
      EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi]
    exact ih _ (left_lt hi) hs
  · obtain ⟨hi,ha,hu,_,hs⟩ := h
    rw [show endpoint s i = endpoint s (right s i) from
      EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hu]
    exact ih _ (right_lt hi hu) hs

/-- Exact sort test for the root of the supplied token registry. -/
def TermTokenTree (s : V) : Prop :=
  Seq s ∧ 0 < lh s ∧ endpoint s (lh s-1) = 1 ∧ sort s (lh s-1) = 1

def FormulaTokenTree (s : V) : Prop :=
  Seq s ∧ 0 < lh s ∧ endpoint s (lh s-1) = 1 ∧ sort s (lh s-1) = 2

end TruthLib.EATypedPrefix
