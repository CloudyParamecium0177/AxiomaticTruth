import TruthLib.EAFreeSlots
import TruthLib.EAFieldLexer
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.HFS.CourseOfValues

/-! Canonical sorted ranks of a finite variable domain in an EA model.
The bound is the input position, so counting does not require PA recursion. -/
namespace TruthLib.EACanonicalRank
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding
open scoped Classical
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private noncomputable def countStep (mask n prev : V) : V :=
  if n=0 then 0 else
    if n-1 ∈ mask then prev+1 else prev

private noncomputable def construction : CourseOfValues.Construction V 1 where
  val v n t := countStep (v 0) n (EA.znth t (n-1))
  val_locallyDelta0 := by
    let p (i : Fin 3) := LocallyDelta0Function.var (V := V) i
    let prev := LocallyDelta0Function.sub.comp₂ (p 1) (LocallyDelta0Function.const 1)
    let vread := LocallyDelta0Function.znth.comp₂ (p 0) prev
    exact LocallyDelta0Function.ite (LocallyDelta0.eq (p 1) (LocallyDelta0Function.const 0))
      (LocallyDelta0Function.const 0)
      (LocallyDelta0Function.ite (LocallyDelta0.mem prev (p 2))
        (LocallyDelta0Function.add_one vread) vread)
  bound _ n := n
  bound_monotone := by intro v m n h; exact h
  bound_locallyDelta0 := LocallyDelta0Function.var 0

/-- Count indices of the mask strictly below the given name.
This is the position of an occupied name in the increasing list. -/
noncomputable def rankBefore (mask n : V) : V :=
  construction.result (fun _ => mask) n

theorem rankBefore_local : LocallyDelta0Function₂ (rankBefore (V := V)) := by
  change LocallyDelta0Function
    (fun v : Fin 2 → V => (construction (V := V)).result (fun _ => v 0) (v 1))
  simpa using (construction (V := V)).result_locallyDelta0.retraction
    (fun i : Fin 2 => ![1,0] i)

theorem rankBefore_le (mask n : V) : rankBefore mask n ≤ n :=
  construction.result_le_bound n

@[simp] theorem rankBefore_zero (mask : V) : rankBefore mask 0 = 0 := by
  unfold rankBefore
  rw [construction.result_eq_val (v := (fun _ => mask)) (by simp [construction,countStep])]
  simp [construction,countStep]

theorem rankBefore_succ (mask n : V) :
    rankBefore mask (n+1) = if n ∈ mask then rankBefore mask n+1 else rankBefore mask n := by
  let c := construction (V := V)
  have ht : EA.znth (c.table (fun _ => mask) (n+1)) n = rankBefore mask n :=
    c.znth_table (lt_add_one n)
  have hn : n+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one n)).ne.symm
  have hc : c.val (fun _ => mask) (n+1) (c.table (fun _ => mask) (n+1)) =
      (if n ∈ mask then rankBefore mask n+1 else rankBefore mask n) := by
    change countStep mask (n+1) (EA.znth (c.table (fun _ => mask) (n+1)) ((n+1)-1)) = _
    simp [countStep,hn,ht]
  change c.result (fun _ => mask) (n+1) = _
  rw [c.result_eq_val (v := (fun _ => mask)) (n := n+1) (by
    rw [hc]
    change (if n ∈ mask then rankBefore mask n+1 else rankBefore mask n) ≤ n+1
    split
    · simpa [add_comm] using add_le_add_right (rankBefore_le mask n) (1:V)
    · exact (rankBefore_le _ _).trans le_self_add),hc]

theorem rankBefore_mono (mask : V) : Monotone (rankBefore mask) := by
  intro lo hi h
  have P : LocallyDelta0Pred (fun k : V => lo ≤ k → rankBefore mask lo ≤ rankBefore mask k) := by
    let k := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let f := LocallyDelta0Function.const (k := 1) lo
    let c := LocallyDelta0Function.const (k := 1) mask
    exact (LocallyDelta0.le f k).imp (LocallyDelta0.le (rankBefore_local.comp₂ c f)
      (rankBefore_local.comp₂ c k))
  have hb : lo ≤ (0:V) → rankBefore mask lo ≤ rankBefore mask 0 := by
    intro hzero
    have : lo = 0 := le_antisymm hzero zero_le
    simp [this]
  have hs (k : V) (ih : lo ≤ k → rankBefore mask lo ≤ rankBefore mask k) :
      lo ≤ k+1 → rankBefore mask lo ≤ rankBefore mask (k+1) := by
    intro hk
    by_cases h' : lo ≤ k
    · have more : rankBefore mask k ≤ rankBefore mask (k+1) := by
        rw [rankBefore_succ]; split <;> simp
      exact (ih h').trans more
    · have eq : lo = k+1 := le_antisymm hk (lt_iff_succ_le.mp (lt_of_not_ge h'))
      rw [eq]
  exact LocallyDelta0Pred.succ_induction P hb hs hi h

/-- Two occupied names in increasing order get different increasing
positions, even at nonstandard names or nonstandard rank. -/
theorem rankBefore_strict_on_domain {mask x y : V} (hx : x ∈ mask) (hxy : x < y) :
    rankBefore mask x < rankBefore mask y := by
  have hx' : rankBefore mask (x+1) = rankBefore mask x+1 := by
    rw [rankBefore_succ,ite_eq_left hx]
  exact (by rw [hx']; exact lt_add_one _ : rankBefore mask x < rankBefore mask (x+1)).trans_le
    (rankBefore_mono mask (lt_iff_succ_le.mp hxy))

theorem rankBefore_surj (mask : V) :
    ∀ limit j : V, j < rankBefore mask limit →
      ∃ i < limit, i ∈ mask ∧ rankBefore mask i = j := by
  have P : LocallyDelta0Pred (fun k : V =>
      ∀ j < rankBefore mask k, ∃ i < k, i ∈ mask ∧ rankBefore mask i = j) := by
    let f {k : ℕ} (i : Fin k) := LocallyDelta0Function.var (V := V) i
    let b {k : ℕ} := LocallyDelta0Function.const (k := k) mask
    exact LocallyDelta0.ball_lt_function (rankBefore_local.comp₂ b (f 0))
      (LocallyDelta0.bexs_lt_function (f 1)
        ((LocallyDelta0.mem (f 0) b).and
          (LocallyDelta0.eq (rankBefore_local.comp₂ b (f 0)) (f 1))))
  apply LocallyDelta0Pred.succ_induction P
  · simp
  · intro k ih j hj
    rw [rankBefore_succ] at hj
    by_cases h : k ∈ mask
    · rw [ite_eq_left h] at hj
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hp | hp
      · obtain ⟨i,hi,hm,he⟩ := ih _ hp
        exact ⟨i,hi.trans (lt_add_one _),hm,he⟩
      · exact ⟨k,lt_add_one _,h,hp.symm⟩
    · rw [ite_eq_right h] at hj
      obtain ⟨i,hi,hm,he⟩ := ih _ hj
      exact ⟨i,hi.trans (lt_add_one _),hm,he⟩

open EATypedPrefix in
theorem freeSlot_le {s i x : V} (hx : FreeSlot s i x) : x ≤ s := by
  obtain ⟨j,_,_,_,hn,_⟩ := hx
  rw [←hn]
  exact (pi₂_le_self _).trans (EA.znth_le _ _)

open EATypedPrefix in
/-- Free names of the actual typed token tree have a single bounded
bitset code, even when its domain is internally nonstandard. -/
theorem actual_free_domain (s i : V) :
    ∃! mask : V, mask < Exp.exp (s+1) ∧ ∀ x, x ∈ mask ↔ FreeSlot s i x := by
  have hd : LocallyDelta0Pred (FreeSlot s i) :=
    freeSlot_comp (LocallyDelta0Function.const s) (LocallyDelta0Function.const i)
      (LocallyDelta0Function.var 0)
  obtain ⟨d,hdlt,hdiff⟩ := hd.finset_comprehension (s+1)
  have hfull (x : V) : x ∈ d ↔ FreeSlot s i x := by
    by_cases h : x < s+1
    · exact hdiff x h
    · exact iff_of_false (fun hm => h ((EA.lt_exp_iff.mp hdlt) x hm))
        (fun hf => h (lt_succ_iff_le.mpr (freeSlot_le hf)))
  refine ⟨d,⟨hdlt,hfull⟩,?_⟩
  intro e he
  apply EA.mem_ext
  exact fun x => (he.2 x).trans (hfull x).symm

theorem rank_lt_of_mem {mask i n : V} (hi : i < n) (hm : i ∈ mask) :
    rankBefore mask i < rankBefore mask n :=
  rankBefore_strict_on_domain hm hi

theorem rank_inj_of_mem {mask i j : V} (hi : i ∈ mask) (hj : j ∈ mask)
    (h : rankBefore mask i = rankBefore mask j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((rankBefore_strict_on_domain hi hlt).ne h)
  · exact heq
  · exact False.elim ((rankBefore_strict_on_domain hj hgt).ne h.symm)

/-- The assignments in the manuscript really are canonical lists. For a
given named dense assignment, one internal list has its values in increasing
order on the chosen free-variable domain; no entries for other names occur. -/
theorem restrict_assignment (mask limit dense : V) :
    ∃! a : V, EA.Seq a ∧ EA.lh a = rankBefore mask limit ∧
      ∀ i < limit, i ∈ mask → EA.znth a (rankBefore mask i) = EA.znth dense i := by
  let P (y : V) := ∃ i < limit, i ∈ mask ∧
    y = ⟪rankBefore mask i,EA.znth dense i⟫
  have hp : LocallyDelta0Pred P := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    let y := LocallyDelta0Function.var (V := V) (1 : Fin 2)
    let m := LocallyDelta0Function.const (k := 2) mask
    let d := LocallyDelta0Function.const (k := 2) dense
    exact LocallyDelta0.bexs_lt_function (LocallyDelta0Function.const limit)
      ((LocallyDelta0.mem i m).and (LocallyDelta0.eq y
        (LocallyDelta0Function.pairing.comp₂ (rankBefore_local.comp₂ m i)
          (LocallyDelta0Function.znth.comp₂ d i))))
  let bound := ⟪limit,dense⟫+1
  have proofBound {y : V} (h : P y) : y < bound := by
    obtain ⟨i,hi,_,rfl⟩ := h
    exact lt_succ_iff_le.mpr (pair_le_pair ((rankBefore_le _ _).trans hi.le) (EA.znth_le _ _))
  obtain ⟨a,ha,read⟩ := hp.finset_comprehension bound
  have allRead (y : V) : y ∈ a ↔ P y := by
    by_cases hy : y < bound
    · exact read y hy
    · exact iff_of_false (fun hm => hy ((EA.lt_exp_iff.mp ha) y hm))
        (fun h => hy (proofBound h))
  have comesFrom {j y : V} (h : ⟪j,y⟫ ∈ a) :
      ∃ i < limit, i ∈ mask ∧ j = rankBefore mask i ∧ y = EA.znth dense i := by
    obtain ⟨i,hi,hm,he⟩ := (allRead _).mp h
    exact ⟨i,hi,hm,(pair_ext_iff.mp he).1,(pair_ext_iff.mp he).2⟩
  have put (i : V) (hi : i < limit) (hm : i ∈ mask) :
      ⟪rankBefore mask i,EA.znth dense i⟫ ∈ a :=
    (allRead _).mpr ⟨i,hi,hm,rfl⟩
  have hmap : EA.IsMapping a := by
    intro j hj
    obtain ⟨y,hy⟩ := EA.mem_domain_iff.mp hj
    refine ⟨y,hy,?_⟩
    intro z hz
    obtain ⟨i,_,him,hji,he⟩ := comesFrom hy
    obtain ⟨k,_,hkm,hjk,hf⟩ := comesFrom hz
    have h := rank_inj_of_mem him hkm (hji.symm.trans hjk)
    rw [he,hf,h]
  have hdom : EA.domain a = EA.under (rankBefore mask limit) := by
    apply EA.mem_ext
    intro j
    rw [EA.mem_under_iff,EA.mem_domain_iff]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi,hm,rfl,_⟩ := comesFrom hy
      exact rank_lt_of_mem hi hm
    · intro hj
      obtain ⟨i,hi,hm,he⟩ := rankBefore_surj mask limit j hj
      exact ⟨_,he ▸ put i hi hm⟩
  have hseq : EA.Seq a := ⟨hmap,_,hdom⟩
  have hlen := hseq.lh_eq_of hdom
  have hval (i : V) (hi : i < limit) (hm : i ∈ mask) :
      EA.znth a (rankBefore mask i) = EA.znth dense i :=
    hseq.znth_eq_of_mem (put i hi hm)
  refine ⟨a,⟨hseq,hlen,hval⟩,?_⟩
  intro a' ha'
  apply EAFieldLexer.seq_eq_of_entries ha'.1 hseq (ha'.2.1.trans hlen.symm)
  intro j hj
  rw [ha'.2.1] at hj
  obtain ⟨i,hi,hm,he⟩ := rankBefore_surj mask limit j hj
  exact he ▸ ((ha'.2.2 i hi hm).trans (hval i hi hm).symm)

private noncomputable def inflateStep (mask a i : V) : V :=
  if i ∈ mask then EA.znth a (rankBefore mask i) else 0

private theorem inflateStep_le (mask a i : V) : inflateStep mask a i ≤ a := by
  unfold inflateStep
  split
  · exact EA.znth_le _ _
  · exact zero_le

private noncomputable def inflateConstruction : CourseOfValues.Construction V 2 where
  val v i _ := inflateStep (v 0) (v 1) i
  val_locallyDelta0 := by
    let v (i : Fin 4) := LocallyDelta0Function.var (V := V) i
    exact LocallyDelta0Function.ite (LocallyDelta0.mem (v 1) (v 2))
      (LocallyDelta0Function.znth.comp₂ (v 3) (rankBefore_local.comp₂ (v 2) (v 1)))
      (LocallyDelta0Function.const 0)
  bound v _ := v 1
  bound_monotone := by intros; exact le_rfl
  bound_locallyDelta0 := LocallyDelta0Function.var 2

/-- Restore an environment indexed by name from a legal canonical list.
Names outside the supplied domain default to zero. -/
noncomputable def inflate (mask limit a : V) : V :=
  inflateConstruction.table ![mask,a] limit

theorem inflate_seq (mask limit a : V) :
    EA.Seq (inflate mask limit a) ∧ EA.lh (inflate mask limit a) = limit :=
  inflateConstruction.table_seq limit

theorem inflate_lookup {mask limit a i : V} (hi : i < limit) :
    EA.znth (inflate mask limit a) i =
      if i ∈ mask then EA.znth a (rankBefore mask i) else 0 := by
  change EA.znth (inflateConstruction.table ![mask,a] limit) i = _
  rw [inflateConstruction.znth_table hi,
    inflateConstruction.result_eq_val (v := ![mask,a]) (inflateStep_le mask a i)]
  rfl

/-- Restriction of the inflated environment returns the actual canonical
list, not just an equivalent external assignment. -/
theorem restrict_inflate {mask limit a b : V} (ha : EA.Seq a) (hlen : EA.lh a = rankBefore mask limit)
    (hb : EA.Seq b) (hbl : EA.lh b = rankBefore mask limit)
    (hre : ∀ i < limit, i ∈ mask →
      EA.znth b (rankBefore mask i) = EA.znth (inflate mask limit a) i) :
    b = a := by
  apply EAFieldLexer.seq_eq_of_entries hb ha (hbl.trans hlen.symm)
  intro j hj
  rw [hbl] at hj
  obtain ⟨i,hi,hiM,he⟩ := rankBefore_surj mask limit j hj
  have eq := hre i hi hiM
  rw [inflate_lookup hi,ite_eq_left hiM,he] at eq
  exact eq

end TruthLib.EACanonicalRank
