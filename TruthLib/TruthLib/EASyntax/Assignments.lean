import TruthLib.EASyntax.Words
import TruthLib.EAPaperInstanceGraphAssignments

/-! Restriction to free slots, canonical assignment codes, and dense update.
Everything here is about arithmetic sequences, before a satisfaction predicate. -/

namespace TruthLib.EACanonicalDenseRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EACanonicalRank
open TruthLib.EAPaperInstanceGraphClosing TruthLib.EAPaperInstanceGraphAssignments
open TruthLib.EAFixedGraphDisquotation

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def root (s : V) : V := lh (rawTokens s)-1
noncomputable def rawMask (s : V) : V := maskOf (rawTokens s) (root s)
noncomputable def rawLimit (s : V) : V := rawTokens s+1

noncomputable def assign (s e : V) : V :=
  Classical.choose (restrict_assignment (rawMask s) (rawLimit s) e).exists

theorem assign_spec (s e : V) :
    Canonical (rawMask s) (rawLimit s) (assign s e) ∧
      ∀ x < rawLimit s, x ∈ rawMask s →
        znth (assign s e) (rankBefore (rawMask s) x) = znth e x := by
  obtain ⟨h1,h2,h3⟩ := Classical.choose_spec
    (restrict_assignment (rawMask s) (rawLimit s) e).exists
  exact ⟨⟨h1,h2⟩,h3⟩

theorem rawMask_bound {s x : V} (h : x ∈ rawMask s) : x < rawLimit s :=
  lt_succ_iff_le.mpr (freeSlot_le ((maskOf_iff ..).mp h))

theorem assign_legal {s e : V} (hs : FormulaWord s) : Legal s (assign s e) (root s) := by
  obtain ⟨n,hn⟩ := hs
  have hQ := (assign_spec s e).1
  have ht : rawTokens s = tokenize s (log s) n := rawTokens_of_complete hn.1
  have hr : root s = n-1 := by rw [root,ht,(tokenize_table _ _ _).2]
  refine ⟨?_,?_,?_,hQ.1,hQ.2⟩
  · rw [hr,ht,(tokenize_table _ _ _).2,sub_add_self_of_le (pos_iff_one_le.mp hn.2.1)]
  · rw [ht,hr]; exact hn.2.2.2
  · rw [ht,hr]; exact hn.2.2.1

theorem assign_congr {s e f : V}
    (h : ∀ x, x ∈ rawMask s → znth e x = znth f x) :
    assign s e = assign s f := by
  apply (restrict_assignment (rawMask s) (rawLimit s) f).unique
  · exact ⟨(assign_spec s e).1.1,(assign_spec s e).1.2,fun x hx hm =>
      ((assign_spec s e).2 x hx hm).trans (h _ hm)⟩
  · exact ⟨(assign_spec s f).1.1,(assign_spec s f).1.2,(assign_spec s f).2⟩

noncomputable def inflateRaw (s a : V) : V := inflate (rawMask s) (rawLimit s) a

theorem inflateRaw_read {s a x : V} (h : x ∈ rawMask s) :
    znth (inflateRaw s a) x = znth a (rankBefore (rawMask s) x) := by
  rw [inflateRaw,inflate_lookup (rawMask_bound h),ite_eq_left h]

theorem assign_inflate {s a : V} (hc : Canonical (rawMask s) (rawLimit s) a) :
    assign s (inflateRaw s a) = a := by
  apply restrict_inflate hc.1 hc.2 (assign_spec ..).1.1 (assign_spec ..).1.2
  exact (assign_spec ..).2

/-- Restriction to a child whose free domain is contained in the parent
loses exactly the omitted entries, not the values in retained slots. -/
theorem assign_child {p q e : V} (h : ∀ x ∈ rawMask q, x ∈ rawMask p) :
    assign q (inflateRaw p (assign p e)) = assign q e := by
  apply assign_congr
  intro x hx
  rw [inflateRaw_read (h x hx)]
  exact (assign_spec p e).2 x (rawMask_bound (h x hx)) (h x hx)

/-- At a binder, the removed name need not occur in the child at all:
the code restriction after update is still literally correct. -/
theorem assign_binder {p q e x a : V}
    (h : ∀ y ∈ rawMask q, y ≠ x → y ∈ rawMask p) :
    assign q (densePut (inflateRaw p (assign p e)) x a) = assign q (densePut e x a) := by
  apply assign_congr
  intro y hy
  rw [densePut_read,densePut_read]
  by_cases he : y=x
  · simp [he]
  · rw [ite_eq_right he,ite_eq_right he,inflateRaw_read (h y hy he)]
    exact (assign_spec p e).2 y (rawMask_bound (h y hy he)) (h y hy he)

open TruthLib.EAFixedGraphWords TruthLib.EAStrings TruthLib.EAWordConstructors

theorem rawMask_iff {s n x : V} (hp : RawComplete s n) : x ∈ rawMask s ↔ RawFV s n x := by
  unfold rawMask root RawFV
  rw [rawTokens_of_complete hp,(tokenize_table _ _ _).2]
  exact maskOf_iff ..

theorem rawMask_fork {id p q k : V} (hh : HeadPacket (fixedToken id) 2 id)
    (hp : ∃ u, ParsedPacket p u k) (hq : ∃ v, ParsedPacket q v k)
    (hk : k ≠ 0) (hi : id ≠ 1) (hb : id ≠ 9 ∧ id ≠ 10) (x : V) :
    x ∈ rawMask (fork id p q) ↔ x ∈ rawMask p ∨ x ∈ rawMask q := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  unfold fork
  rw [append_assoc (fixedToken_pos _) hu.1.1 hv.1.1,
    rawMask_iff (rawConcat_complete hh.1 (rawConcat_complete hu.1 hv.1)),
    rawMask_iff hu.1,rawMask_iff hv.1]
  exact rawFV_binary hh hu hv hk hi hb

theorem rawMask_neg {p : V} (hp : FormulaWord p) (x : V) :
    x ∈ rawMask (neg p) ↔ x ∈ rawMask p := by
  obtain ⟨n,hn⟩ := hp
  have hh := headFixed (6:V) 1 (by exact_mod_cast (by decide : (6:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (6:ℕ)<16)) (by norm_num [nameTag]) (by norm_num)
  unfold neg node
  rw [rawMask_iff (rawConcat_complete hh.1 hn.1),rawMask_iff hn.1,
    rawFV_unary hh hn (by norm_num) (by norm_num)]
  simp [BindsAt,hh.2.2]

theorem rawMask_bind {id p : V} (hi : id=9 ∨ id=10) (hp : FormulaWord p) (x y : V) :
    y ∈ rawMask (EAFixedGraphWords.bind id x p) ↔ y ∈ rawMask p ∧ y ≠ x := by
  obtain ⟨n,hn⟩ := hp
  have h₁ : id≤10 := by rcases hi with rfl|rfl <;> exact_mod_cast (by decide)
  have h₂ : id<Exp.exp 4 := by
    rw [exp_four]
    rcases hi with rfl|rfl <;> exact_mod_cast (by decide)
  have h₃ : nameTag id := by rcases hi with rfl|rfl <;> simp [nameTag]
  have h₄ : (if id ≤ 1 then 0 else if id = 2 ∨ id = 6 ∨ id = 9 ∨ id = 10 then 1 else if id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 7 ∨ id = 8 then 2 else 3) = (1:V) := by rcases hi with rfl|rfl <;> norm_num
  have h₅ : id≠1 := by rcases hi with rfl|rfl <;> norm_num
  have hh := headNamed id x 1 h₁ h₂ h₃ h₄
  unfold EAFixedGraphWords.bind
  rw [rawMask_iff (rawConcat_complete hh.1 hn.1),rawMask_iff hn.1,
    rawFV_unary hh hn (by norm_num) h₅]
  have hn' := namedHeader id x h₁ h₂ h₃
  simp [BindsAt,hh.2.2,hi,hn'.2.2,ne_comm]

theorem wordValue_congr {p e f : V} (hp : TermWord p)
    (h : ∀ x, x ∈ rawMask p → EA.znth e x = EA.znth f x) :
    wordValue p e = wordValue p f := by
  obtain ⟨n,hn⟩ := hp
  rw [wordValue_root hn.1,wordValue_root hn.1]
  apply EATypedPrefix.termValue_congr_env _ _ _ _ hn.2.2.2
  intro x hx
  exact h x ((rawMask_iff hn.1).mpr hx)

theorem value_child {p q e : V} (hq : TermWord q) (h : ∀ x ∈ rawMask q, x ∈ rawMask p) :
    wordValue q (inflateRaw p (assign p e)) = wordValue q e := by
  apply wordValue_congr hq
  intro x hx
  rw [inflateRaw_read (h x hx)]
  exact (assign_spec p e).2 x (rawMask_bound (h x hx)) (h x hx)

theorem assign_singleton {s e k : V} (h : ∀ x, x ∈ rawMask s ↔ x=k) :
    assign s e = !⟦EA.znth e k⟧ := by
  have hm : k ∈ rawMask s := (h k).mpr rfl
  have hlt := rawMask_bound hm
  have hpos : 0 < rankBefore (rawMask s) (rawLimit s) :=
    (zero_le.trans_lt (rankBefore_strict_on_domain hm hlt))
  obtain ⟨x,hx,hxm,hxe⟩ := rankBefore_surj (rawMask s) (rawLimit s) 0 hpos
  have hk : rankBefore (rawMask s) k=0 := by
    rw [← (h x).mp hxm]; exact hxe
  have hlen : rankBefore (rawMask s) (rawLimit s)=1 := by
    apply le_antisymm _ (pos_iff_one_le.mp hpos)
    by_contra! hn
    obtain ⟨y,hy,hym,hye⟩ := rankBefore_surj (rawMask s) (rawLimit s) 1 hn
    rw [(h y).mp hym,hk] at hye
    exact zero_ne_one hye
  apply (restrict_assignment (rawMask s) (rawLimit s) e).unique
  · exact ⟨(assign_spec s e).1.1,(assign_spec s e).1.2,(assign_spec s e).2⟩
  · refine ⟨EA.singleton_seq _,by simp [hlen],?_⟩
    intro y _ hmy
    rw [(h y).mp hmy,hk]
    exact (EA.singleton_seq _).znth_eq_of_mem ((EA.mem_singleton_seq_iff _ _).mpr rfl)

end TruthLib.EACanonicalDenseRead
