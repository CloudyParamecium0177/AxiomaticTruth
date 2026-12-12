import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration
import AlphaCentauri.Bootstrapping.PartialTruth.Assignment

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Same guard term at every level. For the intended application it is a closed
numeral, so it is independent of the slot introduced by each binder. -/
private def ballBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “y u p. y = p”
  succ := .mkSigma “y ih k u p. !qqBallDef y u ih”

private noncomputable def ballConstruction : PR.Construction V ballBlueprint where
  zero := fun v => v 1
  succ := fun v _ q => qqBall (v 0) q
  zero_defined := .mk fun v => by simp [ballBlueprint]
  succ_defined := .mk fun v => by simp [ballBlueprint, (qqBall_defined (V := V)).df]

noncomputable def boundedPrefix (u p k : V) : V := ballConstruction.result ![u,p] k

@[simp] theorem boundedPrefix_zero (u p : V) : boundedPrefix u p 0 = p := by
  simp [boundedPrefix, ballConstruction]

@[simp] theorem boundedPrefix_succ (u p k : V) :
    boundedPrefix u p (k+1) = qqBall u (boundedPrefix u p k) := by
  simp [boundedPrefix, ballConstruction]

noncomputable def boundedPrefixGraph : 𝚺ᴬ₁.Semisentence 4 :=
  ballBlueprint.resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

instance boundedPrefix.defined : 𝚺ᴬ₁-Function₃ (boundedPrefix : V → V → V → V) via boundedPrefixGraph := .mk
  fun v => by simp [ballConstruction.result_defined_iff, boundedPrefixGraph, boundedPrefix]


instance boundedPrefix.definable : 𝚺ᴬ₁-Function₃ (boundedPrefix : V → V → V → V) :=
  boundedPrefix.defined.to_definable

/-- The prefix closes precisely the prescribed number of slots. This holds
at internal arities and nesting depths, not just at external natural depths. -/
theorem boundedPrefix_arity {u p n : V} (hu : ∀ m, IsSemiterm ℒₒᵣ m u)
    (hp : IsSemiformula ℒₒᵣ n p) :
    ∀ k ≤ n, IsSemiformula ℒₒᵣ (n - k) (boundedPrefix u p k) := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simpa using hp
  case succ k ih =>
    intro h
    have hk : k ≤ n := le_trans (by simp) h
    have harity : n - k = n - (k+1) + 1 := by
      rw [← Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (by simpa [add_comm] using h))]
    have hq := ih hk
    rw [harity] at hq
    have hu' := hu (n - (k+1) + 1)
    simp [qqBall, Arithmetic.qqNLT, hq, hu']


/-- Internally coded length-`k` assignments whose entries lie below `b`. -/
def BoundedAssignment (b k e : V) : Prop :=
  len e = k ∧ ∀ i < k, e.[i] < b

/-- A uniform arithmetic cap on *all* codes of assignments in a box. This
is what allows the quantified assignment invariant to be a bounded truth
induction formula. -/
theorem BoundedAssignment.code_le {b k e : V} (he : BoundedAssignment b k e) :
    e ≤ repeatVec b k := by
  have hh : ∀ i < len e, e.[i] ≤ b := fun i hi => (he.2 i (he.1 ▸ hi)).le
  exact he.1 ▸ len_repeatVec_of_nth_le hh

theorem BoundedAssignment.adjoin {b k a e : V} (he : BoundedAssignment b k e) (ha : a < b) :
    BoundedAssignment b (k+1) (a ∷ e) := by
  refine ⟨by simp [he.1], ?_⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simpa
  · simpa using he.2 j (by simpa using hi)


/-- An internally indexed suffix, with `k` new entries to its left. -/
def ExtendsBy (k e w : V) : Prop :=
  len w = k + len e ∧ ∀ i < len e, w.[k+i] = e.[i]

theorem extendsBy_succ_iff (k e w : V) :
    ExtendsBy (k+1) e w ↔ ExtendsBy k (w.[k] ∷ e) w := by
  simp only [ExtendsBy, len_adjoin]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨by simpa [add_assoc, add_comm, add_left_comm] using h, ?_⟩
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp
    · simpa [add_assoc, add_comm, add_left_comm] using he j (by simpa using hi)
  · rintro ⟨h, he⟩
    refine ⟨by simpa [add_assoc, add_comm, add_left_comm] using h, ?_⟩
    intro i hi
    simpa [add_assoc, add_comm, add_left_comm] using he (i+1) (by simpa using hi)

/-- Exact split for the bounded quantifier step: a cap on all completed
assignments can be imposed *once*, independent of the extension stage. -/
theorem boundedExtensions_step {P : V → Prop} (b k e m : V)
    (hlen : m = k+1+len e) :
    (∀ w ≤ repeatVec b m, BoundedAssignment b m w → ExtendsBy (k+1) e w → P w) ↔
    (∀ a < b, ∀ w ≤ repeatVec b m, BoundedAssignment b m w →
        ExtendsBy k (a ∷ e) w → P w) := by
  constructor
  · intro h a _ w wc wb ww
    apply h w wc wb
    obtain ⟨wl, wr⟩ := ww
    have eq : w.[k] = a := by simpa using wr 0 (by simp)
    apply (extendsBy_succ_iff k e w).mpr
    exact eq.symm ▸ (show ExtendsBy k (a ∷ e) w from ⟨wl, wr⟩)
  · intro h w wc wb ww
    have hk : k < m := by
      rw [hlen]
      exact lt_iff_succ_le.mpr (le_add_of_nonneg_right (Arithmetic.zero_le _))
    exact h w.[k] (wb.2 k hk) w wc wb ((extendsBy_succ_iff k e w).mp ww)


/-- The semantic invariant. All quantification over assignments is bounded by
a single coded box. This still exposes the arithmetical evaluation function
as a parameter; compiling its truth atoms to table reads is a separate step. -/
def PrefixAgreement (R : V → V → Prop) (b guard p m k : V) : Prop :=
  ∀ e ≤ repeatVec b (m-k), BoundedAssignment b (m-k) e →
    (R (boundedPrefix guard p k) e ↔
      ∀ w ≤ repeatVec b m, BoundedAssignment b m w → ExtendsBy k e w → R p w)

theorem prefixAgreement_zero (R : V → V → Prop) (b guard p m : V) :
    PrefixAgreement R b guard p m 0 := by
  intro e he hbox
  rw [boundedPrefix_zero]
  constructor
  · intro ht w _ _ hw
    obtain ⟨hl, hwt⟩ := hw
    have eq : w = e := nth_ext' (len e) (by simpa using hl) rfl
      (fun i hi => by simpa using hwt i hi)
    exact eq.symm ▸ ht
  · intro h
    apply h e (by simpa using he) (by simpa using hbox)
    exact ⟨by simp, by simp⟩

/-- Induction step using only one guarded quantifier evaluation and the exact
assignment split. In particular, it does not assume the whole block clause. -/
theorem prefixAgreement_step {R : V → V → Prop} {b guard p m k : V} (hk : k+1 ≤ m)
    (one : ∀ e, BoundedAssignment b (m-(k+1)) e →
      (R (qqBall guard (boundedPrefix guard p k)) e ↔
        ∀ a < b, R (boundedPrefix guard p k) (a ∷ e)))
    (prev : PrefixAgreement R b guard p m k) :
    PrefixAgreement R b guard p m (k+1) := by
  intro e _ hbox
  have hlen : m = k+1+len e := by
    rw [hbox.1, add_comm]
    exact (sub_add_self_of_le hk).symm
  have hlen' : m-k = m-(k+1)+1 := by
    rw [← Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (by simpa [add_comm] using hk))]
  rw [boundedPrefix_succ, one e hbox, boundedExtensions_step b k e m hlen]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro ha
  have hNext : BoundedAssignment b (m-k) (a ∷ e) := hlen'.symm ▸ hbox.adjoin ha
  exact prev _ hNext.code_le hNext


/-- At the root there are no previously assigned slots, and testing every
guard bound suffices to capture all model-internal assignments. -/
theorem allAssignments_of_boundedPrefix {R : V → V → Prop} {p m : V}
    (guard : V → V) (agree : ∀ b, PrefixAgreement R b (guard b) p m m) :
    (∀ b, R (boundedPrefix (guard b) p m) 0) ↔ ∀ w, len w = m → R p w := by
  have rootBox (b : V) : BoundedAssignment b (m-m) 0 := by simp [BoundedAssignment]
  have rootExt (w : V) (hw : len w = m) : ExtendsBy m 0 w := by simp [ExtendsBy, hw]
  constructor
  · intro hb w hw
    let b := w+1
    have hbox : BoundedAssignment b m w :=
      ⟨hw, fun i _ => lt_of_le_of_lt (nth_le w i) (lt_iff_succ_le.mpr le_rfl)⟩
    exact ((agree b 0 ((rootBox b).code_le) (rootBox b)).mp (hb b))
      w hbox.code_le hbox (rootExt w hw)
  · intro h b
    apply (agree b 0 ((rootBox b).code_le) (rootBox b)).mpr
    exact fun w _ hw _ => h w hw.1


/-- Free-variable assignment passes through an arbitrary internal length of
bounds, using the exact Foundation guard construction. -/
theorem fvAssign_boundedPrefix (f t p n : V) (ht : IsUTerm ℒₒᵣ t)
    (htAll : ∀ m, IsSemiterm ℒₒᵣ m (termBShift ℒₒᵣ t))
    (hp : IsSemiformula ℒₒᵣ n p) :
    ∀ k ≤ n, fvAssign f (boundedPrefix (termBShift ℒₒᵣ t) p k) =
      boundedPrefix (termBShift ℒₒᵣ (termFvAssign f t)) (fvAssign f p) k := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simp
  case succ k ih =>
    intro h
    have hk : k ≤ n := le_trans (by simp) h
    have hq := boundedPrefix_arity htAll hp k hk
    rw [boundedPrefix_succ, boundedPrefix_succ, fvAssign_qqBall ht hq.isUFormula, ih hk]

end TruthLib.FirstOrderReflection
