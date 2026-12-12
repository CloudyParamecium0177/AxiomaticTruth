
import PropSnd.NumeralRule.PositiveHistorySatAgreement
import PropSnd.NumeralRule.WitnessOmegaGraph
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem logicalDepth_ex (x p : V) :
    logicalDepth (exQ x p) = logicalDepth p + 3 := by
  simp only [exQ,logicalDepth_neg,logicalDepth_allQ]
  rw [add_assoc,add_assoc,show (1:V) + (1+1) = 3 by exact_mod_cast (by decide : (1:ℕ)+(1+1)=3)]

theorem logicalDepth_or (p q : V) :
    logicalDepth (Code.or p q) = max (logicalDepth p) (logicalDepth q) + 3 := by
  change logicalDepth (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp only [logicalDepth_neg,logicalDepth_and]
  rw [show max (logicalDepth p + 1) (logicalDepth q + 1) = max (logicalDepth p) (logicalDepth q) + 1 by
      rcases le_total (logicalDepth p) (logicalDepth q) with h | h
      · rw [max_eq_right h,max_eq_right (add_le_add_right h _)]
      · rw [max_eq_left h,max_eq_left (add_le_add_right h _)]]
  rw [add_assoc,add_assoc,show (1:V) + (1+1) = 3 by exact_mod_cast (by decide : (1:ℕ)+(1+1)=3)]

theorem logicalDepth_qlt (x t u : V) : logicalDepth (qlt x t u) = 3 := by
  rw [qlt,logicalDepth_ex,logicalDepth_eqn,zero_add]

/-- Arithmetic argument terms and chosen binder names cannot change
the depth of a quoted fixed arithmetic syntax tree. -/
theorem logicalDepth_qf_irrel (b b' : ℕ) :
    ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (a a' : Fin n → V),
      logicalDepth (qf b a φ) = logicalDepth (qf b' a' φ)
  | _, .verum, _, _ => by rfl
  | _, .falsum, _, _ => by rfl
  | _, .rel .eq _, _, _ => by simp [qf]
  | _, .rel .lt _, _, _ => by simp [qf,logicalDepth_qlt]
  | _, .nrel .eq _, _, _ => by simp [qf]
  | _, .nrel .lt _, _, _ => by simp [qf,logicalDepth_qlt]
  | _, .and φ ψ, a, a' => by simp [qf,logicalDepth_qf_irrel b b' φ a a',logicalDepth_qf_irrel b b' ψ a a']
  | _, .or φ ψ, a, a' => by
    simp [qf,logicalDepth_or,logicalDepth_qf_irrel b b' φ a a',logicalDepth_qf_irrel b b' ψ a a']
  | n, .all φ, a, a' => by
    simp only [qf,logicalDepth_allQ,logicalDepth_qf_irrel b b' φ (variableTerm (bname b n) :> a) (variableTerm (bname b' n) :> a')]
  | n, .ex φ, a, a' => by
    simp only [qf,logicalDepth_ex,logicalDepth_qf_irrel b b' φ (variableTerm (bname b n) :> a) (variableTerm (bname b' n) :> a')]

open private validOpen extensionOpen from PropSnd.NumeralRule.WitnessOmegaGraph

theorem choiceRow_depth_irrel (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w k' b' w' j : V) :
    logicalDepth ((choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,j⟫) =
    logicalDepth ((choiceRowsP base valid ext).eval ⟪⟪k',⟪b',w'⟫⟫,j⟫) := by
  rcases zero_or_succ j with rfl | ⟨i,rfl⟩
  · rw [choiceRows_eval_zero,choiceRows_eval_zero,validOpen,validOpen]
    exact logicalDepth_qf_irrel 3 3 _ _ _
  · rw [choiceRows_eval_succ,choiceRows_eval_succ,graphOmega,graphOmega,
      logicalDepth_ex,logicalDepth_ex,logicalDepth_and,logicalDepth_and,
      omegaOpen_eq,omegaOpen_eq,logicalDepth_neg,logicalDepth_neg,
      logicalDepth_replace,logicalDepth_replace,extensionOpen,extensionOpen,
      logicalDepth_qf_irrel 3 3 ext ![num k,num b,variableTerm 1,variableTerm 2]
        ![num k',num b',variableTerm 1,variableTerm 2]]

/-- Actual open conjunction of the Valid row followed by all selected
consistency rows. Implements a left fold of ordinary conjunctions. -/
def choiceAndFoldP : Program :=
  .recN (.eqn .zero .zero) (.conj Program.acc (.entry Program.par Program.k))

noncomputable def choiceAndFold (seq k : V) : V := choiceAndFoldP.eval ⟪k,seq⟫

@[simp] theorem choiceAndFold_zero (seq : V) : choiceAndFold seq 0 = eqn 0 0 := by
  simp [choiceAndFold,choiceAndFoldP,Program.eqn,Program.tag,eqn]

@[simp] theorem choiceAndFold_succ (seq k : V) :
    choiceAndFold seq (k+1) = Code.and (choiceAndFold seq k) (nth seq k) := by
  unfold choiceAndFold choiceAndFoldP
  rw [Program.eval_rec_succ]
  simp [Program.par,Program.k,Program.acc,interp_conj]

theorem choiceAndFold_depth_irrel (s t : V) :
    ∀ n : V, (∀ i < n, logicalDepth (nth s i) = logicalDepth (nth t i)) →
      logicalDepth (choiceAndFold s n) = logicalDepth (choiceAndFold t n) := by
  apply paInd
  · unfold choiceAndFold
    arith_def
  · simp
  · intro n ih hs
    simp [choiceAndFold_succ,ih (fun i hi => hs i (hi.trans (lt_add_one _))),hs n (lt_add_one _)]

def choiceTabP (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) : Program :=
  .call (choiceRowsP base valid ext) (.pair Program.par Program.k)

theorem choiceTabP_eval (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (i pre q : V) :
    (choiceTabP base valid ext).eval ⟪i,⟪pre,q⟫⟫ =
      (choiceRowsP base valid ext).eval ⟪q,i⟫ := by
  simp [choiceTabP,Program.par,Program.k]

/-- Theta collects Valid and Ω_i for all i≤j. The unused base tautology
does not bind any of their names. -/
def historyMatrixP (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) : Program :=
  let n := Program.plus (.snd .arg) (.constant 2)
  .call choiceAndFoldP (.pair n (.table (choiceTabP base valid ext) n (.fst .arg)))

noncomputable def historyMatrix (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w j : V) : V :=
  (historyMatrixP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,j⟫

theorem historyMatrix_eq (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w j : V) :
    historyMatrix base valid ext k b w j =
      choiceAndFold (Program.tab (choiceTabP base valid ext) (j+2) ⟪k,⟪b,w⟫⟫) (j+2) := by
  simp [historyMatrix,historyMatrixP,choiceAndFold,table_eval]

theorem historyMatrix_depth_irrel (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w k' b' w' j : V) :
    logicalDepth (historyMatrix base valid ext k b w j) =
    logicalDepth (historyMatrix base valid ext k' b' w' j) := by
  rw [historyMatrix_eq,historyMatrix_eq]
  apply choiceAndFold_depth_irrel
  intro i hi
  rw [Program.tab_entry _ _ _ _ hi,Program.tab_entry _ _ _ _ hi,choiceTabP_eval,choiceTabP_eval]
  exact choiceRow_depth_irrel base valid ext k b w k' b' w' i 

theorem choiceAndFold_only (seq : V) :
    ∀ n : V, (∀ i < n, Only 1 (nth seq i)) → Only 1 (choiceAndFold seq n) := by
  apply paInd
  · unfold Only choiceAndFold
    arith_def
  · simp [Only]
  · intro n ih hs x r hx
    rw [choiceAndFold_succ,sub_and,ih (fun i hi => hs i (hi.trans (lt_add_one _))) x r hx,
      hs n (lt_add_one _) x r hx]

theorem historyMatrix_only (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (k b w j : V) :
    Only 1 (historyMatrix base valid ext k b w j) := by
  rw [historyMatrix_eq]
  apply choiceAndFold_only
  intro i hi
  rw [Program.tab_entry _ _ _ _ hi,choiceTabP_eval]
  exact choiceRows_only base valid ext k b w i

def historyDepthFoldP (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Program :=
  .recN .zero (maxP Program.acc
    (.plus (.call depthP (.call (historyMatrixP base valid ext) (.pair (.pair .zero (.pair .zero .zero)) Program.k))) (.constant 3)))

noncomputable def historyDepthFold (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (n : V) : V :=
  (historyDepthFoldP base valid ext).eval ⟪n,0⟫

private theorem historyDepthFold_zero (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) :
    historyDepthFold (V:=V) base valid ext 0 = 0 := by
  simp [historyDepthFold,historyDepthFoldP]

private theorem historyDepthFold_succ (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (n : V) :
    historyDepthFold base valid ext (n+1) =
      max (historyDepthFold base valid ext n)
        (logicalDepth (historyMatrix base valid ext 0 0 0 n) + 3) := by
  unfold historyDepthFold historyDepthFoldP
  rw [Program.eval_rec_succ,maxP_eval]
  simp [Program.acc,Program.k,logicalDepth,historyMatrix]

theorem historyDepthFold_bound (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) :
    ∀ n (j : V), j < n →
      logicalDepth (historyMatrix base valid ext 0 0 0 j) + 3 ≤ historyDepthFold base valid ext n := by
  apply paInd
  · unfold historyDepthFold historyMatrix logicalDepth
    arith_def
  · simp
  · intro n ih j hj
    rw [historyDepthFold_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | rfl
    · exact (ih j h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- R(s): computes only depths of the actual choice templates at zero
numeric parameters. It does not compute the history or its growth. -/
def historyQueryBoundP (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) : Program :=
  .plus .one (maxP .arg (.call (historyDepthFoldP base valid ext) (.pair (.plus .arg .one) .zero)))

noncomputable def historyQueryBound (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (s : V) : V :=
  (historyQueryBoundP base valid ext).eval s

theorem historyQueryBound_primrec (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) :
    Primrec (Native.run (historyQueryBoundP base valid ext)) := Native.run_primrec _

theorem historyQueryBound_eq (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (s : V) :
    historyQueryBound base valid ext s = 1 + max s (historyDepthFold base valid ext (s+1)) := by
  simp [historyQueryBound,historyQueryBoundP,historyDepthFold]

theorem historyQueryBound_raw (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) {s p : V} (hp : p ≤ s) :
    logicalDepth p ≤ historyQueryBound base valid ext s := by
  rw [historyQueryBound_eq]
  exact (logicalDepth_le_code p).trans (hp.trans ((le_max_left _ _).trans le_add_self))

theorem historyQueryBound_choice (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (s k b w j : V) (hj : j ≤ s) :
    logicalDepth (exQ 1 (historyMatrix base valid ext k b w j)) ≤ historyQueryBound base valid ext s := by
  rw [logicalDepth_ex,historyMatrix_depth_irrel base valid ext k b w 0 0 0 j,historyQueryBound_eq]
  exact (historyDepthFold_bound base valid ext (s+1) j (lt_succ_iff_le.mpr hj)).trans
    ((le_max_right _ _).trans le_add_self)

theorem historyQueryBound_instance (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) (s k b w j v : V) (hj : j ≤ s) :
    logicalDepth (replace 1 (num v) (historyMatrix base valid ext k b w j)) ≤
      historyQueryBound base valid ext s := by
  rw [logicalDepth_replace]
  exact le_self_add.trans (by
    have hh := historyQueryBound_choice base valid ext s k b w j hj
    rwa [logicalDepth_ex] at hh)

/-- Growth may use arbitrarily large numeral witnesses. The query-depth
bound needs only the original quantified sentence below s, not a bound
on the numeral or on the code of its instance. -/
theorem historyQueryBound_growthInstance (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s x f v : V) (h : exQ x f ≤ s) :
    logicalDepth (replace x (num v) f) ≤ historyQueryBound base valid ext s := by
  rw [logicalDepth_replace]
  have H := historyQueryBound_raw base valid ext h
  rw [logicalDepth_ex] at H
  exact le_self_add.trans H

/-- All choice queries at any internal state (including the last state,
whose b need not be bounded by s) are preserved by the local predicate
provided the inspected consistency index is at most s. -/
theorem historyQuery_agreement_choice {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s k b w j : V) (hj : j ≤ s) :
    U (localSatInstanceP.eval ⟪historyQueryBound base valid ext s,
      exQ 1 (historyMatrix base valid ext k b w j)⟫) ↔
    U (exQ 1 (historyMatrix base valid ext k b w j)) := by
  apply localSatInstance_agreement cl θ
  · exact sent_ex (historyMatrix_only base valid ext k b w j)
  · exact historyQueryBound_choice base valid ext s k b w j hj

theorem historyQuery_agreement_instance {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s k b w j v : V) (hj : j ≤ s) :
    U (localSatInstanceP.eval ⟪historyQueryBound base valid ext s,
      replace 1 (num v) (historyMatrix base valid ext k b w j)⟫) ↔
    U (replace 1 (num v) (historyMatrix base valid ext k b w j)) := by
  apply localSatInstance_agreement cl θ
  · exact sentInstance (sent_all (historyMatrix_only base valid ext k b w j)) v
  · exact historyQueryBound_instance base valid ext s k b w j v hj

theorem historyQuery_agreement_growth {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s x f v : V) (h : exQ x f ≤ s) (hf : Only x f) :
    U (localSatInstanceP.eval ⟪historyQueryBound base valid ext s,replace x (num v) f⟫) ↔
    U (replace x (num v) f) :=
  localSatInstance_agreement cl θ _ _ (sentInstance (sent_all hf) v)
    (historyQueryBound_growthInstance base valid ext s x f v h)

theorem historyQuery_agreement_raw {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s p : V) (h : p ≤ s) (hp : Sent p) :
    U (localSatInstanceP.eval ⟪historyQueryBound base valid ext s,p⟫) ↔ U p :=
  localSatInstance_agreement cl θ _ _ hp (historyQueryBound_raw base valid ext h)

private theorem historyDepthFold_mono (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) :
    ∀ n (j : V), j ≤ n → historyDepthFold base valid ext j ≤ historyDepthFold base valid ext n := by
  apply paInd
  · unfold historyDepthFold
    arith_def
  · intro j hj
    have : j = 0 := le_antisymm hj (zero_le _)
    subst j; rfl
  · intro n ih j hj
    rcases lt_or_eq_of_le hj with h | rfl
    · rw [historyDepthFold_succ]
      exact (ih j (lt_succ_iff_le.mp h)).trans (le_max_left _ _)
    · rfl

theorem historyQueryBound_monotone (base : Semisentence ℒₒᵣ 2)
    (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4) :
    Monotone (historyQueryBound (V:=V) base valid ext) := by
  intro a b h
  rw [historyQueryBound_eq,historyQueryBound_eq]
  exact add_le_add_left (max_le_max h (historyDepthFold_mono base valid ext (b+1) (a+1)
    (add_le_add_right h _))) _

end PropSnd.NumeralRule.PositiveHistory
