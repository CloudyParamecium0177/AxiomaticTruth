import PropSnd.NumeralRule.FreeGenerator
import PropSnd.NumeralRule.Tags
import PropSnd.Hilbert.ArithmeticTruthTrace

namespace PropSnd.NumeralRule.Parity
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def qProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .call (FreeGenerator.atProgram base) (.pair (.fst .arg) (.pair (.snd .arg) (.neg (.eqn .zero .zero))))

noncomputable def q (base : Semisentence ℒₒᵣ 2) (K j : V) :=
  (qProgram base).eval ⟪j,K⟫

theorem q_exact (base : Semisentence ℒₒᵣ 2) (K j : V) :
    q base K j = FreeGenerator.atCode base j K (Code.neg (Code.eqn 0 0)) := by
  simp [q,qProgram,Code.neg,Code.eqn,Program.neg,Program.eqn,Program.tag]

theorem sent_q (base : Semisentence ℒₒᵣ 2) (K j : V) : Sent (q base K j) := by
  rw [q_exact]
  exact FreeGenerator.sent_atCode base j K _ 

private def verum : Program := .eqn .zero .zero
private def falsum : Program := .neg verum

open Program in
private def preProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .recN verum (.conj acc (.neg (.call (qProgram base) (.pair k par))))

noncomputable def pre (base : Semisentence ℒₒᵣ 2) (K j : V) :=
  (preProgram base).eval ⟪j,K⟫

@[simp] theorem pre_zero (base : Semisentence ℒₒᵣ 2) (K : V) : pre base K 0 = Code.eqn 0 0 := by
  simp [pre,preProgram,verum]

theorem pre_step (base : Semisentence ℒₒᵣ 2) (K j : V) :
    pre base K (j+1) = Code.and (pre base K j) (Code.neg (q base K j)) := by
  unfold pre preProgram
  rw [Program.eval_rec_succ]
  simp [Program.acc,Program.k,Program.par,q]

theorem sent_pre (base : Semisentence ℒₒᵣ 2) (K : V) (j : V) : Sent (pre base K j) := by
  induction j using paInd
  · unfold pre; arith_def
  case z => rw [pre_zero]; exact sentZeroEq
  case step n ih => rw [pre_step]; exact sentAnd _ _ ih (sentNeg _ (sent_q base K n))

def hitProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .conj (qProgram base) (preProgram base)

noncomputable def hit (base : Semisentence ℒₒᵣ 2) (K j : V) :=
  (hitProgram base).eval ⟪j,K⟫

theorem hit_exact (base : Semisentence ℒₒᵣ 2) (K j : V) :
    hit base K j = Code.and (q base K j) (pre base K j) := by simp [hit,hitProgram,q,pre]

theorem sent_hit (base : Semisentence ℒₒᵣ 2) (K j : V) : Sent (hit base K j) := by
  rw [hit_exact]; exact sentAnd _ _ (sent_q base K j) (sent_pre base K j)

open Program in
def parityFoldProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  let h := Program.call (hitProgram base) (.pair k (.fst par))
  .recN falsum
    (.condEq (.modulo k (.constant 2)) (.snd par)
      (.condEq k (.snd par) h (.disj acc h)) acc)

noncomputable def parityFold (base : Semisentence ℒₒᵣ 2) (K b n : V) :=
  (parityFoldProgram base).eval ⟪n,⟪K,b⟫⟫

@[simp] theorem parityFold_zero (base : Semisentence ℒₒᵣ 2) (K b : V) :
    parityFold base K b 0 = Code.neg (Code.eqn 0 0) := by simp [parityFold,parityFoldProgram,falsum,verum]

theorem parityFold_step (base : Semisentence ℒₒᵣ 2) (K b n : V) :
    parityFold base K b (n+1) = if n%2=b then
      (if n=b then hit base K n else Code.or (parityFold base K b n) (hit base K n))
      else parityFold base K b n := by
  unfold parityFold parityFoldProgram
  rw [Program.eval_rec_succ]
  simp [Program.acc,Program.k,Program.par,hit]

def sigmaProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .conj (.call (parityFoldProgram base) (.pair (.plus (.fst .arg) .one) (.snd .arg)))
    (.eqn (.num (.fst .arg)) (.num (.fst .arg)))

noncomputable def sigma (base : Semisentence ℒₒᵣ 2) (K b p : V) :=
  (sigmaProgram base).eval ⟪p,⟪K,b⟫⟫

theorem sigma_exact (base : Semisentence ℒₒᵣ 2) (K b p : V) :
    sigma base K b p = Code.and (parityFold base K b (p+1)) (Code.eqn (num p) (num p)) := by
  simp [sigma,sigmaProgram,parityFold]

theorem sigma_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (sigmaProgram base)) :=
  Native.run_primrec _

theorem sent_fold (base : Semisentence ℒₒᵣ 2) (K b n : V) : Sent (parityFold base K b n) := by
  induction n using paInd
  · unfold parityFold; arith_def
  case z => rw [parityFold_zero]; exact sentNeg _ sentZeroEq
  case step n ih =>
    rw [parityFold_step]
    split
    · split
      · exact sent_hit base K n
      · unfold Code.or Sequent.Connectives.or
        exact sentNeg _ (sentAnd _ _ (sentNeg _ ih) (sentNeg _ (sent_hit base K n)))
    · exact ih

theorem sent_sigma (base : Semisentence ℒₒᵣ 2) (K b p : V) : Sent (sigma base K b p) := by
  rw [sigma_exact]
  apply sentAnd _ _ (sent_fold base K b (p+1))
  intro x r
  simp

private theorem trace {T : V → Prop} (ind : ThetaInduction T) (f : Program) (a n : V)
    (step : ∀ j<n, (∀ i<j, T (f.eval ⟪i,a⟫)) → T (f.eval ⟪j,a⟫)) :
    ∀ j<n, T (f.eval ⟪j,a⟫) := by
  let g := Program.call f (.pair Program.k Program.par)
  have entry (j : V) (hj : j<n) : nth (Program.tab g n a) j = f.eval ⟪j,a⟫ := by
    rw [Program.tab_entry _ _ _ _ hj]
    simp [g,Program.k,Program.par]
  have hl : len (Program.tab g n a) = n := Program.len_tab ..
  have h : ∀ j < len (Program.tab g n a), T (nth (Program.tab g n a) j) :=
    @strong_truth_trace V _ _ T ind (Program.tab g n a) (by
    intro j hj ih
    rw [hl] at hj
    rw [entry j hj]
    exact step j hj (fun i hi => entry i (hi.trans hj) ▸ ih i hi))
  intro j hj
  exact entry j hj ▸ h j (hl.symm ▸ hj)

private theorem trace_from {T : V → Prop} (ind : ThetaInduction T)
    (f : Program) (a lo n : V) (init : T (f.eval ⟪lo,a⟫))
    (step : ∀ j<n, T (f.eval ⟪lo+j,a⟫) → T (f.eval ⟪lo+(j+1),a⟫)) :
    T (f.eval ⟪lo+n,a⟫) := by
  let g := Program.call f (.pair (.plus (.fst (.snd .arg)) (.fst .arg)) (.snd (.snd .arg)))
  have e (i : V) : g.eval ⟪i,⟪lo,a⟫⟫ = f.eval ⟪lo+i,a⟫ := by simp [g]
  have h := trace ind g ⟪lo,a⟫ (n+1) (by
    intro j hj ih
    rw [e]
    rcases zero_or_succ j with rfl | ⟨k,rfl⟩
    · simpa using init
    · exact step k (lt_of_add_lt_add_right hj) (by
        simpa only [e] using ih k (lt_add_one k)))
  simpa only [e] using h n (lt_add_one n)

private theorem atom_true {T : V → Prop} (cl : AtomBool T) (n : V) :
    T (Code.eqn (num n) (num n)) := (cl.atom _ _ (num_closed n) (num_closed n)).mpr rfl

private theorem pre_read {T : V → Prop} (cl : AtomBool T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (K n : V) :
    T (pre base K n) ↔ ∀ j<n, ¬T (q base K j) := by
  constructor
  · intro hn j hj hq
    let lo := j+1
    let d := n-lo
    have he : lo+d=n := by
      rw [add_comm]; exact sub_add_self_of_le (not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hj))
    have hn' : T ((Program.neg (preProgram base)).eval ⟪lo+d,K⟫) := by
      apply trace_from (V := V) (T := T) ind (.neg (preProgram base)) K lo d
      · simp only [interp_neg]
        change T (Code.neg (pre base K (j+1)))
        rw [cl.neg _ (sent_pre base K (j+1)),pre_step,cl.and _ _ (sent_pre base K j)
          (sentNeg _ (sent_q base K j)),cl.neg _ (sent_q base K j)]
        exact fun h => h.2 hq
      · intro i _ hi
        simp only [interp_neg] at hi ⊢
        change T (Code.neg (pre base K (lo+i))) at hi
        change T (Code.neg (pre base K (lo+(i+1))))
        rw [←add_assoc,cl.neg _ (sent_pre base K _), pre_step,
          cl.and _ _ (sent_pre base K _) (sentNeg _ (sent_q base K _))]
        exact fun h => (cl.neg _ (sent_pre base K _)).mp hi h.1
    have hs : T (Code.neg (pre base K n)) := by simpa only [interp_neg, he] using hn'
    exact (cl.neg _ (sent_pre base K n)).mp hs hn
  · intro hyp
    have h := trace_from (V := V) (T := T) ind (preProgram base) K 0 n (by
        change T (pre base K 0)
        rw [pre_zero]; simpa only [num,shift_zero] using atom_true cl (0:V)) (by
        intro j hj ih
        change T (pre base K (0+j)) at ih
        change T (pre base K (0+(j+1)))
        rw [zero_add,pre_step,cl.and _ _ (sent_pre base K j) (sentNeg _ (sent_q base K j))]
        exact ⟨by simpa only [zero_add] using ih,(cl.neg _ (sent_q base K j)).mpr (hyp j hj)⟩)
    change T (pre base K (0+n)) at h
    simpa only [zero_add] using h

theorem hit_read {T : V → Prop} (cl : AtomBool T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (K j : V) :
    T (hit base K j) ↔ T (q base K j) ∧ ∀ i<j, ¬T (q base K i) := by
  rw [hit_exact,cl.and _ _ (sent_q base K j) (sent_pre base K j),pre_read cl ind]

private theorem fold_eval (base : Semisentence ℒₒᵣ 2) (K b n : V) :
    (parityFoldProgram base).eval ⟪n,⟪K,b⟫⟫ = parityFold base K b n := rfl

set_option maxHeartbeats 350000 in
theorem fold_read {T : V → Prop} (cl : AtomBool T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (K b n : V) :
    T (parityFold base K b n) ↔ ∃ j<n, j%2=b ∧ T (hit base K j) := by
  classical
  constructor
  · intro ht
    by_contra h
    have hn : T ((Program.neg (parityFoldProgram base)).eval ⟪(0:V)+n,⟪K,b⟫⟫) :=
      trace_from (V := V) (T := T) ind (.neg (parityFoldProgram base)) ⟪K,b⟫ (0:V) n (by
      simp only [interp_neg,fold_eval]
      rw [parityFold_zero,show Code.eqn (0:V) 0 = zeroEq from rfl,cl.neg _ (sentNeg _ sentZeroEq),cl.neg _ sentZeroEq]
      intro hfalse
      exact hfalse (by simpa only [num,shift_zero,zeroEq] using atom_true cl (0:V))) (by
      intro j hj ih
      simp only [interp_neg,fold_eval] at ih ⊢
      rw [zero_add,cl.neg _ (sent_fold base K b (j+1)),parityFold_step]
      rw [zero_add,cl.neg _ (sent_fold base K b j)] at ih
      split
      · rename_i e
        split
        · exact fun hhit => h ⟨j,hj,e,hhit⟩
        · rw [cl.disj (sent_fold base K b j) (sent_hit base K j)]
          exact fun hs => hs.elim ih (fun hhit => h ⟨j,hj,e,hhit⟩)
      · exact ih)
    have hn' : T (Code.neg (parityFold base K b n)) := by simpa only [interp_neg,fold_eval,zero_add] using hn
    exact (cl.neg _ (sent_fold base K b n)).mp hn' ht
  · rintro ⟨j,hj,e,hhit⟩
    let lo := j+1
    let d := n-lo
    have he : lo+d=n := by
      rw [add_comm]; exact sub_add_self_of_le (not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hj))
    have h := trace_from (V := V) (T := T) ind (parityFoldProgram base) ⟪K,b⟫ lo d (by
      rw [fold_eval]
      rw [show lo=j+1 from rfl,parityFold_step,if_pos e]
      split
      · exact hhit
      · exact (cl.disj (sent_fold base K b j) (sent_hit base K j)).mpr (.inr hhit)) (by
      intro i _ ih
      rw [fold_eval] at ih ⊢
      rw [←add_assoc,parityFold_step]
      split
      · have hb : b≤j := e ▸ mod_le j 2
        have hd : b<lo+i := (hb.trans_lt (lt_add_one j)).trans_le le_self_add
        rw [if_neg (ne_of_gt hd)]
        exact (cl.disj (sent_fold base K b _) (sent_hit base K _)).mpr (Or.inl ih)
      · exact ih)
    rw [fold_eval] at h
    rwa [he] at h

theorem sigma_read {T : V → Prop} (cl : AtomBool T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (K b p : V) :
    T (sigma base K b p) ↔ ∃ j≤p, j%2=b ∧ T (q base K j) ∧ ∀ i<j, ¬T (q base K i) := by
  have se : Sent (Code.eqn (num p) (num p)) := by intro x r; simp
  rw [sigma_exact,cl.and _ _ (sent_fold base K b (p+1)) se,fold_read cl ind]
  simp [atom_true cl p,hit_read cl ind,lt_succ_iff_le]

theorem sigma_exclusive {T : V → Prop} (cl : AtomBool T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (K p : V) :
    ¬(T (sigma base K 0 p) ∧ T (sigma base K 1 p)) := by
  rw [sigma_read cl ind,sigma_read cl ind]
  rintro ⟨⟨i,_,hi,hit,him⟩,⟨j,_,hj,hjt,hjm⟩⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact hjm i h hit
  · exact zero_ne_one (hi.symm.trans hj)
  · exact him j h hjt

theorem num_ge (p : V) : p ≤ num p := by
  induction p using paInd
  · arith_def
  case z => exact zero_le _
  case step j ih =>
    rw [num,shift_succ]
    have hlt : j < Code.succ (num j) := ih.trans_lt (tag_lt (num j) 2 (by decide))
    exact not_lt.mp (fun h => (lt_succ_iff_le.mp h).not_gt hlt)

theorem sigma_size (base : Semisentence ℒₒᵣ 2) (K b p : V) : p ≤ sigma base K b p := by
  rw [sigma_exact]
  have t : num p ≤ ⟪num p,num p⟫ := le_pair_left _ _
  have e : ⟪num p,num p⟫ ≤ Code.eqn (num p) (num p) := by
    unfold Code.eqn
    exact le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : (1:ℕ)≤4))
  exact (num_ge p).trans (t.trans (e.trans ((le_pair_right _ _).trans
    (tag_lt _ 2 (by decide)).le)))

end PropSnd.NumeralRule.Parity
