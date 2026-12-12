import PropSnd.NumeralRule.PositiveHistoryLiteralPrefix
import PropSnd.NumeralRule.BoundedCutoff

/-! The arithmetic wrapper eta from Paper IV §6. The two unsupplied
arithmetic formula generators are explicitly parameters: sigma takes
(p,z) and hist takes (p,(z,s)). The wrapper is not a definition or proof
of those generators. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection
open scoped LO.FirstOrder.Arithmetic Classical
open Code WitnessTable
open private powTwo from PropSnd.NumeralRule.WitnessTable
open private power power_exp from PropSnd.NumeralRule.PositiveHistorySourceBits

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Reject a set bit at a nonsentence. The loop bound separately enforces
z < 2^p, so this program checks exactly the remaining canonicality test. -/
def canonicalTest : Program :=
  let i := Program.fst .arg
  let z := Program.snd .arg
  .condEq (.call Program.sentenceTest i) .one .one (.testEq (.call (signBit (.fst .arg) (.snd .arg)) (.pair z i)) .zero)

def canonicalUnder (p z : Program) : Program := .allBelow canonicalTest p z

theorem canonicalUnder_read {p z : Program} (a : V) :
    (canonicalUnder p z).eval a = 1 ↔
      ∀ i < p.eval a, ¬ Sent i →
        (signBit (.fst .arg) (.snd .arg)).eval ⟪z.eval a,i⟫ = 0 := by
  simp [canonicalUnder,canonicalTest,ite_eq_left_iff]

private theorem tableBound_eval (p : Program) (a : V) : (powTwo p).eval a = Exp.exp (p.eval a) := by
  have e := power_exp (p.eval a)
  simpa only [power,powTwo,Program.loop,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_zero] using e

def canonicalP (p z : Program) : Program :=
  .testAnd (.testLt z (powTwo p)) (canonicalUnder p z)

theorem canonicalP_read {p z : Program} (a : V) :
    (canonicalP p z).eval a = 1 ↔ CanonicalSignTable (p.eval a) (z.eval a) := by
  simp only [canonicalP,Program.andPass,Program.ltPass,tableBound_eval,canonicalUnder_read,CanonicalSignTable]

private def topP : Program := .eqn .zero .zero
private def bottomP : Program := .neg topP

def etaBranchP (sigma hist : Program) : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let s := Program.snd (.snd .arg)
  let a := Program.call sigma (.pair p z)
  let b := Program.call hist .arg
  .conj (.call signedPrefixP (.pair p z))
    (.disj (.conj a b) (.conj (.neg a) s))

noncomputable def etaBranch (sigma hist : Program) (p z s : V) : V :=
  (etaBranchP sigma hist).eval ⟪p,⟪z,s⟫⟫

theorem etaBranch_eval (sigma hist : Program) (p z s : V) :
    etaBranch sigma hist p z s =
      Code.and (signedPrefix p z)
        (Code.or (Code.and (sigma.eval ⟪p,z⟫) (hist.eval ⟪p,⟪z,s⟫⟫))
          (Code.and (Code.neg (sigma.eval ⟪p,z⟫)) s)) := by
  simp [etaBranch,etaBranchP,signedPrefix,Program.tag,Program.conj,Program.disj,Program.neg,
    Code.neg,Code.and,Code.or,Code.conn,Sequent.Connectives.or]

/-- State parameters are pair(p,s), and its arithmetic loop counter is z.
One actual disjunction is appended for each canonical z; other rows
leave the code literally unchanged. -/
def etaFoldStep (sigma hist : Program) : Program :=
  let p := .fst Program.par
  let s := .snd Program.par
  let z := Program.k
  .condEq (canonicalP p z) .one
    (.disj Program.acc (.call (etaBranchP sigma hist) (.pair p (.pair z s))))
    Program.acc

def etaFoldP (sigma hist n p s : Program) : Program :=
  .loop n (.pair p s) bottomP (etaFoldStep sigma hist)

noncomputable def etaFold (sigma hist : Program) (p s n : V) : V :=
  (etaFoldP sigma hist (.snd (.snd .arg)) (.fst .arg) (.fst (.snd .arg))).eval ⟪p,⟪s,n⟫⟫

private theorem etaFoldP_eval (sigma hist n p s : Program) (a : V) :
    (etaFoldP sigma hist n p s).eval a = etaFold sigma hist (p.eval a) (s.eval a) (n.eval a) := by
  simp [etaFoldP,etaFold,Program.loop]

theorem etaFold_zero (sigma hist : Program) (p s : V) :
    etaFold sigma hist p s 0 = Code.neg zeroEq := by
  simp [etaFold,etaFoldP,Program.loop,bottomP,topP,Program.neg,Program.eqn,Program.tag,Code.neg,Code.eqn,zeroEq]

theorem etaFold_succ (sigma hist : Program) (p s n : V) :
    etaFold sigma hist p s (n+1) =
      if CanonicalSignTable p n
      then Code.or (etaFold sigma hist p s n) (etaBranch sigma hist p n s)
      else etaFold sigma hist p s n := by
  simp only [etaFold,etaFoldP,Program.loop,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  rw [Program.eval_rec_succ]
  unfold etaFoldStep
  simp only [Program.eval_condEq, Program.eval_one, canonicalP_read]
  simp [Program.k,Program.par,Program.acc,Program.disj,Program.conj,Program.neg,Program.tag,
    Code.or,Code.conn,Code.and,Code.neg,Sequent.Connectives.or,etaBranch]

def etaProgram (test sigma hist : Program) : Program :=
  let c := .call (BoundedCutoff.inclusive test) .arg
  let p := .minus c .one
  .condEq (.call Program.sentenceTest .arg) .one
    (.condEq c .zero .arg (etaFoldP sigma hist (powTwo p) p .arg)) .arg

theorem etaProgram_fixed (test sigma hist : Program) (s : V)
    (h : ¬ (Sent s ∧ (BoundedCutoff.active test).eval s = 1)) :
    (etaProgram test sigma hist).eval s = s := by
  by_cases hs : Sent s
  · have ha : (BoundedCutoff.active test).eval s ≠ 1 := fun hh => h ⟨hs,hh⟩
    have hz : (BoundedCutoff.inclusive test).eval s = 0 := by
      by_contra hne
      apply ha
      simp [BoundedCutoff.active,hne]
    simp [etaProgram,hs,hz]
  · simp [etaProgram,hs]

theorem etaProgram_active (test sigma hist : Program) (s p : V)
    (hs : Sent s) (hp : (BoundedCutoff.inclusive test).eval s = p+1) :
    (etaProgram test sigma hist).eval s = etaFold sigma hist p s (Exp.exp p) := by
  simp [etaProgram,hs,hp,etaFoldP_eval,powTwo,Program.loop]
  have h := power_exp p
  exact congrArg (etaFold sigma hist p s) (by simpa [power,powTwo,Program.loop] using h)

private theorem truth_or {U : V → Prop} (cl : Clauses U) {a b : V}
    (ha : Sent a) (hb : Sent b) : U (Code.or a b) ↔ U a ∨ U b := by
  change U (Code.neg (Code.and (Code.neg a) (Code.neg b))) ↔ _
  rw [cl.neg _ (sentAnd _ _ (sentNeg _ ha) (sentNeg _ hb)),
    cl.and _ _ (sentNeg _ ha) (sentNeg _ hb),cl.neg _ ha,cl.neg _ hb]
  tauto

theorem etaBranch_sent (sigma hist : Program) (p z s : V) (hs : Sent s)
    (ha : Sent (sigma.eval ⟪p,z⟫)) (hb : Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    Sent (etaBranch sigma hist p z s) := by
  rw [etaBranch_eval]
  exact sentAnd _ _ (signedPrefix_sent z p)
    (sentOr _ _ (sentAnd _ _ ha hb) (sentAnd _ _ (sentNeg _ ha) hs))

theorem truth_etaBranch {U : V → Prop} (cl : Clauses U) (sigma hist : Program)
    (p z s : V) (hs : Sent s)
    (ha : Sent (sigma.eval ⟪p,z⟫)) (hb : Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    U (etaBranch sigma hist p z s) ↔ U (signedPrefix p z) ∧
      ((U (sigma.eval ⟪p,z⟫) ∧ U (hist.eval ⟪p,⟪z,s⟫⟫)) ∨ (¬U (sigma.eval ⟪p,z⟫) ∧ U s)) := by
  rw [etaBranch_eval, cl.and _ _ (signedPrefix_sent z p)
    (sentOr _ _ (sentAnd _ _ ha hb) (sentAnd _ _ (sentNeg _ ha) hs)),
    truth_or cl (sentAnd _ _ ha hb) (sentAnd _ _ (sentNeg _ ha) hs),
    cl.and _ _ ha hb, cl.and _ _ (sentNeg _ ha) hs, cl.neg _ ha]

local instance (sigma hist : Program) (p s : V) :
    Language.DefinableFunction₁ ℒₒᵣ (etaFold sigma hist p s) := by
  unfold etaFold
  arith_def

theorem etaFold_sent (sigma hist : Program) (p s : V)
    (legal : ∀ z, CanonicalSignTable p z → Sent (etaBranch sigma hist p z s)) :
    ∀ n, Sent (etaFold sigma hist p s n) := by
  apply paInd
  · arith_def
  · rw [etaFold_zero]
    exact sentNeg _ sentZeroEq
  · intro n ih
    rw [etaFold_succ]
    split
    · next h => exact sentOr _ _ ih (legal n h)
    · exact ih

private def branchImpliesP (sigma hist : Program) : Program :=
  let p := .fst .arg
  let s := .fst (.snd .arg)
  let j := .fst (.snd (.snd .arg))
  let i := .snd (.snd (.snd .arg))
  .condEq (.minus i j) .zero topP
    (.imp (.call (etaBranchP sigma hist) (.pair p (.pair j s))) (etaFoldP sigma hist i p s))

private theorem branchImplies_eval (sigma hist : Program) (p s i j : V) :
    (branchImpliesP sigma hist).eval ⟪p,⟪s,⟪j,i⟫⟫⟫ =
      if i ≤ j then zeroEq else Code.imp (etaBranch sigma hist p j s) (etaFold sigma hist p s i) := by
  simp [branchImpliesP,etaBranch,etaFoldP_eval,topP,Program.eqn,Program.imp,Program.neg,
    Program.conj,Program.tag,Code.imp,Code.eqn,zeroEq,Sequent.Connectives.imp,Code.conn,Code.and,Code.neg]

/-- The actual internally long disjunction, not an externally finite
disjunction schema. A branch is read only if it passes canonicality. -/
theorem truth_etaFold {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (sigma hist : Program) (p s n : V)
    (legal : ∀ z, CanonicalSignTable p z → Sent (etaBranch sigma hist p z s)) :
    U (etaFold sigma hist p s n) ↔ ∃ z < n, CanonicalSignTable p z ∧ U (etaBranch sigma hist p z s) := by
  have top : U (zeroEq : V) := by simpa [zeroEq] using cl.atomTrue
  have step (i : V) (h : CanonicalSignTable p i) :
      U (etaFold sigma hist p s (i+1)) ↔ U (etaFold sigma hist p s i) ∨ U (etaBranch sigma hist p i s) := by
    rw [etaFold_succ,if_pos h]
    exact truth_or cl (etaFold_sent sigma hist p s legal i) (legal i h)
  have skip (i : V) (h : ¬ CanonicalSignTable p i) :
      U (etaFold sigma hist p s (i+1)) ↔ U (etaFold sigma hist p s i) := by
    rw [etaFold_succ,if_neg h]
  constructor
  · intro htrue
    by_contra no
    let f : V → V := fun i => Code.neg (etaFold sigma hist p s i)
    haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
      unfold f Code.neg
      arith_def
    have ff (i : V) : U (f i) ↔ ¬U (etaFold sigma hist p s i) :=
      cl.neg _ (etaFold_sent sigma hist p s legal i)
    have all := definable_truth_trace θ f (n+1) (by
      intro i hi ih
      apply (ff i).mpr
      by_cases hz : i = 0
      · rw [hz,etaFold_zero,cl.neg _ sentZeroEq]
        exact not_not_intro top
      · obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left hz
        have ih' := (ff k).mp (ih k (lt_add_one _))
        by_cases hc : CanonicalSignTable p k
        · intro h
          rcases (step k hc).mp h with left|right
          · exact ih' left
          · exact no ⟨k,lt_of_add_lt_add_right hi,hc,right⟩
        · exact fun h => ih' ((skip k hc).mp h))
    exact (ff n).mp (all n (lt_add_one _)) htrue
  · rintro ⟨j,hj,hc,ht⟩
    let f : V → V := fun i => (branchImpliesP sigma hist).eval ⟪p,⟪s,⟪j,i⟫⟫⟫
    haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
      unfold f
      arith_def
    have ff {i : V} (hi : j < i) : U (f i) ↔
        (U (etaBranch sigma hist p j s) → U (etaFold sigma hist p s i)) := by
      rw [show f i = _ from branchImplies_eval sigma hist p s i j, if_neg (not_le_of_gt hi)]
      exact cl.toAtomBool.impl (legal j hc) (etaFold_sent sigma hist p s legal i)
    have all := definable_truth_trace θ f (n+1) (by
      intro i _ ih
      by_cases hp : i ≤ j
      · simpa [f,branchImplies_eval,hp] using top
      · have hi : j < i := lt_of_not_ge hp
        have hnz : i ≠ 0 := fun e => by simp [e] at hi
        obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left hnz
        apply (ff hi).mpr
        intro h
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt|rfl
        · have ih' := (ff lt).mp (ih k (lt_add_one _)) h
          by_cases hk : CanonicalSignTable p k
          · exact (step k hk).mpr (Or.inl ih')
          · exact (skip k hk).mpr ih'
        · exact (step j hc).mpr (Or.inr h))
    exact (ff hj).mp (all n (lt_add_one _)) ht

/-- Exact semantic reduction to the sole genuine prefix. This proof uses
no assertion that hist's truth expresses an actual successful history. -/
theorem truth_etaProgram_active {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (test sigma hist : Program) (p s z : V) (hs : Sent s)
    (hp : (BoundedCutoff.inclusive test).eval s = p+1)
    (legalSigma : ∀ z, CanonicalSignTable p z → Sent (sigma.eval ⟪p,z⟫))
    (legalHist : ∀ z, CanonicalSignTable p z → Sent (hist.eval ⟪p,⟪z,s⟫⟫))
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z) :
    U ((etaProgram test sigma hist).eval s) ↔
      ((U (sigma.eval ⟪p,z⟫) ∧ U (hist.eval ⟪p,⟪z,s⟫⟫)) ∨ (¬U (sigma.eval ⟪p,z⟫) ∧ U s)) := by
  rw [etaProgram_active test sigma hist s p hs hp,
    truth_etaFold cl θ sigma hist p s _ (fun y hy =>
      etaBranch_sent sigma hist p y s hs (legalSigma y hy) (legalHist y hy))]
  constructor
  · rintro ⟨y,_,hc,hb⟩
    have data := (truth_etaBranch cl sigma hist p y s hs (legalSigma y hc) (legalHist y hc)).mp hb
    rw [unique y ⟨hc,data.1⟩] at data
    exact data.2
  · intro h
    exact ⟨z,chosen.1.1,chosen.1,
      (truth_etaBranch cl sigma hist p z s hs (legalSigma z chosen.1) (legalHist z chosen.1)).mpr
        ⟨chosen.2,h⟩⟩

theorem etaProgram_primrec (test sigma hist : Program) :
    Primrec (Native.run (etaProgram test sigma hist)) := Native.run_primrec _

theorem etaProgram_sent (test sigma hist : Program) (s : V) (hs : Sent s)
    (legalSigma : ∀ p z : V, CanonicalSignTable p z → Sent (sigma.eval ⟪p,z⟫))
    (legalHist : ∀ p z : V, CanonicalSignTable p z → Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    Sent ((etaProgram test sigma hist).eval s) := by
  rcases zero_or_succ ((BoundedCutoff.inclusive test).eval s) with h|⟨p,h⟩
  · simp [etaProgram,hs,h]
  · rw [etaProgram_active test sigma hist s p hs h]
    exact etaFold_sent sigma hist p s
      (fun z hz => etaBranch_sent sigma hist p z s hs (legalSigma p z hz) (legalHist p z hz)) _

/-- Model-level eta readout, using the actual induction instance to
derive both the bounded source coding and the Θ needed to read the fold.
Still parameterized by the actual syntax generators and cutoff checker. -/
theorem truth_eta_selected {U : V → Prop} (cl : Clauses U)
    (ind : (PropSnd.Arithmetic.Object.expanded U).toStruc ⊧
      PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (test sigma hist : Program) (p s : V) (hs : Sent s)
    (hp : (BoundedCutoff.inclusive test).eval s = p+1)
    (legalSigma : ∀ z, CanonicalSignTable p z → Sent (sigma.eval ⟪p,z⟫))
    (legalHist : ∀ z, CanonicalSignTable p z → Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    ∃ z, CanonicalSignTable p z ∧ U (signedPrefix p z) ∧
      (U ((etaProgram test sigma hist).eval s) ↔
        if U (sigma.eval ⟪p,z⟫) then U (hist.eval ⟪p,⟪z,s⟫⟫) else U s) := by
  have θ : ThetaInduction U := theta_of_bounded_entries (raw_bounded_truth_table ind)
  obtain ⟨z,chosen,unique⟩ := unique_true_signedPrefix cl θ ind p
  refine ⟨z,chosen.1,chosen.2,?_⟩
  rw [truth_etaProgram_active cl θ test sigma hist p s z hs hp legalSigma legalHist chosen unique]
  by_cases h : U (sigma.eval ⟪p,z⟫) <;> simp [h]

end PropSnd.NumeralRule.PositiveHistory
