import PropSnd.Reflection.GlobalNamedValuation

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open PropSnd.Hilbert.Simul
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def allStep (test : Program) : Program :=
  .condEq (.call test (.pair Program.par Program.k)) .one Program.acc .zero

/-- Quantification over an internally finite arithmetic interval, without
allowing a truth predicate in the program. -/
private def allP (test n data : Program) : Program :=
  .loop n data .one (allStep test)

private theorem allP_eval (test n data : Program) (u : V) :
    (allP test n data).eval u = 1 ↔
      ∀ i < n.eval u, test.eval ⟪data.eval u,i⟫ = 1 := by
  let f := Program.recN .one (allStep test)
  let t := data.eval u
  change f.eval ⟪n.eval u,t⟫ = 1 ↔ _
  generalize n.eval u = l
  induction l using paInd
  · dsimp [f, t]
    arith_def
  case z => simp [f]
  case step l ih =>
    rw [show f.eval ⟪l+1,t⟫ = (if test.eval ⟪t,l⟫ = 1 then f.eval ⟪l,t⟫ else 0) by
      unfold f
      rw [Program.eval_rec_succ]
      simp [allStep, Program.par, Program.k, Program.acc]]
    by_cases h : test.eval ⟪t,l⟫ = 1
    · simp only [h, if_true, ih]
      constructor
      · intro prev i hi
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
        · exact prev i hlt
        · exact h
      · intro hall i hi
        exact hall i (lt_trans hi (by simp))
    · simp only [h, if_false, zero_ne_one, false_iff]
      exact fun hall => h (hall l (by simp))

private def repeatedP (b g : Program) : Program :=
  .loop g b .zero (.plus (.pair Program.par Program.acc) .one)

private theorem repeatedP_eval (b g : Program) (u : V) :
    (repeatedP b g).eval u = repeatVec (b.eval u) (g.eval u) := by
  let f := Program.recN .zero (.plus (.pair Program.par Program.acc) .one)
  let t := b.eval u
  change f.eval ⟪g.eval u,t⟫ = repeatVec t (g.eval u)
  generalize g.eval u = n
  induction n using paInd
  · dsimp [f,t]
    arith_def
  case z => simp [f]
  case step n ih =>
    unfold f
    rw [Program.eval_rec_succ]
    simpa [Program.par, Program.acc, repeatVec_succ, adjoin_def, f] using ih

private def pt : Program := .fst .arg
private def ix : Program := .snd .arg
private def i0 (p : Program) : Program := .fst p
private def i1 (p : Program) : Program := .fst (.snd p)
private def i2 (p : Program) : Program := .fst (.snd (.snd p))
private def i3 (p : Program) : Program := .fst (.snd (.snd (.snd p)))
private def i4 (p : Program) : Program := .snd (.snd (.snd (.snd p)))

private def boundedLeTest : Program :=
  .condEq (.minus (.entry (.snd pt) ix) (.fst pt)) .zero .one .zero

private def vectorMaskP (b g e : Program) : Program :=
  .condEq (.length e) g (allP boundedLeTest g (.pair b e)) .zero

private theorem vectorMaskP_eval (b g e : Program) (u : V) :
    (vectorMaskP b g e).eval u = 1 ↔ namedVector (b.eval u) (g.eval u) (e.eval u) := by
  unfold vectorMaskP
  by_cases h : len (e.eval u) = g.eval u
  · simp only [Program.eval_condEq, Program.eval_length, h, if_true]
    rw [allP_eval]
    simp [boundedLeTest, pt, ix, namedVector, h]
  · simp [h, namedVector]

/-- Inner row test on ⟪b,⟪k,⟪e,w⟫⟫⟫: below k, the value is
strictly less than b; at and above k, the two value vectors agree. -/
private def extensionTest : Program :=
  .condEq (.minus (i1 pt) ix) .zero
    (.condEq (.entry (.fst (.snd (.snd pt))) ix) (.entry (.snd (.snd (.snd pt))) ix) .one .zero)
    (.condEq (.minus (i0 pt) (.entry (.snd (.snd (.snd pt))) ix)) .zero .zero .one)

private def extensionMaskP (b g k e w : Program) : Program :=
  .condEq (vectorMaskP b g w) .one
    (allP extensionTest g (.pair b (.pair k (.pair e w)))) .zero

private theorem extensionTest_eval (b k e w i : V) :
    extensionTest.eval ⟪⟪b,⟪k,⟪e,w⟫⟫⟫,i⟫ = 1 ↔
      (i < k → nth w i < b) ∧ (k ≤ i → nth w i = nth e i) := by
  by_cases h : i < k
  · have hne : ¬ k ≤ i := not_le_of_gt h
    simp [extensionTest, i0, i1, pt, ix, h, hne]
  · have hle : k ≤ i := le_of_not_gt h
    simp [extensionTest, i0, i1, pt, ix, h, hle, eq_comm]

private theorem extensionMaskP_eval (b g k e w : Program) (u : V) :
    (extensionMaskP b g k e w).eval u = 1 ↔
      namedExtension (b.eval u) (g.eval u) (k.eval u) (e.eval u) (w.eval u) := by
  unfold extensionMaskP
  by_cases h : (vectorMaskP b g w).eval u = 1
  · simp only [Program.eval_condEq, Program.eval_one, h, if_true]
    rw [allP_eval]
    have hw := (vectorMaskP_eval b g w u).mp h
    simp only [Program.eval_pair, extensionTest_eval]
    constructor
    · intro hall
      exact ⟨hw, fun i hi => (hall i hi).1, fun i hi => (hall i hi).2⟩
    · intro he i hi
      exact ⟨he.2.1 i hi, he.2.2 i hi⟩
  · have hw := mt (vectorMaskP_eval b g w u).mpr h
    simp [h, namedExtension, hw]

private def quoteTrue : Program := .eqn .zero .zero

private theorem quoteTrue_eval (x : V) : quoteTrue.eval x = (zeroEq : V) := by
  simp [quoteTrue, Program.eqn, Program.tag, zeroEq, Code.eqn]

private theorem quoteTrue_sent : Sent (zeroEq : V) := by
  intro x r
  simp [zeroEq]

private def packedB (x : Program) : Program := i0 x
private def packedG (x : Program) : Program := i1 x
private def packedP (x : Program) : Program := i2 x
private def packedK (x : Program) : Program := .snd (.snd (.snd x))

-- Inputs to an extension row: ⟪⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫,w⟫.
private def innerReadP : Program :=
  namedReaderP (packedP (.fst pt)) (namedEnvP (packedG (.fst pt)) ix)

private def extensionRowsP : Program :=
  let x := .fst pt
  .condEq (extensionMaskP (packedB x) (packedG x) (packedK x) (.snd pt) ix)
    .one innerReadP quoteTrue

private def extensionCapP (x : Program) : Program :=
  .plus (repeatedP (packedB x) (packedG x)) .one

private noncomputable def extensionBox (b g p k e : V) : V :=
  namedBox extensionRowsP (repeatVec b g + 1) ⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫

open scoped Classical in
private theorem extensionRows_eval (b g p k e w : V) :
    extensionRowsP.eval ⟪⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫,w⟫ =
      if namedExtension b g k e w then close p (Witness.restr (namedEnv g w) (fvl p))
      else zeroEq := by
  classical
  have hcheck := extensionMaskP_eval (packedB (.fst pt)) (packedG (.fst pt))
    (packedK (.fst pt)) (.snd pt) ix (⟪⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫,w⟫ : V)
  simp only [packedB, packedG, packedK, i0, i1, pt, ix, Program.eval_fst,
    Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair] at hcheck
  unfold extensionRowsP
  rw [Program.eval_condEq, Program.eval_one, quoteTrue_eval]
  simp only [packedB, packedG, packedK, i0, i1, pt, ix] at hcheck ⊢
  simp only [hcheck]
  simp [innerReadP, namedReaderP_eval, namedEnvP_eval, packedP, packedG, i1, i2, pt, ix]

private theorem extensionBox_sent (b g p k e : V) :
    Sent (extensionBox b g p k e) := by
  apply namedBox_sent
  intro w _
  rw [extensionRows_eval]
  split
  · exact sent_close (legal_restr _ _)
  · exact quoteTrue_sent

private theorem extensionBox_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (b g p k e : V) :
    T (extensionBox b g p k e) ↔
      ∀ w, namedExtension b g k e w → Dx (Dof T) p (namedEnv g w) := by
  unfold extensionBox
  have legal : ∀ w < repeatVec b g + 1, Sent (extensionRowsP.eval ⟪⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫,w⟫) := by
    intro w _
    rw [extensionRows_eval]
    split
    · exact sent_close (legal_restr _ _)
    · exact quoteTrue_sent
  rw [namedBox_truth cl od _ _ _ legal]
  constructor
  · intro h w hw
    have ht := h w (lt_succ_iff_le.mpr (namedVector_le hw.1))
    rw [extensionRows_eval, if_pos hw] at ht
    exact ⟨legal_restr _ _, ht⟩
  · intro h w _
    rw [extensionRows_eval]
    split
    · rename_i hw
      exact (h w hw).2
    · exact cl.toAtomBool.atomTrue

private def prefixReadP : Program :=
  namedReaderP (.call namedFixedP (.pair (packedK pt) (.pair (packedG pt)
    (.pair (packedB pt) (packedP pt))))) (namedEnvP (packedG pt) ix)

private def agreementRowsP : Program :=
  .condEq (vectorMaskP (packedB pt) (packedG pt) ix) .one
    (.iffCode prefixReadP (namedBoxP extensionRowsP (extensionCapP pt) .arg)) quoteTrue

open scoped Classical in
private theorem agreementRows_eval (b g p k e : V) :
    agreementRowsP.eval ⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫ =
      if namedVector b g e then
        iffCode (close (namedFixedPrefix g b p k)
          (Witness.restr (namedEnv g e) (fvl (namedFixedPrefix g b p k))))
          (extensionBox b g p k e)
      else zeroEq := by
  classical
  have hc := vectorMaskP_eval (packedB pt) (packedG pt) ix (⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫ : V)
  simp only [packedB, packedG, i0, i1, pt, ix, Program.eval_fst,
    Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair] at hc
  unfold agreementRowsP
  rw [Program.eval_condEq, Program.eval_one, quoteTrue_eval]
  simp only [packedB, packedG, i0, i1, pt, ix]
  simp only [hc]
  simp [prefixReadP, namedReaderP_eval, namedBoxP_eval, extensionCapP, repeatedP_eval,
    namedEnvP_eval, packedB, packedG, packedP, packedK, i0, i1, i2, pt, ix,
    namedFixedPrefix, extensionBox, Program.iffCode, Program.conj, Program.imp,
    Program.neg, Program.tag]
  rfl

/-- Exact truth, at all vector environments, for the real fixed-bound code. -/
def namedAgreement (T : V → Prop) (b g p k : V) : Prop :=
  ∀ e, namedVector b g e →
    (Dx (Dof T) (namedFixedPrefix g b p k) (namedEnv g e) ↔
      ∀ w, namedExtension b g k e w → Dx (Dof T) p (namedEnv g w))

private theorem agreementBox_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (b g p k : V) :
    T (namedBox agreementRowsP (repeatVec b g + 1) ⟪b,⟪g,⟪p,k⟫⟫⟫) ↔
      namedAgreement T b g p k := by
  rw [namedBox_truth cl od]
  · have heval (e : V) (he : namedVector b g e) :
        T (agreementRowsP.eval ⟪⟪b,⟪g,⟪p,k⟫⟫⟫,e⟫) ↔
        (Dx (Dof T) (namedFixedPrefix g b p k) (namedEnv g e) ↔
          ∀ w, namedExtension b g k e w → Dx (Dof T) p (namedEnv g w)) := by
      rw [agreementRows_eval, if_pos he,
        cl.toAtomBool.bicond (sent_close (legal_restr _ _)) (extensionBox_sent b g p k e),
        extensionBox_truth cl od]
      simp [Dx, Dof, legal_restr]
    constructor
    · intro h e he
      exact (heval e he).mp (h e (lt_succ_iff_le.mpr (namedVector_le he)))
    · intro h e _
      by_cases he : namedVector b g e
      · exact (heval e he).mpr (h e he)
      · rw [agreementRows_eval, if_neg he]
        exact cl.toAtomBool.atomTrue
  · intro e _
    rw [agreementRows_eval]
    split
    · exact sentIff _ _ (sent_close (legal_restr _ _)) (extensionBox_sent b g p k e)
    · exact quoteTrue_sent

private theorem agreement_zero (T : V → Prop) (b g p : V) :
    namedAgreement T b g p 0 := by
  intro e he
  simp [namedExtension_zero he]

private theorem agreement_step {T : V → Prop} (cs : CSClauses (Dof T))
    {b g p k : V} (hk : k < g) (ih : namedAgreement T b g p k) :
    namedAgreement T b g p (k+1) := by
  intro e he
  rw [namedFixedPrefix_succ, dx_namedBall cs (show g+1 ≠ k from
    ne_of_gt (lt_trans hk (by simp)))]
  have row (a : V) (ha : a < b) :
      Dx (Dof T) (namedFixedPrefix g b p k) (concat (namedEnv g e) ⟪k,a⟫) ↔
        ∀ w, namedExtension b g k (vectorUpdate e k a) w → Dx (Dof T) p (namedEnv g w) :=
    (Dx_congr _ (fun i _ => (namedEnv_lookup_update he.1 hk i).symm)).trans
      (ih _ (namedVector_update he ha.le))
  constructor
  · intro h w hw
    obtain ⟨a,ha,haw⟩ := (namedExtension_succ he hk).mp hw
    exact (row a ha).mp (h a ha) w haw
  · intro h a ha
    exact (row a ha).mpr (fun w hw => h w ((namedExtension_succ he hk).mpr ⟨a,ha,hw⟩))

private def chartP : Program :=
  let x : Program := .pair (i0 pt) (.pair (i1 pt) (.pair (.snd (.snd pt)) ix))
  namedBoxP agreementRowsP (extensionCapP x) x

private theorem chartP_eval (b g p k : V) :
    chartP.eval ⟪⟪b,⟪g,p⟫⟫,k⟫ =
      namedBox agreementRowsP (repeatVec b g + 1) ⟪b,⟪g,⟪p,k⟫⟫⟫ := by
  simp [chartP, namedBoxP_eval, extensionCapP, repeatedP_eval,
    packedB, packedG, i0, i1, pt, ix]

/-- The PA-coded fixed-bound prefix computes the correct finite valuation
quantifier at *every internal depth* k≤g. The iteration uses the actual CT₀
truth trace on a PA-coded chart rather than external induction on syntax. -/
theorem namedFixedPrefix_chart {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : Clauses T) (od : OuterDisj T) (ind : ThetaInduction T)
    {b g p k : V} (hkg : k ≤ g) : namedAgreement T b g p k := by
  have row (i : V) : T (chartP.eval ⟪⟪b,⟪g,p⟫⟫,i⟫) ↔ namedAgreement T b g p i :=
    by rw [chartP_eval, agreementBox_truth cl od]
  apply (row k).mp
  apply namedProgramTrace ind
  · exact (row 0).mpr (agreement_zero T b g p)
  · intro i hi hrow
    apply (row (i+1)).mpr
    apply agreement_step (Dof_clauses ((wclauses_num_iff T).mpr cl)) (lt_of_lt_of_le hi hkg)
    exact (row i).mp hrow


private theorem dx_closed {T : V → Prop} {f : V} (hs : Sent f) (e : V) :
    Dx (Dof T) f e ↔ T f := by
  have hlen : len (fvl f) = 0 := by
    by_contra hn
    have hfree := fvl_free (f := f) (i := 0) (lt_of_le_of_ne (zero_le _) (Ne.symm hn))
    exact ((freeIn_iff_zero _ _).mp hfree) (hs _ 0)
  simp [Dx, Dof, legal_restr, close, simul, hlen]

/-- Taking the full internal prefix yields ordinary bounded universal
quantification over actual canonical assignments to every value slot. -/
theorem oldFixedBound_truth {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : Clauses T) (od : OuterDisj T) (ind : ThetaInduction T)
    (g b p : V) (hp : ∀ x r, g ≤ x → replace x r p = p) :
    T (namedFixedPrefix g b p g) ↔
      ∀ w, len w = g → (∀ i < g, nth w i < b) → Dx (Dof T) p (namedEnv g w) := by
  have hs := sentInstance (oldBoundClosure_sent g p hp) b
  change Sent (replace g (num b) (namedOpenPrefix g p g)) at hs
  rw [namedOpenPrefix_instance g p b g le_rfl, hp _ _ le_rfl] at hs
  have he : namedVector b g (repeatVec b g) := by
    constructor
    · simp
    · intro i hi
      show nth (repeatVec b g) i ≤ b
      rw [nth_repeatVec b g hi]
  rw [← dx_closed (T := T) hs (namedEnv g (repeatVec b g))]
  rw [namedFixedPrefix_chart cl od ind (b := b) (g := g) (p := p) (k := g) le_rfl _ he]
  constructor
  · intro h w hl hv
    exact h w ⟨⟨hl, fun i hi => (hv i hi).le⟩, fun i hi _ => hv i hi,
      fun i hi hgi => absurd hi (not_lt_of_ge hgi)⟩
  · intro h w hw
    exact h w hw.1.1 (fun i hi => hw.2.1 i hi hi)

/-- Exact semantics of the single old bound-closure sentence. -/
theorem oldBoundClosure_boundedValuations {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : Clauses T) (od : OuterDisj T) (ind : ThetaInduction T)
    (g p : V) (hp : ∀ x r, g ≤ x → replace x r p = p) :
    T (oldBoundClosure g p) ↔
      ∀ b w, len w = g → (∀ i < g, nth w i < b) → Dx (Dof T) p (namedEnv g w) := by
  rw [oldBoundClosure_truth cl g p hp]
  exact forall_congr' fun b => oldFixedBound_truth cl od ind g b p hp


/-- Ordinary model-internal assignment vectors are all covered; a vector
code itself supplies a bound on all its entries. -/
theorem oldBoundClosure_valuations {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (g p : V) (hp : ∀ x r, g ≤ x → replace x r p = p) :
    T (oldBoundClosure g p) ↔
      ∀ w, len w = g → Dx (Dof T) p (namedEnv g w) := by
  have od := exactDisjunctionH cl (propRefH_of_induction cl ind).sndH
  rw [oldBoundClosure_boundedValuations cl od ind g p hp]
  constructor
  · intro h w hw
    exact h (w+1) w hw (fun i _ => lt_succ_iff_le.mpr (nth_le _ _))
  · intro h _ w hw _
    exact h w hw

end PropSnd.Reflection
