import PropSnd.Hilbert.Rules

/-! Concrete Hilbert proof vectors. A rule instance starts with its single
axiom line. Each detachment appends both input vectors and the conclusion.
The operations on programs and their model interpretations agree on all inputs. -/
namespace PropSnd.Hilbert.ProofCode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

instance proof_definable : Language.DefinableRel₃ ℒₒᵣ (HProof (V := V)) :=
  (show DefinedRel₃ (HProof (V := V)) hproofDef from ⟨fun v => eval_hproofDef v⟩).to_definable

noncomputable def ax (s : Scheme) (a b c d : V) : V :=
  concat 0 (s.inst Code.conn ![a,b,c,d])

def axP (s : Scheme) (a b c d : Program) : Program :=
  .snoc .zero (.call s.prog (.pair a (.pair b (.pair c d))))

@[simp] theorem eval_axP (s : Scheme) (a b c d : Program) (x : V) :
    (axP s a b c d).eval x = ax s (a.eval x) (b.eval x) (c.eval x) (d.eval x) := by
  simp only [axP, ax, Program.eval_snoc, Program.eval_zero, Program.eval_call, Program.eval_pair]
  rw [Scheme.prog_eval]
  exact congrArg (fun r => concat 0 (s.inst Code.conn r)) (comp_tuple ![_,_,_,_])

theorem ax_ok (s : Scheme) (hs : s ∈ Scheme.all) (a b c d : V)
    (ha : Sent a) (hb : Sent b) (hc : Sent c) (hd : Sent d) :
    HProof Γ (ax s a b c d) (s.inst Code.conn ![a,b,c,d]) :=
  ⟨hvalid_snoc (hvalid_zero Γ) (sent_inst _ _ (sent_params ha hb hc hd))
    (.inl ⟨s, hs, tuple ![a,b,c,d], by rw [Scheme.prog_eval, comp_tuple]⟩),
   len 0, len_concat _ _, concat_nth_len _ _⟩

noncomputable def det (major minor result : V) : V :=
  concat (appendPart major minor (len minor)) result

def detP (major minor result : Program) : Program :=
  .snoc (.call appendProg (.pair (.length minor) (.pair major minor))) result

@[simp] theorem eval_detP (p q b : Program) (x : V) :
    (detP p q b).eval x = det (p.eval x) (q.eval x) (b.eval x) := rfl

theorem det_ok {p q a b : V} (hp : HProof Γ p (Code.imp a b)) (hq : HProof Γ q a) :
    HProof Γ (det p q b) b := by
  obtain ⟨vp, i, hp, ei⟩ := hp
  obtain ⟨vq, j, hq, ej⟩ := hq
  have ip : i < len p := by simp [hp]
  have jq : j < len q := by simp [hq]
  have sb := ((sent_imp_iff a b).mp (ei ▸ (vp i ip).1)).2
  let block := appendPart p q (len q)
  have hi : i < len block := by simpa [block] using lt_of_lt_of_le ip (le_self_add : len p ≤ len p + len q)
  have hj : len p + j < len block := by simpa [block] using jq
  refine ⟨hvalid_snoc (hvalid_append vp vq) sb (.inr (.inr ⟨_, hj, _, hi, ?_⟩)),
    len block, len_concat _ _, concat_nth_len _ _⟩
  rw [appendPart_left p q _ i ip, appendPart_right p q _ j jq, ei, ej]

noncomputable def identity (p : V) : V :=
  ax Scheme.identity p 0 0 0

def identityP (p : Program) : Program :=
  axP Scheme.identity p .zero .zero .zero

@[simp] theorem eval_identityP (p : Program) (x : V) :
    (identityP p).eval x = identity (p.eval x) := by
  simp [identityP, identity]

theorem identity_ok (p : V)
    (sp : Sent p := by sentence_code)
    : HProof Γ (identity p) (Code.imp p p) :=
  ax_ok Scheme.identity (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p 0 0 0 sp sent_zero sent_zero sent_zero

noncomputable def reflexive (p : V) : V :=
  ax Scheme.reflexive p 0 0 0

def reflexiveP (p : Program) : Program :=
  axP Scheme.reflexive p .zero .zero .zero

@[simp] theorem eval_reflexiveP (p : Program) (x : V) :
    (reflexiveP p).eval x = reflexive (p.eval x) := by
  simp [reflexiveP, reflexive]

theorem reflexive_ok (p : V)
    (sp : Sent p := by sentence_code)
    : HProof Γ (reflexive p) (Code.iffCode p p) :=
  ax_ok Scheme.reflexive (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p 0 0 0 sp sent_zero sent_zero sent_zero

noncomputable def conjoin (p q proof0 proof1 : V) : V :=
  det (det (ax Scheme.conjoin p q 0 0) proof0 (Code.imp q (Code.and p q))) proof1 (Code.and p q)

def conjoinP (p q proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.conjoin p q .zero .zero) proof0 (Program.imp q (Program.conj p q))) proof1 (Program.conj p q)

@[simp] theorem eval_conjoinP (p q proof0 proof1 : Program) (x : V) :
    (conjoinP p q proof0 proof1).eval x = conjoin (p.eval x) (q.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [conjoinP, conjoin]

theorem conjoin_ok (p q : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 p)
    (h1 : HProof Γ proof1 q)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (conjoin p q proof0 proof1) (Code.and p q) :=
  det_ok (det_ok (ax_ok Scheme.conjoin (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q 0 0 sp sq sent_zero sent_zero) h0) h1

noncomputable def projLeft (p q : V) : V :=
  ax Scheme.rosser₂ p q 0 0

def projLeftP (p q : Program) : Program :=
  axP Scheme.rosser₂ p q .zero .zero

@[simp] theorem eval_projLeftP (p q : Program) (x : V) :
    (projLeftP p q).eval x = projLeft (p.eval x) (q.eval x) := by
  simp [projLeftP, projLeft]

theorem projLeft_ok (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (projLeft p q) (Code.imp (Code.and p q) p) :=
  ax_ok Scheme.rosser₂ (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q 0 0 sp sq sent_zero sent_zero

noncomputable def projRight (p q : V) : V :=
  ax Scheme.projRight p q 0 0

def projRightP (p q : Program) : Program :=
  axP Scheme.projRight p q .zero .zero

@[simp] theorem eval_projRightP (p q : Program) (x : V) :
    (projRightP p q).eval x = projRight (p.eval x) (q.eval x) := by
  simp [projRightP, projRight]

theorem projRight_ok (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (projRight p q) (Code.imp (Code.and p q) q) :=
  ax_ok Scheme.projRight (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q 0 0 sp sq sent_zero sent_zero

noncomputable def injLeft (p q : V) : V :=
  ax Scheme.injLeft p q 0 0

def injLeftP (p q : Program) : Program :=
  axP Scheme.injLeft p q .zero .zero

@[simp] theorem eval_injLeftP (p q : Program) (x : V) :
    (injLeftP p q).eval x = injLeft (p.eval x) (q.eval x) := by
  simp [injLeftP, injLeft]

theorem injLeft_ok (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (injLeft p q) (Code.imp p (Code.or p q)) :=
  ax_ok Scheme.injLeft (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q 0 0 sp sq sent_zero sent_zero

noncomputable def injRight (p q : V) : V :=
  ax Scheme.injRight p q 0 0

def injRightP (p q : Program) : Program :=
  axP Scheme.injRight p q .zero .zero

@[simp] theorem eval_injRightP (p q : Program) (x : V) :
    (injRightP p q).eval x = injRight (p.eval x) (q.eval x) := by
  simp [injRightP, injRight]

theorem injRight_ok (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (injRight p q) (Code.imp q (Code.or p q)) :=
  ax_ok Scheme.injRight (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q 0 0 sp sq sent_zero sent_zero

noncomputable def trans (p q r proof0 proof1 : V) : V :=
  det (det (ax Scheme.trans p q r 0) proof0 (Code.imp (Code.imp q r) (Code.imp p r))) proof1 (Code.imp p r)

def transP (p q r proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.trans p q r .zero) proof0 (Program.imp (Program.imp q r) (Program.imp p r))) proof1 (Program.imp p r)

@[simp] theorem eval_transP (p q r proof0 proof1 : Program) (x : V) :
    (transP p q r proof0 proof1).eval x = trans (p.eval x) (q.eval x) (r.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [transP, trans]

theorem trans_ok (p q r : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp p q))
    (h1 : HProof Γ proof1 (Code.imp q r))
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HProof Γ (trans p q r proof0 proof1) (Code.imp p r) :=
  det_ok (det_ok (ax_ok Scheme.trans (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p q r 0 sp sq sr sent_zero) h0) h1

noncomputable def start (e g p proof0 : V) : V :=
  det (ax Scheme.start e g p 0) proof0 (Code.imp (Code.and e g) p)

def startP (e g p proof0 : Program) : Program :=
  detP (axP Scheme.start e g p .zero) proof0 (Program.imp (Program.conj e g) p)

@[simp] theorem eval_startP (e g p proof0 : Program) (x : V) :
    (startP e g p proof0).eval x = start (e.eval x) (g.eval x) (p.eval x) (proof0.eval x) := by
  simp [startP, start]

theorem start_ok (e g p : V) {proof0 : V}
    (h0 : HProof Γ proof0 (Code.imp e p))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HProof Γ (start e g p proof0) (Code.imp (Code.and e g) p) :=
  det_ok (ax_ok Scheme.start (by simp [Scheme.all, Scheme.base, Scheme.convenient]) e g p 0 se sg sp sent_zero) h0

noncomputable def edgeFwd (g p r proof0 proof1 : V) : V :=
  det (det (ax Scheme.edgeFwd g p r 0) proof0 (Code.imp (Code.imp g (Code.iffCode p r)) (Code.imp g r))) proof1 (Code.imp g r)

def edgeFwdP (g p r proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.edgeFwd g p r .zero) proof0 (Program.imp (Program.imp g (Program.iffCode p r)) (Program.imp g r))) proof1 (Program.imp g r)

@[simp] theorem eval_edgeFwdP (g p r proof0 proof1 : Program) (x : V) :
    (edgeFwdP g p r proof0 proof1).eval x = edgeFwd (g.eval x) (p.eval x) (r.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [edgeFwdP, edgeFwd]

theorem edgeFwd_ok (g p r : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp g p))
    (h1 : HProof Γ proof1 (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HProof Γ (edgeFwd g p r proof0 proof1) (Code.imp g r) :=
  det_ok (det_ok (ax_ok Scheme.edgeFwd (by simp [Scheme.all, Scheme.base, Scheme.convenient]) g p r 0 sg sp sr sent_zero) h0) h1

noncomputable def edgeBack (g p r proof0 proof1 : V) : V :=
  det (det (ax Scheme.edgeBack g p r 0) proof0 (Code.imp (Code.imp g (Code.iffCode p r)) (Code.imp g p))) proof1 (Code.imp g p)

def edgeBackP (g p r proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.edgeBack g p r .zero) proof0 (Program.imp (Program.imp g (Program.iffCode p r)) (Program.imp g p))) proof1 (Program.imp g p)

@[simp] theorem eval_edgeBackP (g p r proof0 proof1 : Program) (x : V) :
    (edgeBackP g p r proof0 proof1).eval x = edgeBack (g.eval x) (p.eval x) (r.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [edgeBackP, edgeBack]

theorem edgeBack_ok (g p r : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp g r))
    (h1 : HProof Γ proof1 (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HProof Γ (edgeBack g p r proof0 proof1) (Code.imp g p) :=
  det_ok (det_ok (ax_ok Scheme.edgeBack (by simp [Scheme.all, Scheme.base, Scheme.convenient]) g p r 0 sg sp sr sent_zero) h0) h1

noncomputable def impossible (e g z v proof0 proof1 : V) : V :=
  det (det (ax Scheme.impossible e g z v) proof0 (Code.imp (Code.imp e (Code.neg z)) (Code.imp (Code.and e g) v))) proof1 (Code.imp (Code.and e g) v)

def impossibleP (e g z v proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.impossible e g z v) proof0 (Program.imp (Program.imp e (Program.neg z)) (Program.imp (Program.conj e g) v))) proof1 (Program.imp (Program.conj e g) v)

@[simp] theorem eval_impossibleP (e g z v proof0 proof1 : Program) (x : V) :
    (impossibleP e g z v proof0 proof1).eval x = impossible (e.eval x) (g.eval x) (z.eval x) (v.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [impossibleP, impossible]

theorem impossible_ok (e g z v : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp (Code.and e g) z))
    (h1 : HProof Γ proof1 (Code.imp e (Code.neg z)))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sz : Sent z := by sentence_code)
    (sv : Sent v := by sentence_code)
    : HProof Γ (impossible e g z v proof0 proof1) (Code.imp (Code.and e g) v) :=
  det_ok (det_ok (ax_ok Scheme.impossible (by simp [Scheme.all, Scheme.base, Scheme.convenient]) e g z v se sg sz sv) h0) h1

noncomputable def rowGood (e g p : V) : V :=
  ax Scheme.rowGood e g p 0

def rowGoodP (e g p : Program) : Program :=
  axP Scheme.rowGood e g p .zero

@[simp] theorem eval_rowGoodP (e g p : Program) (x : V) :
    (rowGoodP e g p).eval x = rowGood (e.eval x) (g.eval x) (p.eval x) := by
  simp [rowGoodP, rowGood]

theorem rowGood_ok (e g p : V)
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HProof Γ (rowGood e g p) (Code.imp (Code.and e (Code.and g p)) p) :=
  ax_ok Scheme.rowGood (by simp [Scheme.all, Scheme.base, Scheme.convenient]) e g p 0 se sg sp sent_zero

noncomputable def rowBad (e g p v proof0 : V) : V :=
  det (ax Scheme.rowBad e g p v) proof0 (Code.imp (Code.and e (Code.and g p)) v)

def rowBadP (e g p v proof0 : Program) : Program :=
  detP (axP Scheme.rowBad e g p v) proof0 (Program.imp (Program.conj e (Program.conj g p)) v)

@[simp] theorem eval_rowBadP (e g p v proof0 : Program) (x : V) :
    (rowBadP e g p v proof0).eval x = rowBad (e.eval x) (g.eval x) (p.eval x) (v.eval x) (proof0.eval x) := by
  simp [rowBadP, rowBad]

theorem rowBad_ok (e g p v : V) {proof0 : V}
    (h0 : HProof Γ proof0 (Code.imp (Code.and e g) v))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sv : Sent v := by sentence_code)
    : HProof Γ (rowBad e g p v proof0) (Code.imp (Code.and e (Code.and g p)) v) :=
  det_ok (ax_ok Scheme.rowBad (by simp [Scheme.all, Scheme.base, Scheme.convenient]) e g p v se sg sp sv) h0

noncomputable def orCases (g e p q proof0 proof1 : V) : V :=
  det (det (ax Scheme.orCases g e p q) proof0 (Code.imp (Code.imp (Code.and g q) e) (Code.imp (Code.and g (Code.or p q)) e))) proof1 (Code.imp (Code.and g (Code.or p q)) e)

def orCasesP (g e p q proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.orCases g e p q) proof0 (Program.imp (Program.imp (Program.conj g q) e) (Program.imp (Program.conj g (Program.disj p q)) e))) proof1 (Program.imp (Program.conj g (Program.disj p q)) e)

@[simp] theorem eval_orCasesP (g e p q proof0 proof1 : Program) (x : V) :
    (orCasesP g e p q proof0 proof1).eval x = orCases (g.eval x) (e.eval x) (p.eval x) (q.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [orCasesP, orCases]

theorem orCases_ok (g e p q : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp (Code.and g p) e))
    (h1 : HProof Γ proof1 (Code.imp (Code.and g q) e))
    (sg : Sent g := by sentence_code)
    (se : Sent e := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HProof Γ (orCases g e p q proof0 proof1) (Code.imp (Code.and g (Code.or p q)) e) :=
  det_ok (det_ok (ax_ok Scheme.orCases (by simp [Scheme.all, Scheme.base, Scheme.convenient]) g e p q sg se sp sq) h0) h1

noncomputable def attach (p f proof0 : V) : V :=
  det (ax Scheme.conjoin p f 0 0) proof0 (Code.imp f (Code.and p f))

def attachP (p f proof0 : Program) : Program :=
  detP (axP Scheme.conjoin p f .zero .zero) proof0 (Program.imp f (Program.conj p f))

@[simp] theorem eval_attachP (p f proof0 : Program) (x : V) :
    (attachP p f proof0).eval x = attach (p.eval x) (f.eval x) (proof0.eval x) := by
  simp [attachP, attach]

theorem attach_ok (p f : V) {proof0 : V}
    (h0 : HProof Γ proof0 p)
    (sp : Sent p := by sentence_code)
    (sf : Sent f := by sentence_code)
    : HProof Γ (attach p f proof0) (Code.imp f (Code.and p f)) :=
  det_ok (ax_ok Scheme.conjoin (by simp [Scheme.all, Scheme.base, Scheme.convenient]) p f 0 0 sp sf sent_zero sent_zero) h0

noncomputable def finish (g c p proof0 proof1 : V) : V :=
  det (det (ax Scheme.finish g c p 0) proof0 (Code.imp (Code.imp p c) (Code.imp g (Code.iffCode c p)))) proof1 (Code.imp g (Code.iffCode c p))

def finishP (g c p proof0 proof1 : Program) : Program :=
  detP (detP (axP Scheme.finish g c p .zero) proof0 (Program.imp (Program.imp p c) (Program.imp g (Program.iffCode c p)))) proof1 (Program.imp g (Program.iffCode c p))

@[simp] theorem eval_finishP (g c p proof0 proof1 : Program) (x : V) :
    (finishP g c p proof0 proof1).eval x = finish (g.eval x) (c.eval x) (p.eval x) (proof0.eval x) (proof1.eval x) := by
  simp [finishP, finish]

theorem finish_ok (g c p : V) {proof0 proof1 : V}
    (h0 : HProof Γ proof0 (Code.imp (Code.and g c) p))
    (h1 : HProof Γ proof1 (Code.imp p c))
    (sg : Sent g := by sentence_code)
    (sc : Sent c := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HProof Γ (finish g c p proof0 proof1) (Code.imp g (Code.iffCode c p)) :=
  det_ok (det_ok (ax_ok Scheme.finish (by simp [Scheme.all, Scheme.base, Scheme.convenient]) g c p 0 sg sc sp sent_zero) h0) h1

end PropSnd.Hilbert.ProofCode
