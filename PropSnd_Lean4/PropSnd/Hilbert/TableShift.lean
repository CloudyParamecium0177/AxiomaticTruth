import PropSnd.Hilbert.Derived
import PropSnd.Hilbert.ProofCode
import PropSnd.Hilbert.Certificate
import PropSnd.Arithmetic.Checks

/-! The shifted-row Hilbert generators do not require the markers to be
unary-numeral equations. They only require a uniform arithmetic marker program. -/
namespace PropSnd.Hilbert.TableShift
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open ProofCode Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

def edgeP (Z a i s : Program) : Program :=
  .iffCode (.call Z (.plus s a)) (.call Z (.plus s i))

noncomputable def edge (Z : Program) (a i s : V) : V :=
  iffCode (Z.eval (s+a)) (Z.eval (s+i))

@[simp] theorem eval_edgeP (Z a i s : Program) (v : V) :
    (edgeP Z a i s).eval v = edge Z (a.eval v) (i.eval v) (s.eval v) := by
  simp [edgeP, edge]

private def guardCore (Z : Program) : Program :=
  let e := edgeP Z (.fst Program.par) (.snd Program.par) Program.k
  .recN (.imp (.eqn .zero .zero) (.eqn .zero .zero))
    (.condEq Program.k .zero e (.conj Program.acc e))

def guardP (Z a i n : Program) : Program := .call (guardCore Z) (.pair n (.pair a i))
noncomputable def guard (Z : Program) (a i n : V) : V := (guardCore Z).eval ⟪n,⟪a,i⟫⟫

@[simp] theorem eval_guardP (Z a i n : Program) (v : V) :
    (guardP Z a i n).eval v = guard Z (a.eval v) (i.eval v) (n.eval v) := rfl

@[simp] theorem guard_zero (Z : Program) (a i : V) : guard Z a i 0 = top := by
  simp [guard, guardCore, top, zeroEq]

theorem guard_succ (Z : Program) (a i n : V) :
    guard Z a i (n+1) =
      if n=0 then edge Z a i n else Code.and (guard Z a i n) (edge Z a i n) := by
  simp [guard, guardCore, Program.k, Program.acc, Program.par]

private def projectCore (Z : Program) : Program :=
  let a := Program.fst Program.par
  let i := Program.fst (.snd Program.par)
  let j := Program.snd (.snd Program.par)
  let n := Program.k
  let g := guardP Z a i n
  let e := edgeP Z a i n
  let goal := edgeP Z a i j
  .recN .zero <| .condEq n .zero (identityP e)
    (.condEq n j (projRightP g e)
      (transP (.conj g e) g goal (projLeftP g e) Program.acc))

def projectP (Z a i j n : Program) : Program :=
  .call (projectCore Z) (.pair n (.pair a (.pair i j)))
noncomputable def project (Z : Program) (a i j n : V) : V :=
  (projectCore Z).eval ⟪n,⟪a,⟪i,j⟫⟫⟫

@[simp] theorem eval_projectP (Z a i j n : Program) (v : V) :
    (projectP Z a i j n).eval v = project Z (a.eval v) (i.eval v) (j.eval v) (n.eval v) := rfl

private theorem project_succ (Z : Program) (a i j n : V) :
    project Z a i j (n+1) =
    let e := edge Z a i n
    let g := guard Z a i n
    if n=0 then identity e else if n=j then projRight g e else
      trans (Code.and g e) g (edge Z a i j) (projLeft g e) (project Z a i j n) := by
  simp [project, projectCore, Program.k, Program.acc, Program.par]

private theorem edge_sent (Z : Program) (hs : ∀ k : V, Sent (Z.eval k)) (a i s : V) :
    Sent (edge Z a i s) := by
  unfold edge
  sentence_code

private theorem guard_sent (Z : Program) (hs : ∀ k : V, Sent (Z.eval k)) (a i n : V) :
    Sent (guard Z a i n) := by
  induction n using paInd
  · unfold guard; arith_def
  case z => rw [guard_zero]; unfold top; have hh := sentZeroEq (V := V); sentence_code
  case step n ih =>
    rw [guard_succ]
    split
    · exact edge_sent Z hs a i n
    · exact sentAnd _ _ ih (edge_sent Z hs a i n)

theorem project_ok (Z : Program) (hs : ∀ k : V, Sent (Z.eval k))
    (a i j n : V) (hj : j < n) :
    HProof Γ (project Z a i j n) (imp (guard Z a i n) (edge Z a i j)) := by
  induction n using paInd
  · unfold project guard edge; arith_def
  case z => simp at hj
  case step n ih =>
    have sg := guard_sent Z hs a i n
    have se := edge_sent Z hs a i n
    have sj := edge_sent Z hs a i j
    rw [project_succ, guard_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with lt | rfl
    · have hn := ne_of_gt (lt_of_le_of_lt (zero_le _) lt)
      simp only [if_neg hn, if_neg (ne_of_gt lt)]
      exact trans_ok _ _ _ (projLeft_ok _ _) (ih lt)
    · by_cases e : j=0
      · simp only [if_pos e]
        exact identity_ok _
      · simp only [if_neg e, ↓reduceIte]
        exact projRight_ok _ _
def anchorsP (Z b : Program) : Program :=
  .conj (.call Z b) (.neg (.call Z (.plus b (.call .factor b))))

noncomputable def anchors (Z : Program) (b : V) : V :=
  Code.and (Z.eval b) (Code.neg (Z.eval (b+factorial b)))

private def walkCore (Z : Program) : Program :=
  let bp := Program.fst .arg
  let ap := Program.fst (.snd .arg)
  let ip := Program.snd (.snd .arg)
  let base := startP (anchorsP Z bp) (guardP Z ap ip (.window bp)) (.call Z bp)
    (projLeftP (.call Z bp) (.neg (.call Z (.plus bp (.call .factor bp)))))
  let b := Program.fst Program.par
  let a := Program.fst (.snd Program.par)
  let i := Program.snd (.snd Program.par)
  let lt := Program.testLt i a
  let m := Program.condEq lt .one i a
  let d := Program.condEq lt .one (.minus a i) (.minus i a)
  let v := Program.plus b (.times d Program.k)
  let s := Program.minus v m
  let g := guardP Z a i (.window b)
  let ctx := Program.conj (anchorsP Z b) g
  let edge := edgeP Z a i s
  let pf := transP ctx g edge (projRightP (anchorsP Z b) g) (projectP Z a i s (.window b))
  let l := Program.call Z (.plus s a)
  let r := Program.call Z (.plus s i)
  .recN base <| .condEq lt .one (edgeBackP ctx l r Program.acc pf)
    (edgeFwdP ctx l r Program.acc pf)

private noncomputable def walkCode (Z : Program) (b a i n : V) : V := (walkCore Z).eval ⟪n,⟪b,⟪a,i⟫⟫⟫

/-- On a wrong row take exactly b! / |a-i| steps. -/
def wrongEndpointP (Z b a i : Program) : Program :=
  let d := Program.condEq (.testLt i a) .one (.minus a i) (.minus i a)
  .call (walkCore Z) (.pair (.quot (.call .factor b) d) (.pair b (.pair a i)))

noncomputable def wrongEndpoint (Z : Program) (b a i : V) : V :=
  walkCode Z b a i (factorial b / (max a i - min a i))

@[simp] theorem eval_wrongEndpointP (Z b a i : Program) (x : V) :
    (wrongEndpointP Z b a i).eval x = wrongEndpoint Z (b.eval x) (a.eval x) (i.eval x) := by
  by_cases h : i.eval x < a.eval x
  · simp [wrongEndpointP, wrongEndpoint, walkCode, factorial, h, min_eq_right h.le, max_eq_left h.le]
  · simp [wrongEndpointP, wrongEndpoint, walkCode, factorial, h, min_eq_left (le_of_not_gt h),
      max_eq_right (le_of_not_gt h)]

private theorem walk_zero (Z : Program) (b a i : V) :
    walkCode Z b a i 0 = start (anchors Z b) (guard Z a i (H b)) (Z.eval b)
      (projLeft (Z.eval b) (Code.neg (Z.eval (b+factorial b)))) := by
  simp [walkCode, walkCore, anchorsP, anchors, factorial]

private theorem walk_succ (Z : Program) (b a i n : V) :
    walkCode Z b a i (n+1) =
    let v := b + (max a i - min a i)*n
    let s := v-min a i
    let g := guard Z a i (H b)
    let ctx := Code.and (anchors Z b) g
    let pf := trans ctx g (edge Z a i s) (projRight (anchors Z b) g) (project Z a i s (H b))
    let l := Z.eval (s+a)
    let r := Z.eval (s+i)
    if i<a then edgeBack ctx l r (walkCode Z b a i n) pf else edgeFwd ctx l r (walkCode Z b a i n) pf := by
  unfold walkCode walkCore
  rw [Program.eval_rec_succ]
  by_cases h : i<a
  · simp [Program.k, Program.par, Program.acc, anchorsP, anchors, factorial, h,
      min_eq_right h.le, max_eq_left h.le]
  · simp [Program.k, Program.par, Program.acc, anchorsP, anchors, factorial, h,
      min_eq_left (le_of_not_gt h), max_eq_right (le_of_not_gt h)]

private theorem proofAlong₂ (f q : V → V)
    [Language.DefinableFunction₁ ℒₒᵣ f] [Language.DefinableFunction₁ ℒₒᵣ q]
    (prem ctx t : V) :
    Language.DefinablePred ℒₒᵣ (fun j => j ≤ t → HProof prem (f j) (imp ctx (q j))) := by
  arith_def

theorem wrongEndpoint_ok (Z : Program) (hs : ∀ k : V, Sent (Z.eval k)) {b a i : V} (ha : a < b) (hi : i < b) (hne : a ≠ i) :
    HProof Γ (wrongEndpoint Z b a i) (imp (Code.and (anchors Z b) (guard Z a i (H b)))
      (Z.eval (b+factorial b))) := by
  let g := guard Z a i (H b)
  let ctx := Code.and (anchors Z b) g
  have sg : Sent g := guard_sent Z hs a i (H b)
  have se : Sent (anchors Z b) := sentAnd _ _ (hs b) (sentNeg _ (hs (b+factorial b)))
  have sc : Sent ctx := sentAnd _ _ se sg
  let m := min a i
  let d := max a i - m
  have mm : m ≤ max a i := (min_le_left _ _).trans (le_max_left _ _)
  have mx : max a i < b := max_lt ha hi
  have md : m < max a i := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [m,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [m,min_eq_right h.le,max_eq_left h.le] using h
  have pos : 0 < d := tsub_pos_of_lt md
  obtain ⟨t, ht⟩ := factorial_multiple b d pos ((tsub_le_self : d ≤ max a i).trans mx.le)
  have div : factorial b / d = t := by rw [ht, div_mul_right t pos]
  haveI : Language.DefinableFunction₁ ℒₒᵣ (walkCode Z b a i) := by
    change Language.DefinableFunction₁ _ (fun j : V => (walkCore Z).eval ⟪j,⟪b,⟪a,i⟫⟫⟫)
    definability
  let q (j : V) := Z.eval (b+d*j)
  haveI : Language.DefinableFunction₁ ℒₒᵣ q := by unfold q; definability
  have reach (j : V) : j ≤ t → HProof Γ (walkCode Z b a i j) (imp ctx (Z.eval (b+d*j))) := by
    induction j using paInd
    · exact proofAlong₂ (walkCode Z b a i) q Γ ctx t
    case z =>
      intro _
      simp only [walk_zero, mul_zero, add_zero]
      exact start_ok _ _ _ (projLeft_ok _ _ (hs b) (sentNeg _ (hs (b+factorial b)))) se sg (hs b)
    case step j ih =>
      intro h
      have hj : j < t := succ_le_iff_lt.mp h
      let v := b+d*j
      let s := v-m
      have mv : m ≤ v := (mm.trans mx.le).trans le_self_add
      have ev : s+m = v := tsub_add_cancel_of_le mv
      have ev' : s+max a i = v+d := by
        calc
          _ = s+(m+d) := congrArg (s+·) (add_tsub_cancel_of_le mm).symm
          _ = v+d := by rw [←add_assoc,ev]
      have vq : v < b+factorial b := by
        rw [ht]; exact add_lt_add_left (mul_lt_mul_of_pos_left hj pos) _
      have sh : s < H b := lt_trans (lt_of_le_of_lt tsub_le_self vq) (by simp [H])
      let pf := trans ctx g (edge Z a i s) (projRight (anchors Z b) g) (project Z a i s (H b))
      have edge : HProof Γ pf (imp ctx (edge Z a i s)) :=
        trans_ok _ _ _ (projRight_ok _ _ se sg) (project_ok Z hs a i s _ sh) sc sg (edge_sent Z hs a i s)
      change HProof Γ pf (imp ctx (iffCode (Z.eval (s+a)) (Z.eval (s+i)))) at edge
      rw [walk_succ, mul_add, mul_one, ←add_assoc]
      change HProof Γ
        (if i<a then edgeBack ctx (Z.eval (s+a)) (Z.eval (s+i)) (walkCode Z b a i j) pf
                else edgeFwd ctx (Z.eval (s+a)) (Z.eval (s+i)) (walkCode Z b a i j) pf)
        (imp ctx (Z.eval (v+d)))
      by_cases al : i<a
      · have l : s+i=v := by simpa [m,min_eq_right al.le] using ev
        have r : s+a=v+d := by simpa [max_eq_left al.le] using ev'
        rw [if_pos al, l, r]
        rw [l,r] at edge
        exact edgeBack_ok _ _ _ (ih hj.le) edge sc (hs (v+d)) (hs v)
      · have ia := le_of_not_gt al
        have l : s+a=v := by simpa [m,min_eq_left ia] using ev
        have r : s+i=v+d := by simpa [max_eq_right ia] using ev'
        rw [if_neg al,l,r]
        rw [l,r] at edge
        exact edgeFwd_ok _ _ _ (ih hj.le) edge sc (hs v) (hs (v+d))
  change HProof Γ (walkCode Z b a i (factorial b / d)) (imp ctx (Z.eval (b+factorial b)))
  rw [div, ht]
  exact reach t le_rfl

private def diagonalCore (Z : Program) : Program :=
  let a := Program.par
  let n := Program.k
  let pf := reflexiveP (.call Z (.plus n a))
  .recN (identityP (.eqn .zero .zero)) <|
    .condEq n .zero pf (conjoinP (guardP Z a a n) (edgeP Z a a n) Program.acc pf)

def diagonalP (Z a n : Program) : Program :=
  .call (diagonalCore Z) (.pair n a)

noncomputable def diagonal (Z : Program) (a n : V) : V :=
  (diagonalCore Z).eval ⟪n,a⟫

@[simp] theorem eval_diagonalP (Z a n : Program) (x : V) :
    (diagonalP Z a n).eval x = diagonal Z (a.eval x) (n.eval x) := rfl

private theorem diagonal_zero (Z : Program) (a : V) : diagonal Z a 0 = identity zeroEq := by
  simp [diagonal, diagonalCore, zeroEq]

private theorem diagonal_succ (Z : Program) (a n : V) :
    diagonal Z a (n+1) =
      let pf := reflexive (Z.eval (n+a))
      if n=0 then pf else conjoin (guard Z a a n) (edge Z a a n) (diagonal Z a n) pf := by
  simp [diagonal, diagonalCore, Program.k, Program.acc, Program.par]

theorem diagonal_ok (Z : Program) (hs : ∀ k : V, Sent (Z.eval k)) (a n : V) :
    HProof Γ (diagonal Z a n) (guard Z a a n) := by
  induction n using paInd
  · unfold diagonal guard; arith_def
  case z =>
    rw [guard_zero, diagonal_zero]
    exact identity_ok zeroEq
  case step n ih =>
    have h : HProof Γ (reflexive (Z.eval (n+a))) (edge Z a a n) := reflexive_ok _ (hs _)
    rw [diagonal_succ, guard_succ]
    by_cases hn : n=0
    · simp only [if_pos hn]; exact h
    · simp only [if_neg hn]
      exact conjoin_ok _ _ ih h (guard_sent Z hs a a n) (edge_sent Z hs a a n)

def wrongRowP (Z b a i p v : Program) : Program :=
  let e := anchorsP Z b
  let g := guardP Z a i (.window b)
  let z := Program.call Z (.plus b (.call .factor b))
  let pf := impossibleP e g z v (wrongEndpointP Z b a i) (projRightP (.call Z b) (.neg z))
  rowBadP e g p v pf

/-- Uniform proof script for an off-diagonal row, with arbitrary input and target
sentences. The only semantic assumptions required elsewhere are truth of the
start marker and falsity of the end marker; this generator itself is purely syntactic. -/
theorem wrongRow_ok (Z : Program) (hs : ∀ k : V, Sent (Z.eval k)) {b a i : V}
    (ha : a < b) (hi : i < b) (hne : a ≠ i) {p v : V} (hp : Sent p) (hv : Sent v)
    {w : V} {B A I P Q : Program} (hb : B.eval w = b) (haa : A.eval w = a) (hii : I.eval w = i)
    (hpp : P.eval w = p) (hvv : Q.eval w = v) :
    HProof Γ ((wrongRowP Z B A I P Q).eval w)
      (imp (Code.and (anchors Z b) (Code.and (guard Z a i (H b)) p)) v) := by
  have se : Sent (anchors Z b) := sentAnd _ _ (hs b) (sentNeg _ (hs (b+factorial b)))
  have sg : Sent (guard Z a i (H b)) := guard_sent Z hs a i (H b)
  have sz : Sent (Z.eval (b+factorial b)) := hs _
  simp [wrongRowP, anchorsP, anchors, factorial, hb, haa, hii, hpp, hvv]
  exact rowBad_ok _ _ _ _
    (impossible_ok _ _ _ _ (wrongEndpoint_ok Z hs ha hi hne)
      (projRight_ok _ _ (hs b) (sentNeg _ sz)) se sg sz hv) se sg hp hv
/-- A definable chain of available implications can be composed over its
entire internal length. No table of proof choices is assumed. -/
theorem chain_hpr (z : V → V) [Language.DefinableFunction₁ ℒₒᵣ z]
    (ctx t : V) (hc : Sent ctx) (hz : ∀ j ≤ t, Sent (z j))
    (h0 : HPr Γ (imp ctx (z 0)))
    (hstep : ∀ j < t, HPr Γ (imp (z j) (z (j+1)))) :
    HPr Γ (imp ctx (z t)) := by
  suffices h : ∀ j ≤ t, HPr Γ (imp ctx (z j)) by exact h t le_rfl
  intro j
  induction j using paInd
  · unfold HPr; arith_def
  case z => exact fun _ => h0
  case step j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨p, hp⟩ := ih hj'.le
    obtain ⟨q, hq⟩ := hstep j hj'
    exact ⟨_, trans_ok _ _ _ hp hq hc (hz j hj'.le) (hz (j+1) hj)⟩

/-- A definable chain of guarded implications can be transported to its
endpoint even when the common context and all formulas depend on parameters
from the model. -/
theorem chain_guarded_hpr (z : V → V) [Language.DefinableFunction₁ ℒₒᵣ z]
    (ctx t : V) (hc : Sent ctx) (hz : ∀ j ≤ t, Sent (z j))
    (h0 : HPr Γ (imp ctx (z 0)))
    (hstep : ∀ j < t, HPr Γ (imp ctx (iffCode (z j) (z (j+1))))) :
    HPr Γ (imp ctx (z t)) := by
  suffices h : ∀ j ≤ t, HPr Γ (imp ctx (z j)) by exact h t le_rfl
  intro j
  induction j using paInd
  · unfold HPr; arith_def
  case z => exact fun _ => h0
  case step j ih =>
    intro hj
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨p, hp⟩ := ih hj'.le
    obtain ⟨q, hq⟩ := hstep j hj'
    exact ⟨_, edgeFwd_ok _ _ _ hp hq hc (hz j hj'.le) (hz (j+1) hj)⟩
/-- Parametric version for rows laid out in arbitrary order. Membership
in the row is used only to supply the two guarded directional proofs. -/
theorem factorial_guarded_hpr (Z : V → V) [Language.DefinableFunction₁ ℒₒᵣ Z]
    (ctx : V) (hc : Sent ctx) (hs : ∀ k, Sent (Z k)) {b a i : V}
    (ha : a < b) (hi : i < b) (hne : a ≠ i) (hbase : HPr Γ (imp ctx (Z b)))
    (hforward : ∀ s < H b, HPr Γ (imp ctx (imp (Z (s+a)) (Z (s+i)))))
    (hback : ∀ s < H b, HPr Γ (imp ctx (imp (Z (s+i)) (Z (s+a))))) :
    HPr Γ (imp ctx (Z (b+factorial b))) := by
  let m := min a i
  let d := max a i - m
  have mm : m ≤ max a i := (min_le_left _ _).trans (le_max_left _ _)
  have mx : max a i < b := max_lt ha hi
  have md : m < max a i := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [m,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [m,min_eq_right h.le,max_eq_left h.le] using h
  have pos : 0 < d := tsub_pos_of_lt md
  obtain ⟨t, ht⟩ := factorial_multiple b d pos ((tsub_le_self : d ≤ max a i).trans mx.le)
  let z (j : V) := Z (b+d*j)
  haveI : Language.DefinableFunction₁ ℒₒᵣ z := by unfold z; definability
  have endProof : HPr Γ (imp ctx (z t)) :=
    chain_guarded_hpr z ctx t hc (fun _ _ => hs _) (by simpa [z] using hbase) (by
      intro j hj
      let v := b+d*j
      let s := v-m
      have mv : m ≤ v := (mm.trans mx.le).trans le_self_add
      have ev : s+m = v := tsub_add_cancel_of_le mv
      have ev' : s+max a i = v+d := by
        calc
          _ = s+(m+d) := congrArg (s+·) (add_tsub_cancel_of_le mm).symm
          _ = v+d := by rw [←add_assoc,ev]
      have vq : v < b+factorial b := by
        rw [ht]; exact add_lt_add_left (mul_lt_mul_of_pos_left hj pos) _
      have sh : s < H b := lt_trans (lt_of_le_of_lt tsub_le_self vq) (by simp [H])
      have hf := hforward s sh
      have hr := hback s sh
      change HPr Γ (imp ctx (iffCode (Z v) (Z (b+d*(j+1)))))
      rw [mul_add, mul_one, ←add_assoc]
      by_cases al : i<a
      · have l : s+i=v := by simpa [m,min_eq_right al.le] using ev
        have r : s+a=v+d := by simpa [max_eq_left al.le] using ev'
        rw [l,r] at hf hr
        exact Derived.pair hr hf hc (by have h1 := hs v; have h2 := hs (v+d); sentence_code)
          (by have h1 := hs v; have h2 := hs (v+d); sentence_code)
      · have ia := le_of_not_gt al
        have l : s+a=v := by simpa [m,min_eq_left ia] using ev
        have r : s+i=v+d := by simpa [max_eq_right ia] using ev'
        rw [l,r] at hf hr
        exact Derived.pair hf hr hc (by have h1 := hs v; have h2 := hs (v+d); sentence_code)
          (by have h1 := hs v; have h2 := hs (v+d); sentence_code))
  change HPr Γ (imp ctx (Z (b+d*t))) at endProof
  rwa [ht]
end PropSnd.Hilbert.TableShift
