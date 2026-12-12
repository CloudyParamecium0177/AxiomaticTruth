import PropSnd.Hilbert.ProofCode
import PropSnd.Hilbert.Certificate
import PropSnd.Arithmetic.Checks

/-! Explicit Hilbert proof generators for the left-associated guard and
the factorial shift. All loops run on arithmetic data and proof codes. -/

namespace PropSnd.Hilbert.ShiftProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open ProofCode
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

private def projectCore : Program :=
  let b := Program.fst Program.par
  let a := Program.fst (.snd Program.par)
  let i := Program.fst (.snd (.snd Program.par))
  let j := Program.snd (.snd (.snd Program.par))
  let n := Program.k
  let g := Program.guardN b (.num a) i n
  let edge := Program.guardEdge b (.num a) i n
  let goal := Program.guardEdge b (.num a) i j
  .recN .zero <| .condEq n .zero (identityP edge)
    (.condEq n j (projRightP g edge)
      (transP (.conj g edge) g goal (projLeftP g edge) Program.acc))

/-- Projection from the left-associated guard of length n onto its j-th edge. -/
def projectP (b a i j n : Program) : Program :=
  .call projectCore (.pair n (.pair b (.pair a (.pair i j))))

noncomputable def project (b a i j n : V) : V := projectCore.eval ⟪n,⟪b,⟪a,⟪i,j⟫⟫⟫⟫

@[simp] theorem eval_projectP (b a i j n : Program) (x : V) :
    (projectP b a i j n).eval x = project (b.eval x) (a.eval x) (i.eval x) (j.eval x) (n.eval x) := rfl

private theorem project_succ (b a i j n : V) :
    project b a i j (n+1) =
    let edge := Edge b (num a) i n
    let g := G b (num a) i n
    if n=0 then identity edge else if n=j then projRight g edge else
      trans (Code.and g edge) g (Edge b (num a) i j) (projLeft g edge) (project b a i j n) := by
  unfold project projectCore
  rw [Program.eval_rec_succ]
  simp [Program.k, Program.acc, Program.par]

private def diagonalCore : Program :=
  let b := Program.fst Program.par
  let a := Program.snd Program.par
  let n := Program.k
  let g := Program.guardN b (.num a) a n
  let edge := Program.guardEdge b (.num a) a n
  let proof := reflexiveP (.marker b (.plus n a))
  .recN (identityP (.eqn .zero .zero)) <| .condEq n .zero proof (conjoinP g edge Program.acc proof)

/-- Conjunction of all diagonal edge proofs. -/
def diagonalP (b a n : Program) : Program := .call diagonalCore (.pair n (.pair b a))

noncomputable def diagonal (b a n : V) : V := diagonalCore.eval ⟪n,⟪b,a⟫⟫

@[simp] theorem eval_diagonalP (b a n : Program) (x : V) :
    (diagonalP b a n).eval x = diagonal (b.eval x) (a.eval x) (n.eval x) := rfl

private theorem diagonal_zero (b a : V) : diagonal b a 0 = identity zeroEq := by
  simp [diagonal, diagonalCore, zeroEq]

private theorem diagonal_succ (b a n : V) :
    diagonal b a (n+1) =
      let pf := reflexive (z b (n+a))
      if n=0 then pf else conjoin (G b (num a) a n) (Edge b (num a) a n) (diagonal b a n) pf := by
  unfold diagonal diagonalCore
  rw [Program.eval_rec_succ]
  simp [Program.k, Program.acc, Program.par]

private def walkCore : Program :=
  let bp := Program.fst .arg
  let ap := Program.fst (.snd .arg)
  let ip := Program.snd (.snd .arg)
  let base := startP (.anchors bp) (.guardN bp (.num ap) ip (.window bp)) (.marker bp bp)
    (projLeftP (.marker bp bp) (.neg (.marker bp (.plus bp (.call .factor bp)))))
  let b := Program.fst Program.par
  let a := Program.fst (.snd Program.par)
  let i := Program.snd (.snd Program.par)
  let lt := Program.testLt i a
  let m := Program.condEq lt .one i a
  let d := Program.condEq lt .one (.minus a i) (.minus i a)
  let v := Program.plus b (.times d Program.k)
  let s := Program.minus v m
  let g := Program.guardN b (.num a) i (.window b)
  let ctx := Program.conj (.anchors b) g
  let edge := Program.guardEdge b (.num a) i s
  let pf := transP ctx g edge (projRightP (.anchors b) g) (projectP b a i s (.window b))
  let l := Program.marker b (.plus s a)
  let r := Program.marker b (.plus s i)
  .recN base <| .condEq lt .one (edgeBackP ctx l r Program.acc pf)
    (edgeFwdP ctx l r Program.acc pf)

private noncomputable def walkCode (b a i n : V) : V := walkCore.eval ⟪n,⟪b,⟪a,i⟫⟫⟫

/-- On a wrong row take exactly b! / |a-i| steps. -/
def wrongEndpointP (b a i : Program) : Program :=
  let d := Program.condEq (.testLt i a) .one (.minus a i) (.minus i a)
  .call walkCore (.pair (.quot (.call .factor b) d) (.pair b (.pair a i)))

noncomputable def wrongEndpoint (b a i : V) : V :=
  walkCode b a i (factorial b / (max a i - min a i))

@[simp] theorem eval_wrongEndpointP (b a i : Program) (x : V) :
    (wrongEndpointP b a i).eval x = wrongEndpoint (b.eval x) (a.eval x) (i.eval x) := by
  by_cases h : i.eval x < a.eval x
  · simp [wrongEndpointP, wrongEndpoint, walkCode, factorial, h, min_eq_right h.le, max_eq_left h.le]
  · simp [wrongEndpointP, wrongEndpoint, walkCode, factorial, h, min_eq_left (le_of_not_gt h),
      max_eq_right (le_of_not_gt h)]

private theorem walk_zero (b a i : V) :
    walkCode b a i 0 = start (E b) (G b (num a) i (H b)) (z b b)
      (projLeft (z b b) (Code.neg (z b (b+factorial b)))) := by
  simp [walkCode, walkCore, Program.anchors, E, factorial]

private theorem walk_succ (b a i n : V) :
    walkCode b a i (n+1) =
    let v := b + (max a i - min a i)*n
    let s := v-min a i
    let g := G b (num a) i (H b)
    let ctx := Code.and (E b) g
    let pf := trans ctx g (Edge b (num a) i s) (projRight (E b) g) (project b a i s (H b))
    let l := z b (s+a)
    let r := z b (s+i)
    if i<a then edgeBack ctx l r (walkCode b a i n) pf else edgeFwd ctx l r (walkCode b a i n) pf := by
  unfold walkCode walkCore
  rw [Program.eval_rec_succ]
  by_cases h : i<a
  · simp [Program.k, Program.par, Program.acc, Program.anchors, E, factorial, h,
      min_eq_right h.le, max_eq_left h.le]
  · simp [Program.k, Program.par, Program.acc, Program.anchors, E, factorial, h,
      min_eq_left (le_of_not_gt h), max_eq_right (le_of_not_gt h)]

theorem project_ok (b a i j n : V) (hj : j < n) :
    HProof Γ (project b a i j n) (imp (G b (num a) i n) (Edge b (num a) i j)) := by
  induction n using paInd
  · unfold project G; arith_def
  case z => simp at hj
  case step n ih =>
    rw [project_succ, G_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with lt | rfl
    · have hn := ne_of_gt (lt_of_le_of_lt (zero_le _) lt)
      simp only [if_neg hn, if_neg (ne_of_gt lt)]
      exact trans_ok _ _ _ (projLeft_ok _ _) (ih lt)
    · by_cases e : j=0
      · simp only [if_pos e]
        exact identity_ok _
      · simp only [if_neg e, ↓reduceIte]
        exact projRight_ok _ _

theorem diagonal_ok (b a n : V) : HProof Γ (diagonal b a n) (G b (num a) a n) := by
  induction n using paInd
  · unfold diagonal G; arith_def
  case z =>
    rw [G_zero, diagonal_zero]
    exact identity_ok zeroEq
  case step n ih =>
    have edge : HProof Γ (reflexive (z b (n+a))) (Edge b (num a) a n) := by
      rw [edge_num]
      exact reflexive_ok _
    rw [diagonal_succ, G_succ]
    by_cases h : n=0
    · simp only [if_pos h]; exact edge
    · simp only [if_neg h]; exact conjoin_ok _ _ ih edge

private theorem proofAlong (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f]
    (prem ctx b d t : V) :
    Language.DefinablePred ℒₒᵣ (fun j => j ≤ t → HProof prem (f j) (imp ctx (z b (b+d*j)))) := by
  arith_def

theorem wrongEndpoint_ok {b a i : V} (ha : a < b) (hi : i < b) (hne : a ≠ i) :
    HProof Γ (wrongEndpoint b a i) (imp (Code.and (E b) (G b (num a) i (H b)))
      (z b (b+factorial b))) := by
  let g := G b (num a) i (H b)
  let ctx := Code.and (E b) g
  have sg : Sent g := sentG _ _ _ _
  have sc : Sent ctx := sentAnd _ _ (sentE _) sg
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
  haveI : Language.DefinableFunction₁ ℒₒᵣ (walkCode b a i) := by
    change Language.DefinableFunction₁ _ (fun j : V => walkCore.eval ⟪j,⟪b,⟪a,i⟫⟫⟫)
    definability
  have reach (j : V) : j ≤ t → HProof Γ (walkCode b a i j) (imp ctx (z b (b+d*j))) := by
    induction j using paInd
    · exact proofAlong (walkCode b a i) Γ ctx b d t
    case z =>
      intro _
      simp only [walk_zero, mul_zero, add_zero]
      exact start_ok _ _ _ (projLeft_ok _ _)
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
      let pf := trans ctx g (Edge b (num a) i s) (projRight (E b) g) (project b a i s (H b))
      have edge : HProof Γ pf (imp ctx (Edge b (num a) i s)) :=
        trans_ok _ _ _ (projRight_ok _ _) (project_ok b a i s _ sh)
      rw [edge_num] at edge
      rw [walk_succ, mul_add, mul_one, ←add_assoc]
      change HProof Γ
        (if i<a then edgeBack ctx (z b (s+a)) (z b (s+i)) (walkCode b a i j) pf
                else edgeFwd ctx (z b (s+a)) (z b (s+i)) (walkCode b a i j) pf)
        (imp ctx (z b (v+d)))
      by_cases al : i<a
      · have l : s+i=v := by simpa [m,min_eq_right al.le] using ev
        have r : s+a=v+d := by simpa [max_eq_left al.le] using ev'
        rw [if_pos al, l, r]
        rw [l,r] at edge
        exact edgeBack_ok _ _ _ (ih hj.le) edge
      · have ia := le_of_not_gt al
        have l : s+a=v := by simpa [m,min_eq_left ia] using ev
        have r : s+i=v+d := by simpa [max_eq_right ia] using ev'
        rw [if_neg al,l,r]
        rw [l,r] at edge
        exact edgeFwd_ok _ _ _ (ih hj.le) edge
  change HProof Γ (walkCode b a i (factorial b / d)) (imp ctx (z b (b+factorial b)))
  rw [div, ht]
  exact reach t le_rfl

end PropSnd.Hilbert.ShiftProof
