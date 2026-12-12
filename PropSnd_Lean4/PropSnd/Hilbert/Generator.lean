import PropSnd.Hilbert.ShiftProof
import PropSnd.Arithmetic.PrimitiveRecursive
import PropSnd.Witness.Functional

/-! An explicit primitive recursive generator for the numeral selection proof
(paper II, Lemma 2.1). Vectors contain Hilbert lines over the original internal
sentence codes. The initial, unused accumulator is zero in both prefix loops. -/
namespace PropSnd.Hilbert.Generator
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic Code ProofCode ShiftProof
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

private theorem eval_anchor (b : Program) (x : V) : (Program.anchors b).eval x = E (b.eval x) := by
  simp [Program.anchors, E, factorial]

/-- A branch either extracts the selected entry, or follows the wrong row to
the negative endpoint and derives the selected entry by contradiction. -/
def branchP (s a i : Program) : Program :=
  let b := Program.length s
  let t := Program.num a
  let e := Program.anchors b
  let g := Program.guardN b t i (.window b)
  let zq := Program.marker b (.plus b (.call .factor b))
  let goal := Program.entry s a
  .condEq a i (rowGoodP e g goal)
    (rowBadP e g (.entry s i) goal
      (impossibleP e g zq goal (wrongEndpointP b a i)
        (projRightP (.marker b b) (.neg zq))))

theorem branch_ok (s a i : V) (hs : SentSeq s) (ha : a < len s) (hi : i < len s) :
    HProof Γ ((branchP (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))).eval ⟪s,⟪a,i⟫⟫)
      (Code.imp (Code.and (E (len s)) (Row s (num a) i)) (nth s a)) := by
  simp only [branchP, Program.eval_condEq, Program.eval_fst, Program.eval_arg, Program.eval_snd,
    pi₁_pair, pi₂_pair, eval_rowGoodP, eval_rowBadP, eval_impossibleP, eval_projRightP,
    eval_anchor, interpretGuard, Program.eval_length, interp_num, interp_H, Program.eval_entry,
    interp_z, Program.eval_plus, Program.eval_call, interp_neg, eval_wrongEndpointP]
  split
  · next h => subst i; exact rowGood_ok _ _ _
  · next h =>
      refine rowBad_ok _ _ _ _ ?_
      refine impossible_ok _ _ _ _ ?_ ?_
      · exact wrongEndpoint_ok ha hi h
      · exact projRight_ok _ _

private theorem branch_at (s a i : Program) (x : V)
    (hs : SentSeq (s.eval x)) (ha : a.eval x < len (s.eval x)) (hi : i.eval x < len (s.eval x)) :
    HProof Γ ((branchP s a i).eval x)
      (Code.imp (Code.and (E (len (s.eval x))) (Row (s.eval x) (num (a.eval x)) (i.eval x)))
        (nth (s.eval x) (a.eval x))) := by
  simpa only [branchP, Program.eval_condEq, Program.eval_fst, Program.eval_arg, Program.eval_snd,
    pi₁_pair, pi₂_pair, eval_rowGoodP, eval_rowBadP, eval_impossibleP, eval_projRightP,
    eval_anchor, interpretGuard, Program.eval_length, interp_num, interp_H, Program.eval_entry,
    interp_z, Program.eval_plus, Program.eval_call, interp_neg, eval_wrongEndpointP]
    using branch_ok (Γ := Γ) _ _ _ hs ha hi

private def collectCore : Program :=
  let s := Program.fst Program.par
  let a := Program.snd Program.par
  let t := Program.num a
  let n := Program.k
  let next := branchP s a n
  .recN .zero <| .condEq n .zero next
    (orCasesP (.anchors (.length s)) (.entry s a) (.matrixN s t n) (.row s t n) Program.acc next)

private def injectCore : Program :=
  let s := Program.fst Program.par
  let a := Program.snd Program.par
  let n := Program.k
  let t := Program.num a
  let r := Program.row s t n
  let m := Program.matrixN s t n
  .recN .zero <| .condEq n a
    (.condEq n .zero (identityP r) (injRightP m r))
    (transP (.row s t a) m (.disj m r) Program.acc (injLeftP m r))

private noncomputable def collect (s a n : V) := collectCore.eval ⟪n,⟪s,a⟫⟫
private noncomputable def injectRow (s a n : V) := injectCore.eval ⟪n,⟪s,a⟫⟫

private theorem collect_ok {s a : V} (hs : SentSeq s) (ha : a < len s) (n : V)
    (hn : 0 < n) (hb : n ≤ len s) :
    HProof Γ (collect s a n) (Code.imp (Code.and (E (len s)) (Mx s (num a) n)) (nth s a)) := by
  induction n using paInd
  · unfold collect; arith_def
  case z => simp at hn
  case step n ih =>
    have lt := succ_le_iff_lt.mp hb
    have br := branch_at (Γ := Γ) (.fst Program.par) (.snd Program.par) Program.k
      ⟪n,⟪collect s a n,⟪s,a⟫⟫⟫ (by simpa [Program.par] using hs)
      (by simpa [Program.par] using ha) (by simpa [Program.par, Program.k] using lt)
    simp only [Program.par, Program.k, Program.eval_fst, Program.eval_snd, Program.eval_arg,
      pi₁_pair, pi₂_pair] at br
    unfold collect collectCore
    rw [Program.eval_rec_succ, Mx_succ]
    simp only [Program.eval_condEq, Program.k, Program.acc, Program.par, Program.eval_arg,
      Program.eval_fst, Program.eval_snd, pi₁_pair, pi₂_pair, Program.eval_zero,
      eval_orCasesP, eval_anchor, Program.eval_length, Program.eval_entry, interpretMatrix, interp_row, interp_num]
    by_cases h : n = 0
    · rw [if_pos h, if_pos h]; exact br
    · rw [if_neg h, if_neg h]
      exact orCases_ok _ _ _ _ (ih (pos_iff_ne_zero.mpr h) lt.le) br

private theorem inject_ok {s : V} (hs : SentSeq s) (a n : V) (ha : a < n) :
    HProof Γ (injectRow s a n) (Code.imp (Row s (num a) a) (Mx s (num a) n)) := by
  induction n using paInd
  · unfold injectRow Row; arith_def
  case z => simp at ha
  case step n ih =>
    unfold injectRow injectCore
    rw [Program.eval_rec_succ, Mx_succ]
    simp only [Program.eval_condEq, Program.k, Program.acc, Program.par, Program.eval_arg,
      Program.eval_fst, Program.eval_snd, pi₁_pair, pi₂_pair, Program.eval_zero, eval_identityP,
      eval_injRightP, eval_transP, eval_injLeftP, interp_num, interp_or, interp_row, interpretMatrix]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with h | rfl
    · have hn := ne_of_gt (lt_of_le_of_lt (zero_le _) h)
      rw [if_neg (ne_of_gt h), if_neg hn]
      exact trans_ok _ _ _ (ih h) (injLeft_ok _ _)
    · rw [if_pos rfl]
      by_cases h : a = 0
      · rw [if_pos h, if_pos h]; exact identity_ok _
      · rw [if_neg h, if_neg h]; exact injRight_ok _ _

/-- Input is the pair of an internal sentence list and an index. -/
def certificate : Program :=
  let s := Program.fst .arg
  let a := Program.snd .arg
  let b := Program.length s
  let t := Program.num a
  let g := Program.guardN b t a (.window b)
  let m := Program.matrixN s t b
  let goal := Program.entry s a
  let inp := Program.pair b .arg
  finishP (.anchors b) m goal (.call collectCore inp)
    (transP goal (.row s t a) m (attachP g goal (diagonalP b a (.window b))) (.call injectCore inp))

theorem certificate_ok (s a : V) (hs : SentSeq s) (ha : a < len s) :
    HProof Γ (certificate.eval ⟪s,a⟫) (Θ s a) := by
  rw [theta_eq _ _ hs]
  simp only [certificate, eval_finishP, eval_transP, eval_attachP, eval_diagonalP, eval_anchor,
    Program.eval_length, Program.eval_fst, Program.eval_snd, Program.eval_arg, Program.eval_pair,
    Program.eval_call, pi₁_pair, pi₂_pair, interp_H, interpretGuard, interpretMatrix, interp_row,
    Program.eval_entry, interp_num]
  refine finish_ok _ _ _ ?_ ?_
  · exact collect_ok hs ha _ (lt_of_le_of_lt (zero_le _) ha) le_rfl
  · refine trans_ok _ _ _ ?_ ?_
    · exact attach_ok _ _ (diagonal_ok _ _ _)
    · exact inject_ok hs _ _ ha

/-- The numerical function itself, executable on standard inputs. -/
def generate := Native.run certificate

theorem generate_primrec : Nat.Primrec generate :=
  Primrec.nat_iff.mp (Native.run_primrec certificate)

def acceptanceFor (P : Program) : Sentence ℒₒᵣ :=
  “∀ s a, !sentenceSeqDef s → ∀ n, !lenDef n s → a < n →
     ∃ p f, !(binaryApp P) p s a ∧ !(binaryApp thetaProg) f s a ∧ !hproofDef 0 p f”

theorem pa_acceptance : 𝗣𝗔 ⊢ acceptanceFor certificate := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simpa [acceptanceFor, models_iff] using
    (fun (s a : M) (hs : SentSeq s) (ha : a < len s) => certificate_ok (Γ := 0) s a hs ha)

/-- Paper II, Lemma 2.1. A single program, with no proof or search oracle as input. -/
theorem numeralProofGenerator :
    ∃ P : Program, Nat.Primrec (Native.run P) ∧
      (𝗣𝗔 ⊢ Witness.totalSentence P.graph.val) ∧ (𝗣𝗔 ⊢ acceptanceFor P) :=
  ⟨certificate, generate_primrec, Witness.provablyFunctional_program certificate, pa_acceptance⟩

end PropSnd.Hilbert.Generator
