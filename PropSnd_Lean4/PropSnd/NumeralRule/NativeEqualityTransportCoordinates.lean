import PropSnd.NumeralRule.NativeEqualityTransportQuantPR

namespace PropSnd.NumeralRule.NativeEqualityTransportCoordinates
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Opening the immediate child after simultaneous closed-vector
substitution. This is actual eigenvariable/fresh-name exchange on raw
codes, not a statement up to formula equivalence. -/
theorem free_lifted_subst {n w p : V}
    (hw : IsSemitermVec ℒₒᵣ n 0 w) (hp : IsSemiformula ℒₒᵣ (n+1) p) :
    free ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ w) p) =
      subst ℒₒᵣ ((^&0 : V) ∷ termShiftVec ℒₒᵣ n w) (shift ℒₒᵣ p) := by
  unfold free substs1
  rw [shift_substs hp hw.qVec,termShift_qVec hw]
  let t := termShiftVec ℒₒᵣ n w
  have ht : IsSemitermVec ℒₒᵣ n 0 t := hw.termShiftVec
  have h₀ : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V) ]) := by simp
  have hq : IsSemitermVec ℒₒᵣ (n+1) 1 (qVec ℒₒᵣ t) := by simpa using ht.qVec
  change subst ℒₒᵣ (?[ (^&0 : V) ]) (subst ℒₒᵣ (qVec ℒₒᵣ t) (shift ℒₒᵣ p)) = _
  rw [substs_substs hp.shift h₀ hq]
  congr 1
  rw [qVec,ht.lh,termSubstVec_cons (by simp) ht.termBShiftVec.isUTerm]
  simp only [termSubst_bvar]
  rw [show (?[ (^&0 : V) ] : V).[0] = (^&0 : V) by simp]
  congr 1
  apply nth_ext' n (len_termSubstVec ht.termBShiftVec.isUTerm) ht.lh
  intro i hi
  rw [nth_termSubstVec ht.termBShiftVec.isUTerm hi,nth_termBShiftVec ht.isUTerm hi]
  rw [substs_cons_bShift (ht.nth hi),substs_nil (ht.nth hi)]

/-- Input (depth,t). The vector lists the opened binder names from newest
to oldest, and the repeatedly shifted original argument at the final slot. -/
def depthVecP : Program :=
  let cons := fun x y => Program.plus (.pair x y) .one
  let fzero := Program.plus (.pair .one .zero) .one
  .recN (cons .arg .zero) (cons fzero (.call shiftVecP Program.acc))

/-- Apply the genuine free-name shift once for each opened binder. -/
def depthFormulaP : Program := .recN .arg (.call shiftFormulaP Program.acc)

def depthVec (t d : V) : V := depthVecP.eval ⟪d,t⟫
def depthFormula (a d : V) : V := depthFormulaP.eval ⟪d,a⟫

theorem depthVec_zero (t : V) : depthVec t 0 = ?[t] := by simp [depthVec,depthVecP,adjoin_def]
theorem depthFormula_zero (a : V) : depthFormula a 0 = a := by simp [depthFormula,depthFormulaP]

theorem depthVec_step {t d : V} (h : IsSemitermVec ℒₒᵣ (d+1) 0 (depthVec t d)) :
    depthVec t (d+1) = (^&0 : V) ∷ termShiftVec ℒₒᵣ (d+1) (depthVec t d) := by
  have e : shiftVecP.eval (depthVec t d) = termShiftVec ℒₒᵣ (d+1) (depthVec t d) :=
    shiftVecOut_exact _ _ h.isUTerm
  have E : depthVec t (d+1) = (^&0 : V) ∷ shiftVecP.eval (depthVec t d) := by
    simp [depthVec,depthVecP,Program.eval_rec_succ,Program.acc,qqFvar,adjoin_def]
  rw [E,e]

theorem depthVec_legal {t : V} (ht : IsTerm ℒₒᵣ t) (d : V) :
    IsSemitermVec ℒₒᵣ (d+1) 0 (depthVec t d) := by
  induction d using paInd
  · unfold depthVec; arith_def
  case z => simpa [depthVec_zero] using ht
  case step d ih =>
    rw [depthVec_step ih]
    exact (IsSemitermVec.cons_iff (L:=ℒₒᵣ)).mpr ⟨by simp,ih.termShiftVec⟩

theorem depthFormula_step {a d : V} (h : IsUFormula ℒₒᵣ (depthFormula a d)) :
    depthFormula a (d+1) = shift ℒₒᵣ (depthFormula a d) := by
  have e := shiftFormulaOut_exact (depthFormula a d) h
  simpa [depthFormula,depthFormulaP,Program.eval_rec_succ,Program.acc] using e

theorem depthFormula_legal {a n : V} (ha : IsSemiformula ℒₒᵣ n a) (d : V) :
    IsSemiformula ℒₒᵣ n (depthFormula a d) := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simpa [depthFormula_zero] using ha
  case step d ih =>
    rw [depthFormula_step ih.isUFormula]
    exact ih.shift

/-- The depth transition of the proof fold agrees literally with fresh
opening of the already substituted child matrix. -/
theorem coordinate_open {t a d : V} (ht : IsTerm ℒₒᵣ t)
    (ha : IsSemiformula ℒₒᵣ ((d+1)+1) a) :
    free ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ (depthVec t d)) (depthFormula a d)) =
      subst ℒₒᵣ (depthVec t (d+1)) (depthFormula a (d+1)) := by
  have hV := depthVec_legal ht d
  have hA := depthFormula_legal ha d
  rw [free_lifted_subst hV hA,depthVec_step hV,depthFormula_step hA.isUFormula]

end
end PropSnd.NumeralRule.NativeEqualityTransportCoordinates
