import PropSnd.NumeralRule.NativeBinaryAtomicTransportPR
import PropSnd.NumeralRule.NativeAtomDepthSyntax
import PropSnd.NumeralRule.NativeEqualityTransportRootPR

/-! All atom choices are decoded from the actual native source tags.
No semantic Σ₁-completeness or arbitrary proof search is used. -/
namespace PropSnd.NumeralRule.NativeAtomicTransportPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeBinaryAtomicTransportPR NativeEqualityTransportFoldPR
open NativeEqualityTransportCoordinates NativeEqualityTransportMapsPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private def raw (s : Sign) (v : V) : V :=
  match s with
  | .eq => ^rel 2 (↑eqIndex) v
  | .ne => ^nrel 2 (↑eqIndex) v
  | .lt => ^rel 2 (↑ltIndex) v
  | .nlt => ^nrel 2 (↑ltIndex) v

/-- Branch input (actual source atom, depth, (literal u,v,neg equality)).
Terms are shifted to the current capture context before scanning. -/
private def branchP (s : Sign) : Program :=
  let A := Program.fst .arg
  let d := Program.fst (.snd .arg)
  let X := Program.snd (.snd .arg)
  let h := Program.snd (.snd X)
  let t := Program.fst X
  let u := Program.fst (.snd X)
  let v := Program.snd (.snd (.snd (.minus A .one)))
  let v' := Program.call depthTermVecP (.pair d v)
  let H := Program.call depthFormulaP (.pair d h)
  let l := Program.call depthVecP (.pair d t)
  let r := Program.call depthVecP (.pair d u)
  .call (binaryAtomTransportP s)
    (.pair H (.pair l (.pair r (.pair (.entry v' .zero) (.entry v' .one)))))

/-- The only remaining tags for legal leaves are ⊤ and ⊥, where
both substitutions are literally identical. -/
private def constantP : Program :=
  let A := Program.fst .arg
  let d := Program.fst (.snd .arg)
  let X := Program.snd (.snd .arg)
  let H := Program.call depthFormulaP (.pair d (.snd (.snd X)))
  let N := Program.call nativeNegProgram A
  let Γ := Program.ins H (.ins N (.ins A .zero))
  .plus (.pair Γ (.pair .zero A)) .one

def atomicTransportP : Program :=
  let p := Program.minus (.fst .arg) .one
  let tag := Program.fst p
  let rel := Program.fst (.snd (.snd p))
  let posBranch := Program.condEq rel (.constant eqIndex) (branchP .eq) (branchP .lt)
  let negBranch := Program.condEq rel (.constant eqIndex) (branchP .ne) (branchP .nlt)
  .condEq tag .zero posBranch (.condEq tag .one negBranch constantP)

theorem atomicTransportP_primrec : Primrec (Native.run atomicTransportP) := Native.run_primrec _

open private lsel rsel hsel from PropSnd.NumeralRule.NativeEqualityTransportRootPR
open private guard_exact from PropSnd.NumeralRule.NativeEqualityTransportMapsPR

private theorem raw_legal (s : Sign) {v n : V} (hv : IsSemitermVec ℒₒᵣ 2 n v) :
    IsSemiformula ℒₒᵣ n (raw s v) := by cases s <;> simp [raw,hv]

private theorem raw_depth (s : Sign) {v n : V} (hv : IsSemitermVec ℒₒᵣ 2 n v) (d : V) :
    depthFormula (raw s v) d = raw s (depthTermVec v d) := by
  cases s
  · exact depth_rel LOR_rel_eqIndex hv d
  · exact depth_nrel LOR_rel_eqIndex hv d
  · exact depth_rel LOR_rel_ltIndex hv d
  · exact depth_nrel LOR_rel_ltIndex hv d

private theorem raw_subst (s : Sign) {n v w : V} (hv : IsSemitermVec ℒₒᵣ 2 n v)
    (hw : IsSemitermVec ℒₒᵣ n 0 w) :
    let a : T V := ⟨termSubst ℒₒᵣ w v.[0],hw.termSubst (hv.nth (by simp))⟩
    let b : T V := ⟨termSubst ℒₒᵣ w v.[1],hw.termSubst (hv.nth (by simp))⟩
    subst ℒₒᵣ w (raw s v) = (s.formula a b).val := by
  have V : termSubstVec ℒₒᵣ 2 w v = ?[termSubst ℒₒᵣ w v.[0],termSubst ℒₒᵣ w v.[1]] := by
    rw [←vec2_eq (len_termSubstVec hv.isUTerm),nth_termSubstVec hv.isUTerm (by simp),
      nth_termSubstVec hv.isUTerm (by simp)]
  dsimp only
  cases s
  · simp [raw,Sign.formula,substs_rel LOR_rel_eqIndex hv.isUTerm,V,qqEQ]
  · simp [raw,Sign.formula,substs_nrel LOR_rel_eqIndex hv.isUTerm,V,qqNEQ]
  · simp [raw,Sign.formula,substs_rel LOR_rel_ltIndex hv.isUTerm,V,qqLT]
  · simp [raw,Sign.formula,substs_nrel LOR_rel_ltIndex hv.isUTerm,V,qqNLT]

private theorem branch_eq (s : Sign) (v d t u h : V) :
    atomicTransportP.eval ⟪raw s v,d,t,u,h⟫ = (branchP s).eval ⟪raw s v,d,t,u,h⟫ := by
  have heq : (↑ltIndex:V) ≠ ↑eqIndex := by exact_mod_cast (by decide : ltIndex ≠ eqIndex)
  cases s <;> simp [atomicTransportP,raw,qqRel,qqNRel,heq]

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval binaryAtomTransportP
set_option maxRecDepth 2000 in
set_option maxHeartbeats 1300000 in
private theorem rel_checked (s : Sign) {t u v d : V}
    (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) (hv : IsSemitermVec ℒₒᵣ 2 (d+1) v) :
    let h := neg ℒₒᵣ (qqEQ t u)
    let X := (⟪t,u,h⟫ : V)
    PA.DerivationOf (atNode atomicTransportP (raw s v) d X)
      (transportContext ((shiftGuardP hsel).eval ⟪d,X⟫)
        (atNode (mapAtP lsel) (raw s v) d X) (atNode (mapAtP rsel) (raw s v) d X)) := by
  dsimp only
  let h := neg ℒₒᵣ (qqEQ t u)
  let X : V := ⟪t,u,h⟫
  let head := depthFormula h d
  let L := depthVec t d
  let R := depthVec u d
  let v' := depthTermVec v d
  have hp : IsFormula ℒₒᵣ (qqEQ t u) := (show Bootstrapping.Formula V ℒₒᵣ from
    (⟨t,ht⟩ : T V) ≐ (⟨u,hu⟩ : T V)).isSemiformula_zero
  have hHead : IsFormula ℒₒᵣ head := depthFormula_legal hp.neg d
  have hV := depthTermVec_legal hv d
  have H := binaryAtomTransportP_checked s hHead (depthVec_legal ht d) (depthVec_legal hu d)
      (hV.nth (by simp : (0:V)<2)) (hV.nth (by simp : (1:V)<2)) (depthGuard_checked ht hu d)
  change PA.DerivationOf (atNode atomicTransportP (raw s v) d X) _
  have L₀ : IsTerm ℒₒᵣ (lsel.eval X) := by simpa [lsel,Program.eval_fst,Program.eval_arg,X] using ht
  have R₀ : IsTerm ℒₒᵣ (rsel.eval X) := by simpa [rsel,Program.eval_fst,Program.eval_snd,Program.eval_arg,X] using hu
  rw [guard_exact,mapAtP_exact lsel L₀ (raw_legal s hv),mapAtP_exact rsel R₀ (raw_legal s hv)]
  simp only [lsel,rsel,hsel,X,Program.eval_arg,Program.eval_fst,Program.eval_snd,pi₁_pair,pi₂_pair]
  rw [raw_depth s hv d,raw_subst s hV (depthVec_legal ht d),raw_subst s hV (depthVec_legal hu d)]
  have e : atNode atomicTransportP (raw s v) d X =
      (binaryAtomTransportP s).eval ⟪head,L,R,v'.[0],v'.[1]⟫ := by
    unfold atNode
    rw [branch_eq]
    cases s <;> simp [branchP,raw,qqRel,qqNRel,head,L,R,v',depthFormula,depthVec,depthTermVec,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_one,Program.eval_zero,Program.eval_minus,Program.eval_entry]
  rw [e]
  exact H

set_option maxHeartbeats 850000 in
private theorem constant_checked {a d t u h : V} (ha : a = (^⊤ : V) ∨ a = (^⊥ : V))
    (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) (hh : IsFormula ℒₒᵣ h) :
    let X := (⟪t,u,h⟫ : V)
    PA.DerivationOf (atNode atomicTransportP a d X)
      (transportContext ((shiftGuardP hsel).eval ⟪d,X⟫)
        (atNode (mapAtP lsel) a d X) (atNode (mapAtP rsel) a d X)) := by
  dsimp only
  let X : V := ⟪t,u,h⟫
  let H := depthFormula h d
  let Γ := transportContext H a a
  have hH : IsFormula ℒₒᵣ H := depthFormula_legal hh d
  have hA : IsFormula ℒₒᵣ a := by rcases ha with rfl | rfl <;> simp
  have hA' : IsSemiformula ℒₒᵣ (d+1) a := by rcases ha with rfl | rfl <;> simp
  have L₀ : IsTerm ℒₒᵣ (lsel.eval X) := by simpa [lsel,Program.eval_fst,Program.eval_arg,X] using ht
  have R₀ : IsTerm ℒₒᵣ (rsel.eval X) := by simpa [rsel,Program.eval_fst,Program.eval_snd,Program.eval_arg,X] using hu
  have eA : depthFormula a d = a := by
    rcases ha with rfl | rfl
    · exact depth_verum d
    · exact depth_falsum d
  have sA (z : V) : subst ℒₒᵣ z a = a := by rcases ha with rfl | rfl <;> simp
  rw [guard_exact,mapAtP_exact lsel L₀ hA',mapAtP_exact rsel R₀ hA',eA,sA,sA]
  simp only [hsel,Program.eval_arg,Program.eval_snd,pi₂_pair]
  have hhΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,transportContext,hH,hA]
  have HA : PA.DerivationOf (axL Γ a) Γ :=
    ⟨by simp, Theory.Derivation.axL hhΓ (by simp [Γ,transportContext]) (by simp [Γ,transportContext])⟩
  have en : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact hA.isUFormula
  have e : atNode atomicTransportP a d X = axL Γ a := by
    rcases ha with rfl | rfl
    · simp only [qqVerum] at en
      simp [atNode,atomicTransportP,constantP,Γ,transportContext,qqVerum,axL,X,H,
        depthFormula,singleton_eq_insert,emptyset_def,en,Program.eval_condEq,Program.eval_call,
        Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,
        Program.eval_one,Program.eval_zero,Program.eval_minus,Program.eval_ins]
    · simp only [qqFalsum] at en
      simp [atNode,atomicTransportP,constantP,Γ,transportContext,qqFalsum,axL,X,H,
        depthFormula,singleton_eq_insert,emptyset_def,en,Program.eval_condEq,Program.eval_call,
        Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,
        Program.eval_one,Program.eval_zero,Program.eval_minus,Program.eval_ins]
  rw [e]
  exact HA

set_option maxHeartbeats 1400000 in
theorem atomicTransportP_checked (A t u : V) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) :
    AtomicTransport atomicTransportP A t u (neg ℒₒᵣ (qqEQ t u)) := by
  intro a d _ ha htag
  have hE : IsFormula ℒₒᵣ (qqEQ t u) := (show Bootstrapping.Formula V ℒₒᵣ from
    (⟨t,ht⟩ : T V) ≐ (⟨u,hu⟩ : T V)).isSemiformula_zero
  rcases ha.isUFormula.case with (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ |
    ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨p,q,_,_,rfl⟩ | ⟨p,q,_,_,rfl⟩ | ⟨p,_,rfl⟩ | ⟨p,_,rfl⟩)
  · have hT := (IsSemiformula.rel (L:=ℒₒᵣ)).mp ha
    rcases isRel_iff_LOR.mp hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rel_checked .eq ht hu hT.2
    · exact rel_checked .lt ht hu hT.2
  · have hT := (IsSemiformula.nrel (L:=ℒₒᵣ)).mp ha
    rcases isRel_iff_LOR.mp hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rel_checked .ne ht hu hT.2
    · exact rel_checked .nlt ht hu hT.2
  · exact constant_checked (.inl rfl) ht hu hE.neg
  · exact constant_checked (.inr rfl) ht hu hE.neg
  · simp [qqAnd] at htag
  · have hf : ¬(5:V)<4 := by exact_mod_cast (by decide : ¬(5:Nat)<4)
    exact (hf (by simpa [qqOr] using htag)).elim
  · have hf : ¬(6:V)<4 := by exact_mod_cast (by decide : ¬(6:Nat)<4)
    exact (hf (by simpa [qqAll] using htag)).elim
  · have hf : ¬(7:V)<4 := by exact_mod_cast (by decide : ¬(7:Nat)<4)
    exact (hf (by simpa [qqEx] using htag)).elim

/-- Entire checked formula equality transport, input (A,t,u), with no
atomic-emitter hypothesis. Actual native derivation code, not mere
arithmetic proof existence. -/
def fullEqualityTransportP : Program :=
  let A := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let u := Program.snd (.snd .arg)
  let h := Program.call nativeNegProgram (NativeTermEqualityLeafPR.rawEqP t u)
  .call (equalityTransportP atomicTransportP) (.pair A (.pair t (.pair u h)))

theorem fullEqualityTransportP_primrec : Primrec (Native.run fullEqualityTransportP) :=
  Native.run_primrec _

theorem fullEqualityTransportP_checked {A t u : V}
    (hA : IsSemiformula ℒₒᵣ 1 A) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) :
    PA.DerivationOf (fullEqualityTransportP.eval ⟪A,t,u⟫)
      (transportContext (neg ℒₒᵣ (qqEQ t u)) (substs1 ℒₒᵣ t A) (substs1 ℒₒᵣ u A)) := by
  have hE : IsFormula ℒₒᵣ (qqEQ t u) := (show Bootstrapping.Formula V ℒₒᵣ from
    (⟨t,ht⟩ : T V) ≐ (⟨u,hu⟩ : T V)).isSemiformula_zero
  have en : nativeNegProgram.eval (qqEQ t u) = neg ℒₒᵣ (qqEQ t u) :=
    nativeNegCode_exact hE.isUFormula
  simpa [fullEqualityTransportP,en,NativeTermEqualityLeafPR.rawEqP_exact,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg] using
    (equalityTransportP_checked atomicTransportP hA ht hu hE.neg (atomicTransportP_checked A t u ht hu))

end
end PropSnd.NumeralRule.NativeAtomicTransportPR
