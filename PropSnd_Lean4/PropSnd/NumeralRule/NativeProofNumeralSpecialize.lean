import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.NumeralRule.NativeUniversalElimPR
import PropSnd.NumeralRule.NamedEncodeNumerals

/-! A genuine PR state transition: open the outermost universal formula
in an actual native checker proof, using its literal successor numeral.
The state stores both the proof and its checked target. -/
namespace PropSnd.NumeralRule.NativeProofNumeralSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeOpen NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def specializeState : Program :=
  let d := Program.fst (.fst .arg)
  let m := Program.snd (.minus (.snd (.fst .arg)) .one)
  let t := Program.call NamedEncode.encodeTermProgram (.num (.snd .arg))
  let b := Program.call substs1P (.pair t m)
  .pair (.call FinitePAProof.universalElimProgram (.pair d (.pair m (.pair t b)))) b

theorem specializeState_primrec : Primrec (Native.run specializeState) :=
  Native.run_primrec _

theorem specializeState_exact (d m x : V) (hm : IsSemiformula ℒₒᵣ 1 m) :
    let b := substs1 ℒₒᵣ (successorNumeral x) m
    specializeState.eval ⟪⟪d,(^∀ m : V)⟫,x⟫ =
      ⟪FinitePAProof.universalElimCode m (successorNumeral x) b d,b⟫ := by
  have h := substs1P_exact (successorNumeral_closed x) hm
  have e : π₂ ((^∀ m : V) - 1) = m := by simp [qqAll]
  have ht : NamedEncode.encodeTermProgram.eval ((Program.num (.snd .arg)).eval ⟪⟪d,(^∀ m : V)⟫,x⟫) = successorNumeral x := by
    simpa [Program.num,Program.shift,Program.loop,Code.num,Code.shift,NamedEncode.encodeTerm] using
      NamedEncode.encode_numeral x
  simp only [specializeState,Program.eval_pair, Program.eval_call, Program.eval_fst,
    Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair, Program.eval_minus,
    Program.eval_one, e, ht, h,
    FinitePAProof.universalElimCode]

theorem specializeState_checked {K d m : V} (x : V)
    (hm : IsSemiformula ℒₒᵣ 1 m)
    (hd : FinitePAProof.Proof K d (^∀ m)) :
    let state := specializeState.eval ⟪⟪d,(^∀ m : V)⟫,x⟫
    π₂ state = substs1 ℒₒᵣ (successorNumeral x) m ∧
    FinitePAProof.Proof K (π₁ state) (π₂ state) := by
  dsimp only
  rw [specializeState_exact d m x hm]
  simpa only [pi₁_pair,pi₂_pair,true_and] using
    (FinitePAProof.universalElimCode_ok hm (successorNumeral_closed x) rfl hd)


/-- Literal outer universal spine, without an assertion about standard
complexity below the spine. -/
inductive Prefix : Nat → V → Prop
  | zero {q : V} (hq : IsUFormula ℒₒᵣ q) : Prefix 0 q
  | succ {n : Nat} {q : V} (h : Prefix n q) : Prefix (n+1) (^∀ q)

theorem Prefix.legal {n : Nat} {q : V} (h : Prefix n q) : IsUFormula ℒₒᵣ q := by
  induction h with
  | zero hq => exact hq
  | succ h ih => exact (IsUFormula.all (L:=ℒₒᵣ)).mpr ih

theorem Prefix.substitute {n : Nat} {q : V} (h : Prefix n q) :
    ∀ {k m a : V}, IsSemiformula ℒₒᵣ k q → IsSemitermVec ℒₒᵣ k m a →
      Prefix n (subst ℒₒᵣ a q) := by
  induction h with
  | zero hq =>
    intro k m a hq' ha
    exact .zero (hq'.subst ha).isUFormula
  | @succ n q hp ih =>
    intro k m a hq ha
    have hc := ((IsSemiformula.all (L:=ℒₒᵣ)).mp hq)
    rw [substs_all hp.legal]
    exact .succ (ih hc ha.qVec)

/-- At external binder count n, the exact pipeline applies n literal
numerals read from an internal vector. Codes below the prefix remain
unrestricted and can be nonstandard. -/
def binderFold : Nat → Program
  | 0 => .fst .arg
  | n+1 => .call specializeState
      (.pair (.call (binderFold n) .arg) (.entry (.snd .arg) (.constant n)))

theorem binderFold_primrec (n : Nat) : Primrec (Native.run (binderFold n)) :=
  Native.run_primrec _

theorem binderFold_checked (K : V) :
    ∀ n (d q xs : V), Prefix n q → FinitePAProof.Proof K d q →
      FinitePAProof.Proof K (π₁ ((binderFold n).eval ⟪⟪d,q⟫,xs⟫))
        (π₂ ((binderFold n).eval ⟪⟪d,q⟫,xs⟫)) := by
  intro n d q xs h hd
  suffices H : ∀ j ≤ n, ∃ q', π₂ ((binderFold j).eval ⟪⟪d,q⟫,xs⟫) = q' ∧
      Prefix (n-j) q' ∧ FinitePAProof.Proof K (π₁ ((binderFold j).eval ⟪⟪d,q⟫,xs⟫)) q' by
    obtain ⟨q',hq,_,hp⟩ := H n le_rfl
    rwa [hq]
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨q,by simp [binderFold],by simpa using h,by simpa [binderFold] using hd⟩
  | succ j ih =>
    intro hj
    obtain ⟨q',hq,hp,hproof⟩ := ih (Nat.le_of_succ_le hj)
    have ee : n-j=(n-(j+1))+1 := by omega
    rw [ee] at hp
    cases hp with
    | @succ _ m hpre =>
      let s := (binderFold j).eval ⟪⟪d,q⟫,xs⟫
      have hs : s = ⟪π₁ s,(^∀ m : V)⟫ := by
        calc
          s = ⟪π₁ s,π₂ s⟫ := (pair_unpair _).symm
          _ = _ := congrArg (fun a => ⟪π₁ s,a⟫) hq
      have hm : IsSemiformula ℒₒᵣ 1 m := by
        have hf := ((FinitePAProof.derivation_cases _ _).mp hproof.2).1
        rw [hproof.1] at hf
        have hx : IsFormula ℒₒᵣ (^∀ m : V) := by simpa using hf
        simpa using (IsSemiformula.all (L:=ℒₒᵣ)).mp hx
      have hstep := specializeState_checked (xs.[(j:V)]) hm hproof
      have ef : (binderFold (j+1)).eval ⟪⟪d,q⟫,xs⟫ =
          specializeState.eval ⟪⟪π₁ s,(^∀ m : V)⟫,xs.[(j:V)]⟫ := by
        simp only [binderFold,Program.eval_call,Program.eval_pair,Program.eval_arg,
          Program.eval_entry,Program.eval_snd,pi₂_pair,Program.eval_constant]
        exact congrArg (fun u => specializeState.eval ⟪u,xs.[(j:V)]⟫) hs
      rw [ef]
      refine ⟨_,hstep.1,?_, hstep.1 ▸ hstep.2⟩
      have hv : IsSemitermVec ℒₒᵣ (1:V) 0 (?[successorNumeral xs.[(j:V)]]) := by
        simp [successorNumeral_closed]
      exact hpre.substitute hm hv

#print axioms binderFold_primrec
#print axioms binderFold_checked
#print axioms specializeState_primrec
#print axioms specializeState_exact
#print axioms specializeState_checked
end
end PropSnd.NumeralRule.NativeProofNumeralSpecialize

namespace PropSnd.NumeralRule.NativeProofNumeralSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiformula V ℒₒᵣ n

def SNum (x : V) : Bootstrapping.Term V ℒₒᵣ := ⟨successorNumeral x,successorNumeral_closed x⟩

theorem specialize_target {q s : V} (x : V) (hs : π₂ s = (^∀ q : V))
    (hq : IsSemiformula ℒₒᵣ 1 q) :
    π₂ (specializeState.eval ⟪s,x⟫) = substs1 ℒₒᵣ (successorNumeral x) q := by
  have h : s = ⟪π₁ s,(^∀ q : V)⟫ := by
    calc
      s = ⟪π₁ s,π₂ s⟫ := (pair_unpair _).symm
      _ = _ := congrArg (fun a => ⟪π₁ s,a⟫) hs
  rw [show ⟪s,x⟫ = ⟪⟪π₁ s,^∀ q⟫,x⟫ from congrArg (fun u => ⟪u,x⟫) h]
  simp [specializeState_exact _ _ _ hq]

theorem specialize_target_typed {s : V} (x : V) (p : F V 1)
    (hs : π₂ s = (∀' p).val) :
    π₂ (specializeState.eval ⟪s,x⟫) = (p.subst ![SNum x]).val :=
  specialize_target x hs (by simpa only [Nat.cast_one] using p.isSemiformula)

theorem bind_target_succ (n : Nat) (s xs : V) :
    (binderFold (n+1)).eval ⟪s,xs⟫ =
      specializeState.eval ⟪(binderFold n).eval ⟪s,xs⟫,xs.[(n:V)]⟫ := by
  simp [binderFold]

open Bootstrapping.Semiterm in
theorem binderFold_three_target (d x y z : V) (p : F V 3) :
    π₂ ((binderFold 3).eval ⟪⟪d,(∀' ∀' ∀' p).val⟫,?[x,y,z]⟫) =
      (p.subst ![SNum z,SNum y,SNum x]).val := by
  let A := fun j : Nat => (binderFold j).eval ⟪⟪d,(∀' ∀' ∀' p).val⟫,?[x,y,z]⟫
  let B : F V 2 := p.subst (Bootstrapping.SemitermVec.q (Bootstrapping.SemitermVec.q (![SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0)))
  let C : F V 1 := B.subst (Bootstrapping.SemitermVec.q (![SNum y] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
  have e0 : π₂ (A 0) = (∀' ∀' ∀' p).val := by simp [A,binderFold]
  have e1 : π₂ (A 1) = (∀' ∀' B).val := by
    dsimp only [A]
    rw [bind_target_succ 0]
    simp only [Nat.cast_zero,nth_adjoin_zero]
    rw [specialize_target_typed x (∀' ∀' p) e0]
    simp [B]
  have e2 : π₂ (A 2) = (∀' C).val := by
    dsimp only [A]
    rw [bind_target_succ 1]
    have eh : (?[x,y,z] : V).[(1:V)] = y := by
      have h1 : (0:V)+1=1 := zero_add _
      rw [←h1,nth_adjoin_succ,nth_adjoin_zero]
    rw [Nat.cast_one,eh]
    rw [specialize_target_typed y (∀' B) e1]
    simp [C]
  have e3 : π₂ (A 3) = (C.subst ![SNum z]).val := by
    dsimp only [A]
    rw [bind_target_succ 2]
    have eh : (?[x,y,z] : V).[(2:V)] = z := by
      rw [←one_add_one_eq_two,nth_adjoin_succ]
      simp
    rw [Nat.cast_ofNat,eh,specialize_target_typed z C e2]
  change π₂ (A 3) = _
  rw [e3]
  dsimp only [C,B]
  simp only [Bootstrapping.Semiformula.substs_substs]
  congr 2
  funext i
  fin_cases i <;> simp [Bootstrapping.SemitermVec.q]
  change (((SNum x).bShift.bShift.subst (Bootstrapping.SemitermVec.q
    (![SNum y] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))).subst ![SNum z]) = _
  rw [Bootstrapping.Semiterm.bShift_substs_q (L:=ℒₒᵣ)]
  simp

#print axioms binderFold_three_target
end
end PropSnd.NumeralRule.NativeProofNumeralSpecialize

