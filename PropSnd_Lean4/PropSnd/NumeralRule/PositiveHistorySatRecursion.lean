import PropSnd.NumeralRule.PositiveHistorySatScope
import Mathlib.Tactic.FinCases
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private graphQuote named cst bindSome bindAll from PropSnd.NumeralRule.PositiveHistorySatCompiler
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem applyAssignP_read' {D : V → V → Prop} (cs : CSClauses D)
    (f : Program) (g b : ℕ) (v e : V)
    (hg : (0:V) ≠ (g:V)) (hb : (0:V) ≠ (b:V)) (h1b : (1:V) ≠ (b:V)) :
    Dx D ((applyAssignP f g b).eval v) e ↔
      Dx D (f.eval v) (concat (concat e ⟪0,lookupE e (g:V)⟫) ⟪1,lookupE e (b:V)⟫) := by
  rw [applyAssignP_eval',Dx_exQ cs]
  simp only [Dx_and cs,Dx_eqn cs,tvalE_var,lookupE_concat,if_neg hg]
  constructor
  · rintro ⟨a,ha,k⟩
    have aeq : a = lookupE e (g:V) := ha
    subst a
    rcases (Dx_exQ cs _ _ _).mp k with ⟨a,k⟩
    rw [Dx_and cs,Dx_eqn cs] at k
    simp only [tvalE_var,lookupE_concat,if_neg hb,if_neg h1b] at k
    rcases k with ⟨rfl,k⟩
    exact k
  · intro h
    refine ⟨lookupE e (g:V),rfl,(Dx_exQ cs _ _ _).mpr ⟨lookupE e (b:V),?_⟩⟩
    rw [Dx_and cs,Dx_eqn cs]
    simp only [tvalE_var,lookupE_concat,if_neg hb,if_neg h1b]
    exact ⟨rfl,h⟩

noncomputable def satEnv (f a : V) : V :=
  concat (concat 0 ⟪0,f⟫) ⟪1,a⟫

noncomputable def satAt (D : V → V → Prop) (d f a : V) : Prop :=
  Dx D (satCode d) (satEnv f a)

theorem satAt_env (D : V → V → Prop) (d e : V) :
    Dx D (satCode d) e ↔ satAt D d (lookupE e 0) (lookupE e 1) := by
  apply Dx_congr D
  intro x hx
  by_cases h0 : x=0
  · subst x
    simp only [satEnv,lookupE_concat,if_neg Arithmetic.one_ne_zero,if_true]
  by_cases h1 : x=1
  · subst x
    simp only [satEnv,lookupE_concat,if_true]
  exact False.elim ((freeIn_iff_zero _ _).mp hx (satCode_scope x 0 h0 h1 d))

theorem localSatCode_readAt {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D (localSatCode d) e ↔ Sent (lookupE e 0) ∧ satAt D d (lookupE e 0) 0 := by
  rw [localSatCode_read' cs,satAt_env]
  simp [lookupE_concat]


private theorem graphRead {D : V → V → Prop} (cs : CSClauses D)
    {n : ℕ} (a : Fin n → Program) (φ : Semisentence ℒₒᵣ n) (v e : V)
    (h : SlotFresh 10 n (fun i => (a i).eval v)) (b : Fin n → V)
    (hb : ∀ i, tvalE e ((a i).eval v) = b i) :
    Dx D ((graphQuote a φ).eval v) e ↔ Semiformula.Evalbm V b φ := by
  rw [graphQuote_eval',sat_qf cs 10 _ _ h]
  exact iff_of_eq (congrArg (fun f => Semiformula.Evalbm V f φ) (funext hb))

private theorem named_at_fresh (i : ℕ) (hi : i < 10) (v : V) (m : ℕ) (e u : V) :
    tvalE (concat e ⟪(bname 10 m : V),u⟫) ((named i).eval v) =
      tvalE e ((named i).eval v) := by
  rw [named_eval',tvalE_var,tvalE_var,lookupE_concat,if_neg]
  intro h
  have hh : (bname 0 (10+m):V) = bname 0 i := by simpa [bname] using h
  have he := bname_inj hh
  omega

private theorem eval_num_at (v e : V) (p : Program) :
    tvalE e ((p.num).eval v) = p.eval v := by
  rw [interp_num]
  generalize p.eval v = k
  induction k using paInd
  · unfold Code.num Code.shift
    arith_def
  case z => simp [Code.num]
  case step k ih =>
    rw [show Code.num (k+1) = Code.succ (Code.num k) from Code.shift_succ k _,
      tvalE_succ,ih]

private theorem eval_named_at (e v : V) (i : ℕ) :
    tvalE e ((named i).eval v) = lookupE e (i:V) := by
  rw [named_eval',tvalE_var]

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval qf graphQuote named applyAssignP
attribute [local irreducible] Code.neg Code.and Code.exQ Code.allQ

set_option linter.unusedSimpArgs false in
private theorem readGuard {D : V → V → Prop} (cs : CSClauses D) (v e : V) (p : Program) :
    Dx D ((graphQuote ![named 0,named 1,p.num] depthGuardDef).eval v) e ↔
      Legal (lookupE e 0) (lookupE e 1) ∧ logicalDepth (lookupE e 0) ≤ p.eval v := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,p.eval v] ?_).trans (depthGuard_read (lookupE e 0) (lookupE e 1) (p.eval v))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · change tvalE (concat en ⟪(bname 10 m:V),u⟫) (p.num.eval v) = tvalE en (p.num.eval v)
      rw [eval_num_at,eval_num_at]
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · exact eval_num_at v e p

set_option linter.unusedSimpArgs false in
private theorem readEqAt {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1] eqAtDef).eval v) e ↔
      let f := lookupE e 0; let a := lookupE e 1; f % 4 = 0 ∧ tvalE (zipEnv (fvl f) a) (π₁ (f/4)) = tvalE (zipEnv (fvl f) a) (π₂ (f/4)) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1] ?_).trans (eqAt_read (lookupE e 0) (lookupE e 1))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1

set_option linter.unusedSimpArgs false in
private theorem readNegShape {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 2] negShapeDef).eval v) e ↔
      lookupE e 0 = Code.neg (lookupE e 2) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 2] ?_).trans (negShape_read (lookupE e 0) (lookupE e 2))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2

set_option linter.unusedSimpArgs false in
private theorem readAndShape {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 2,named 3] andShapeDef).eval v) e ↔
      lookupE e 0 = Code.and (lookupE e 2) (lookupE e 3) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 2,lookupE e 3] ?_).trans (andShape_read (lookupE e 0) (lookupE e 2) (lookupE e 3))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
    · exact named_at_fresh 3 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 3

set_option linter.unusedSimpArgs false in
private theorem readAllShape {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 2,named 3] allShapeDef).eval v) e ↔
      lookupE e 0 = allQ (lookupE e 2) (lookupE e 3) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 2,lookupE e 3] ?_).trans (allShape_read (lookupE e 0) (lookupE e 2) (lookupE e 3))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
    · exact named_at_fresh 3 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 3

set_option linter.unusedSimpArgs false in
private theorem readChild3 {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1,named 2,named 3] childAssignDef).eval v) e ↔
      lookupE e 3 = Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl (lookupE e 2)) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,lookupE e 2,lookupE e 3] ?_).trans (childAssign_read (lookupE e 0) (lookupE e 1) (lookupE e 2) (lookupE e 3))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
    · exact named_at_fresh 3 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 3

set_option linter.unusedSimpArgs false in
private theorem readChild4 {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1,named 2,named 4] childAssignDef).eval v) e ↔
      lookupE e 4 = Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl (lookupE e 2)) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,lookupE e 2,lookupE e 4] ?_).trans (childAssign_read (lookupE e 0) (lookupE e 1) (lookupE e 2) (lookupE e 4))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
    · exact named_at_fresh 4 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 4

set_option linter.unusedSimpArgs false in
private theorem readChild5 {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1,named 3,named 5] childAssignDef).eval v) e ↔
      lookupE e 5 = Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl (lookupE e 3)) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,lookupE e 3,lookupE e 5] ?_).trans (childAssign_read (lookupE e 0) (lookupE e 1) (lookupE e 3) (lookupE e 5))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · exact named_at_fresh 3 (by decide) v m en u
    · exact named_at_fresh 5 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 3
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 5

set_option linter.unusedSimpArgs false in
private theorem readBound {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1,named 2,named 4,named 3,named 5] boundAssignDef).eval v) e ↔
      lookupE e 5 = Witness.restr (concat (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) ⟪lookupE e 2, lookupE e 4⟫) (fvl (lookupE e 3)) := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,lookupE e 2,lookupE e 4,lookupE e 3,lookupE e 5] ?_).trans (boundAssign_read (lookupE e 0) (lookupE e 1) (lookupE e 2) (lookupE e 4) (lookupE e 3) (lookupE e 5))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · exact named_at_fresh 2 (by decide) v m en u
    · exact named_at_fresh 4 (by decide) v m en u
    · exact named_at_fresh 3 (by decide) v m en u
    · exact named_at_fresh 5 (by decide) v m en u
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 2
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 4
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 3
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 5


private theorem applyAcc_read {D : V → V → Prop} (cs : CSClauses D) (d j e : V)
    (g b : ℕ) (hg : (0:V) ≠ (g:V)) (hb : (0:V) ≠ (b:V)) (h1b : (1:V) ≠ (b:V)) :
    Dx D ((applyAssignP Program.acc g b).eval ⟪j,⟪satCode d,0⟫⟫) e ↔
      satAt D d (lookupE e (g:V)) (lookupE e (b:V)) := by
  rw [applyAssignP_read' cs _ _ _ _ _ hg hb h1b]
  simp only [Program.acc,Program.eval_fst,Program.eval_snd,Program.eval_arg]
  have hp : π₁ (π₂ ⟪j,⟪satCode d,0⟫⟫) = satCode d := by simp
  rw [hp,satAt_env]
  simp only [lookupE_concat,if_true,if_neg Arithmetic.one_ne_zero]

set_option linter.unusedSimpArgs false in
theorem satNeg_read {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D ((satNegP Program.acc).eval ⟪d,⟪satCode d,0⟫⟫) e ↔
      ∃ g, lookupE e 0 = Code.neg g ∧ ¬ satAt D d g
        (Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl g)) := by
  have ha (en : V) := applyAcc_read (V:=V) cs d d en 2 3 (by simp) (by simp) (by simp)
  simp only [Nat.cast_ofNat] at ha
  simp only [satNegP,bindSome,cst,Program.eval_constant,Nat.cast_ofNat,interp_exQ,interp_conj,
    interp_neg,Dx_exQ cs,Dx_and cs,Dx_neg cs,readNegShape cs,readChild3 cs,ha,
    lookupE_concat]
  have h30 : (3:V) ≠ 0 := by simp
  have h20 : (2:V) ≠ 0 := by simp
  have h32 : (3:V) ≠ 2 := by simp
  have h31 : (3:V) ≠ 1 := by simp
  have h21 : (2:V) ≠ 1 := by simp
  simp only [h30,h20,h32,h31,h21,if_false,if_true]
  constructor
  · rintro ⟨g,b,hf,rfl,hh⟩
    exact ⟨g,hf,hh⟩
  · rintro ⟨g,hf,hh⟩
    exact ⟨g,_,hf,rfl,hh⟩


set_option linter.unusedSimpArgs false in
theorem satAnd_read {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D ((satAndP Program.acc).eval ⟪d,⟪satCode d,0⟫⟫) e ↔
      ∃ g h, lookupE e 0 = Code.and g h ∧
        satAt D d g (Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl g)) ∧
        satAt D d h (Witness.restr (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) (fvl h)) := by
  have ha (en : V) := applyAcc_read (V:=V) cs d d en 2 4 (by simp) (by simp) (by simp)
  have hb (en : V) := applyAcc_read (V:=V) cs d d en 3 5 (by simp) (by simp) (by simp)
  simp only [Nat.cast_ofNat] at ha hb
  simp only [satAndP,bindSome,cst,Program.eval_constant,Nat.cast_ofNat,interp_exQ,interp_conj,
    Dx_exQ cs,Dx_and cs,readAndShape cs,readChild4 cs,readChild5 cs,ha,hb,lookupE_concat]
  simp only [show (2:V) ≠ 0 by simp,show (2:V) ≠ 1 by simp,show (2:V) ≠ 3 by simp,show (2:V) ≠ 4 by simp,show (2:V) ≠ 5 by simp,show (3:V) ≠ 0 by simp,show (3:V) ≠ 1 by simp,show (3:V) ≠ 2 by simp,show (3:V) ≠ 4 by simp,show (3:V) ≠ 5 by simp,show (4:V) ≠ 0 by simp,show (4:V) ≠ 1 by simp,show (4:V) ≠ 2 by simp,show (4:V) ≠ 3 by simp,show (4:V) ≠ 5 by simp,show (5:V) ≠ 0 by simp,show (5:V) ≠ 1 by simp,show (5:V) ≠ 2 by simp,show (5:V) ≠ 3 by simp,show (5:V) ≠ 4 by simp,if_false,if_true]
  constructor
  · rintro ⟨g,h,b,c,hf,rfl,rfl,hg,hh⟩
    exact ⟨g,h,hf,hg,hh⟩
  · rintro ⟨g,h,hf,hg,hh⟩
    exact ⟨g,h,_,_,hf,rfl,rfl,hg,hh⟩

set_option linter.unusedSimpArgs false in
theorem satAll_read {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D ((satAllP Program.acc).eval ⟪d,⟪satCode d,0⟫⟫) e ↔
      ∃ x g, lookupE e 0 = allQ x g ∧
        ∀ v, satAt D d g
          (Witness.restr (concat (zipEnv (fvl (lookupE e 0)) (lookupE e 1)) ⟪x,v⟫) (fvl g)) := by
  have ha (en : V) := applyAcc_read (V:=V) cs d d en 3 5 (by simp) (by simp) (by simp)
  simp only [Nat.cast_ofNat] at ha
  simp only [satAllP,bindSome,bindAll,cst,Program.eval_constant,Nat.cast_ofNat,interp_exQ,interp_allQ,interp_conj,
    Dx_exQ cs,Dx_allQ cs,Dx_and cs,readAllShape cs,readBound cs,ha,lookupE_concat]
  simp only [show (2:V) ≠ 0 by simp,show (2:V) ≠ 1 by simp,show (2:V) ≠ 3 by simp,show (2:V) ≠ 4 by simp,show (2:V) ≠ 5 by simp,show (3:V) ≠ 0 by simp,show (3:V) ≠ 1 by simp,show (3:V) ≠ 2 by simp,show (3:V) ≠ 4 by simp,show (3:V) ≠ 5 by simp,show (4:V) ≠ 0 by simp,show (4:V) ≠ 1 by simp,show (4:V) ≠ 2 by simp,show (4:V) ≠ 3 by simp,show (4:V) ≠ 5 by simp,show (5:V) ≠ 0 by simp,show (5:V) ≠ 1 by simp,show (5:V) ≠ 2 by simp,show (5:V) ≠ 3 by simp,show (5:V) ≠ 4 by simp,if_false,if_true]
  constructor
  · rintro ⟨x,g,hf,hh⟩
    refine ⟨x,g,hf,fun v => ?_⟩
    rcases hh v with ⟨b,rfl,hb⟩
    exact hb
  · rintro ⟨x,g,hf,hh⟩
    exact ⟨x,g,hf,fun v => ⟨_,rfl,hh v⟩⟩
set_option linter.unusedSimpArgs false in
private theorem readGuardZero {D : V → V → Prop} (cs : CSClauses D) (v e : V) :
    Dx D ((graphQuote ![named 0,named 1,Program.zero] depthGuardDef).eval v) e ↔
      Legal (lookupE e 0) (lookupE e 1) ∧ logicalDepth (lookupE e 0) ≤ 0 := by
  refine (graphRead cs _ _ v e ?_ ![lookupE e 0,lookupE e 1,0] ?_).trans (depthGuard_read (lookupE e 0) (lookupE e 1) (0))
  · intro i m _ en u
    fin_cases i
    · exact named_at_fresh 0 (by decide) v m en u
    · exact named_at_fresh 1 (by decide) v m en u
    · change tvalE (concat en ⟪(bname 10 m:V),u⟫) (Program.zero.eval v) = tvalE en (Program.zero.eval v)
      simp only [Program.eval_zero,tvalE_zero]
  · intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 0
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using eval_named_at e v 1
    · change tvalE e (Program.zero.eval v) = 0
      simp only [Program.eval_zero,tvalE_zero]


private theorem interp_disj' (p q : Program) (v : V) :
    (p.disj q).eval v = Code.or (p.eval v) (q.eval v) := by
  simp only [Program.disj,interp_neg,interp_conj]
  rfl

theorem satBase_read {D : V → V → Prop} (cs : CSClauses D) (e : V) :
    Dx D (satCode 0) e ↔
      let f := lookupE e 0
      let a := lookupE e 1
      Legal f a ∧ logicalDepth f ≤ 0 ∧
        (f % 4 = 0 ∧ tvalE (zipEnv (fvl f) a) (π₁ (f/4)) = tvalE (zipEnv (fvl f) a) (π₂ (f/4))) := by
  simp only [satCode_zero,satBaseP,interp_conj,Dx_and cs,readGuardZero cs,readEqAt cs,and_assoc]

theorem satSucc_read {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D (satCode (d+1)) e ↔
      let f := lookupE e 0
      let a := lookupE e 1
      let E := zipEnv (fvl f) a
      Legal f a ∧ logicalDepth f ≤ d+1 ∧
        ((f % 4 = 0 ∧ tvalE E (π₁ (f/4)) = tvalE E (π₂ (f/4))) ∨
        (∃ g, f = Code.neg g ∧ ¬ satAt D d g (Witness.restr E (fvl g))) ∨
        (∃ g h, f = Code.and g h ∧ satAt D d g (Witness.restr E (fvl g)) ∧
          satAt D d h (Witness.restr E (fvl h))) ∨
        (∃ x g, f = allQ x g ∧ ∀ v, satAt D d g (Witness.restr (concat E ⟪x,v⟫) (fvl g)))) := by
  have hk : (Program.k.plus Program.one).eval ⟪d,⟪satCode d,0⟫⟫ = d+1 := by
    simp [Program.k,Program.eval_plus,Program.eval_fst,Program.eval_arg,Program.eval_one]
  simp only [satCode_succ,satStep,interp_conj,interp_disj',Dx_and cs,Dx_or cs,readGuard cs,
    hk,readEqAt cs,satNeg_read cs,satAnd_read cs,satAll_read cs,and_assoc]

end PropSnd.NumeralRule.PositiveHistory
