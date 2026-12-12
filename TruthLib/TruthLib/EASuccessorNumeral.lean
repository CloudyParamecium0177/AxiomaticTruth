import TruthLib.EATypedTermValues
import TruthLib.EAWordScan
import TruthLib.EABitFieldRoundTrip

/-! Literal successor numerals in the raw bit syntax, constructed by an
EA-bounded word scan, with the exact linear bit length. -/
namespace TruthLib.EASuccessorNumeral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAWordScan EAStrings EAFieldLexer
open Bounding
open scoped Classical
set_option maxHeartbeats 1600000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def zeroWord (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] : V :=
  block 4 0
noncomputable def succWord (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] : V :=
  block 4 2

private theorem exp_four_gt_two : (2 : V) < Exp.exp 4 :=
  (by exact_mod_cast (by decide : (2:ℕ) ≤ 4) : (2:V) ≤ 4).trans_lt (EA.lt_exp _)

@[simp] theorem zeroWord_pos : (0:V) < zeroWord V := block_pos _ _
@[simp] theorem succWord_pos : (0:V) < succWord V := block_pos _ _
@[simp] theorem zeroWord_width : log (zeroWord V) = 4 := log_block (by simp)
@[simp] theorem succWord_width : log (succWord V) = 4 := log_block exp_four_gt_two

private theorem zeroWord_cap : zeroWord V ≤ Exp.exp 5 := by
  have h : zeroWord V < Exp.exp 5 := by
    have h5 : (4:V)+1=5 := by exact_mod_cast (by decide : (4:ℕ)+1=5)
    simpa [h5] using code_lt (zeroWord_pos (V := V))
  exact h.le

private theorem succWord_cap : succWord V ≤ Exp.exp 5 := by
  have h : succWord V < Exp.exp 5 := by
    have h5 : (4:V)+1=5 := by exact_mod_cast (by decide : (4:ℕ)+1=5)
    simpa [h5] using code_lt (succWord_pos (V := V))
  exact h.le

private noncomputable def piece (n : V) : V := if n = 0 then zeroWord V else succWord V

private theorem piece_local : LocallyDelta0Function₁ (piece (V := V)) :=
  LocallyDelta0Function.ite (LocallyDelta0.eq (LocallyDelta0Function.var 0)
    (LocallyDelta0Function.const 0))
    (LocallyDelta0Function.const (zeroWord V)) (LocallyDelta0Function.const (succWord V))

/-- The raw code for the term with n successive successor tokens and
one terminal zero token. -/
noncomputable def numeralWord (n : V) : V := scan 5 piece piece_local n

private theorem anyScan_local (width : V) (piece' : V → V) (hpiece : LocallyDelta0Function₁ piece') :
    LocallyDelta0Function₁ (scan width piece' hpiece) := by
  let c := construction width piece' hpiece
  have h : LocallyDelta0Function (fun w : Fin 1 → V => c.result (w ·.succ) (w 0)) :=
    c.result_locallyDelta0
  have he : (fun w : Fin 1 → V => c.result (w ·.succ) (w 0)) =
      (fun w : Fin 1 → V => c.result ![] (w 0)) := by
    funext w
    exact congrArg (fun a => c.result a (w 0)) (Subsingleton.elim _ _)
  have hh := he ▸ h
  exact hh

theorem numeralWord_local : LocallyDelta0Function₁ (numeralWord (V := V)) := by
  unfold numeralWord
  exact anyScan_local (5:V) (piece (V := V)) piece_local

theorem numeralWord_pos (n : V) : 0 < numeralWord n := scan_pos _ _ _ _
@[simp] theorem numeralWord_zero : numeralWord (0 : V) = zeroWord V := by
  have h : 0 < piece (0:V) ∧ piece (0:V) ≤ Exp.exp 5 := by
    simpa [piece] using
      And.intro (zeroWord_pos (V := V)) (zeroWord_cap (V := V))
  unfold numeralWord
  rw [scan_zero (5:V) (piece (V := V)) piece_local h]
  simp [piece]

theorem numeralWord_succ (n : V) :
    numeralWord (n+1) = append (succWord V) (numeralWord n) := by
  have hn : n+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one n)).ne.symm
  have h : 0 < piece (n+1) ∧ piece (n+1) ≤ Exp.exp 5 := by
    rw [piece,ite_eq_right hn]
    exact ⟨succWord_pos,succWord_cap⟩
  exact (scan_succ _ _ _ n h).trans (by simp [piece,hn,numeralWord])

theorem numeralWord_width (n : V) : log (numeralWord n) = 4*(n+1) := by
  have hP : LocallyDelta0Pred (fun i : V => log (numeralWord i) = 4*(i+1)) :=
    LocallyDelta0.eq (packetWidth_local.comp₁ numeralWord_local)
      (LocallyDelta0Function.mul.comp₂ (LocallyDelta0Function.const 4)
        (LocallyDelta0Function.add_one (LocallyDelta0Function.var 0)))
  exact LocallyDelta0Pred.succ_induction hP (by simp) (fun i ih => by
    rw [numeralWord_succ, log_append succWord_pos (numeralWord_pos i),succWord_width,ih]
    ring) n

/-- The numeral construction obeys a fixed-height EA code bound at
arbitrary internal numbers, without using the PA numeral compiler. -/
theorem numeralWord_bound (n : V) : numeralWord n < Exp.exp (4*(n+1)+1) := by
  simpa [numeralWord_width] using code_lt (numeralWord_pos n)

private theorem alwaysSucc_local : LocallyDelta0Function₁ (fun _ : V => succWord V) :=
  LocallyDelta0Function.const _

private noncomputable def steps (n : V) : V :=
  if n=0 then 1 else scan 5 (fun _ => succWord V) alwaysSucc_local (n-1)

private theorem steps_local : LocallyDelta0Function₁ (steps (V := V)) := by
  let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  have hs : LocallyDelta0Function₁
      (fun n : V => scan 5 (fun _ => succWord V) alwaysSucc_local n) :=
    anyScan_local 5 (fun _ => succWord V) alwaysSucc_local
  exact LocallyDelta0Function.ite (LocallyDelta0.eq i (LocallyDelta0Function.const 0))
    (LocallyDelta0Function.const 1)
    (hs.comp₁ (LocallyDelta0Function.sub.comp₂ i (LocallyDelta0Function.const 1)))

private theorem steps_pos (n : V) : 0 < steps n := by
  unfold steps
  split
  · simp
  · apply scan_pos

@[simp] private theorem steps_zero : steps (0:V) = 1 := by simp [steps]

private theorem steps_succ (n : V) : steps (n+1) = append (succWord V) (steps n) := by
  have hword : 0 < succWord V ∧ succWord V ≤ Exp.exp 5 := ⟨succWord_pos,succWord_cap⟩
  by_cases h : n=0
  · subst n
    have h0 := scan_zero (5:V) (fun _ => succWord V) alwaysSucc_local hword
    simpa [steps,append_one,succWord_pos] using h0
  · have h' : n+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one n)).ne.symm
    have hn : 0 < n := pos_iff_ne_zero.mpr h
    obtain ⟨i,rfl⟩ := eq_succ_of_pos hn
    rw [steps,ite_eq_right h',add_tsub_cancel_right,steps,ite_eq_right h,add_tsub_cancel_right]
    exact scan_succ _ _ _ _ hword

private theorem steps_width (n : V) : log (steps n) = 4*n := by
  have hP : LocallyDelta0Pred (fun i : V => log (steps i) = 4*i) :=
    LocallyDelta0.eq (packetWidth_local.comp₁ steps_local)
      (LocallyDelta0Function.mul.comp₂ (LocallyDelta0Function.const 4)
        (LocallyDelta0Function.var 0))
  exact LocallyDelta0Pred.succ_induction hP (by simp) (fun i ih => by
    rw [steps_succ,log_append succWord_pos (steps_pos i),succWord_width,ih]
    ring) n

private theorem numeralWord_split (suffix : V) :
    ∀ lead : V, numeralWord (lead+suffix) = append (steps lead) (numeralWord suffix) := by
  have hP : LocallyDelta0Pred (fun i : V =>
      numeralWord (i+suffix) = append (steps i) (numeralWord suffix)) := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    exact LocallyDelta0.eq
      (numeralWord_local.comp₁ (LocallyDelta0Function.add.comp₂ i (LocallyDelta0Function.const suffix)))
      (append_local.comp₂ steps_local (LocallyDelta0Function.const (numeralWord suffix)))
  apply LocallyDelta0Pred.succ_induction hP
  · simp [one_append (numeralWord_pos suffix)]
  · intro i ih
    rw [add_right_comm i 1 suffix, numeralWord_succ, ih, steps_succ,
      append_assoc succWord_pos (steps_pos i) (numeralWord_pos suffix)]

/-- At every internal cursor before the terminal zero, the raw lexer
reads the correct successor token. -/
theorem numeralWord_lex_succ {n i : V} (hi : i < n) :
    lexStep (numeralWord n) (log (numeralWord n)) (4*i) =
      ⟪4*i+4,⟪2,0⟫⟫ := by
  let j := n-(i+1)
  have hn : i+1+j=n := add_tsub_self_of_le (lt_iff_succ_le.mp hi)
  have he : numeralWord n = append (append (steps i) (succWord V)) (numeralWord j) := by
    have htwo : n = i+(j+1) := hn.symm.trans (by ring)
    rw [htwo,numeralWord_split,numeralWord_succ,
      ←append_assoc (steps_pos i) succWord_pos (numeralWord_pos j)]
  have h := lex_constant_token (pre := steps i) (tail := numeralWord j)
    (tag := (2:V)) (steps_pos i) (numeralWord_pos j) (by exact_mod_cast (by decide : (2:ℕ) ≤ 10)) exp_four_gt_two (by simp [nameTag])
  rw [steps_width] at h
  rw [he]
  exact h

/-- The last raw token is zero and consumes the whole numeral packet. -/
theorem numeralWord_lex_zero (n : V) :
    lexStep (numeralWord n) (log (numeralWord n)) (4*n) =
      ⟪4*n+4,⟪0,0⟫⟫ := by
  have he : numeralWord n = append (steps n) (zeroWord V) := by
    simpa using (numeralWord_split (0:V) n)
  have h := lex_constant_token (pre := steps n) (tail := (1:V)) (tag := (0:V))
    (steps_pos n) (by simp) (by simp) (EA.exp_pos _) (by simp [nameTag])
  have eh : block (4:V) 0 = zeroWord V := rfl
  simp only [eh,←he] at h
  simpa only [append_one (numeralWord_pos n),steps_width] using h

theorem numeralWord_rows_succ (n : V) :
    ∀ i < n, lexRow (numeralWord n) (log (numeralWord n)) i =
      ⟪4*i+4,⟪2,0⟫⟫ := by
  let s := numeralWord n
  let m := log s
  have P : LocallyDelta0Pred (fun i : V => i<n → lexRow s m i = ⟪4*i+4,⟪2,0⟫⟫) := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (u : V) := LocallyDelta0Function.const (k := 1) u
    have off := LocallyDelta0Function.add.comp₂ (LocallyDelta0Function.mul.comp₂ (c 4) i) (c 4)
    exact (LocallyDelta0.lt i (c n)).imp
      (LocallyDelta0.eq (lexRow_local.comp₃ (c s) (c m) i)
        (LocallyDelta0Function.pairing.comp₂ off (c ⟪2,0⟫)))
  apply LocallyDelta0Pred.succ_induction P
  · intro h
    rw [lexRow_zero]
    simpa [s,m] using numeralWord_lex_succ (i := 0) h
  · intro i ih hi
    have hp := ih ((lt_add_one i).trans hi)
    have off : 4*i+4 = 4*(i+1) := by ring
    have hpos : 4*i+4 ≠ 0 := (lt_of_le_of_lt zero_le
      (lt_add_of_pos_right (4*i) (show (0:V)<4 by simp))).ne.symm
    rw [lexRow_succ,hp,pi₁_pair,ite_eq_right hpos,off]
    exact numeralWord_lex_succ hi

theorem numeralWord_rows_zero (n : V) :
    lexRow (numeralWord n) (log (numeralWord n)) n = ⟪4*n+4,⟪0,0⟫⟫ := by
  by_cases hn : n = 0
  · subst n
    rw [lexRow_zero]
    simpa using numeralWord_lex_zero (0:V)
  · obtain ⟨i,rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hn)
    rw [lexRow_succ,numeralWord_rows_succ (i+1) i (lt_add_one i),pi₁_pair]
    have hp : 4*i+4 ≠ 0 := (lt_of_le_of_lt zero_le
      (lt_add_of_pos_right (4*i) (show (0:V)<4 by simp))).ne.symm
    rw [ite_eq_right hp,show 4*i+4 = 4*(i+1) by ring]
    exact numeralWord_lex_zero (i+1)

theorem numeralWord_lex_complete (n : V) : RawComplete (numeralWord n) (n+1) := by
  refine ⟨numeralWord_pos _,?_,Or.inr ⟨lt_of_le_of_lt zero_le (lt_add_one n),?_⟩⟩
  · intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | heq
    · rw [numeralWord_rows_succ n i hlt]
      intro he
      have h := congrArg (fun x : V => π₁ x) he
      rw [pi₁_pair,show π₁ (0:V)=0 from le_antisymm (pi₁_le_self _) zero_le] at h
      exact (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ (show (0:V)<4 by simp))).ne.symm h
    · subst i
      rw [numeralWord_rows_zero]
      intro he
      have h := congrArg (fun x : V => π₁ x) he
      rw [pi₁_pair,show π₁ (0:V)=0 from le_antisymm (pi₁_le_self _) zero_le] at h
      exact (lt_of_le_of_lt zero_le (lt_add_of_pos_right _ (show (0:V)<4 by simp))).ne.symm h
  · rw [add_tsub_cancel_right,numeralWord_rows_zero,pi₁_pair,numeralWord_width]
    ring

theorem numeralWord_tokens (n : V) :
    EA.Seq (rawTokens (numeralWord n)) ∧ EA.lh (rawTokens (numeralWord n)) = n+1 ∧
      ∀ i < n+1, EA.znth (rawTokens (numeralWord n)) i =
        if i=0 then ⟪0,0⟫ else ⟪2,0⟫ := by
  obtain ⟨hs,hl,h⟩ := rawTokens_spec (numeralWord_lex_complete n)
  refine ⟨hs,hl,?_⟩
  intro i hi
  rw [h i hi,add_tsub_cancel_right]
  by_cases hz : i=0
  · subst i
    simp [numeralWord_rows_zero]
  · have hn : 0 < n := lt_of_lt_of_le (pos_iff_ne_zero.mpr hz) (lt_succ_iff_le.mp hi)
    rw [ite_eq_right hz,numeralWord_rows_succ n _ (tsub_lt_self hn (pos_iff_ne_zero.mpr hz)),pi₂_pair]

open EATypedPrefix in
/-- The literal successor numeral, after actual lexing and typed parsing,
is a closed term of the correct value at every internal numeral index. -/
theorem numeralWord_closed_value (n e : V) :
    let s := rawTokens (numeralWord n)
    TermTokenTree s ∧ EATypedTermValues.value s e n = n ∧ ∀ x, ¬FreeSlot s n x := by
  let s := rawTokens (numeralWord n)
  obtain ⟨hseq,hlen,entries⟩ := numeralWord_tokens n
  have htag (i : V) (hi : i < n+1) : tag s i = if i=0 then 0 else 2 := by
    unfold tag s
    rw [entries i hi]
    split <;> simp
  have hname (i : V) (hi : i < n+1) : name s i = 0 := by
    unfold name s
    rw [entries i hi]
    split <;> simp
  have ha (i : V) (hi : i<n+1) : arity s i = if i=0 then 0 else 1 := by
    have hh : i < EA.lh s := hlen.symm ▸ hi
    have hs : EA.Seq s := hseq
    by_cases h : i=0
    · subst i
      have ht : tag s 0 = 0 := by simpa using htag 0 hi
      simp [arity,hs,not_le_of_gt hh,ht,hname 0 hi]
    · have ht : tag s i = 2 := by simpa [h] using htag i hi
      simp [arity,hs,not_le_of_gt hh,ht,hname i hi,h]
  have hP : LocallyDelta0Pred (fun i : V =>
      i<n+1 → endpoint s i=1 ∧ sort s i=1 ∧ EATypedTermValues.value s e i=i) := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (u : V) := LocallyDelta0Function.const (k := 1) u
    have he := endpoint_locallyDelta0.comp₂ (c s) i
    have hsort := sort_locallyDelta0.comp₂ (c s) i
    have val := (EATermValues.value_locallyDelta0 EATypedTermValues.ops).comp
      (f := ![fun _ => s,fun _ => e,fun _ => e,(· 0)]) (Fin.forall_fin_succ.mpr
        ⟨c s,Fin.forall_fin_succ.mpr ⟨c e,Fin.forall_fin_succ.mpr ⟨c e,
          Fin.forall_fin_succ.mpr ⟨i,finZeroElim⟩⟩⟩⟩)
    exact (LocallyDelta0.lt i (c (n+1))).imp
      ((LocallyDelta0.eq he (c 1)).and ((LocallyDelta0.eq hsort (c 1)).and (LocallyDelta0.eq val i)))
  have all := LocallyDelta0Pred.succ_induction hP (by
    intro h
    have ha0 : arity s 0 = 0 := by simpa using ha 0 h
    exact ⟨by simpa [endpoint] using EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 ha0,
      sort_leaf ha0,EATypedTermValues.value_zero (by simpa using htag 0 h)⟩) (fun i ih hi => by
    have he := ih ((lt_add_one i).trans hi)
    have iz : i+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one i)).ne.symm
    have ip : 0 < i+1 := pos_iff_ne_zero.mpr iz
    have h1 : arity s (i+1)=1 := by simpa [iz] using ha (i+1) hi
    have h2 : tag s (i+1)=2 := by simpa [iz] using htag (i+1) hi
    refine ⟨?_,?_,?_⟩
    · have hw := EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 h1 ip
      simpa [endpoint,he.1] using hw.trans (show endpoint s ((i+1)-1)=1 from by simpa using he.1)
    · exact (sort_succ_term ip h1 h2).2 (by simpa [left] using he.2.1)
    · rw [EATypedTermValues.value_succ h2 ip]
      simp [left,he.2.2])
  have hlast := all n (lt_add_one n)
  refine ⟨⟨hseq,by rw [hlen]; exact lt_of_le_of_lt zero_le (lt_add_one n),?_,?_⟩,
    hlast.2.2,?_⟩
  · rw [hlen, add_tsub_cancel_right]; exact hlast.1
  · rw [hlen, add_tsub_cancel_right]; exact hlast.2.1
  · rintro x ⟨i,hi,_,h1,_,_⟩
    have h := htag i (lt_succ_iff_le.mpr hi)
    rw [h1] at h
    split at h <;> simp at h

end TruthLib.EASuccessorNumeral
