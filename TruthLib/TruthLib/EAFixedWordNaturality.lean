import TruthLib.EAFixedGraphWords

/-! A fixed standard graph word is one standard numeral in every EA model.
These are external structural inductions on the fixed formula and its
arithmetic terms, not induction on an internal code. -/
set_option linter.unusedSimpArgs false

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAStrings EAWordConstructors EAFieldLexer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem exp_nat_cast (n : ℕ) : (Exp.exp n : ℕ) = Exp.exp (n : V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,EA.exp_succ,EA.exp_succ,Nat.cast_mul,ih]
    congr 1

theorem log_nat_cast (n : ℕ) (hn : 0 < n) : (log n : ℕ) = log (n : V) := by
  symm
  have hn' : (0 : V) < n := by exact_mod_cast hn
  apply Arithmetic.log_eq_of_pos hn' (EA.exponential_exp ((log n : ℕ):V))
  · rw [←exp_nat_cast]
    have h := EA.exp_log_le_self hn
    rcases h with h | h
    · rw [h]
    · exact (Nat.cast_lt.mpr h).le
  · rw [←exp_nat_cast]
    rw [←Nat.cast_ofNat (R := V) (n := 2),←Nat.cast_mul]
    exact Nat.cast_lt.mpr (show n < (2:ℕ)*Exp.exp (log n) from EA.lt_two_mul_exponential_log hn)

theorem block_nat_cast (b d : ℕ) : (block b d : ℕ) = block (b:V) (d:V) := by
  simp only [block,Nat.cast_add,exp_nat_cast]

theorem append_nat_cast (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (append a b : ℕ) = append (a:V) (b:V) := by
  have ha' : (0:V) < a := by exact_mod_cast ha
  have hb' : (0:V) < b := by exact_mod_cast hb
  have hN : append a b + Exp.exp (log b) = a*Exp.exp (log b)+b := by
    rw [append_eq_mul_payload ha hb, add_assoc, sub_add_self_of_le (EA.exp_log_le_self hb)]
  have hV : append (a:V) (b:V) + Exp.exp (log (b:V)) = (a:V)*Exp.exp (log (b:V))+(b:V) := by
    rw [append_eq_mul_payload ha' hb',add_assoc,sub_add_self_of_le (EA.exp_log_le_self hb')]
  have hN' := congrArg (fun x : ℕ => (x:V)) hN
  simp only [Nat.cast_add,Nat.cast_mul,exp_nat_cast,log_nat_cast b hb] at hN'
  exact add_right_cancel (hN'.trans hV.symm)

theorem nameWidth_nat_cast (n : ℕ) : (nameWidth n : ℕ) = nameWidth (n:V) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nameWidth]
  · have hn' : (0:V) < n := by exact_mod_cast hn
    rw [nameWidth,ite_eq_right hn.ne',nameWidth,ite_eq_right hn'.ne',Nat.cast_add,
      log_nat_cast n hn,Nat.cast_one]

private theorem under_nat_cast (n : ℕ) : (EA.under n : ℕ) = EA.under (n:V) := by
  have hN : EA.under n+1 = Exp.exp n := by
    exact sub_add_self_of_le (pos_iff_one_le.mp (EA.exp_pos n))
  have hV : EA.under (n:V)+1 = Exp.exp (n:V) := by
    exact sub_add_self_of_le (pos_iff_one_le.mp (EA.exp_pos (n:V)))
  have hc := congrArg (fun x : ℕ => (x:V)) hN
  simp only [Nat.cast_add,Nat.cast_one,exp_nat_cast] at hc
  exact add_right_cancel (hc.trans hV.symm)

theorem variableToken_nat_cast (t x : ℕ) : (variableToken t x : ℕ) = variableToken (t:V) (x:V) := by
  change ((append (append (append (block 4 t) (block (nameWidth x) (EA.under (nameWidth x))))
    (block 1 0)) (block (nameWidth x) x) : ℕ) : V) = _
  rw [append_nat_cast _ _ (append_pos ..) (block_pos ..),
    append_nat_cast _ _ (append_pos ..) (block_pos ..),
    append_nat_cast _ _ (block_pos ..) (block_pos ..),
    block_nat_cast,block_nat_cast,block_nat_cast,block_nat_cast]
  simp only [under_nat_cast,nameWidth_nat_cast,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
  rfl

theorem node_pos (t q : V) : 0 < node t q := append_pos _ _
theorem fork_pos (t p q : V) : 0 < fork t p q := append_pos _ _
theorem bind_pos (t x p : V) : 0 < bind t x p := append_pos _ _

theorem node_nat_cast (t q : ℕ) (hq : 0 < q) : (node t q : ℕ) = node (t:V) (q:V) := by
  unfold node fixedToken
  rw [append_nat_cast _ _ (block_pos ..) hq, block_nat_cast]
  rfl

theorem fork_nat_cast (t p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (fork t p q : ℕ) = fork (t:V) (p:V) (q:V) := by
  unfold fork fixedToken
  rw [append_nat_cast _ _ (append_pos ..) hq,append_nat_cast _ _ (block_pos ..) hp,block_nat_cast]
  rfl

theorem bind_nat_cast (t x q : ℕ) (hq : 0 < q) :
    (bind t x q : ℕ) = bind (t:V) (x:V) (q:V) := by
  unfold bind
  rw [append_nat_cast _ _ (variableToken_pos ..) hq,variableToken_nat_cast]

theorem termCode_pos {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) :
    (0:V) < termCode t v := by
  cases t with
  | bvar i => exact variableToken_pos _ _
  | fvar x => exact x.elim
  | func f _ =>
    cases f
    · exact fixedToken_pos _
    · exact append_pos _ _
    · exact append_pos _ _
    · exact append_pos _ _

theorem termCode_nat_cast {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) :
    (termCode t v : ℕ) = (termCode t v : V) := by
  induction t with
  | bvar i => simpa [termCode,var] using variableToken_nat_cast (V := V) 1 (v i)
  | fvar x => exact x.elim
  | func f xs ih =>
    cases f
    · simp only [termCode,zero,fixedToken,block_nat_cast,Nat.cast_zero]
      congr 1
    · have hz : ((zero : ℕ) : V) = (zero : V) := by
        simp only [zero,fixedToken,block_nat_cast,Nat.cast_zero]
        congr 1
      have h := node_nat_cast (V := V) 2 (zero : ℕ) (fixedToken_pos 0)
      rw [hz,Nat.cast_two] at h
      exact h
    · simp only [termCode,sum]
      rw [fork_nat_cast _ _ _ (termCode_pos (V := ℕ) (xs 0) v) (termCode_pos (V := ℕ) (xs 1) v),ih,ih]
      congr 1
    · simp only [termCode,prod]
      rw [fork_nat_cast _ _ _ (termCode_pos (V := ℕ) (xs 0) v) (termCode_pos (V := ℕ) (xs 1) v),ih,ih]
      congr 1

attribute [local simp] node_pos fork_pos bind_pos code_pos termCode_pos append_pos fixedToken_pos variableToken_pos

private theorem relationCode_nat_cast {n m : ℕ} (r : (ℒₒᵣ).Rel m)
    (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (fresh : ℕ) :
    ((relationCode r ts v fresh : ℕ) : V) = relationCode r ts v fresh := by
  cases r <;> simp [relationCode,eql,ex,next,sum,var, fork_nat_cast,bind_nat_cast,
    node_nat_cast,termCode_nat_cast,variableToken_nat_cast,Nat.cast_ofNat] <;> congr

theorem code_nat_cast {n : ℕ} (p : ArithmeticSemisentence n)
    (v : Fin n → ℕ) (fresh : ℕ) :
    ((code p v fresh : ℕ) : V) = code p v fresh := by
  induction p using Semiformula.rec' generalizing fresh with
  | hverum =>
    change ((eql (zero : ℕ) zero : ℕ) : V) = eql (zero : V) zero
    simp [eql,zero,fixedToken,fork_nat_cast,block_nat_cast,block_pos] ; congr
  | hfalsum =>
    change ((neg (eql (zero : ℕ) zero) : ℕ) : V) = neg (eql (zero : V) zero)
    simp [neg,eql,zero,fixedToken,node_nat_cast,fork_nat_cast,block_nat_cast,block_pos] ; congr
  | hrel r ts => exact relationCode_nat_cast r ts v fresh
  | hnrel r ts =>
    change ((neg (relationCode r ts v fresh : ℕ) : ℕ) : V) =
      neg (relationCode r ts v fresh : V)
    have hpos : 0 < (relationCode r ts v fresh : ℕ) := by cases r <;> exact append_pos _ _
    rw [neg,node_nat_cast _ _ hpos,relationCode_nat_cast]
    congr
  | hand l r hl hr =>
    change ((meet (code l v fresh : ℕ) (code r v fresh) : ℕ) : V) =
      meet (code l v fresh : V) (code r v fresh)
    simp [meet,fork_nat_cast,hl,hr] ; congr
  | hor l r hl hr =>
    change ((join (code l v fresh : ℕ) (code r v fresh) : ℕ) : V) =
      join (code l v fresh : V) (code r v fresh)
    simp [join,fork_nat_cast,hl,hr] ; congr
  | hall r hr =>
    let l : ℕ := code r (fresh :> v) (fresh+1)
    let q : V := code r (fresh :> v) (fresh+1)
    have h : (l:V)=q := hr _ _
    have hp : 0 < l := code_pos r _ _
    have hf := bind_nat_cast (V := V) 10 fresh l hp
    rw [h] at hf
    have he :
        ((code (Semiformula.all r) v fresh : ℕ) : V) = ((bind 10 fresh l : ℕ) : V) := by
      simp only [code,Semiformula.rec',all,l]
      congr 2
      exact Arithmetic.natCast_nat fresh
    refine he.trans (hf.trans ?_)
    congr 1
  | hexs r hr =>
    let l : ℕ := code r (fresh :> v) (fresh+1)
    let q : V := code r (fresh :> v) (fresh+1)
    have h : (l:V)=q := hr _ _
    have hp : 0 < l := code_pos r _ _
    have hf := bind_nat_cast (V := V) 9 fresh l hp
    rw [h] at hf
    have he :
        ((code (Semiformula.exs r) v fresh : ℕ) : V) = ((bind 9 fresh l : ℕ) : V) := by
      simp only [code,Semiformula.rec',ex,l]
      congr 2
      exact Arithmetic.natCast_nat fresh
    refine he.trans (hf.trans ?_)
    congr 1

/-- Every word is a fixed standard natural number, independently of the
EA model. Thus the code parameter can be replaced by an arithmetic numeral
rather than an extra nonstandard parameter in the interpretation. -/
theorem templateWords_nat_cast (E : ArithmeticSemisentence 1) (Ln L0 L1 : ArithmeticSemisentence 2)
    (J : ArithmeticSemisentence 3) (k : Fin 9) :
    ((templateWords E Ln L0 L1 J k : ℕ) : V) = templateWords E Ln L0 L1 J k := by
  have hk : ∀ i : Fin 9, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  rcases hk k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [templateWords, node_nat_cast,fork_nat_cast,bind_nat_cast,append_nat_cast,
      code_nat_cast,variableToken_nat_cast,fixedToken,eql,var,ex,neg,block_nat_cast,block_pos,Nat.cast_ofNat] <;> congr

theorem templateWidth_nat_cast (E : ArithmeticSemisentence 1) (Ln L0 L1 : ArithmeticSemisentence 2)
    (J : ArithmeticSemisentence 3) :
    (((templates E Ln L0 L1 J : EAFormulaTemplates.Templates ℕ).width : ℕ) : V) =
      (templates E Ln L0 L1 J : EAFormulaTemplates.Templates V).width := by
  simp only [templates]
  generalize Finset.univ (α := Fin 9) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    classical
    rw [@Finset.sum_insert _ ℕ _ _ instAddCommMonoid_foundation _ _ hk,Finset.sum_insert hk,Nat.cast_add,ih,
      log_nat_cast _ (templateWords_pos E Ln L0 L1 J k),templateWords_nat_cast]

end TruthLib.EAFixedGraphWords
