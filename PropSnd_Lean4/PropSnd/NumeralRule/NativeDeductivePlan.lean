import PropSnd.NumeralRule.NativeDeductionRangeMonotone

/-! Fixed analytic proof trees, executed directly on arbitrary internal
formula codes. The stack contains *signed* formulas in the order in which
they were opened; its underlying finite set is the native PA sequent. -/
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
abbrev Form (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := F V 0

def stack : List (Form V) → V
  | [] => 0
  | p::Γ => ⟪p.val,stack Γ⟫

def seq : List (Form V) → V
  | [] => ∅
  | p::Γ => insert p.val (seq Γ)

theorem seq_ok (Γ : List (Form V)) : IsFormulaSet ℒₒᵣ (seq Γ) := by
  induction Γ with
  | nil => simp [seq]
  | cons p Γ h => simp [seq,h]

theorem seq_shift (Γ : List (Form V)) :
    seq (Γ.map Bootstrapping.Semiformula.shift) = setShift ℒₒᵣ (seq Γ) := by
  induction Γ <;> simp [seq, *]

theorem seq_contains {Γ : List (Form V)} {p : Form V} (hp : p ∈ Γ) : p.val ∈ seq Γ := by
  induction Γ with
  | nil => simp at hp
  | cons q Γ ih =>
    rcases List.mem_cons.mp hp with e | e
    · simp [seq,e]
    · simp [seq,ih e]

def nthP : Nat → Program
  | 0 => .fst .arg
  | i+1 => .call (nthP i) (.snd .arg)
def seqP : Nat → Program
  | 0 => .zero
  | i+1 => .ins (.fst .arg) (.call (seqP i) (.snd .arg))
def shiftStackP : Nat → Program
  | 0 => .zero
  | i+1 => .pair (.call shiftFormulaP (.fst .arg)) (.call (shiftStackP i) (.snd .arg))

theorem nthP_ok {Γ : List (Form V)} {p : Form V} {i : ℕ}
    (e : Γ[i]? = some p) : (nthP i).eval (stack Γ) = p.val := by
  induction Γ generalizing i with
  | nil => simp at e
  | cons q Γ ih =>
    cases i with
    | zero => simp at e; simp [nthP,stack,e]
    | succ i =>
      have h := ih (i:=i) (by simpa using e)
      simp [nthP,stack,h]

theorem seqP_ok (Γ : List (Form V)) : (seqP Γ.length).eval (stack Γ) = seq Γ := by
  induction Γ <;> simp [seqP,stack,seq,emptyset_def, *]

theorem shiftStackP_ok (Γ : List (Form V)) :
    (shiftStackP Γ.length).eval (stack Γ) = stack (Γ.map Bootstrapping.Semiformula.shift) := by
  induction Γ with
  | nil => simp [stack,shiftStackP]
  | cons p Γ ih =>
    simp [shiftStackP,stack,ih]
    exact shiftFormulaOut_exact _ p.isSemiformula.isUFormula

inductive Plan where
  | ax (i : ℕ)
  | both (i : ℕ) (l r : Plan)
  | either (i : ℕ) (d : Plan)
  | eigen (i : ℕ) (d : Plan)
  | inst (i k : ℕ) (d : Plan)
  deriving Repr

def node (tag : Nat) (s data : Program) : Program := .plus (.pair s (.pair (.constant tag) data)) .one
private def body (i : Nat) := Program.snd (.minus (nthP i) .one)
private def nameP (k : Nat) := Program.plus (.pair .one (.constant k)) .one
def name (k : Nat) : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar (↑k : V)

/-- Compile a fixed finite analysis of the sequent. The generated program
does not depend on the model, the rank, or any formula parameter. -/
def Plan.code : Plan → Nat → Program
  | .ax i, n => node 0 (seqP n) (nthP i)
  | .both i l r, n =>
    let p := Program.fst (body i)
    let q := Program.snd (body i)
    node 2 (seqP n) (.pair p (.pair q (.pair (.call (l.code (n+1)) (.pair p .arg))
      (.call (r.code (n+1)) (.pair q .arg)))))
  | .either i d, n =>
    let p := Program.fst (body i)
    let q := Program.snd (body i)
    node 3 (seqP n) (.pair p (.pair q (.call (d.code (n+2)) (.pair p (.pair q .arg)))))
  | .eigen i d, n =>
    let m := body i
    node 4 (seqP n) (.pair m (.call (d.code (n+1)) (.pair (.call freeP m) (shiftStackP n))))
  | .inst i k d, n =>
    let m := body i
    let t := nameP k
    let b := Program.call substs1P (.pair t m)
    node 5 (seqP n) (.pair m (.pair t (.call (d.code (n+1)) (.pair b .arg))))

theorem code_primrec (d : Plan) (n : Nat) : Primrec (Native.run (d.code n)) := Native.run_primrec _

inductive Valid : List (Form V) → Plan → Prop where
  | ax {Γ : List (Form V)} {p : Form V} {i} (e : Γ[i]? = some p)
      (h : ∼p ∈ Γ) : Valid Γ (.ax i)
  | both {Γ : List (Form V)} {p q : Form V} {i l r}
      (e : Γ[i]? = some (p ⋏ q)) (a : Valid (p::Γ) l) (b : Valid (q::Γ) r) :
      Valid Γ (.both i l r)
  | either {Γ : List (Form V)} {p q : Form V} {i d}
      (e : Γ[i]? = some (p ⋎ q)) (h : Valid (p::q::Γ) d) : Valid Γ (.either i d)
  | eigen {Γ : List (Form V)} {m : F V 1} {i d}
      (e : Γ[i]? = some (∀' m)) (h : Valid (m.free :: Γ.map Bootstrapping.Semiformula.shift) d) :
      Valid Γ (.eigen i d)
  | inst {Γ : List (Form V)} {m : F V 1} {i k d}
      (e : Γ[i]? = some (∃' m)) (h : Valid (m.subst ![name k] :: Γ) d) :
      Valid Γ (.inst i k d)

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

attribute [local irreducible] substs1P freeP shiftFormulaP in
theorem Valid.checked {Γ : List (Form V)} {d : Plan} (H : Valid Γ d) :
    PA.DerivationOf ((d.code Γ.length).eval (stack Γ)) (seq Γ) := by
  induction H with
  | @ax Γ p i e h =>
    have a : p.val ∈ seq Γ := seq_contains (List.mem_of_getElem? e)
    have b : neg ℒₒᵣ p.val ∈ seq Γ := seq_contains h
    have he : ((Plan.ax i).code Γ.length).eval (stack Γ) = axL (seq Γ) p.val := by
      simp [Plan.code,node,nthP_ok e,seqP_ok,axL]
    rw [he]
    exact ⟨by simp,Theory.Derivation.axL (seq_ok Γ) a b⟩
  | @both Γ p q i l r e _ _ a b =>
    have m : p.val ^⋏ q.val ∈ seq Γ := seq_contains (List.mem_of_getElem? e)
    have he : ((Plan.both i l r).code Γ.length).eval (stack Γ) =
        andIntro (seq Γ) p.val q.val ((l.code (Γ.length+1)).eval (stack (p::Γ)))
          ((r.code (Γ.length+1)).eval (stack (q::Γ))) := by
      simp [Plan.code,node,body,nthP_ok e,seqP_ok,stack,andIntro,qqAnd]
    rw [he]
    exact ⟨by simp,Theory.Derivation.andIntro m a b⟩
  | @either Γ p q i d e _ h =>
    have m : p.val ^⋎ q.val ∈ seq Γ := seq_contains (List.mem_of_getElem? e)
    have he : ((Plan.either i d).code Γ.length).eval (stack Γ) =
        orIntro (seq Γ) p.val q.val ((d.code (Γ.length+2)).eval (stack (p::q::Γ))) := by
      simp [Plan.code,node,body,nthP_ok e,seqP_ok,stack,orIntro,qqOr]
    rw [he]
    exact ⟨by simp,Theory.Derivation.orIntro m h⟩
  | @eigen Γ m i d e _ h =>
    have hm : IsSemiformula ℒₒᵣ 1 m.val := by exact_mod_cast m.isSemiformula
    have mem : (^∀ m.val) ∈ seq Γ := seq_contains (List.mem_of_getElem? e)
    have he : ((Plan.eigen i d).code Γ.length).eval (stack Γ) =
        allIntro (seq Γ) m.val ((d.code (Γ.length+1)).eval
          (stack (m.free::Γ.map Bootstrapping.Semiformula.shift))) := by
      simp [Plan.code,node,body,nthP_ok e,seqP_ok,stack,allIntro,qqAll,shiftStackP_ok,freeP_exact hm]
    simp only [List.length_cons,List.length_map,seq,seq_shift] at h
    rw [he]
    exact ⟨by simp,Theory.Derivation.allIntro mem h⟩
  | @inst Γ m i k d e _ h =>
    have hm : IsSemiformula ℒₒᵣ 1 m.val := by exact_mod_cast m.isSemiformula
    have mem : (^∃ m.val) ∈ seq Γ := seq_contains (List.mem_of_getElem? e)
    have ht : IsTerm ℒₒᵣ (name (V:=V) k).val := by simp [name]
    have et : (⟪(1:V),(↑k:V)⟫+1) = (name (V:=V) k).val := by simp [name,qqFvar]
    have he : ((Plan.inst i k d).code Γ.length).eval (stack Γ) =
        exIntro (seq Γ) m.val (name k).val ((d.code (Γ.length+1)).eval
          (stack (m.subst ![name k]::Γ))) := by
      simp only [Plan.code,node,body,nameP,nthP_ok e,seqP_ok,stack,exIntro,
        Program.eval_call,Program.eval_plus,Program.eval_snd,
        Program.eval_pair,Program.eval_one,Program.eval_constant,Program.eval_minus,
        Program.eval_arg,pi₂_pair,Bootstrapping.Semiformula.val_ex,qqEx,
        add_tsub_cancel_right,et,substs1P_exact ht hm,Nat.cast_ofNat]
      rfl
    rw [he]
    exact ⟨by simp,Theory.Derivation.exIntro mem ht h⟩
end
end PropSnd.NumeralRule.NativeDeductive

