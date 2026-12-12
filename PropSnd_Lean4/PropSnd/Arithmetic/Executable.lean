import PropSnd.Arithmetic.Search

/-! Executable standard-model interpreter for the very same arithmetic
programs. The proof-producing search is unbounded minimization of verify. -/
namespace PropSnd.Arithmetic.Native
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

def encode : List Nat → Nat
  | [] => 0
  | a::xs => Nat.pair a (encode xs) + 1

def decode : Nat → List Nat
  | 0 => []
  | n+1 => n.unpair.1 :: decode n.unpair.2
termination_by s => s
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

private theorem unpair_eq (n : Nat) : n.unpair=(π₁ n,π₂ n) := by
  calc n.unpair = (Nat.pair (π₁ n) (π₂ n)).unpair := congrArg Nat.unpair (by rw [←nat_pair_eq,pair_unpair])
       _ = _ := Nat.unpair_pair _ _

private theorem encode_cons (x : Nat) (s : List Nat) : encode (x::s)=adjoin x (encode s) := by
  simp [encode,adjoin_def,nat_pair_eq]

private theorem decode_cons (x s : Nat) : decode (adjoin x s)=x::decode s := by
  rw [adjoin_def,nat_pair_eq]
  change decode (Nat.succ (Nat.pair x s))=_
  rw [decode,Nat.unpair_pair]

private theorem length_eq (s : Nat) : (decode s).length=len s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases nil_or_adjoin s with rfl|⟨x,t,rfl⟩
    · simp [decode]
    · simp [decode_cons,ih t (lt_adjoin' _ _)]

private theorem entry_eq (s i : Nat) : (getElem? (decode s) i).getD 0=nth s i := by
  induction i generalizing s with
  | zero => rcases nil_or_adjoin s with rfl|⟨x,s,rfl⟩ <;> simp [decode,decode_cons]
  | succ i ih => rcases nil_or_adjoin s with rfl|⟨x,s,rfl⟩ <;> simp [decode,decode_cons,ih]

private theorem snoc_eq (s x : Nat) : encode (decode s ++ [x])=concat s x := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases nil_or_adjoin s with rfl|⟨a,t,rfl⟩
    · simp [decode,encode,adjoin_def,nat_pair_eq]
    · simp [decode_cons,encode_cons,ih t (lt_adjoin' _ _)]

private theorem sub_eq (a b : Nat) : Nat.sub a b = sub a b := by
  apply sub_eq_iff.mpr
  constructor
  · intro h
    have le : Nat.le b a := h.elim Nat.le_of_eq Nat.le_of_lt
    exact (Nat.add_sub_of_le le).symm
  · exact fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt h)

private noncomputable def arDiv {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (a b : V) := a/b

private theorem div_eq (a b : Nat) : Nat.div a b = arDiv a b := by
  apply div_graph.mpr
  constructor
  · intro h
    refine ⟨?_,Nat.lt_mul_div_succ a h⟩
    rcases Nat.lt_or_eq_of_le (Nat.mul_div_le a b) with lt|eq
    · exact Or.inr lt
    · exact Or.inl eq
  · rintro rfl; exact Nat.div_zero _

private theorem mod_eq (a b : Nat) : Nat.mod a b = rem a b := by
  change Nat.mod a b = sub a (b * arDiv a b)
  rw [←div_eq,←sub_eq]
  exact @Nat.mod_eq_sub_mul_div a b

private theorem pow_exp (i : Nat) : 2^i=Exp.exp i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,exp_succ,←ih,Nat.mul_comm]

private def insertBit (i a : Nat) : Nat :=
  if Nat.mod (Nat.div a (2^i)) 2 = 1 then a else a+2^i

private theorem insert_eq' (i a : Nat) : insertBit i a=insert i a := by
  classical
  have hb : Nat.mod (Nat.div a (2^i)) 2 = 1 ↔ i∈a := by
    rw [mem_iff_bit,Bit,LenBit.iff_rem,←pow_exp,mod_eq,div_eq]; rfl
  unfold insertBit
  rw [if_congr hb rfl rfl,insert_eq,bitInsert,pow_exp]

def run : Program → Nat → Nat
  | .arg, x => x
  | .zero, _ => 0
  | .one, _ => 1
  | .plus p q, x => run p x + run q x
  | .times p q, x => run p x * run q x
  | .minus p q, x => Nat.sub (run p x) (run q x)
  | .quot p q, x => Nat.div (run p x) (run q x)
  | .modulo p q, x => Nat.mod (run p x) (run q x)
  | .ins p q, x => insertBit (run p x) (run q x)
  | .pair p q, x => Nat.pair (run p x) (run q x)
  | .fst p, x => (run p x).unpair.1
  | .snd p, x => (run p x).unpair.2
  | .length p, x => (decode (run p x)).length
  | .entry p i, x => (getElem? (decode (run p x)) (run i x)).getD 0
  | .snoc p q, x => encode (decode (run p x) ++ [run q x])
  | .condEq p q yes no, x => if run p x=run q x then run yes x else run no x
  | .call p q, x => run p (run q x)
  | .recN base step, x =>
    let (n,t) := x.unpair
    Nat.rec (run base t) (fun k acc => run step (Nat.pair k (Nat.pair acc t))) n

theorem run_correct (p : Program) (x : Nat) : run p x=p.eval x := by
  induction p generalizing x <;>
    simp only [run,Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_plus,Program.eval_times,
      Program.eval_minus,Program.eval_quot,Program.eval_modulo,Program.eval_ins,Program.eval_pair,Program.eval_fst,
      Program.eval_snd,Program.eval_length,Program.eval_entry,Program.eval_snoc,Program.eval_condEq,Program.eval_call,
      *,sub_eq,mod_eq,insert_eq',←nat_pair_eq,unpair_eq,length_eq,entry_eq,snoc_eq]
  case minus => rfl
  case quot p q ip iq => exact div_eq (p.eval x) (q.eval x)
  case modulo => rfl
  case condEq p q yes no ip iq iy ino =>
    by_cases h : p.eval x=q.eval x <;> simp [h]
  case recN b s ib is =>
    obtain ⟨n,t,e⟩ : ∃ n t : Nat, x=⟪n,t⟫ := ⟨_,_,(pair_unpair _).symm⟩
    subst x
    simp only [pi₁_pair,pi₂_pair]
    induction n with
    | zero => simp
    | succ n ih => rw [Program.eval_rec_succ]; simp only [ih]

def goodInput : Program :=
  .testAnd (.testLt (.snd .arg) (.length (.fst .arg)))
    (.allBelow (.call .sentenceTest (.entry (.snd .arg) (.fst .arg))) (.length (.fst .arg)) (.fst .arg))

private theorem goodPass (s a : Nat) : run goodInput (Nat.pair s a)=1 ↔ SentSeq s ∧ a<len s := by
  rw [run_correct,←nat_pair_eq]
  simp [goodInput,SentSeq,and_comm]

private theorem searchTerminates (s a : Nat) (good : run goodInput (Nat.pair s a)=1) :
    ∃ w, run Checker.verify (Nat.pair w (run thetaProg (Nat.pair s a)))=1 := by
  obtain ⟨hs,ha⟩ := (goodPass ..).mp good
  obtain ⟨p,h⟩ := modelCertificate s a hs ha
  obtain ⟨w,hw⟩ := modelTranslate h
  exact ⟨w,by simpa only [run_correct,←nat_pair_eq,Checker.accepts] using hw⟩

/-- An executable reference generator; mathematical sizes grow very quickly. -/
def generate (s a : Nat) : Nat :=
  if h : run goodInput (Nat.pair s a)=1 then Nat.find (searchTerminates s a h) else 0

theorem generate_correct (s a : Nat) (hs : SentSeq s) (ha : a<len s) :
    AnnotatedProof (generate s a) (Code.Θ s a) := by
  have h := (goodPass s a).mpr ⟨hs,ha⟩
  simp only [generate,dif_pos h]
  simpa only [run_correct,←nat_pair_eq,Checker.accepts] using Nat.find_spec (searchTerminates s a h)

/-- The executable returns the exact function specified by the PA graph,
including its value on inputs outside the domain of (4). -/
theorem generate_graph (s a : Nat) : Semiformula.Evalbm Nat ![generate s a,s,a] generatorDef := by
  by_cases good : run goodInput (Nat.pair s a)=1
  · obtain ⟨hs,ha⟩ := (goodPass s a).mp good
    apply (generator_valid _ _ _ hs ha).mpr
    refine ⟨generate_correct _ _ hs ha,?_⟩
    intro j lt hp
    rw [generate,dif_pos good] at lt
    apply Nat.find_min (searchTerminates s a good) lt
    simpa only [run_correct,←nat_pair_eq,Checker.accepts] using hp
  · apply (generator_invalid _ _ _ (mt (goodPass s a).mpr good)).mpr
    simp [generate,good]

end PropSnd.Arithmetic.Native
