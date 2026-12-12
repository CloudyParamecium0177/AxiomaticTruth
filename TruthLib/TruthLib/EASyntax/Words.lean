import TruthLib.EAWordConstructors
import TruthLib.EARawConstructorFV
import TruthLib.EASuccessorNumeralGraph
import TruthLib.EATermValueEmbedding

/-! Internal EA words, literal constructors, legality, value and environment update.
The historical namespaces are kept in place to avoid an encoding or API change.
The fixed-template compiler and disquotation over satisfaction relations are clients. -/

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAStrings EAWordConstructors

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def node (tag p : V) : V := append (fixedToken tag) p
noncomputable def fork (tag p q : V) : V := append (append (fixedToken tag) p) q
noncomputable def bind (tag x p : V) : V := append (variableToken tag x) p

noncomputable def var (x : V) : V := variableToken 1 x
noncomputable def zero : V := fixedToken 0
noncomputable def next (p : V) : V := node 2 p
noncomputable def sum (p q : V) : V := fork 3 p q
noncomputable def prod (p q : V) : V := fork 4 p q
noncomputable def eql (p q : V) : V := fork 5 p q
noncomputable def neg (p : V) : V := node 6 p
noncomputable def meet (p q : V) : V := fork 7 p q
noncomputable def join (p q : V) : V := fork 8 p q
noncomputable def ex (x p : V) : V := bind 9 x p
noncomputable def all (x p : V) : V := bind 10 x p

end TruthLib.EAFixedGraphWords

namespace TruthLib.EAFixedGraphDisquotation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFixedGraphWords TruthLib.EAWordConstructors TruthLib.EAStrings
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix


variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem exp_four : Exp.exp (4 : V) = 16 := by
  have h : (4 : V) = 1+1+1+1 := by norm_num
  rw [h, EA.exp_add, EA.exp_add, EA.exp_add]
  simp
  norm_num

private theorem oneRow {s t x : V} (hs : 0 < s)
    (h : lexStep s (log s) 0 = ⟪log s,⟪t,x⟫⟫)
    (hlog : 0 < log s) :
    RawComplete s 1 ∧ tag (tokenize s (log s) 1) 0 = t ∧ name (tokenize s (log s) 1) 0 = x := by
  have he : lexRow s (log s) 0 = ⟪log s,⟪t,x⟫⟫ := by rw [lexRow_zero,h]
  have hat : znth (tokenize s (log s) 1) 0 = ⟪t,x⟫ := by
    rw [tokenize_entry (by simp : (0:V) < 1)]
    simp [he]
  refine ⟨⟨hs,?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [lt_one_iff_eq_zero.mp hi,he]
    intro heq
    have hh := le_pair_left (log s) (⟪t,x⟫ : V)
    rw [heq] at hh
    exact hlog.not_ge hh
  · right
    simp [he]
  · simp [tag,hat]
  · simp [name,hat]

private theorem fixedHeader (t : V) (ht : t ≤ 10) (hw : t < Exp.exp 4) (hn : ¬nameTag t) :
    RawComplete (fixedToken t) 1 ∧
      tag (tokenize (fixedToken t) (log (fixedToken t)) 1) 0 = t ∧
      name (tokenize (fixedToken t) (log (fixedToken t)) 1) 0 = 0 := by
  apply oneRow (fixedToken_pos t) _ (by rw [fixedToken_width hw]; simp)
  have h := lex_constant_token (pre := (1:V)) (tail := (1:V)) (by simp) (by simp) ht hw hn
  change lexStep (append (append 1 (fixedToken t)) 1) (log (append (append 1 (fixedToken t)) 1)) (log 1) = _ at h
  simpa [one_append (fixedToken_pos t),append_one (fixedToken_pos t),fixedToken_width hw] using h

theorem namedHeader (t x : V) (ht : t ≤ 10) (hw : t < Exp.exp 4) (hn : nameTag t) :
    RawComplete (variableToken t x) 1 ∧
      tag (tokenize (variableToken t x) (log (variableToken t x)) 1) 0 = t ∧
      name (tokenize (variableToken t x) (log (variableToken t x)) 1) 0 = x := by
  apply oneRow (variableToken_pos t x) _ (by rw [variableToken_width hw]; simp)
  have h := scan_variableToken (pre := (1:V)) (tail := (1:V)) (name := x)
    (by simp) (by simp) ht hw hn
  dsimp only at h
  simpa [one_append (variableToken_pos t x),append_one (variableToken_pos t x)] using h

theorem headFixed (t a : V) (ht : t ≤ 10) (hw : t < Exp.exp 4) (hn : ¬ nameTag t)
    (ha : (if t ≤ 1 then 0 else if t = 2 ∨ t = 6 ∨ t = 9 ∨ t = 10 then 1
      else if t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 then 2 else 3) = a) :
    HeadPacket (fixedToken t) a t := by
  obtain ⟨hp,ht',hn'⟩ := fixedHeader t ht hw hn
  refine ⟨hp,?_,ht'⟩
  simp only [arity,ht',hn',(tokenize_table _ _ _).1,(tokenize_table _ _ _).2]
  simp [ha]

theorem headNamed (t x a : V) (ht : t ≤ 10) (hw : t < Exp.exp 4) (hn : nameTag t)
    (ha : (if t ≤ 1 then 0 else if t = 2 ∨ t = 6 ∨ t = 9 ∨ t = 10 then 1
      else if t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 then 2 else 3) = a) :
    HeadPacket (variableToken t x) a t := by
  obtain ⟨hp,ht',hn'⟩ := namedHeader t x ht hw hn
  refine ⟨hp,?_,ht'⟩
  have hnot : ¬ (t ≠ 1 ∧ t ≠ 9 ∧ t ≠ 10) := by
    intro h
    rcases hn with rfl | rfl | rfl
    · exact h.1 rfl
    · exact h.2.1 rfl
    · exact h.2.2 rfl
  simp [arity,ht',hn',(tokenize_table _ _ _).1,(tokenize_table _ _ _).2,hnot,ha]

/-- Actual admissible term words in the fixed graph serializer. -/
def TermWord (p : V) : Prop := ∃ n, ParsedPacket p n 1
/-- Actual admissible formula words in the fixed graph serializer. -/
def FormulaWord (p : V) : Prop := ∃ n, ParsedPacket p n 2

theorem legal_zero : TermWord (zero : V) := by
  exact ⟨1,parsed_leaf (headFixed 0 0 (by exact_mod_cast (by decide : (0:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (0:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))⟩

theorem legal_var (x : V) : TermWord (var x) := by
  exact ⟨1,parsed_leaf (headNamed 1 x 0 (by exact_mod_cast (by decide : (1:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (1:ℕ)<16)) (by simp [nameTag]) (by norm_num))⟩

theorem legal_next {s : V} (hs : TermWord s) : TermWord (next s) := by
  obtain ⟨n,hn⟩ := hs
  exact ⟨1+n,parsed_unary (headFixed 2 1 (by exact_mod_cast (by decide : (2:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (2:ℕ)<16)) (by norm_num [nameTag]) (by norm_num)) hn (by simp)⟩

private theorem forkParser {id l r k o : V} (ht : HeadPacket (fixedToken id) 2 id)
    (h : BinarySorts id k o) (hl : ∃ n, ParsedPacket l n k) (hr : ∃ n, ParsedPacket r n k) :
    ∃ n, ParsedPacket (fork id l r) n o := by
  obtain ⟨m,hm⟩ := hl
  obtain ⟨n,hn⟩ := hr
  unfold fork
  rw [append_assoc (fixedToken_pos _) hm.1.1 hn.1.1]
  exact ⟨1+(m+n),parsed_binary ht hm hn h⟩

theorem legal_sum {s t : V} (hs : TermWord s) (ht : TermWord t) : TermWord (sum s t) :=
  forkParser (headFixed 3 2 (by exact_mod_cast (by decide : (3:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (3:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
    (.inl ⟨.inl rfl,rfl,rfl⟩) hs ht

theorem legal_prod {s t : V} (hs : TermWord s) (ht : TermWord t) : TermWord (prod s t) :=
  forkParser (headFixed 4 2 (by exact_mod_cast (by decide : (4:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (4:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
    (.inl ⟨.inr rfl,rfl,rfl⟩) hs ht

theorem legal_eql {s t : V} (hs : TermWord s) (ht : TermWord t) : FormulaWord (eql s t) :=
  forkParser (headFixed 5 2 (by exact_mod_cast (by decide : (5:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (5:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
    (.inr (.inl ⟨rfl,rfl,rfl⟩)) hs ht

theorem legal_neg {s : V} (hs : FormulaWord s) : FormulaWord (neg s) := by
  obtain ⟨n,hn⟩ := hs
  exact ⟨1+n,parsed_unary (headFixed 6 1 (by exact_mod_cast (by decide : (6:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (6:ℕ)<16)) (by norm_num [nameTag]) (by norm_num)) hn (by norm_num)⟩

theorem legal_meet {s t : V} (hs : FormulaWord s) (ht : FormulaWord t) : FormulaWord (meet s t) :=
  forkParser (headFixed 7 2 (by exact_mod_cast (by decide : (7:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (7:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
    (.inr (.inr ⟨.inl rfl,rfl,rfl⟩)) hs ht

theorem legal_join {s t : V} (hs : FormulaWord s) (ht : FormulaWord t) : FormulaWord (join s t) :=
  forkParser (headFixed 8 2 (by exact_mod_cast (by decide : (8:ℕ)≤10)) (by rw [exp_four]; exact_mod_cast (by decide : (8:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
    (.inr (.inr ⟨.inr rfl,rfl,rfl⟩)) hs ht

theorem legal_ex (x : V) {s : V} (hs : FormulaWord s) : FormulaWord (ex x s) := by
  obtain ⟨n,hn⟩ := hs
  exact ⟨1+n,parsed_unary (headNamed 9 x 1 (by exact_mod_cast (by decide : (9:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (9:ℕ)<16)) (by simp [nameTag]) (by norm_num)) hn (by norm_num)⟩

theorem legal_all (x : V) {s : V} (hs : FormulaWord s) : FormulaWord (all x s) := by
  obtain ⟨n,hn⟩ := hs
  exact ⟨1+n,parsed_unary (headNamed 10 x 1 (by exact_mod_cast (by decide : (10:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (10:ℕ)<16)) (by simp [nameTag]) (by norm_num)) hn (by norm_num)⟩

/-- Exact value equations on actual legal raw term words. These are where
the model's typed token table and elementary arithmetic value scan enter. -/
structure RawTerms {Env : Type} (eval : V → Env → V) (read : Env → V → V) : Prop where
  zero : ∀ e, eval zero e = 0
  var : ∀ x e, eval (var x) e = read e x
  next : ∀ s e, TermWord s → eval (next s) e = eval s e + 1
  sum : ∀ s t e, TermWord s → TermWord t → eval (sum s t) e = eval s e + eval t e
  prod : ∀ s t e, TermWord s → TermWord t → eval (prod s t) e = eval s e * eval t e

/-- Actual parsed word value from the root of the actual lexical registry. -/
noncomputable def wordValue (p e : V) : V :=
  EATypedTermValues.value (rawTokens p) e (EA.lh (rawTokens p)-1)

theorem wordValue_root {p n : V} (hp : RawComplete p n) (e : V) :
    wordValue p e = EATypedTermValues.value (tokenize p (log p) n) e (n-1) := by
  rw [wordValue,rawTokens_of_complete hp,(tokenize_table _ _ _).2]

theorem wordValue_zero (e : V) : wordValue zero e = 0 := by
  obtain ⟨hp,ht,_⟩ := fixedHeader (0:V) (by simp) (by rw [exp_four]; exact_mod_cast (by decide : (0:ℕ)<16)) (by norm_num [nameTag])
  change wordValue (fixedToken 0) e = 0
  rw [wordValue_root hp]
  exact EATypedTermValues.value_zero (by simpa using ht)

theorem wordValue_var (x e : V) : wordValue (var x) e = znth e x := by
  obtain ⟨hp,ht,hn⟩ := namedHeader (1:V) x (by simp)
    (by rw [exp_four]; exact_mod_cast (by decide : (1:ℕ)<16)) (by simp [nameTag])
  change wordValue (variableToken 1 x) e = _
  rw [wordValue_root hp,show (1:V)-1 = 0 by simp,
    EATypedTermValues.value_var ht,hn]

theorem wordValue_next {p : V} (hp : TermWord p) (e : V) :
    wordValue (next p) e = wordValue p e + 1 := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨hh,ht,_⟩ := fixedHeader (2:V) (by exact_mod_cast (by decide : (2:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (2:ℕ)<16)) (by norm_num [nameTag])
  obtain ⟨embH,embP⟩ := rawConcat_embeddings hh hn.1
  have hht : (0:V) < EA.lh (tokenize (fixedToken 2) (log (fixedToken 2)) 1) := by
    rw [(tokenize_table _ _ _).2]; simp
  have hn' : n-1 < EA.lh (tokenize p (log p) n) := by
    rw [(tokenize_table _ _ _).2]
    exact pred_lt_self_of_pos hn.2.1
  have he := embP.termValue_typed e (n-1) hn' hn.2.2.2
  have htag := (embH.tag_eq hht).trans ht
  have hc := rawConcat_complete hh hn.1
  change wordValue (append (fixedToken 2) p) e = _
  rw [wordValue_root hc,wordValue_root hn.1,show (1:V)+n-1 = n by
    rw [add_comm, add_tsub_cancel_right]]
  rw [EATypedTermValues.value_succ (by simpa using htag) hn.2.1]
  unfold left
  rw [show EATypedTermValues.value
     (tokenize (append (fixedToken 2) p) (log (append (fixedToken 2) p)) (1+n)) e (n-1) =
    EATypedTermValues.value (tokenize p (log p) n) e (n-1) by
    simpa only [zero_add] using he]

private theorem wordValue_arith_binary {p q id : V}
    (hp : TermWord p) (hq : TermWord q) (hd : id = 3 ∨ id = 4) (e : V) :
    wordValue (fork id p q) e =
      if id = 3 then wordValue p e + wordValue q e else wordValue p e * wordValue q e := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  obtain ⟨hh,htag,_⟩ := fixedHeader id
    (by rcases hd with rfl | rfl
        · exact_mod_cast (by decide : (3:ℕ)≤10)
        · exact_mod_cast (by decide : (4:ℕ)≤10))
    (by rw [exp_four]; rcases hd with rfl | rfl
        · exact_mod_cast (by decide : (3:ℕ)<16)
        · exact_mod_cast (by decide : (4:ℕ)<16))
    (by rcases hd with rfl | rfl <;> norm_num [nameTag])
  let m := u+v
  let pq := append p q
  let s := tokenize pq (log pq) m
  let f := append (fixedToken id) pq
  let t := tokenize f (log f) (1+m)
  obtain ⟨hL,hR⟩ := rawConcat_embeddings hu.1 hv.1
  have hmid := rawConcat_complete hu.1 hv.1
  obtain ⟨hHead,hSub⟩ := rawConcat_embeddings hh hmid
  have hu' : u-1 < EA.lh (tokenize p (log p) u) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hu.2.1
  have hv' : v-1 < EA.lh (tokenize q (log q) v) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hv.2.1
  have hpos : 0 < m := zero_le.trans_lt (lt_add_of_pos_right _ hv.2.1)
  have hhead : (0:V) < EA.lh (tokenize (fixedToken id) (log (fixedToken id)) 1) := by
    rw [(tokenize_table _ _ _).2]; simp
  have hroot : tag t m = id := by simpa [t,f,add_zero] using (hHead.tag_eq hhead).trans htag
  have hLpos : v+(u-1) = m-1 := by
    unfold m
    rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hu.2.1)]
  have h1 : m-1 < EA.lh s := by rw [show EA.lh s = m from (tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hpos
  have h2 : v-1 < EA.lh s := by
    rw [show EA.lh s = m from (tokenize_table _ _ _).2]
    exact (pred_lt_self_of_pos hv.2.1).trans_le le_add_self
  have hu0 : sort (tokenize p (log p) u) (u-1) ≠ 0 := by rw [hu.2.2.2]; simp
  have hv0 : sort (tokenize q (log q) v) (v-1) ≠ 0 := by rw [hv.2.2.2]; simp
  have huS : sort s (m-1) = 1 := by
    simpa [s,pq,m,hLpos,hu.2.2.2] using (hL.subtree _ hu' hu0).1
  have hvS : sort s (v-1) = 1 := by
    simpa only [s,pq,m,zero_add,hv.2.2.2] using (hR.subtree _ hv' hv0).1
  have hEL : endpoint s (m-1) = v+1 := by simpa [s,pq,m,hLpos,hu.2.2.1] using (hL.subtree _ hu' hu0).2
  have hEL' : endpoint t (left t m) = v+1 := by
    have hne : sort s (m-1) ≠ 0 := by rw [huS]; simp
    have hx : endpoint t (m-1) = endpoint s (m-1) := by
      simpa only [zero_add] using (hSub.subtree _ h1 hne).2
    exact hx.trans hEL
  have hB : 1 < endpoint t (left t m) := by
    rw [hEL']; exact lt_iff_succ_le.mpr (add_le_add_left (pos_iff_one_le.mp hv.2.1) _)
  have hRt : right t m = v-1 := by
    unfold right
    rw [hEL',← one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  have vL : EATypedTermValues.value t e (left t m) = wordValue p e := by
    have hz : EATypedTermValues.value s e (m-1) = wordValue p e := by
      rw [wordValue_root hu.1]
      simpa [s,pq,m,hLpos] using hL.termValue_typed e (u-1) hu' hu.2.2.2
    have hx : EATypedTermValues.value t e (m-1) = EATypedTermValues.value s e (m-1) := by
      simpa only [zero_add] using hSub.termValue_typed e (m-1) h1 huS
    exact hx.trans hz
  have vR : EATypedTermValues.value t e (right t m) = wordValue q e := by
    rw [hRt]
    have hz : EATypedTermValues.value s e (v-1) = wordValue q e := by
      rw [wordValue_root hv.1]
      simpa only [s,pq,m,zero_add] using hR.termValue_typed e (v-1) hv' hv.2.2.2
    have hx : EATypedTermValues.value t e (v-1) = EATypedTermValues.value s e (v-1) := by
      simpa only [zero_add] using hSub.termValue_typed e (v-1) h2 hvS
    exact hx.trans hz
  have hF : wordValue (fork id p q) e = EATypedTermValues.value t e m := by
    unfold fork
    rw [append_assoc (fixedToken_pos _) hu.1.1 hv.1.1]
    change wordValue f e = _
    rw [wordValue_root (rawConcat_complete hh hmid),show (1:V)+m-1 = m by
      rw [add_comm,add_tsub_cancel_right]]
  rcases hd with rfl | rfl
  · rw [hF, EATypedTermValues.value_add hroot hpos hB, vL,vR, ite_eq_left rfl]
  · rw [hF, EATypedTermValues.value_mul hroot hpos hB, vL,vR, ite_eq_right (by norm_num)]

/-- All genuine raw word value rules are discharged for dense coded
environments, with no use of PA induction or an external evaluator. -/
theorem actualRawTerms : RawTerms (wordValue : V → V → V) (fun e x => znth e x) :=
  ⟨wordValue_zero,wordValue_var,fun _ _ h => wordValue_next h _,
    fun p q e hp hq => by simpa [sum] using wordValue_arith_binary (id := 3) hp hq (Or.inl rfl) e,
    fun p q e hp hq => by simpa [prod] using wordValue_arith_binary (id := 4) hp hq (Or.inr rfl) e⟩


open Bounding in
private noncomputable def putMaker (e x a : V) : CourseOfValues.Construction V 0 where
  val _ i _ := if i=x then a else znth e i
  bound _ _ := e+a
  val_locallyDelta0 := LocallyDelta0Function.ite (LocallyDelta0.eq (.var 1) (.const x))
    (.const a) (LocallyDelta0Function.znth.comp₂ (.const e) (.var 1))
  bound_locallyDelta0 := .const _
  bound_monotone := fun _ _ _ _ => le_rfl

/-- Extend a numeric name environment by one genuine internal EA sequence. -/
noncomputable def densePut (e x a : V) : V :=
  (putMaker e x a).table ![] (max (EA.lh e) (x+1))

theorem densePut_read (e x a y : V) :
    znth (densePut e x a) y = if y=x then a else znth e y := by
  let n := max (EA.lh e) (x+1)
  let mk := putMaker e x a
  by_cases hy : y<n
  · change znth (mk.table ![] n) y = _
    rw [mk.znth_table hy,mk.result_eq_val]
    · rfl
    · change (if y=x then a else znth e y) ≤ e+a
      split
      · exact le_add_self
      · exact (znth_le _ _).trans le_self_add
  · have he : EA.lh e ≤ y := (le_max_left _ _).trans (le_of_not_gt hy)
    have hx : y ≠ x := by
      intro h
      subst y
      exact hy ((lt_add_one x).trans_le (le_max_right _ _))
    unfold densePut
    rw [EA.znth_prop_not (.inr ?_),ite_eq_right hx,EA.znth_prop_not (.inr he)]
    change EA.lh (mk.table ![] n) ≤ y
    rw [(mk.table_seq n).2]
    exact le_of_not_gt hy

end TruthLib.EAFixedGraphDisquotation

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem FormulaWord.locallyDelta0 : LocallyDelta0Pred (FormulaWord (V := V)) := by
  let s := LocallyDelta0Function.var (V := V) (1 : Fin 2)
  let n := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  let w := packetWidth_local.comp₁ s
  let t := tokenize_local.comp₃ s w n
  let j := LocallyDelta0Function.sub.comp₂ n (.const 1)
  let e := endpoint_locallyDelta0.comp₂ t j
  let k := sort_locallyDelta0.comp₂ t j
  exact (LocallyDelta0.bexs_le_function packetWidth_local
    ((rawComplete_local.comp₂ s n).and ((LocallyDelta0.lt (.const 0) n).and
      ((LocallyDelta0.eq e (.const 1)).and (LocallyDelta0.eq k (.const 2)))))).of_iff
    (fun u => by
      change (∃ a, ParsedPacket (u 0) a 2) ↔ (∃ a ≤ log (u 0), ParsedPacket (u 0) a 2)
      exact ⟨fun ⟨a,ha⟩ => ⟨a,rawComplete_le ha.1,ha⟩, fun ⟨a,_,ha⟩ => ⟨a,ha⟩⟩)

def HasFree (p x : V) : Prop := ∃ n, RawComplete p n ∧ RawFV p n x

theorem HasFree.locallyDelta0 {x : V} : LocallyDelta0Pred (fun p => HasFree p x) := by
  let s := LocallyDelta0Function.var (V := V) (1 : Fin 2)
  let n := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  let t := tokenize_local.comp₃ s (packetWidth_local.comp₁ s) n
  let i := LocallyDelta0Function.sub.comp₂ n (.const 1)
  exact (LocallyDelta0.bexs_le_function packetWidth_local
    ((rawComplete_local.comp₂ s n).and (freeSlot_comp t i (.const x)))).of_iff
    (fun u => by
      change HasFree (u 0) x ↔ ∃ n ≤ log (u 0), RawComplete (u 0) n ∧ RawFV (u 0) n x
      exact ⟨fun ⟨n,h,hf⟩ => ⟨n,rawComplete_le h,h,hf⟩,fun ⟨n,_,h,hf⟩ => ⟨n,h,hf⟩⟩)

theorem HasFree.atCount {p n x : V} (hp : RawComplete p n) :
    HasFree p x ↔ RawFV p n x := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact (complete_count_unique hm.2 hp.2) ▸ h
  · exact fun h => ⟨n,hp,h⟩

end TruthLib.EAFixedGraphWords
