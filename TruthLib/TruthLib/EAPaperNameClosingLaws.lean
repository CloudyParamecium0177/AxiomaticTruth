import TruthLib.EASyntax.Named
import TruthLib.EAClosingFusionNode

/-! Literal constructor identities for closing by actual term names. -/
namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAClosingFusion
open TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation TruthLib.EAWordConstructors
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem act_scan {p n k : V} (hp : ParsedPacket p n k) (W : V)
    (r : V → V) (hr : LocallyDelta0Function₁ r) :
    act W p n r hr = scanPrefix W
      (selected (tokenize p (log p) n) (n-1) (tokenWord p (log p) n) r)
      (selected_local _ _ (tokenWord_local ..) hr) n := by
  have hlow : lowRow (tokenize p (log p) n) (n-1) = 0 := by simp [lowRow,hp.2.2.1]
  unfold act replacementWord
  simp only [hlow,tsub_zero,sub_add_self_of_le (pos_iff_one_le.mp hp.2.1)]
  apply prefix_congr
  intro i _
  simp [shiftedPiece]

theorem close_width {p n k : V} (hp : ParsedPacket p n k)
    {closed : Bool} (e : NameEnv (V := V) closed) {W : V} (hW : closingWidth p e.1 ≤ W) :
    close p e.1 = act W p n (nameAt e.1) (nameAt_local e.1) := by
  rw [act_scan hp]
  unfold close
  have hn := (rawTokens_spec hp.1).2.1
  rw [hn]
  let f := closingWords p n e.1
  have h (i : V) : f i = selected (tokenize p (log p) n) (n-1) (tokenWord p (log p) n) (nameAt e.1) i := by
    unfold f closingWords; rw [rawTokens_of_complete hp.1]
  apply EAClosingRepresentations.same_scan
  · intro i _; exact h i
  · exact fun i hi => words_admissible hp.1 e hi
  · intro i hi
    rw [← h]
    obtain ⟨hh,hb⟩ := words_admissible hp.1 e hi
    exact ⟨hh,hb.trans (EA.exp_monotone_le.mpr hW)⟩

private theorem close_binary {h p q u v t k o : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u k) (hq : ParsedPacket q v k) (hk : k ≠ 0)
    (hb : ParsedPacket (append h (append p q)) (1+(u+v)) o)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (append h (append p q)) e.1 = append h (append (close p e.1) (close q e.1)) := by
  let s := append h (append p q)
  let W := (closingWidth s e.1+closingWidth p e.1)+(closingWidth q e.1+log h+1)
  have hs : closingWidth s e.1 ≤ W := le_self_add.trans le_self_add
  have hp' : closingWidth p e.1 ≤ W := le_add_self.trans le_self_add
  have hq' : closingWidth q e.1 ≤ W := (le_self_add.trans le_self_add).trans le_add_self
  have hh' : log h+1 ≤ W := by
    change log h+1 ≤ (closingWidth s e.1+closingWidth p e.1)+(closingWidth q e.1+log h+1)
    rw [add_assoc (closingWidth q e.1)]
    exact le_add_self.trans le_add_self
  have cap : h ≤ Exp.exp W := (code_lt hh.1.1).le.trans (EA.exp_monotone_le.mpr hh')
  have he := act_binary hh hp hq hk cap (nameAt e.1) (nameAt_local e.1)
  rw [← close_width hb e hs,← close_width hp e hp',← close_width hq e hq'] at he
  exact he

private theorem fixedHead_small {t a : V} (ht : t ≤ 10) (hn : ¬nameTag t)
    (ha : (if t ≤ 1 then 0 else if t=2 ∨ t=6 ∨ t=9 ∨ t=10 then 1
      else if t=3 ∨ t=4 ∨ t=5 ∨ t=7 ∨ t=8 then 2 else 3)=a) :
    HeadPacket (fixedToken t) a t :=
  headFixed t a ht (by rw [exp_four]; exact ht.trans_lt (by exact_mod_cast (by decide : (10:ℕ)<16))) hn ha

theorem close_fork {p q t k o : V}
    (hh : HeadPacket (fixedToken t) 2 t)
    (hp : ∃ u, ParsedPacket p u k) (hq : ∃ v, ParsedPacket q v k)
    (hb : ∃ m, ParsedPacket (fork t p q) m o) (hk : k ≠ 0)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (fork t p q) e.1 = fork t (close p e.1) (close q e.1) := by
  obtain ⟨u,hp⟩ := hp
  obtain ⟨v,hq⟩ := hq
  obtain ⟨m,hb⟩ := hb
  let h := fixedToken t
  have eq : fork t p q = append h (append p q) := append_assoc hh.1.1 hp.1.1 hq.1.1
  rw [eq] at hb ⊢
  have n := rawConcat_complete hh.1 (rawConcat_complete hp.1 hq.1)
  have en : m=1+(u+v) := complete_count_unique hb.1.2 n.2
  rw [en] at hb
  have h := close_binary hh hp hq hk hb e
  rw [h]
  have hc (r : V) : 0 < close r e.1 := prefix_pos _ _ _ _
  exact (append_assoc hh.1.1 (hc _) (hc _)).symm

theorem close_eql {p q : V} (hp : TermWord p) (hq : TermWord q)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (eql p q) e.1 = eql (close p e.1) (close q e.1) :=
  close_fork (fixedHead_small (t := 5) (a := 2) (by exact_mod_cast (by decide : (5:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)) hp hq (legal_eql hp hq) (by simp) e

theorem close_meet {p q : V} (hp : FormulaWord p) (hq : FormulaWord q)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (meet p q) e.1 = meet (close p e.1) (close q e.1) :=
  close_fork (fixedHead_small (t := 7) (a := 2) (by exact_mod_cast (by decide : (7:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)) hp hq (legal_meet hp hq) (by simp) e

theorem close_join {p q : V} (hp : FormulaWord p) (hq : FormulaWord q)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (join p q) e.1 = join (close p e.1) (close q e.1) :=
  close_fork (fixedHead_small (t := 8) (a := 2) (by exact_mod_cast (by decide : (8:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)) hp hq (legal_join hp hq) (by simp) e

private theorem close_unary {h s n t k o : V} (hh : HeadPacket h 1 t)
    (hs : ParsedPacket s n k) (hk : k≠0) (hb : t≠9 ∧ t≠10)
    (hp : ParsedPacket (append h s) (1+n) o)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (append h s) e.1 = append h (close s e.1) := by
  let p := append h s
  let W := closingWidth p e.1+(closingWidth s e.1+(log h+1))
  have hsp : closingWidth p e.1 ≤ W := le_self_add
  have hs' : closingWidth s e.1 ≤ W := le_self_add.trans le_add_self
  have hh' : log h+1 ≤ W := le_add_self.trans le_add_self
  have cap : h ≤ Exp.exp W := (code_lt hh.1.1).le.trans (EA.exp_monotone_le.mpr hh')
  have he := act_unary_nonbinder hh hs hk cap hb (nameAt e.1) (nameAt_local e.1)
  rw [← close_width hp e hsp,← close_width hs e hs'] at he
  exact he

theorem close_neg {p : V} (hp : FormulaWord p)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (neg p) e.1 = neg (close p e.1) := by
  obtain ⟨n,hp'⟩ := hp
  have h := fixedHead_small (t := (6:V)) (a := 1) (by exact_mod_cast (by decide : (6:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)
  exact close_unary h hp' (by simp) (by norm_num)
    (parsed_unary h hp' (by simp)) e

theorem close_next {p : V} (hp : TermWord p)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (next p) e.1 = next (close p e.1) := by
  obtain ⟨n,hp'⟩ := hp
  have h := fixedHead_small (t := (2:V)) (a := 1) (by exact_mod_cast (by decide : (2:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)
  exact close_unary h hp' (by simp) (by norm_num)
    (parsed_unary h hp' (by simp)) e

theorem close_term_closed {p : V} (hp : TermWord p) {closed : Bool} (e : NameEnv (V := V) closed) :
    ClosedWitness (close p e.1) := by
  obtain ⟨n,hp⟩ := hp
  rw [close_width hp e le_rfl]
  exact EASyntax.act_closed hp (by simp) (nameAt_local e.1)
    le_self_add (fun y _ => ⟨nameAt_cap p e y,(e.2 y).1⟩)

private theorem close_leaf {p t : V} (hp : HeadPacket p 0 t) {closed : Bool}
    (e : NameEnv (V := V) closed) :
    close p e.1 = if t=1 then nameAt e.1 (EATypedPrefix.name (tokenize p (log p) 1) 0) else p := by
  let W := closingWidth p e.1
  let a := tokenize p (log p) 1
  let tok := tokenWord p (log p) 1
  let r := nameAt e.1
  rw [close_width (parsed_leaf hp) e le_rfl]
  unfold act
  rw [show (1:V)-1 = 0 by simp]
  change chunk a 0 W (selected a 0 tok r) (selected_local _ _ (tokenWord_local ..) (nameAt_local e.1)) = _
  have token0 : tok 0=p := token_singleton hp.1
  have he : selected a 0 tok r 0 = if t=1 then r (EATypedPrefix.name a 0) else p := by
    have hpos : 0 < r (EATypedPrefix.name a 0) := pos_iff_ne_zero.mpr (name_nz (e.2 _))
    simp [selected,hp.2.2,freeOcc_leaf hp.2.1,token0,hpos,a]
  have hb : 0 < selected a 0 tok r 0 ∧ selected a 0 tok r 0 ≤ Exp.exp W := by
    rw [he]
    split
    · exact ⟨pos_iff_ne_zero.mpr (name_nz (e.2 _)),nameAt_cap p e _⟩
    · exact ⟨hp.1.1,(code_lt hp.1.1).le.trans (EA.exp_monotone_le.mpr le_self_add)⟩
  rw [chunk_leaf hp.2.1 _ hb,he]

theorem close_zero {closed : Bool} (e : NameEnv (V := V) closed) :
    close (zero:V) e.1 = zero := by
  have h := fixedHead_small (t := (0:V)) (a := 0)
    (by norm_num) (by norm_num [nameTag]) (by norm_num)
  simpa [zero] using close_leaf h e

theorem close_var {closed : Bool} (e : NameEnv (V := V) closed) (x : V) :
    close (var x) e.1 = (name e x).1 := by
  have h := headNamed (1:V) x 0 (by norm_num) (by rw [exp_four]; norm_num)
    (by simp [nameTag]) (by norm_num)
  have he := (namedHeader (1:V) x (by norm_num) (by rw [exp_four]; norm_num) (by simp [nameTag])).2.2
  let w := variableToken 1 x
  change close w e.1 = nameAt e.1 x
  simpa [he,w] using close_leaf h e

theorem close_sum {p q : V} (hp : TermWord p) (hq : TermWord q)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (sum p q) e.1 = sum (close p e.1) (close q e.1) :=
  close_fork (fixedHead_small (t := 3) (a := 2) (by exact_mod_cast (by decide : (3:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)) hp hq (legal_sum hp hq) (by simp) e

theorem close_prod {p q : V} (hp : TermWord p) (hq : TermWord q)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    close (prod p q) e.1 = prod (close p e.1) (close q e.1) :=
  close_fork (fixedHead_small (t := 4) (a := 2) (by exact_mod_cast (by decide : (4:ℕ) ≤ 10))
    (by norm_num [nameTag]) (by norm_num)) hp hq (legal_prod hp hq) (by simp) e

theorem closure_valuation (closed : Bool) :
    RawTerms (fun p (e : NameEnv (V := V) closed) => value (close p e.1))
      (fun e x => value (name e x).1) := by
  let ar : RawTerms (wordValue : V → V → V) (fun e x => EA.znth e x) := actualRawTerms
  constructor
  · intro e
    rw [close_zero e]
    exact ar.zero 0
  · intro x e
    rw [close_var e x]
  · intro p e hp
    rw [close_next hp e]
    exact ar.next _ 0 (by
      obtain ⟨n,hn,_⟩ := closedWitness_parsed (close_term_closed hp e)
      exact ⟨n,hn⟩)
  · intro p q e hp hq
    rw [close_sum hp hq e]
    exact ar.sum _ _ 0 (by
      obtain ⟨n,hn,_⟩ := closedWitness_parsed (close_term_closed hp e)
      exact ⟨n,hn⟩) (by
      obtain ⟨n,hn,_⟩ := closedWitness_parsed (close_term_closed hq e)
      exact ⟨n,hn⟩)
  · intro p q e hp hq
    rw [close_prod hp hq e]
    exact ar.prod _ _ 0 (by
      obtain ⟨n,hn,_⟩ := closedWitness_parsed (close_term_closed hp e)
      exact ⟨n,hn⟩) (by
      obtain ⟨n,hn,_⟩ := closedWitness_parsed (close_term_closed hq e)
      exact ⟨n,hn⟩)

end TruthLib.EAPaperTruthRead
