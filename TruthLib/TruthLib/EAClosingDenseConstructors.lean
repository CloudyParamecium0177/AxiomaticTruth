import TruthLib.EASyntax.DenseClose
import TruthLib.EAClosingFusionWidth
import TruthLib.EAClosingQuantifierDense

namespace TruthLib.EAClosingDenseConstructors
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
open EAClosingFusion EAPaperNumeralSatisfaction
open EAFixedGraphWords EAFixedGraphDisquotation EASuccessorNumeral EAWordConstructors
open scoped Classical

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- A unary nonbinder does not change the free status of any body slot. -/
theorem replacement_unary {s i W : V} (hi : 0<i) (ha : arity s i=1)
    (hb : tag s i≠9 ∧ tag s i≠10) {tok r : V → V}
    (ht : LocallyDelta0Function₁ tok) (hr : LocallyDelta0Function₁ r)
    (hw : 0<tok i ∧ tok i≤Exp.exp W) :
    replacementWord s i W tok r ht hr =
      append (tok i) (replacementWord s (left s i) W tok r ht hr) := by
  apply replacementWord_unary_scoped hi ha ht hr hr hw
  intro x _
  rw [underUnary_nonbinder hb]

theorem act_neg {h p n k W : V} (hh : HeadPacket h 1 6)
    (hp : ParsedPacket p n k) (hk : k≠0) (hW : h≤Exp.exp W)
    (r : V → V) (hr : LocallyDelta0Function₁ r) :
    act W (append h p) (1+n) r hr = append h (act W p n r hr) := by
  exact act_unary_nonbinder hh hp hk hW (by norm_num) r hr

/-- A binder preserves its own literal header and suppresses that *name*
in the body substitution; it does not suppress all equal-valued terms. -/
theorem act_binder {h p n k W x t : V} (hh : HeadPacket h 1 t)
    (ht : t=9 ∨ t=10) (hn : name (tokenize h (log h) 1) 0=x)
    (hp : ParsedPacket p n k) (hk : k≠0) (hW : h≤Exp.exp W)
    (r : V → V) (hr : LocallyDelta0Function₁ r) :
    act W (append h p) (1+n) r hr =
      append h (act W p n (suppress x r) (suppress_local x hr)) := by
  apply act_unary_scoped hh hp hk hW hr (suppress_local x hr)
  intro y _
  rw [underUnary_binder (hh.2.2.symm ▸ ht) hn]

theorem dense_as_act {s n k : V} (h : ParsedPacket s n k) (e : V) :
    denseClose s e =
      act (EAClosingAssignment.width s e) s n
        (EAClosingAssignment.replacement e) (EAClosingAssignment.replacement_local e) :=
  EAClosingQuantifierDense.denseClose_is_act h e

theorem dense_width {s n k : V} (h : ParsedPacket s n k) (e W : V)
    (hW : log s+1≤W) (he : 4*(e+1)+1≤W) :
    act W s n (EAClosingAssignment.replacement e) (EAClosingAssignment.replacement_local e) =
      denseClose s e := by
  rw [dense_as_act h]
  apply act_congr_on_fv h (EAClosingAssignment.replacement_local e)
    (EAClosingAssignment.replacement_local e) hW le_self_add
  · intro y _
    have hex : EAClosingAssignment.replacement e y ≤ Exp.exp (4*(e+1)+1) :=
      (numeralWord_bound _).le.trans (EA.exp_monotone_le.mpr (by
       exact add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left (EA.znth_le e _) 1)) 1))
    exact ⟨hex.trans (EA.exp_monotone_le.mpr he),hex.trans (EA.exp_monotone_le.mpr le_add_self)⟩
  · intros; rfl

private theorem headerCap {h q e : V} (hh : 0<h) (hq : 0<q) :
    h ≤ Exp.exp (EAClosingAssignment.width (append h q) e) := by
  apply (code_lt hh).le.trans
  apply EA.exp_monotone_le.mpr
  unfold EAClosingAssignment.width
  rw [log_append hh hq]
  exact (add_le_add_left le_self_add 1).trans le_self_add

theorem denseClose_binary {h p q u v t k out : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u k) (hq : ParsedPacket q v k) (hk : k≠0)
    (hSort : BinarySorts t k out) (e : V) :
    denseClose (append h (append p q)) e = append h (append (denseClose p e) (denseClose q e)) := by
  rw [dense_as_act (parsed_binary hh hp hq hSort)]
  let W := EAClosingAssignment.width (append h (append p q)) e
  have hcode : h ≤ Exp.exp W := headerCap hh.1.1 (append_pos ..)
  rw [act_binary hh hp hq hk hcode]
  have hpw : log p+1≤W := by
    unfold W EAClosingAssignment.width
    rw [log_append hh.1.1 (append_pos ..),log_append hp.1.1 hq.1.1]
    have hh' : log p ≤ log h + (log p + log q) := le_self_add.trans le_add_self
    exact (add_le_add_left hh' 1).trans le_self_add
  have hqw : log q+1≤W := by
    unfold W EAClosingAssignment.width
    rw [log_append hh.1.1 (append_pos ..),log_append hp.1.1 hq.1.1]
    have hh' : log q ≤ log h + (log p + log q) := le_add_self.trans le_add_self
    exact (add_le_add_left hh' 1).trans le_self_add
  rw [dense_width hp e W hpw le_add_self,dense_width hq e W hqw le_add_self]

private theorem exp_four_local : Exp.exp (4:V) = 16 := by
  rw [show (4:V)=1+1+1+1 by norm_num,EA.exp_add,EA.exp_add,EA.exp_add]
  simp
  norm_num

theorem denseClose_neg {p : V} (hp : FormulaWord p) (e : V) :
    denseClose (neg p) e = neg (denseClose p e) := by
  obtain ⟨n,hp⟩ := hp
  have hh : HeadPacket (fixedToken (6:V)) 1 6 :=
    headFixed 6 1 (by exact_mod_cast (by decide : (6:ℕ)≤10))
      (by rw [exp_four_local]; exact_mod_cast (by decide : (6:ℕ)<16))
      (by norm_num [nameTag]) (by norm_num)
  change denseClose (append (fixedToken 6) p) e = append (fixedToken 6) (denseClose p e)
  rw [dense_as_act (parsed_unary hh hp (by simp)),act_neg hh hp (by simp) (headerCap hh.1.1 hp.1.1)]
  apply congrArg (append (fixedToken 6))
  apply dense_width hp e
  · unfold EAClosingAssignment.width
    rw [log_append hh.1.1 hp.1.1]
    exact (add_le_add_left le_add_self 1).trans le_self_add
  · exact le_add_self

theorem denseClose_pos (s e : V) : 0 < denseClose s e := by
  unfold denseClose EAClosingAssignment.close scanPrefix
  split
  · simp
  · apply scan_pos

private theorem eqHead : HeadPacket (fixedToken (5:V)) 2 5 :=
  headFixed 5 2 (by exact_mod_cast (by decide : (5:ℕ)≤10))
    (by rw [exp_four_local]; exact_mod_cast (by decide : (5:ℕ)<16))
    (by norm_num [nameTag]) (by norm_num)

private theorem meetHead : HeadPacket (fixedToken (7:V)) 2 7 :=
  headFixed 7 2 (by exact_mod_cast (by decide : (7:ℕ)≤10))
    (by rw [exp_four_local]; exact_mod_cast (by decide : (7:ℕ)<16))
    (by norm_num [nameTag]) (by norm_num)

private theorem joinHead : HeadPacket (fixedToken (8:V)) 2 8 :=
  headFixed 8 2 (by exact_mod_cast (by decide : (8:ℕ)≤10))
    (by rw [exp_four_local]; exact_mod_cast (by decide : (8:ℕ)<16))
    (by norm_num [nameTag]) (by norm_num)

theorem denseClose_eq {p q : V} (hp : TermWord p) (hq : TermWord q) (e : V) :
    denseClose (eql p q) e = eql (denseClose p e) (denseClose q e) := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  unfold eql fork
  rw [append_assoc (fixedToken_pos 5) hm.1.1 hn.1.1,
    append_assoc (fixedToken_pos 5) (denseClose_pos p e) (denseClose_pos q e)]
  exact denseClose_binary eqHead hm hn (by simp) (.inr (.inl ⟨rfl,rfl,rfl⟩)) e

theorem denseClose_meet {p q : V} (hp : FormulaWord p) (hq : FormulaWord q) (e : V) :
    denseClose (meet p q) e = meet (denseClose p e) (denseClose q e) := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  unfold meet fork
  rw [append_assoc (fixedToken_pos 7) hm.1.1 hn.1.1,
    append_assoc (fixedToken_pos 7) (denseClose_pos p e) (denseClose_pos q e)]
  exact denseClose_binary meetHead hm hn (by norm_num) (.inr (.inr ⟨.inl rfl,rfl,rfl⟩)) e

theorem denseClose_join {p q : V} (hp : FormulaWord p) (hq : FormulaWord q) (e : V) :
    denseClose (join p q) e = join (denseClose p e) (denseClose q e) := by
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  unfold join fork
  rw [append_assoc (fixedToken_pos 8) hm.1.1 hn.1.1,
    append_assoc (fixedToken_pos 8) (denseClose_pos p e) (denseClose_pos q e)]
  exact denseClose_binary joinHead hm hn (by norm_num) (.inr (.inr ⟨.inr rfl,rfl,rfl⟩)) e

private theorem semi_width {p n : V} (hp : ParsedPacket p n 2) (e x W : V)
    (hW : log p+1≤W) (he : 4*(e+1)+1≤W) :
    act W p n (suppress x (EAClosingAssignment.replacement e))
      (suppress_local _ (EAClosingAssignment.replacement_local ..)) =
        EAClosingQuantifierDense.semi p x e := by
  rw [EAClosingQuantifierDense.semi_spec hp.1]
  apply act_congr_on_fv hp (suppress_local x (EAClosingAssignment.replacement_local e))
    (suppress_local x (EAClosingAssignment.replacement_local e)) hW le_self_add
  · intro y _
    have hex : EAClosingAssignment.replacement e y ≤ Exp.exp (4*(e+1)+1) :=
      (numeralWord_bound _).le.trans (EA.exp_monotone_le.mpr (by
        exact add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left (EA.znth_le e _) 1)) 1))
    unfold suppress
    split
    · exact ⟨zero_le,zero_le⟩
    · exact ⟨hex.trans (EA.exp_monotone_le.mpr he),EAClosingQuantifierDense.dense_cap ..⟩
  · intros; rfl

theorem denseClose_binder {t p : V} (ht : t=9 ∨ t=10) (hp : FormulaWord p) (e x : V) :
    denseClose (bind t x p) e = bind t x (EAClosingQuantifierDense.semi p x e) := by
  obtain ⟨n,hp⟩ := hp
  have hle : t≤10 := by rcases ht with rfl|rfl <;> exact_mod_cast (by decide)
  have hlt : t<Exp.exp 4 := by
    rw [exp_four_local]
    rcases ht with rfl|rfl <;> exact_mod_cast (by decide)
  have hn : nameTag t := by rcases ht with rfl|rfl <;> simp [nameTag]
  have hh : HeadPacket (variableToken t x) 1 t :=
    headNamed t x 1 hle hlt hn (by rcases ht with rfl|rfl <;> norm_num)
  have he := (namedHeader t x hle hlt hn).2.2
  change denseClose (append (variableToken t x) p) e = append (variableToken t x) _
  have ha : ∃ k, ParsedPacket (append (variableToken t x) p) (1+n) k := by
    exact ⟨2,parsed_unary hh hp (by rcases ht with rfl|rfl <;> norm_num)⟩
  obtain ⟨k,hk⟩ := ha
  rw [dense_as_act hk,act_binder hh ht he hp (by norm_num) (headerCap hh.1.1 hp.1.1)]
  apply congrArg (append (variableToken t x))
  apply semi_width hp e x
  · unfold EAClosingAssignment.width
    rw [log_append hh.1.1 hp.1.1]
    exact (add_le_add_left le_add_self 1).trans le_self_add
  · exact le_add_self

theorem denseClose_bind {p : V} (hp : FormulaWord p) (x e : V) : ∃ b,
    EAPaperRawCT.OneFree x b ∧ denseClose (ex x p) e = ex x b ∧
      denseClose (all x p) e = all x b ∧
      ∀ a, EAPaperRawCT.replaceName x b (numeralWord a) =
        denseClose p (EAFixedGraphDisquotation.densePut e x a) := by
  refine ⟨EAClosingQuantifierDense.semi p x e,EAClosingQuantifierDense.semi_oneFree hp x e,
    ?_,?_,EAClosingQuantifierDense.replace_semi hp x e⟩
  · exact denseClose_binder (.inl rfl) hp e x
  · exact denseClose_binder (.inr rfl) hp e x

end TruthLib.EAClosingDenseConstructors
