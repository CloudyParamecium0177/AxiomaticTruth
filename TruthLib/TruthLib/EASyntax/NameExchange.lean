import TruthLib.EAPaperNameClosingLaws
import TruthLib.EAClosingFusionWidth

/-! Quantifier closing commutes with one literal witness substitution,
with arbitrary code names admitted by the source witness convention. -/
namespace TruthLib.EAPaperTruthRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAWordScan TruthLib.EAFieldLexer TruthLib.EATypedPrefix
open TruthLib.EALiteralSubstitution TruthLib.EAClosingFusion
open TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation TruthLib.EAWordConstructors
open TruthLib.EAPaperRawCT TruthLib.EASuccessorNumeral TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem binder_exchange {p x t : V} (hp : FormulaWord p) (ht : t=9 ∨ t=10)
    {closed : Bool} (e : NameEnv (V := V) closed) :
    ∃ b, OneFree x b ∧ close (bind t x p) e.1 = bind t x b ∧
      ∀ w : Name (V := V) closed, replaceName x b w.1 = close p (put e x w).1 := by
  obtain ⟨n,hp⟩ := hp
  let h := variableToken t x
  let s := bind t x p
  have ha : (if t ≤ 1 then (0:V) else if t=2 ∨ t=6 ∨ t=9 ∨ t=10 then 1
      else if t=3 ∨ t=4 ∨ t=5 ∨ t=7 ∨ t=8 then 2 else 3)=1 := by
    rcases ht with he | he <;> norm_num [he]
  have htbound : t ≤ 10 := by
    rcases ht with rfl | rfl
    · exact_mod_cast (by decide : (9:ℕ)≤10)
    · exact le_rfl
  have htwidth : t < Exp.exp 4 := by
    rw [exp_four]
    exact htbound.trans_lt (by exact_mod_cast (by decide : (10:ℕ)<16))
  have named : nameTag t := .inr ht
  have hh := headNamed t x 1 htbound htwidth named ha
  have hname := (namedHeader t x htbound htwidth named).2.2
  have hs : ParsedPacket s (1+n) 2 := parsed_unary hh hp (by rcases ht with he | he <;> norm_num [he])
  let W := (closingWidth s e.1+closingWidth p e.1)+(log h+1)
  let r := suppress x (nameAt e.1)
  let hr := suppress_local x (nameAt_local e.1)
  let b := act W p n r hr
  have hWs : closingWidth s e.1 ≤ W := le_self_add.trans le_self_add
  have hWp : closingWidth p e.1 ≤ W := le_add_self.trans le_self_add
  have hWidth : log p+1 ≤ W := le_self_add.trans hWp
  have hHeader : h ≤ Exp.exp W :=
    (code_lt hh.1.1).le.trans (EA.exp_monotone_le.mpr le_add_self)
  have valid (y : V) (_ : RawFV p n y) :
      r y ≤ Exp.exp W ∧ (0 < r y → ClosedWitness (r y)) := by
    unfold r suppress
    split
    · exact ⟨zero_le,fun h => (_root_.lt_irrefl _ h).elim⟩
    · exact ⟨(nameAt_cap p e y).trans (EA.exp_monotone_le.mpr hWp),fun _ => (e.2 y).1⟩
  have bfree : OneFree x b := by
    apply EASyntax.act_oneFree hp hr hWidth valid
    intro y _ hy
    rw [suppress,ite_eq_right hy]
    exact pos_iff_ne_zero.mpr (name_nz (e.2 y))
  have parent : close s e.1 = bind t x b := by
    refine (close_width hs e hWs).trans ?_
    apply act_unary_scoped hh hp (by simp) hHeader (nameAt_local e.1) hr
    intro y _
    rw [underUnary_binder (hh.2.2.symm ▸ ht) hname]
  refine ⟨b,bfree,parent,?_⟩
  intro w
  have wu : 0 < w.1 := pos_iff_ne_zero.mpr (name_nz w.2)
  let f := put e x w
  rw [close_width hp f le_rfl]
  apply EASyntax.replace_after_act hp (by simp) hr (nameAt_local f.1)
    hWidth le_self_add wu valid (by simp [suppress])
  intro y _
  refine ⟨nameAt_cap p f y,?_⟩
  by_cases hy : y=x
  · subst y; rw [EAClosingFusion.put,ite_eq_left rfl]
    exact nameAt_put_self e.1 x w
  · rw [EAClosingFusion.put,ite_eq_right hy]
    unfold suppress
    rw [ite_eq_right hy]
    exact nameAt_put_of_ne e.1 x y w.1 (Ne.symm hy)

end TruthLib.EAPaperTruthRead
