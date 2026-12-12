import TruthLib.EAPaperRawNeg
import TruthLib.EAPaperRawAtomic
import TruthLib.EAPaperRawBoolean
import TruthLib.EAClosingFusionWidth

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer TruthLib.EAPaperTransferSyntax
open TruthLib.EAPaperInstanceGraph TruthLib.EAClosingFusion TruthLib.EAClosingTokenAssembly
open TruthLib.EALiteralSubstitution TruthLib.EAWordScan
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem bind_constructor {t x p : V} (ht : t=9 ∨ t=10) (hp : OneFree x p) :
    ∃ i, ClosedRoot (bind t x p) i ∧ tag (rawTokens (bind t x p)) i=t ∧
      ∀ w, substituteBody (bind t x p) i w = replaceName x p w := by
  let h := variableToken t x
  let z := bind t x p
  obtain ⟨n,hn⟩ := hp.1
  have hle : t≤10 := by rcases ht with rfl|rfl <;> exact_mod_cast (by decide)
  have hlt : t<Exp.exp 4 := by
    rw [exp_four]
    rcases ht with rfl|rfl <;> exact_mod_cast (by decide)
  have hnt : nameTag t := by rcases ht with rfl|rfl <;> simp [nameTag]
  have hh : HeadPacket h 1 t :=
    headNamed t x 1 hle hlt hnt (by rcases ht with rfl|rfl <;> norm_num)
  have hz : ParsedPacket z (1+n) 2 :=
    parsed_unary hh hn (by rcases ht with rfl|rfl <;> norm_num)
  have hf (y : V) : ¬HasFree z y := by
    rintro ⟨m,hm,hy⟩
    have hr := (rawMask_bind ht hp.1 x y).mp ((rawMask_iff hm).mpr hy)
    exact hr.2 (hp.2 y ⟨n,hn.1,(rawMask_iff hn.1).mp hr.1⟩)
  have hc := formulaWord_closedRoot ⟨_,hz⟩ hf
  have hroot : EAPaperRawCT.root z=n := by
    rw [EAPaperRawCT.root,(rawTokens_spec hz.1).2.1,add_comm (1:V) n,add_tsub_cancel_right]
  rw [hroot] at hc
  refine ⟨n,hc,(unary_cut hh hn).1,?_⟩
  intro w
  have hlabel := (namedHeader t x hle hlt hnt).2.2
  obtain ⟨eh,ep⟩ := rawConcat_embeddings hh.1 hn.1
  have h0 : (0:V)<EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table ..).2]; simp
  have hx : name (tokenize z (log z) (1+n)) n=x := by
    simpa only [add_zero,z,EAFixedGraphWords.bind,h] using (eh.name_eq h0).trans hlabel
  have hqp : ∀ j<n, tokenWord z (log z) (1+n) (0+j)=tokenWord p (log p) n j := by
    intro j hj
    simpa only [zero_add,z,EAFixedGraphWords.bind,h] using concat_token_right hh.1 hn.1 hj
  have actEq := act_embedding hn (by norm_num : (2:V)≠0) ep hqp (width z w) (single x w)
    (single_local x w)
  simp only [zero_add] at actEq
  change replacementWord (tokenize z (log z) (1+n)) (n-1) (width z w) _ _ _ _ = _ at actEq
  change substituteBody z n w = replaceName x p w
  unfold substituteBody replaceName
  dsimp only
  simp only [EAPaperRawCT.root, rawTokens_of_complete hz.1,rawTokens_of_complete hn.1,hx,
    (tokenize_table _ _ _).2,left]
  change replacementWord _ (n-1) (width z w) _ _ _ _ =
    act (width p w) p n (single x w) (single_local x w)
  refine actEq.trans ?_
  have hl : log p+1 ≤ log z+1 := by
    rw [show log z=log h+log p from log_append hh.1.1 hn.1.1]
    exact add_le_add_left le_add_self 1
  have hw (s : V) : w≤Exp.exp (width s w) := by
    by_cases hwp : 0<w
    · exact (code_lt hwp).le.trans (EA.exp_monotone_le.mpr le_add_self)
    · have hh0 : w=0 := le_antisymm (le_of_not_gt hwp) zero_le
      rw [hh0]; exact zero_le
  exact act_width hn (hl.trans le_self_add) le_self_add (hw z) (hw p)

theorem Jnum_ex_iff {x f a z : V} (hf : OneFree x f) :
    (V ⊧/![ex x f,a,z] Jnum) ↔ z = replaceName x f (EASuccessorNumeral.numeralWord a) := by
  obtain ⟨i,hi,ht,he⟩ := bind_constructor (t:=9) (.inl rfl) hf
  change (paperGraphs false).instanceOf (bind 9 x f) a z ↔ _
  rw [rel_J_at_root false hi (.inl ht),he]
  simp [witnessWord]

theorem GuardedCT.ex_raw {closed : Bool} {T : V → Prop} (H : GuardedCT closed T)
    {x p : V} (hp : OneFree x p) :
    T (ex x p) ↔ ∃ a, (closed=true → ClosedWitness a) ∧ T (replaceName x p (witnessWord closed a)) := by
  obtain ⟨i,hi,ht,he⟩ := bind_constructor (t:=9) (.inl rfl) hp
  change T (bind 9 x p) ↔ _
  rw [H.exs _ _ hi ht]
  simp only [rel_J_at_root closed hi (.inl ht),he]
  constructor
  · rintro ⟨a,q,⟨ha,rfl⟩,hq⟩
    exact ⟨a,ha,hq⟩
  · rintro ⟨a,ha,hq⟩
    exact ⟨a,_,⟨ha,rfl⟩,hq⟩

theorem GuardedCT.all_raw {closed : Bool} {T : V → Prop} (H : GuardedCT closed T)
    {x p : V} (hp : OneFree x p) :
    T (all x p) ↔ ∀ a, (closed=true → ClosedWitness a) → T (replaceName x p (witnessWord closed a)) := by
  obtain ⟨i,hi,ht,he⟩ := bind_constructor (t:=10) (.inr rfl) hp
  change T (bind 10 x p) ↔ _
  rw [H.all _ _ hi ht]
  simp only [rel_J_at_root closed hi (.inr ht),he]
  constructor
  · intro h a ha
    exact h a _ ⟨ha,rfl⟩
  · rintro h a q ⟨ha,rfl⟩
    exact h a ha

theorem GuardedCT.toRawCT {closed : Bool} {T : V → Prop} (H : GuardedCT closed T) :
    RawCT closed T where
  typed := H.typed
  atom _ _ := atomic_raw H
  neg _ := neg_raw H
  conj _ _ := conj_raw H
  disj _ _ := disj_raw H
  ex _ _ := ex_raw H
  all _ _ := all_raw H

end TruthLib.EAPaperRawConstructorCuts
