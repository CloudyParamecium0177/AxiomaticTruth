import TruthLib.EAClosingFusionNode

/-! Internal splice/substitution fusion. Freeze the first pass at its
actual scope, and induct on the old parse rows only. No induction on
truth, no collection of unbounded assignments, no REG. -/
namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
open EAPaperInstanceGraph
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem splice_single (s W B x u : V) (hWB : W≤B) (hu : 0<u ∧ u≤Exp.exp B)
    {p : V → V} (hp : LocallyDelta0Function₁ p)
    (size : ∀ j<EA.lh s, 0<p j ∧ p j≤Exp.exp W)
    (widths : ∀ j<EA.lh s, log (chunk s j W p hp)+1≤B)
    (head : ∀ j<EA.lh s, tag s j≠1 → HeadPacket (p j) (arity s j) (tag s j) ∧
      name (tokenize (p j) (log (p j)) 1) 0=name s j)
    (leaf : ∀ j<EA.lh s, arity s j=0 → ∃ n, ParsedPacket (p j) n 1 ∧
      ((tag s j=1 ∧ name s j=x) → n=1 ∧ HeadPacket (p j) 0 1 ∧ name (tokenize (p j) (log (p j)) 1) 0=x) ∧
      (¬(tag s j=1 ∧ name s j=x) → ¬RawFV (p j) n x)) :
    ∀ i<EA.lh s, sort s i≠0 → ∃ n≤log (chunk s i W p hp),
      ParsedPacket (chunk s i W p hp) n (sort s i) ∧
      act B (chunk s i W p hp) n (single x u) (single_local ..) =
        replacementWord s i B p (single x u) hp (single_local ..) := by
  let f := fun i => chunk s i W p hp
  let g := fun i => replacementWord s i B p (single x u) hp (single_local ..)
  let R := fun (_ : V) => single x u
  have hR : LocallyDelta0Function (fun v : Fin 2 → V => R (v 0) (v 1)) := (single_local x u).comp₁ (.var 1)
  let hf := chunk_local s W hp
  let hg := replacementWord_local s B hp (single_local x u)
  let b (i : Fin 2) := LocallyDelta0Function.var (V:=V) i
  let arg := hf.comp₁ (b 1)
  have transfer (i : V) (hi : i < EA.lh s) :
      0 < p i ∧ p i ≤ Exp.exp B :=
    ⟨(size i hi).1,(size i hi).2.trans (EA.exp_monotone_le.mpr hWB)⟩
  intro row hrow hs
  suffices out : ∃ n ≤ log (f row), ParsedPacket (f row) n (sort s row) ∧
      maskedScan B R hR (f row) n 0 = g row by
    obtain ⟨n,hn,hN,hE⟩ := out
    exact ⟨n,hn,hN,(masked_act hN (single x u) (single_local ..)).symm.trans hE⟩
  refine typed_splice_induction s W hp (D := fun _ => True)
    (fun j hj _ => size j hj) (fun i hi _ hn => (head i hi hn).1)
    (LocallyDelta0.of_definable (by definability)) (fun _ _ _ _ => trivial)
    (fun i z n => maskedScan B R hR z n 0 = g i)
    (LocallyDelta0.eq ((maskedScan_local B R hR).comp₃ arg (b 0) (.const 0)) (hg.comp₁ (b 1)))
    ?_ ?_ ?_ row hrow trivial hs
  · intro i hi _ h
    have cap : log (f i)+1 ≤ B := widths i hi
    have eF : f i=p i := chunk_leaf h hp (size i hi)
    obtain ⟨n,hn,hyes,hno⟩ := leaf i hi h
    refine ⟨n,hn,(masked_act hn (single x u) (single_local ..)).trans ?_⟩
    by_cases htarget : tag s i=1 ∧ name s i=x
    · obtain ⟨rfl,hh,he⟩ := hyes htarget
      have hFree : FreeOcc s i i x := (freeOcc_leaf h).mpr ⟨rfl,htarget⟩
      have hsel : selected s i p (single x u) i=u := by simp [selected,htarget.2,hFree,single,hu.1]
      rw [leaf_single hh rfl he hu]
      change _=chunk s i B (selected s i p (single x u)) (selected_local s i hp (single_local x u))
      rw [chunk_leaf h _ (hsel.symm ▸ hu),hsel]
    · have H := vacuous (x:=x) (w:=u) hn.1 (sub_add_self_of_le (pos_iff_one_le.mp hn.2.1)) hn.2.2.1
        (eF ▸ cap) (hno htarget)
      have no : ¬FreeSlot s i x := by
        rintro ⟨j,_,hj⟩
        obtain ⟨rfl,ht,hname⟩ := (freeOcc_leaf h).mp hj
        exact htarget ⟨ht,hname⟩
      exact H.trans (eF.symm.trans (dead_node hi hp size hWB no).symm)
  · intro i hi _ h0 ha hL _ hh n hn he hr
    have cap : log (f i)+1 ≤ B := widths i hi
    have bi := transfer i hi
    have nv := nonvar (Or.inl ha)
    have hname := (head i hi nv).2
    have eF : f i=append (p i) (f (left s i)) := chunk_unary h0 ha hp (size i hi)
    refine (masked_act hr (single x u) (single_local ..)).trans ?_
    have he' := (masked_act hn (single x u) (single_local ..)).symm.trans he
    have hbEq : BindsAt (tokenize (p i) (log (p i)) 1) 0 x ↔ BindsAt s i x := by
      simp only [BindsAt,hh.2.2,hname]
    by_cases hb : BindsAt s i x
    · have no : ¬FreeSlot s i x := fun hf => ((freeSlot_unary_iff h0 ha nv).mp hf).2 hb
      have no' : ¬RawFV (append (p i) (f (left s i))) (1+n) x := fun hf =>
        ((rawFV_unary hh hn hL nv).mp hf).2 (hbEq.mpr hb)
      have H := vacuous (x:=x) (w:=u) hr.1 (sub_add_self_of_le (pos_iff_one_le.mp hr.2.1)) hr.2.2.1
        (eF ▸ cap) no'
      exact H.trans (eF.symm.trans (dead_node hi hp size hWB no).symm)
    · rw [act_unary hh hn hL bi.2 (fun z => hb (hbEq.mp z)),he']
      exact (active_unary h0 ha hb hp bi).symm
  · intro i hi _ h0 ha hEnd hL hR' hh k kl _ _ n m hn hm en em hr
    have bi := transfer i hi
    have nv := nonvar (Or.inr ha)
    refine (masked_act hr (single x u) (single_local ..)).trans ?_
    have en' := (masked_act hn (single x u) (single_local ..)).symm.trans en
    have em' := (masked_act hm (single x u) (single_local ..)).symm.trans em
    rw [act_binary hh hn hm (kl ▸ hL) bi.2,en',em']
    have hnot : tag s i≠9 ∧ tag s i≠10 := by rcases binary_tags ha with h|h|h|h|h <;> simp [h]
    exact (replacementWord_binary h0 ha hEnd nv hnot hL hR' hp (single_local x u) bi).symm

end TruthLib.EAClosingFusion
