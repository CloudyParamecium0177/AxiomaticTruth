import TruthLib.EAPaperRawWordGuards

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperTransferRoot TruthLib.EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem neg_closed_root {p : V} (hp : SentenceWord p) :
    ClosedRoot (neg p) (EAPaperRawCT.root (neg p)) := by
  have hfp := SentenceWord.formulaWord hp
  have hfn := legal_neg hfp
  have hcl (x : V) : ¬ HasFree (neg p) x := by
    obtain ⟨j,hj⟩ := hp
    obtain ⟨n,hn⟩ := hfp
    rintro ⟨m,hm,hx⟩
    have hmask := (rawMask_iff hm).mpr hx
    exact closedRoot_noFree hj x ⟨n,hn.1,(rawMask_iff hn.1).mp ((rawMask_neg ⟨n,hn⟩ x).mp hmask)⟩
  exact formulaWord_closedRoot hfn hcl

theorem unary_cut {h p t n : V} (hh : HeadPacket h 1 t) (hn : ParsedPacket p n 2) :
    let z := append h p
    let ts := rawTokens z
    tag ts n=t ∧ subtreeWord z ts (EA.lh ts) (left ts n)=p := by
  dsimp only
  let z := append h p
  let ts := rawTokens z
  have hcat := rawConcat_complete hh.1 hn.1
  have ht : ts = tokenize z (log z) (1+n) := rawTokens_of_complete hcat
  obtain ⟨hlf,hrg⟩ := rawConcat_embeddings hh.1 hn.1
  have hh0 : (0:V)<EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have htag : tag ts n=t := by
    rw [ht]
    simpa only [z,add_zero] using (hlf.tag_eq hh0).trans hh.2.2
  have hm : n-1 < EA.lh (tokenize p (log p) n) := by
    rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hn.2.1
  have hnz : sort (tokenize p (log p) n) (n-1) ≠ 0 := by rw [hn.2.2.2]; norm_num
  have he : endpoint ts (left ts n)=1 := by
    rw [ht]
    exact (by simpa only [left,z,zero_add] using (hrg.subtree _ hm hnz).2 :
      endpoint (tokenize z (log z) (1+n)) (n-1) =
        endpoint (tokenize p (log p) n) (n-1)).trans hn.2.2.1
  refine ⟨htag,?_⟩
  have ha : (1+n)-(left ts n+1)=1 := by
    unfold left
    rw [sub_add_self_of_le (pos_iff_one_le.mp hn.2.1),add_tsub_cancel_right]
  have hb : (1+n)+1-endpoint ts (left ts n)=1+n := by rw [he,add_tsub_cancel_right]
  change subtreeWord z ts (EA.lh ts) (left ts n)=p
  unfold subtreeWord
  rw [(rawTokens_spec hcat).2.1,ha,hb]
  change cutWord z (log z) (boundary z (1+n) 1)
    (boundary z (1+n) (1+n)-boundary z (1+n) 1)=p
  rw [boundary_end hcat,boundary_append hh.1 hn.1,show log z=log h+log p from
    log_append hh.1.1 hn.1.1,add_tsub_cancel_left,← log_append hh.1.1 hn.1.1]
  exact cut_append_right hh.1.1 hn.1.1

theorem neg_constructor {p : V} (hp : SentenceWord p) :
    ∃ i, ClosedRoot (neg p) i ∧ tag (rawTokens (neg p)) i=6 ∧
      subtreeWord (neg p) (rawTokens (neg p)) (EA.lh (rawTokens (neg p)))
        (left (rawTokens (neg p)) i) = p := by
  have hroot := neg_closed_root hp
  obtain ⟨n,hn⟩ := SentenceWord.formulaWord hp
  have hh := headFixed (6:V) 1 (by exact_mod_cast (by decide : (6:ℕ)≤10))
    (by rw [exp_four]; exact_mod_cast (by decide : (6:ℕ)<16)) (by norm_num [nameTag]) (by norm_num)
  have hc : RawComplete (neg p) (1+n) := rawConcat_complete hh.1 hn.1
  have hl : EAPaperRawCT.root (neg p)=n := by
    rw [EAPaperRawCT.root,(rawTokens_spec hc).2.1,show 1+n=n+1 by ac_rfl,add_tsub_cancel_right]
  rw [hl] at hroot
  exact ⟨n,hroot,unary_cut hh hn⟩

theorem GuardedCT.neg_raw {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {p : V} (hp : SentenceWord p) : T (neg p) ↔ ¬ T p := by
  obtain ⟨i,hi,ht,he⟩ := neg_constructor hp
  rw [h.neg _ _ hi ht]
  have hgraph (z : V) : (paperGraphs closed).negChild (neg p) z ↔ z=p := by
    change (V ⊧/![neg p,z] negChildGraph) ↔ z=p
    rw [negChildGraph_spec]
    constructor
    · rintro ⟨j,hj,_,hz⟩
      have hj' : j=i := (EAPaperRawCT.root_eq hj).symm.trans (EAPaperRawCT.root_eq hi)
      subst j
      exact hz.trans he
    · intro hz
      exact ⟨i,hi,ht,hz.trans he.symm⟩
  simp [hgraph]

end TruthLib.EAPaperRawConstructorCuts
