import TruthLib.EAPaperRawBinary
import TruthLib.EAPaperRawWordGuards

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

set_option maxHeartbeats 1300000 in
theorem binary_constructor {p q id : V} (hp : SentenceWord p) (hq : SentenceWord q)
    (hd : id=7 ∨ id=8) :
    let z := fork id p q
    let t := rawTokens z
    ∃ i, ClosedRoot z i ∧ tag t i=id ∧
      subtreeWord z t (EA.lh t) (left t i)=p ∧ subtreeWord z t (EA.lh t) (right t i)=q := by
  let z := fork id p q
  let f := fixedToken id
  let t := rawTokens z
  have hh := headFixed id 2
    (by rcases hd with rfl|rfl <;> exact_mod_cast (by decide))
    (by rw [exp_four]; rcases hd with rfl|rfl <;> exact_mod_cast (by decide))
    (by rcases hd with rfl|rfl <;> norm_num [nameTag])
    (by rcases hd with rfl|rfl <;> norm_num)
  have hpw := SentenceWord.formulaWord hp
  have hqw := SentenceWord.formulaWord hq
  have hcl (x : V) : ¬HasFree z x := by
    rintro ⟨n,hn,hx⟩
    have h7 : id≠1 := by rcases hd with rfl|rfl <;> norm_num
    have h8 : id≠9 ∧ id≠10 := by rcases hd with rfl|rfl <;> norm_num
    have hmask := (rawMask_iff hn).mpr hx
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    obtain ⟨u,hu⟩ := hpw
    obtain ⟨v,hv⟩ := hqw
    rcases (rawMask_fork hh (⟨u,hu⟩ : FormulaWord p) (⟨v,hv⟩ : FormulaWord q) (by norm_num) h7 h8 x).mp hmask with h'|h'
    · exact closedRoot_noFree hi x ⟨u,hu.1,(rawMask_iff hu.1).mp h'⟩
    · exact closedRoot_noFree hj x ⟨v,hv.1,(rawMask_iff hv.1).mp h'⟩
  have hzword : FormulaWord z := by
    rcases hd with rfl|rfl
    · exact legal_meet hpw hqw
    · exact legal_join hpw hqw
  have hroot := formulaWord_closedRoot hzword hcl
  obtain ⟨u,hu⟩ := hpw
  obtain ⟨v,hv⟩ := hqw
  let m := u+v
  have hu' : 1≤u := pos_iff_one_le.mp hu.2.1
  have hv' : 1≤v := pos_iff_one_le.mp hv.2.1
  have hm : 1≤m := hu'.trans le_self_add
  have hg := binary_geometry hu hv hh (by norm_num : (2:V)≠0)
  change 1+m=EA.lh t ∧ tag t m=id ∧ endpoint t (left t m)=v+1 ∧ right t m=v-1 ∧
    endpoint t (right t m)=1 ∧ _ at hg
  have hi : EAPaperRawCT.root z=m := by
    unfold EAPaperRawCT.root; change EA.lh t-1=m; rw [←hg.1,add_comm,add_tsub_cancel_right]
  let hfp := rawConcat_complete hh.1 hu.1
  let hfq := rawConcat_complete hu.1 hv.1
  have hf : z = append f (append p q) := by
    unfold z fork; rw [append_assoc hh.1.1 hu.1.1 hv.1.1]
  have hleft : 1+m-(left t m+1)=1 := by
    unfold left; rw [sub_add_self_of_le hm,add_tsub_cancel_right]
  have hend : 1+m+1-endpoint t (left t m)=1+u := by
    rw [hg.2.2.1,show 1+m+1=1+u+(v+1) by dsimp [m]; ac_rfl,add_tsub_cancel_right]
  have hright : 1+m-(right t m+1)=1+u := by
    rw [hg.2.2.2.1,sub_add_self_of_le hv',show 1+m=1+u+v by dsimp [m]; ac_rfl,add_tsub_cancel_right]
  have hlast : 1+m+1-endpoint t (right t m)=1+m := by
    rw [hg.2.2.2.2.1,add_tsub_cancel_right]
  have hmid : boundary z (1+m) (1+u)=log (append f p) := by
    change boundary (append (append f p) q) (1+(u+v)) (1+u)=_
    rw [show (1:V)+(u+v)=(1+u)+v by ac_rfl]
    exact boundary_append hfp hv.1
  have hstart : boundary z (1+m) 1=log f := by
    rw [hf]
    exact boundary_append hh.1 hfq
  have hend' : boundary z (1+m) (1+m)=log z := by
    rw [hf]
    exact boundary_end (rawConcat_complete hh.1 hfq)
  rw [hi] at hroot
  refine ⟨m,hroot,hg.2.1,?_ ,?_⟩
  · unfold subtreeWord; rw [← hg.1,hleft,hend,hmid,hstart]
    change cutWord z (log z) (log f) (log (append f p) - log f) = p
    rw [hf,log_append hh.1.1 hu.1.1,add_tsub_cancel_left]
    exact cut_append_middle hh.1.1 hu.1.1 hv.1.1
  · unfold subtreeWord; rw [← hg.1,hright,hlast,hmid,hend']
    change cutWord (append (append f p) q) (log (append (append f p) q)) (log (append f p))
      (log (append (append f p) q)-log (append f p)) = q
    rw [log_append hfp.1 hv.1.1,add_tsub_cancel_left,← log_append hfp.1 hv.1.1]
    exact cut_append_right hfp.1 hv.1.1

theorem binary_graphs {p q id : V} (hp : SentenceWord p) (hq : SentenceWord q)
    (hd : id=7 ∨ id=8) (closed : Bool) (z : V) :
    ((paperGraphs closed).leftChild (fork id p q) z ↔ z=p) ∧
      ((paperGraphs closed).rightChild (fork id p q) z ↔ z=q) := by
  obtain ⟨i,hi,ht,hp',hq'⟩ := binary_constructor hp hq hd
  constructor
  · change (V ⊧/![fork id p q,z] binaryLeftGraph) ↔ _
    rw [binaryLeftGraph_spec]
    constructor
    · rintro ⟨j,hj,_,hz⟩
      have he : j=i := (EAPaperRawCT.root_eq hj).symm.trans (EAPaperRawCT.root_eq hi)
      subst j
      exact hz.trans hp'
    · exact fun hz => ⟨i,hi,by change tag (rawTokens (fork id p q)) i=7 ∨ tag (rawTokens (fork id p q)) i=8; rw [ht]; exact hd,hz.trans hp'.symm⟩
  · change (V ⊧/![fork id p q,z] binaryRightGraph) ↔ _
    rw [binaryRightGraph_spec]
    constructor
    · rintro ⟨j,hj,_,hz⟩
      have he : j=i := (EAPaperRawCT.root_eq hj).symm.trans (EAPaperRawCT.root_eq hi)
      subst j
      exact hz.trans hq'
    · exact fun hz => ⟨i,hi,by change tag (rawTokens (fork id p q)) i=7 ∨ tag (rawTokens (fork id p q)) i=8; rw [ht]; exact hd,hz.trans hq'.symm⟩

theorem GuardedCT.conj_raw {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {p q : V} (hp : SentenceWord p) (hq : SentenceWord q) : T (meet p q) ↔ T p ∧ T q := by
  obtain ⟨i,hi,ht,_,_⟩ := binary_constructor hp hq (.inl rfl)
  change T (fork 7 p q) ↔ _
  rw [h.conj _ _ hi ht]
  simp [(binary_graphs hp hq (.inl rfl) closed _).1,(binary_graphs hp hq (.inl rfl) closed _).2]

theorem GuardedCT.disj_raw {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {p q : V} (hp : SentenceWord p) (hq : SentenceWord q) : T (join p q) ↔ T p ∨ T q := by
  obtain ⟨i,hi,ht,_,_⟩ := binary_constructor hp hq (.inr rfl)
  change T (fork 8 p q) ↔ _
  rw [h.disj _ _ hi ht]
  simp [(binary_graphs hp hq (.inr rfl) closed _).1,(binary_graphs hp hq (.inr rfl) closed _).2]

end TruthLib.EAPaperRawConstructorCuts
