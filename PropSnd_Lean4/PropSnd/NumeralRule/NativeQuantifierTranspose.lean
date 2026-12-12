import PropSnd.NumeralRule.NativeVacuousContext

/-! Explicit native kernel proof of
  ∀x (v → m(x)) → (v → ∀x m(x)).
Every proof node is an actual Foundation constructor. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def SeqProof (K d s : V) := fstIdx d = s ∧ Derivation K d

private theorem seqEM {K s p : V} (hf : IsFormulaSet ℒₒᵣ s) (hp : p∈s) (hn : neg ℒₒᵣ p∈s) :
    SeqProof K (axL s p) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inl ⟨_,_,rfl,hp,hn⟩⟩⟩

private theorem seqAnd {K s p q l r : V} (hf : IsFormulaSet ℒₒᵣ s) (hm : p ^⋏ q∈s)
    (hl : SeqProof K l (insert p s)) (hr : SeqProof K r (insert q s)) :
    SeqProof K (andIntro s p q l r) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inr (.inr (.inl ⟨_,_,_,_,_,rfl,hm,hl,hr⟩))⟩⟩

private theorem seqOr {K s p q d : V} (hf : IsFormulaSet ℒₒᵣ s) (hm : p ^⋎ q∈s)
    (hd : SeqProof K d (insert p (insert q s))) :
    SeqProof K (orIntro s p q d) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inr (.inr (.inr (.inl
    ⟨_,_,_,_,rfl,hm,hd.1,hd.2⟩)))⟩⟩

private theorem seqAll {K s p d : V} (hf : IsFormulaSet ℒₒᵣ s) (hm : (^∀ p)∈s)
    (hd : SeqProof K d (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s))) :
    SeqProof K (allIntro s p d) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inr (.inr (.inr (.inr (.inl
    ⟨_,_,_,rfl,hm,hd.1,hd.2⟩))))⟩⟩

private theorem seqEx {K s p t d : V} (hf : IsFormulaSet ℒₒᵣ s) (hm : (^∃ p)∈s) (ht : IsTerm ℒₒᵣ t)
    (hd : SeqProof K d (insert (substs1 ℒₒᵣ t p) s)) :
    SeqProof K (exIntro s p t d) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inr (.inr (.inr (.inr (.inr (.inl
    ⟨_,_,_,_,rfl,hm,ht,hd.1,hd.2⟩)))))⟩⟩

def transposeAntecedent (v m : V) : V := ^∀ (neg ℒₒᵣ v ^⋎ m)
def transposeConsequent (v m : V) : V := neg ℒₒᵣ v ^⋎ (^∀ m)
def transposeSentence (v m : V) : V := neg ℒₒᵣ (transposeAntecedent v m) ^⋎ transposeConsequent v m

def transposeProofCode (v m : V) : V :=
  let Z := transposeSentence v m
  let n := neg ℒₒᵣ (transposeAntecedent v m)
  let b := transposeConsequent v m
  let v' := neg ℒₒᵣ v
  let B := ^∀ m
  let S : V := {Z}
  let U := insert n (insert b S)
  let R := insert v' (insert B U)
  let f := free ℒₒᵣ m
  let E := insert f (setShift ℒₒᵣ R)
  let W := insert (v ^⋏ neg ℒₒᵣ f) E
  let I := andIntro W v (neg ℒₒᵣ f) (axL (insert v W) v) (axL (insert (neg ℒₒᵣ f) W) f)
  let J := exIntro E (shift ℒₒᵣ (v ^⋏ neg ℒₒᵣ m)) (^&0) I
  orIntro S n b (orIntro U v' B (allIntro R m J))

/-- Exact proof of the nontrivial quantifier transport, in an arbitrary
PA+K proof checker, for every internal closed premise and matrix. -/
theorem transposeProofCode_ok (K : V) {v m : V} (hv : IsFormula ℒₒᵣ v)
    (hs : shift ℒₒᵣ v = v) (hm : IsSemiformula ℒₒᵣ 1 m) :
    Proof K (transposeProofCode v m) (transposeSentence v m) := by
  let Z := transposeSentence v m
  let n := neg ℒₒᵣ (transposeAntecedent v m)
  let b := transposeConsequent v m
  let v' := neg ℒₒᵣ v
  let B := (^∀ m : V)
  let S : V := {Z}
  let U := insert n (insert b S)
  let R := insert v' (insert B U)
  let f := free ℒₒᵣ m
  let E := insert f (setShift ℒₒᵣ R)
  let W := insert (v ^⋏ neg ℒₒᵣ f) E
  have hv' : IsFormula ℒₒᵣ v' := by simp [v',hv]
  have hv₁ : IsSemiformula ℒₒᵣ 1 v := ⟨hv.isUFormula,hv.bv_le.trans (zero_le _)⟩
  have hv'₁ : IsSemiformula ℒₒᵣ 1 v' := by simp [v',hv₁]
  have ha : IsFormula ℒₒᵣ (transposeAntecedent v m) := by simp [transposeAntecedent,v',hv'₁,hm]
  have hn : IsFormula ℒₒᵣ n := by simp [n,ha]
  have hB : IsFormula ℒₒᵣ B := by simp [B,hm]
  have hb : IsFormula ℒₒᵣ b := by simp [b,transposeConsequent,hB,B,hv',v']
  have hZ : IsFormula ℒₒᵣ Z := by simp [Z,transposeSentence,ha,hb,b]
  have hf := hm.free
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hZ]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hn,hb,hS]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hv',hB,hU]
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,f,hf,hR]
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,f,hf,hv,hE]
  have eN : ^∃ (v ^⋏ neg ℒₒᵣ m) = n := by
    change (^∃ (v ^⋏ neg ℒₒᵣ m)) = neg ℒₒᵣ (^∀ (v' ^⋎ m))
    have hdis : IsUFormula ℒₒᵣ (v' ^⋎ m) := by simp [hv'.isUFormula,hm.isUFormula]
    rw [neg_all hdis,neg_or hv'.isUFormula hm.isUFormula]
    change (^∃ (v ^⋏ neg ℒₒᵣ m)) = ^∃ (neg ℒₒᵣ (neg ℒₒᵣ v) ^⋏ neg ℒₒᵣ m)
    rw [hv.isUFormula.neg_neg]
  have es : (^∃ (shift ℒₒᵣ (v ^⋏ neg ℒₒᵣ m))) ∈ E := by
    have h1 : n∈R := by simp [R,U]
    have hh : shift ℒₒᵣ n∈setShift ℒₒᵣ R := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨n,h1,rfl⟩
    rw [←eN,shift_ex (by simp [hv.isUFormula,hm.isUFormula] : IsUFormula ℒₒᵣ (v ^⋏ neg ℒₒᵣ m))] at hh
    simp [E,hh]
  have ev' : v'∈E := by
    have h1 : v'∈R := by simp [R]
    have hh : shift ℒₒᵣ v'∈setShift ℒₒᵣ R := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨v',h1,rfl⟩
    have e : shift ℒₒᵣ v'=v' := by simp [v',shift_neg hv,hs]
    rw [e] at hh
    simp [E,hh]
  have eI : substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ (v ^⋏ neg ℒₒᵣ m)) = v ^⋏ neg ℒₒᵣ f := by
    rw [shift_and hv.isUFormula (by simp [hm.isUFormula]),hs,shift_neg hm]
    unfold substs1
    rw [substs_and hv.isUFormula (by simp [hm.isUFormula])]
    have hv0 := vacuous_substs1 (t := (^&0 : V)) hv (by simp)
    have hnm := substs_neg hm.shift (by simp : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V) ]))
    rw [show subst ℒₒᵣ (?[ (^&0 : V) ]) v = v from hv0,hnm]
    rfl
  have hV : SeqProof K (axL (insert v W) v) (insert v W) :=
    seqEM (by simp [hv,hW]) (by simp) (by change v' ∈ insert v W; simp [W,ev'])
  have hF : SeqProof K (axL (insert (neg ℒₒᵣ f) W) f) (insert (neg ℒₒᵣ f) W) :=
    seqEM (by simp [hf,f,hW]) (by simp [W,E]) (by simp)
  let I := andIntro W v (neg ℒₒᵣ f) (axL (insert v W) v) (axL (insert (neg ℒₒᵣ f) W) f)
  let J := exIntro E (shift ℒₒᵣ (v ^⋏ neg ℒₒᵣ m)) (^&0) I
  have hI : SeqProof K I W := seqAnd hW (by simp [W]) hV hF
  have hJ : SeqProof K J E := seqEx hE es (by simp) (by rw [eI]; exact hI)
  have hAll : SeqProof K (allIntro R m J) R := seqAll hR (by simp [R,B]) hJ
  have hOr : SeqProof K (orIntro U v' B (allIntro R m J)) U :=
    seqOr hU (by change b∈U; simp [U]) hAll
  exact seqOr hS (by change Z∈S; simp [S]) hOr

private theorem seqWk {K s S d : V} (hf : IsFormulaSet ℒₒᵣ S) (h : s ⊆ S)
    (hd : SeqProof K d s) : SeqProof K (wkRule S d) S := by
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,?_⟩⟩
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨_,_,rfl,by rw [hd.1]; exact h,hd.2⟩))))))

private theorem seqCut {K s p l r : V} (hf : IsFormulaSet ℒₒᵣ s)
    (hl : SeqProof K l (insert p s)) (hr : SeqProof K r (insert (neg ℒₒᵣ p) s)) :
    SeqProof K (cutRule s p l r) s :=
  ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa using hf,.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inl ⟨_,_,_,_,rfl,hl,hr⟩))))))))⟩⟩

private theorem seqRelabel {K d s t : V} (e : s=t) (h : SeqProof K d s) : SeqProof K d t :=
  ⟨h.1.trans e,h.2⟩

/-- Combine actual proofs of v→(B→w) and A→(v→B), keeping both
premises in the same internally coded PA+K checker. -/
def terminalTransposeCode (A v B w d t : V) : V :=
  let nv := neg ℒₒᵣ v
  let nw := neg ℒₒᵣ w
  let na := neg ℒₒᵣ A
  let nb := neg ℒₒᵣ B
  let Q := nv ^⋎ w
  let Z := na ^⋎ Q
  let D := nv ^⋎ (nb ^⋎ w)
  let T := na ^⋎ (nv ^⋎ B)
  let ND := v ^⋏ (B ^⋏ nw)
  let NT := A ^⋏ (v ^⋏ nb)
  let S : V := {Z}
  let R := insert ND S
  let H := insert NT R
  let G := insert na (insert Q H)
  let J := insert nv (insert w G)
  let J₂ := insert (B ^⋏ nw) J
  let P := insert B J₂
  let P₂ := insert (v ^⋏ nb) P
  let l1 := axL (insert A P) A
  let l2 := axL (insert v P₂) v
  let l3 := axL (insert nb P₂) B
  let r1 := andIntro P₂ v nb l2 l3
  let r2 := andIntro P A (v ^⋏ nb) l1 r1
  let l4 := axL (insert nw J₂) w
  let r3 := andIntro J₂ B nw r2 l4
  let l5 := axL (insert v J) v
  let r4 := andIntro J v (B ^⋏ nw) l5 r3
  let main := orIntro H na Q (orIntro G nv w r4)
  cutRule S D (wkRule (insert D S) d) (cutRule R T (wkRule (insert T R) t) main)

theorem terminalTransposeCode_ok {K A v B w d t : V}
    (hA : IsFormula ℒₒᵣ A) (hv : IsFormula ℒₒᵣ v) (hB : IsFormula ℒₒᵣ B) (hw : IsFormula ℒₒᵣ w)
    (hd : Proof K d (neg ℒₒᵣ v ^⋎ (neg ℒₒᵣ B ^⋎ w)))
    (ht : Proof K t (neg ℒₒᵣ A ^⋎ (neg ℒₒᵣ v ^⋎ B))) :
    Proof K (terminalTransposeCode A v B w d t) (neg ℒₒᵣ A ^⋎ (neg ℒₒᵣ v ^⋎ w)) := by
  let nv := neg ℒₒᵣ v
  let nw := neg ℒₒᵣ w
  let na := neg ℒₒᵣ A
  let nb := neg ℒₒᵣ B
  let Q := nv ^⋎ w
  let Z := na ^⋎ Q
  let D := nv ^⋎ (nb ^⋎ w)
  let T := na ^⋎ (nv ^⋎ B)
  let ND := v ^⋏ (B ^⋏ nw)
  let NT := A ^⋏ (v ^⋏ nb)
  let S : V := {Z}
  let R := insert ND S
  let H := insert NT R
  let G := insert na (insert Q H)
  let J := insert nv (insert w G)
  let J₂ := insert (B ^⋏ nw) J
  let P := insert B J₂
  let P₂ := insert (v ^⋏ nb) P
  have nD : neg ℒₒᵣ D = ND := by
    have hD : IsUFormula ℒₒᵣ (nb ^⋎ w) := by simp [nb,hB.isUFormula,hw.isUFormula]
    have hvn : IsUFormula ℒₒᵣ nv := by simp [nv,hv.isUFormula]
    have hbn : IsUFormula ℒₒᵣ nb := by simp [nb,hB.isUFormula]
    unfold D
    rw [neg_or hvn hD,neg_or hbn hw.isUFormula]
    simp [ND,nv,nb,nw,hv.isUFormula,hB.isUFormula]
  have nT : neg ℒₒᵣ T = NT := by
    have hT : IsUFormula ℒₒᵣ (nv ^⋎ B) := by simp [nv,hv.isUFormula,hB.isUFormula]
    have han : IsUFormula ℒₒᵣ na := by simp [na,hA.isUFormula]
    have hvn : IsUFormula ℒₒᵣ nv := by simp [nv,hv.isUFormula]
    unfold T
    rw [neg_or han hT,neg_or hvn hB.isUFormula]
    simp [NT,na,nv,nb,hA.isUFormula,hv.isUFormula]
  have fS : IsFormulaSet ℒₒᵣ S := by simp [S,Z,Q,na,nv,hA,hv,hw]
  have fR : IsFormulaSet ℒₒᵣ R := by simp [R,ND,nw,hB,hv,hw,fS]
  have fH : IsFormulaSet ℒₒᵣ H := by simp [H,NT,nb,hA,hv,hB,fR]
  have fG : IsFormulaSet ℒₒᵣ G := by simp [G,na,Q,nv,hA,hv,hw,fH]
  have fJ : IsFormulaSet ℒₒᵣ J := by simp [J,nv,hv,hw,fG]
  have fJ₂ : IsFormulaSet ℒₒᵣ J₂ := by simp [J₂,nw,hB,hw,fJ]
  have fP : IsFormulaSet ℒₒᵣ P := by simp [P,hB,fJ₂]
  have fP₂ : IsFormulaSet ℒₒᵣ P₂ := by simp [P₂,nb,hv,hB,fP]
  have h1 : SeqProof K (axL (insert A P) A) (insert A P) :=
    seqEM (by simp [hA,fP]) (by simp) (by change na ∈ insert A P; simp [P,J₂,J,G])
  have h2 : SeqProof K (axL (insert v P₂) v) (insert v P₂) :=
    seqEM (by simp [hv,fP₂]) (by simp) (by change nv ∈ insert v P₂; simp [P₂,P,J₂,J])
  have h3 : SeqProof K (axL (insert nb P₂) B) (insert nb P₂) :=
    seqEM (by simp [nb,hB,fP₂]) (by simp [P₂,P]) (by change nb ∈ insert nb P₂; simp)
  have h4 : SeqProof K (axL (insert nw J₂) w) (insert nw J₂) :=
    seqEM (by simp [nw,hw,fJ₂]) (by simp [J₂,J]) (by change nw ∈ insert nw J₂; simp)
  have h5 : SeqProof K (axL (insert v J) v) (insert v J) :=
    seqEM (by simp [hv,fJ]) (by simp) (by change nv ∈ insert v J; simp [J])
  have r1 := seqAnd fP₂ (by simp [P₂]) h2 h3
  have r2 := seqAnd fP (by change NT ∈ P; simp [P,J₂,J,G,H]) h1 r1
  have r3 := seqAnd fJ₂ (by simp [J₂]) r2 h4
  have r4 := seqAnd fJ (by change ND ∈ J; simp [J,G,H,R]) h5 r3
  have r5 := seqOr fG (by change Q∈G; simp [G]) r4
  have r6 := seqOr fH (by change Z∈H; simp [H,R,S]) r5
  have wd : SeqProof K (wkRule (insert D S) d) (insert D S) :=
    seqWk (by simp [D,nv,nb,hv,hB,hw,fS]) (by intro x hx; simp [show x=D by simpa using hx]) hd
  have wt : SeqProof K (wkRule (insert T R) t) (insert T R) :=
    seqWk (by simp [T,na,nv,hA,hv,hB,fR]) (by intro x hx; simp [show x=T by simpa using hx]) ht
  have r6' := seqRelabel (show H = insert (neg ℒₒᵣ T) R by rw [nT]) r6
  have tr := seqCut fR wt r6'
  have tr' := seqRelabel (show R = insert (neg ℒₒᵣ D) S by rw [nD]) tr
  exact seqCut fS wd tr'

/-- Remove a proved closed premise from the consequent of a terminal
implication. The transition is one checked native cut. -/
def terminalDetachCode (A v w d t : V) : V :=
  let na := neg ℒₒᵣ A
  let nv := neg ℒₒᵣ v
  let nw := neg ℒₒᵣ w
  let Q := na ^⋎ w
  let D := na ^⋎ (nv ^⋎ w)
  let ND := A ^⋏ (v ^⋏ nw)
  let S : V := {Q}
  let R := insert ND S
  let H := insert na (insert w R)
  let G := insert (v ^⋏ nw) H
  let a := axL (insert A H) A
  let b := wkRule (insert v G) t
  let c := axL (insert nw G) w
  let e := andIntro H A (v ^⋏ nw) a (andIntro G v nw b c)
  cutRule S D (wkRule (insert D S) d) (orIntro R na w e)

theorem terminalDetachCode_ok {K A v w d t : V}
    (hA : IsFormula ℒₒᵣ A) (hv : IsFormula ℒₒᵣ v) (hw : IsFormula ℒₒᵣ w)
    (hd : Proof K d (neg ℒₒᵣ A ^⋎ (neg ℒₒᵣ v ^⋎ w))) (ht : Proof K t v) :
    Proof K (terminalDetachCode A v w d t) (neg ℒₒᵣ A ^⋎ w) := by
  let na := neg ℒₒᵣ A
  let nv := neg ℒₒᵣ v
  let nw := neg ℒₒᵣ w
  let Q := na ^⋎ w
  let D := na ^⋎ (nv ^⋎ w)
  let ND := A ^⋏ (v ^⋏ nw)
  let S : V := {Q}
  let R := insert ND S
  let H := insert na (insert w R)
  let G := insert (v ^⋏ nw) H
  have en : neg ℒₒᵣ D = ND := by
    have han : IsUFormula ℒₒᵣ na := by simp [na,hA.isUFormula]
    have hvn : IsUFormula ℒₒᵣ nv := by simp [nv,hv.isUFormula]
    have hq : IsUFormula ℒₒᵣ (nv ^⋎ w) := by simp [hvn,hw.isUFormula]
    unfold D
    rw [neg_or han hq,neg_or hvn hw.isUFormula]
    simp [ND,na,nv,nw,hA.isUFormula,hv.isUFormula]
  have fS : IsFormulaSet ℒₒᵣ S := by simp [S,Q,na,hA,hw]
  have fR : IsFormulaSet ℒₒᵣ R := by simp [R,ND,nw,hA,hv,hw,fS]
  have fH : IsFormulaSet ℒₒᵣ H := by simp [H,na,hA,hw,fR]
  have fG : IsFormulaSet ℒₒᵣ G := by simp [G,nw,hv,hw,fH]
  have ha : SeqProof K (axL (insert A H) A) (insert A H) :=
    seqEM (by simp [hA,fH]) (by simp) (by change na∈insert A H; simp [H])
  have hb : SeqProof K (wkRule (insert v G) t) (insert v G) :=
    seqWk (by simp [hv,fG]) (by intro x hx; simp [show x=v by simpa using hx]) ht
  have hc : SeqProof K (axL (insert nw G) w) (insert nw G) :=
    seqEM (by simp [nw,hw,fG]) (by simp [G,H]) (by change nw∈insert nw G; simp)
  have h1 := seqAnd fG (by simp [G]) hb hc
  have h2 := seqAnd fH (by change ND∈H; simp [H,R]) ha h1
  have h3 := seqOr fR (by change Q∈R; simp [R,S]) h2
  have hd' : SeqProof K (wkRule (insert D S) d) (insert D S) :=
    seqWk (by simp [D,na,nv,hA,hv,hw,fS]) (by intro x hx; simp [show x=D by simpa using hx]) hd
  exact seqCut fS hd' (seqRelabel (show R=insert (neg ℒₒᵣ D) S by rw [en]) h3)

end
end PropSnd.NumeralRule.FinitePAProof
