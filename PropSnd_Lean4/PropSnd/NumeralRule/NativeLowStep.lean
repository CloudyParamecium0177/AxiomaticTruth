import PropSnd.NumeralRule.NamedPremiseEncode
import PropSnd.NumeralRule.ParityNativeIncompatible

namespace PropSnd.NumeralRule.NativeLow
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev S (p q : V) := insert p (insert q (∅:V))

/-- Explicit code of a native sequent derivation.  Given the previous
two-element sequent p,pre, enlarge the inherited disjunct to p∨c, add
literal complement n of p∨c to the prefix, and retain p∨c in the conclusion. -/
def step (p c pre n d : V) : V :=
  let q := qqOr p c
  let z := S q (qqAnd pre n)
  let s := insert pre z
  let d₁ := Bootstrapping.orIntro s p c
    (Bootstrapping.wkRule (insert p (insert c s)) d)
  let d₂ := Bootstrapping.axL (insert n z) q
  Bootstrapping.andIntro z pre n d₁ d₂

theorem step_code {p c pre n d : V}
    (hp : IsFormula ℒₒᵣ p) (hc : IsFormula ℒₒᵣ c)
    (hpre : IsFormula ℒₒᵣ pre)
    (hn : n = neg ℒₒᵣ (qqOr p c))
    (hd : PA.DerivationOf d (S p pre)) :
    PA.DerivationOf (step p c pre n d) (S (qqOr p c) (qqAnd pre n)) := by
  let q := qqOr p c
  let z := S q (qqAnd pre n)
  let s := insert pre z
  have hq : IsFormula ℒₒᵣ q := by simp [q,hp,hc]
  have hn' : IsFormula ℒₒᵣ n := by rw [hn]; exact hq.neg
  have hz : IsFormulaSet ℒₒᵣ z := by simp [z,hq,hpre,hn']
  have hwf : IsFormulaSet ℒₒᵣ (insert p (insert c s)) := by simp [s,hp,hc,hpre,hz]
  have hsub : S p pre ⊆ insert p (insert c s) := by intro x hx; simp [s] at hx ⊢; tauto
  have hD : PA.DerivationOf (Bootstrapping.wkRule (insert p (insert c s)) d) (insert p (insert c s)) :=
    ⟨by simp,Theory.Derivation.wkRule hwf hsub hd⟩
  have hmem : q ∈ s := by simp [s,z]
  have d₁ : PA.DerivationOf (Bootstrapping.orIntro s p c
      (Bootstrapping.wkRule (insert p (insert c s)) d)) s :=
    ⟨by simp,Theory.Derivation.orIntro hmem hD⟩
  have hmem₂ : q ∈ insert n z := by simp [z]
  have hmemN : neg ℒₒᵣ q ∈ insert n z := by rw [←hn]; simp
  have d₂ : PA.DerivationOf (Bootstrapping.axL (insert n z) q) (insert n z) :=
    ⟨by simp,Theory.Derivation.axL (by simp [hn',hz]) hmem₂ hmemN⟩
  have hand : qqAnd pre n ∈ z := by simp [z]
  exact ⟨by simp [step],Theory.Derivation.andIntro hand d₁ d₂⟩

/-- Primitive-recursive native code step, as a program on five input
subprograms. Each ordinal-independent constructor is the actual native code. -/
def stepP (p c pre n d : Program) : Program :=
  let q := .plus (.pair (.constant 5) (.pair p c)) .one
  let a := .plus (.pair (.constant 4) (.pair pre n)) .one
  let z := .ins q (.ins a .zero)
  let s := .ins pre z
  let s' := .ins p (.ins c s)
  let w := .plus (.pair s' (.pair (.constant 6) d)) .one
  let d₁ := .plus (.pair s (.pair (.constant 3) (.pair p (.pair c w)))) .one
  let d₂ := .plus (.pair (.ins n z) (.pair .zero q)) .one
  .plus (.pair z (.pair (.constant 2) (.pair pre (.pair n (.pair d₁ d₂))))) .one

@[simp] theorem eval_stepP (p c pre n d : Program) (v : V) :
    (stepP p c pre n d).eval v = step (p.eval v) (c.eval v) (pre.eval v) (n.eval v) (d.eval v) := by
  simp [stepP,step,qqAnd,qqOr,Bootstrapping.wkRule,Bootstrapping.orIntro,Bootstrapping.axL,
    Bootstrapping.andIntro,S,←emptyset_def]

def rightP (q : Program) : Program := .snd (.snd (.minus q .one))
@[simp] theorem eval_rightP (q : Program) (v : V) :
    (rightP q).eval v = π₂ (π₂ (q.eval v-1)) := by simp [rightP]

private theorem formula (p : V) : IsFormula ℒₒᵣ (encodeFormula p) := (encode_signed p).1

private theorem enc_neg (p : V) :
    encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
  simpa [encodeFormula,encodeComplement,formulaPair_neg] using (encode_signed p).2.2

private theorem enc_and (p q : V) :
    encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
  simp [encodeFormula,formulaPair_and]

private theorem enc_or (p q : V) :
    encodeFormula (Code.or p q) = qqOr (encodeFormula p) (encodeFormula q) := by
  change encodeFormula (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]

def seedP : Program := .plus (.pair (.ins (.fst .arg) (.ins (.snd .arg) .zero)) (.pair .zero (.fst .arg))) .one

@[simp] theorem eval_seedP (p n : V) :
    seedP.eval ⟪p,n⟫ = Bootstrapping.axL (S p n) p := by simp [seedP,S,Bootstrapping.axL,←emptyset_def]

def atEncodedGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y j k w. ∃ u t f, !pairDef u k w ∧ !pairDef t j u ∧
    !((Internal.atProgram base).graph) f t ∧ !encodeFormulaGraph y f”

def negAtEncodedGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y j k w. ∃ u t f, !pairDef u k w ∧ !pairDef t j u ∧
    !((Program.neg (Internal.atProgram base)).graph) f t ∧ !encodeFormulaGraph y f”

def preEncodedGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y j k w. ∃ u t f, !pairDef u k w ∧ !pairDef t j u ∧
    !((Internal.negPrefixProgram base).graph) f t ∧ !encodeFormulaGraph y f”

private theorem atEncoded_spec (base : Semisentence ℒₒᵣ 2) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (atEncodedGraph base).val ↔
      v 0 = encodeFormula (Internal.atCode base (v 1) (v 2) (v 3)) := by
  simp [atEncodedGraph,(Program.impl _).spec.iff,encodeFormula_defined.iff]

private theorem negAtEncoded_spec (base : Semisentence ℒₒᵣ 2) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (negAtEncodedGraph base).val ↔
      v 0 = encodeFormula (Code.neg (Internal.atCode base (v 1) (v 2) (v 3))) := by
  simp [negAtEncodedGraph,(Program.impl _).spec.iff,encodeFormula_defined.iff]

private theorem preEncoded_spec (base : Semisentence ℒₒᵣ 2) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (preEncodedGraph base).val ↔
      v 0 = encodeFormula (Internal.negPrefix base (v 1) (v 2) (v 3)) := by
  simp [preEncodedGraph,(Program.impl _).spec.iff,encodeFormula_defined.iff,Internal.negPrefix]

def lowBlueprint (base : Semisentence ℒₒᵣ 2) : PR.Blueprint 2 where
  zero := .mkSigma “y k w. ∃ p n s, !(atEncodedGraph base) p 0 k w ∧
    !(negAtEncodedGraph base) n 0 k w ∧ !pairDef s p n ∧ !seedP.graph y s”
  succ := .mkSigma “y ih j k w. ∃ p q pre n t, !(atEncodedGraph base) p j k w ∧
    !(atEncodedGraph base) q (j+1) k w ∧ !(preEncodedGraph base) pre j k w ∧
    !(negAtEncodedGraph base) n (j+1) k w ∧
    !((stepP (.fst .arg) (rightP (.fst (.snd .arg))) (.fst (.snd (.snd .arg)))
      (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg))))).graph) y t ∧
    ∃ d e f, !pairDef d n ih ∧ !pairDef e pre d ∧ !pairDef f q e ∧ !pairDef t p f”

private def zcode (base : Semisentence ℒₒᵣ 2) (k w : V) : V :=
  seedP.eval ⟪encodeFormula (Internal.atCode base 0 k w),
    encodeFormula (Code.neg (Internal.atCode base 0 k w))⟫

private def scode (base : Semisentence ℒₒᵣ 2) (j k w d : V) : V :=
  let p := encodeFormula (Internal.atCode base j k w)
  let q := encodeFormula (Internal.atCode base (j+1) k w)
  let f := encodeFormula (Internal.negPrefix base j k w)
  let n := encodeFormula (Code.neg (Internal.atCode base (j+1) k w))
  step p (π₂ (π₂ (q-1))) f n d

private theorem pair_ex (a b : V) (P : V → Prop) :
    (∃ c, c=⟪a,b⟫ ∧ P c) ↔ P ⟪a,b⟫ := by simp

def lowConstruction (base : Semisentence ℒₒᵣ 2) : PR.Construction V (lowBlueprint base) where
  zero v := zcode base (v 0) (v 1)
  succ v j d := scode base j (v 0) (v 1) d
  zero_defined := .mk fun v => by
    simp [lowBlueprint,atEncoded_spec,negAtEncoded_spec,zcode,(Program.impl _).spec.iff]
  succ_defined := .mk fun v => by
    simp [lowBlueprint,atEncoded_spec,negAtEncoded_spec,preEncoded_spec,scode,(Program.impl _).spec.iff]

def nativeLow (base : Semisentence ℒₒᵣ 2) (j k w : V) : V :=
  (lowConstruction base).result ![k,w] j

def nativeLowGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  (lowBlueprint base).resultDef

instance nativeLow_defined (base : Semisentence ℒₒᵣ 2) :
    𝚺₁-Function₃ (nativeLow base : V → V → V → V) via nativeLowGraph base := .mk fun v => by
  have h : (fun x : Fin 2 => v x.succ.succ) = ![v 2,v 3] := by
    funext x; match x with | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  simp [nativeLowGraph,nativeLow,(lowConstruction base).result_defined_iff,h]

instance nativeLow_definable (base : Semisentence ℒₒᵣ 2) :
    𝚺₁-Function₃ (nativeLow base : V → V → V → V) := (nativeLow_defined base).to_definable

local instance atEncodedDef (base : Semisentence ℒₒᵣ 2) :
    𝚺₁-Function₃ (fun (j k w : V) => encodeFormula (Internal.atCode base j k w)) :=
  (show 𝚺₁-Function₃ (fun (j k w : V) => encodeFormula (Internal.atCode base j k w)) via
    atEncodedGraph base from .mk (atEncoded_spec base)).to_definable

local instance preEncodedDef (base : Semisentence ℒₒᵣ 2) :
    𝚺₁-Function₃ (fun (j k w : V) => encodeFormula (Internal.negPrefix base j k w)) :=
  (show 𝚺₁-Function₃ (fun (j k w : V) => encodeFormula (Internal.negPrefix base j k w)) via
    preEncodedGraph base from .mk (preEncoded_spec base)).to_definable

set_option maxHeartbeats 1200000 in
theorem nativeLow_code (base : Semisentence ℒₒᵣ 2) (j k w : V) :
    PA.DerivationOf (nativeLow base j k w)
      (S (encodeFormula (Internal.atCode base j k w)) (encodeFormula (Internal.negPrefix base j k w))) := by
  induction j using paInd
  · let f : V → V := fun j => nativeLow base j k w
    let e : V → V := fun j => encodeFormula (Internal.atCode base j k w)
    let r : V → V := fun j => encodeFormula (Internal.negPrefix base j k w)
    have d0 : Language.DefinableFunction₁ ℒₒᵣ f :=
      Language.DefinableFunction₃.comp (F := nativeLow base)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const k)
        (Language.DefinableFunction.const w)
    have d1 : Language.DefinableFunction₁ ℒₒᵣ e :=
      Language.DefinableFunction₃.comp (F := fun (j k w : V) => encodeFormula (Internal.atCode base j k w))
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const k)
        (Language.DefinableFunction.const w)
    have d2 : Language.DefinableFunction₁ ℒₒᵣ r :=
      Language.DefinableFunction₃.comp (F := fun (j k w : V) => encodeFormula (Internal.negPrefix base j k w))
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const k)
        (Language.DefinableFunction.const w)
    have dS : Language.DefinableFunction₂ ℒₒᵣ (S (V:=V)) := by
      unfold S; arith_def
    letI := dS
    have ds : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => S (e j) (r j)) :=
      Language.DefinableFunction₂.comp (F := S) d1 d2
    exact Language.DefinableRel.comp (P := PA.DerivationOf) d0 ds
  case z =>
    rw [Internal.negPrefix_zero]
    simp only [nativeLow,PR.Construction.result_zero,lowConstruction,zcode,eval_seedP]
    let p := Internal.atCode base 0 k w
    exact ⟨by simp,Theory.Derivation.axL (by simp [formula]) (by simp)
      (by rw [←enc_neg]; simp)⟩
  case step j ih =>
    let p := Internal.atCode base j k w
    let c := Code.replace 0 (Code.num w) (Internal.critical base k (Internal.template base j k))
    have he : Internal.atCode base (j+1) k w = Code.or p c := by
      simp [Internal.atCode,Internal.template_succ,Code.sub_or,p,c]
    have hq : encodeFormula (Internal.atCode base (j+1) k w) =
        qqOr (encodeFormula p) (encodeFormula c) := by rw [he,enc_or]
    have eq : π₂ (π₂ (encodeFormula (Internal.atCode base (j+1) k w)-1)) = encodeFormula c :=
      by rw [hq]; simp [qqOr]
    have hn : encodeFormula (Code.neg (Internal.atCode base (j+1) k w)) =
        neg ℒₒᵣ (qqOr (encodeFormula p) (encodeFormula c)) := by rw [enc_neg,hq]
    rw [Internal.negPrefix_succ,enc_and]
    conv in nativeLow base (j+1) k w =>
      simp only [nativeLow,PR.Construction.result_succ,lowConstruction,scode]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at *
    rw [eq,hq]
    apply step_code (formula p) (formula c) (formula _) hn
    exact ih

/-- Last native or-introduction on the literal singleton conclusion. -/
def finish (p r d : V) : V :=
  let s := insert (qqOr p r) (∅:V)
  Bootstrapping.orIntro s p r (Bootstrapping.wkRule (insert p (insert r s)) d)

theorem finish_code {p r d : V} (hp : IsFormula ℒₒᵣ p) (hr : IsFormula ℒₒᵣ r)
    (hd : PA.DerivationOf d (S p r)) :
    PA.Proof (finish p r d) (qqOr p r) := by
  let s := insert (qqOr p r) (∅:V)
  have hwf : IsFormulaSet ℒₒᵣ (insert p (insert r s)) := by simp [s,hp,hr]
  have hs : S p r ⊆ insert p (insert r s) := by intro x hx; simp [s] at hx ⊢; tauto
  have hw : PA.DerivationOf (Bootstrapping.wkRule (insert p (insert r s)) d) (insert p (insert r s)) :=
    ⟨by simp,Theory.Derivation.wkRule hwf hs hd⟩
  refine ⟨by simp [finish],?_⟩
  exact Theory.Derivation.orIntro (by simp) hw

def nativeLowProof (base : Semisentence ℒₒᵣ 2) (j k w : V) : V :=
  finish (encodeFormula (Internal.atCode base j k w)) (encodeFormula (Internal.negPrefix base j k w))
    (nativeLow base j k w)

theorem nativeLowProof_code (base : Semisentence ℒₒᵣ 2) (j k w : V) :
    PA.Proof (nativeLowProof base j k w)
      (encodeFormula ((Internal.lowProgram base).eval ⟪j,⟪k,w⟫⟫)) := by
  have h := finish_code (formula (Internal.atCode base j k w))
    (formula (Internal.negPrefix base j k w)) (nativeLow_code base j k w)
  have eq : (Internal.lowProgram base).eval ⟪j,⟪k,w⟫⟫ =
      Code.imp (Code.neg (Internal.atCode base j k w)) (Internal.negPrefix base j k w) := by
    simp [Internal.lowProgram,Internal.negPrefix]
  rw [eq,encode_imp,show encodeComplement (Code.neg (Internal.atCode base j k w)) =
    encodeFormula (Internal.atCode base j k w) from by simp [encodeComplement,encodeFormula,formulaPair_neg]] 
  exact h

def finishP (p r d : Program) : Program :=
  let o := Program.plus (.pair (.constant 5) (.pair p r)) .one
  let s := Program.ins o .zero
  let w := Program.plus (.pair (.ins p (.ins r s)) (.pair (.constant 6) d)) .one
  .plus (.pair s (.pair (.constant 3) (.pair p (.pair r w)))) .one

@[simp] theorem eval_finishP (p r d : Program) (v : V) :
    (finishP p r d).eval v = finish (p.eval v) (r.eval v) (d.eval v) := by
  simp [finishP,finish,qqOr,Bootstrapping.orIntro,Bootstrapping.wkRule,←emptyset_def]

open Program in
def lowCoreP (serialize : Program) (base : Semisentence ℒₒᵣ 2) : Program :=
  let init := Program.call (Internal.atProgram base) (.pair .zero .arg)
  let p := Program.call (Internal.atProgram base) (.pair k par)
  let q := Program.call (Internal.atProgram base) (.pair (.plus k .one) par)
  let r := Program.call (Internal.negPrefixProgram base) (.pair k par)
  .recN (Program.call seedP (.pair (.call serialize init) (.call serialize (.neg init))))
    (stepP (.call serialize p) (rightP (.call serialize q)) (.call serialize r)
       (.call serialize (.neg q)) acc)

def lowProofP (serialize : Program) (base : Semisentence ℒₒᵣ 2) :=
  finishP (.call serialize (Internal.atProgram base)) (.call serialize (Internal.negPrefixProgram base))
    (lowCoreP serialize base)

theorem eval_lowCoreP (serialize : Program) (base : Semisentence ℒₒᵣ 2)
    (h : ∀ p : V, serialize.eval p = encodeFormula p) (j k w : V) :
    (lowCoreP serialize base).eval ⟪j,⟪k,w⟫⟫ = nativeLow base j k w := by
  induction j using paInd
  · arith_def
  case z => simp [lowCoreP,h,nativeLow,lowConstruction,zcode]
  case step j ih =>
    rw [lowCoreP,Program.eval_rec_succ]
    simp [lowCoreP,nativeLow,lowConstruction,scode,Internal.negPrefix] at ih
    simp [Program.k,Program.par,Program.acc,h,nativeLow,lowConstruction,scode,Internal.negPrefix]
    congr 1

theorem lowProofP_code (serialize : Program) (base : Semisentence ℒₒᵣ 2)
    (h : ∀ p : V, serialize.eval p = encodeFormula p) (j k w : V) :
    PA.Proof ((lowProofP serialize base).eval ⟪j,⟪k,w⟫⟫)
      (encodeFormula ((Internal.lowProgram base).eval ⟪j,⟪k,w⟫⟫)) := by
  simpa [lowProofP,Internal.negPrefix,eval_lowCoreP,h,nativeLowProof] using nativeLowProof_code base j k w

theorem lowProofP_primrec (serialize : Program) (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (lowProofP serialize base)) := Native.run_primrec _

def lowProofGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y j k w. ∃ p r d t a, !(atEncodedGraph base) p j k w ∧
    !(preEncodedGraph base) r j k w ∧ !(nativeLowGraph base) d j k w ∧
    !pairDef t r d ∧ !pairDef a p t ∧
    !((finishP (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))).graph) y a”

theorem lowProofGraph_spec (base : Semisentence ℒₒᵣ 2) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (lowProofGraph base).val ↔ v 0 = nativeLowProof base (v 1) (v 2) (v 3) := by
  simp [lowProofGraph,atEncoded_spec,preEncoded_spec,(nativeLow_defined base).iff,
    (Program.impl _).spec.iff,nativeLowProof]

def lowTargetGraph (base : Semisentence ℒₒᵣ 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y j k w. ∃ u t f, !pairDef u k w ∧ !pairDef t j u ∧
    !((Internal.lowProgram base).graph) f t ∧ !encodeFormulaGraph y f”

theorem lowTargetGraph_spec (base : Semisentence ℒₒᵣ 2) (v : Fin 4 → V) :
    Semiformula.Evalbm V v (lowTargetGraph base).val ↔
      v 0 = encodeFormula ((Internal.lowProgram base).eval ⟪v 1,⟪v 2,v 3⟫⟫) := by
  simp [lowTargetGraph,(Program.impl _).spec.iff,encodeFormula_defined.iff]

def verifiesNativeLow (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ j k w, ∃ d f, !(lowProofGraph base) d j k w ∧ !(lowTargetGraph base) f j k w ∧ !(PA.proof).sigma d f”

theorem paVerifiesNativeLow (base : Semisentence ℒₒᵣ 2) :
    PA ⊢ verifiesNativeLow base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simpa [verifiesNativeLow,models_iff,lowProofGraph_spec,lowTargetGraph_spec,(Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=PA)).iff]
    using nativeLowProof_code (V:=M) base

end
end PropSnd.NumeralRule.NativeLow
