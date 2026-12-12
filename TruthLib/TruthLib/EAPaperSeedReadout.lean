import TruthLib.EAPaperSeedClosing
import TruthLib.EAPaperTruthRead
import TruthLib.EAPaperTransferRoot
import TruthLib.EATruth.NumeralGraph

/-! The graph-reading predicate used in the public formula agrees with
the numerical profile computed by the source truth axioms. -/
namespace TruthLib.EAPaperSeedReadout
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.EA
open EAPaperTruthRead EAPaperRawCT EAPaperSeedClosing
open EAFixedGraphWords EAPaperLeafChildGraph EAPaperFixedCompilerGraph
open EAPaperReverseEndpoint EAPaperDefinitionFormulas
open EASatisfactionTransfer EAPaperTransferNodes EAPaperTransferRoot
open EAPaperInstanceGraph EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def targetProfile (closed target : Bool) (T : V → Prop) (s : V) : Prop :=
  ∃ i, ∃ hs : ClosedRoot s i, H (Fword target) (read T) (seed closed) (RootNode s i hs) s

def profileTruth (closed : Bool) (T : V → Prop) (s : V) : Prop :=
  targetProfile closed false T s

theorem Fword_oneFree (closed : Bool) (p : FormulaNode V) :
    OneFree 0 (Fword closed p).1 :=
  ⟨(Fword closed p).2, fun _ hx => (F_free_exact closedEqualityGraph negChildGraph
    binaryLeftGraph binaryRightGraph (EAPaperTransferFixedGraphs.J closed) p.2).1 hx⟩

/-- F follows the target convention; its argument at the source is
always the literal numeral of s, allowed under either convention. -/
theorem rebaseGraph_eq_profile (T : V → Prop) (closed target : Bool)
    (Jex : ∀ {p : V}, OneFree 0 p → ∀ a z,
      (V ⊧/![ex 0 p,a,z] Jnum) ↔ z = replaceName 0 p (numeralWord a)) (s : V) :
    rebaseGraphRead target T s ↔ targetProfile closed target T s := by
  constructor
  · rintro ⟨f,z,hf,_,hj,hT⟩
    obtain ⟨t,n,i,ht,hn,hi,hs,he,hc,hcode⟩ := (compilerGraph_spec closedEqualityGraph negChildGraph
      binaryLeftGraph binaryRightGraph (EAPaperTransferFixedGraphs.J target) ![f,s]).1 hf
    dsimp at ht hcode
    subst t
    have root : ClosedRoot s i := ⟨hi.trans hn,hs,he,hc⟩
    let p := RootNode s i root
    have eqF : f = (Fword target p).1 := hcode
    subst f
    have hz := (Jex (Fword_oneFree target p) s z).1 hj
    subst z
    refine ⟨i,root,?_⟩
    change T (close (Fword target p).1 (seed closed s).1)
    rw [seed_close closed (Fword_oneFree target p)]
    exact hT
  · rintro ⟨i,hi,h⟩
    let p := RootNode s i hi
    let f := (Fword target p).1
    let z := replaceName 0 f (numeralWord s)
    have hfree := Fword_oneFree target p
    have hf : (V ⊧/![f,s] (paperCompile target)) :=
      (compilerGraph_spec closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (EAPaperTransferFixedGraphs.J target) ![f,s]).2
        ⟨_,_,i,rfl,rfl,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,rfl⟩
    have hp : 0 < f :=
      EAFormulaTemplates.F_pos _ _ _ _
    have hJ : V ⊧/![ex 0 f,s,z] Jnum := (Jex hfree s z).2 rfl
    have hT : T z := by
      change T (close f (seed closed s).1) at h
      rwa [seed_close closed hfree] at h
    exact ⟨f,z,hf,hp,hJ,hT⟩

theorem graph_eq_profile (T : V → Prop) (closed : Bool)
    (Jex : ∀ {p : V}, OneFree 0 p → ∀ a z,
      (V ⊧/![ex 0 p,a,z] Jnum) ↔ z = replaceName 0 p (numeralWord a)) (s : V) :
    numeralTruthGraphRead T s ↔ profileTruth closed T s :=
  rebaseGraph_eq_profile T closed false Jex s

end TruthLib.EAPaperSeedReadout
