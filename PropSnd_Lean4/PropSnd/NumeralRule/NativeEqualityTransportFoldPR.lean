import PropSnd.NumeralRule.NativeEqualityTransportQuantPR

/-! Internal course-of-values proof fold. The coordinate maps must present
the two literal instances and their shifted eigenvariable contexts. The leaf
program must validate the actual atomic derivations; no assertion that an
arbitrary proposed coordinate map or leaf compiler meets these contracts. -/
namespace PropSnd.NumeralRule.NativeEqualityTransportFoldPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NativeEqualityTransportBoolPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
def transportContext (h a b : V) : V := insert h (insert (neg ℒₒᵣ a) ({b}:V))
def atNode (p : Program) (a d X : V) : V := p.eval ⟪a,d,X⟫

private def row (L R H F : Program) : Program :=
  let a := Program.fst Program.par
  let prev := Program.fst (Program.snd Program.par)
  let ctx := Program.snd (Program.snd Program.par)
  let d := Program.k
  let hd := .call H (.pair d ctx)
  let leftAt := fun t => Program.call L (.pair t (.pair d ctx))
  let rightAt := fun t => Program.call R (.pair t (.pair d ctx))
  let look := fun t dep => Program.entry (.entry prev t) dep
  let v := .minus a .one
  let tag := .fst v
  let data := .snd v
  let x := .fst data
  let y := .snd data
  let bool := fun rule => Program.call rule (.pair hd (.pair (leftAt x) (.pair (leftAt y)
    (.pair (rightAt x) (.pair (rightAt y) (.pair (look x d) (look y d)))))))
  let quant := fun rule =>
    let matrix := fun c => Program.snd (.minus c .one)
    .call rule (.pair hd (.pair (matrix (leftAt a)) (.pair (matrix (rightAt a)) (look data (.plus d .one)))))
  .condEq tag (.constant 4) (bool andTransportP) (.condEq tag (.constant 5) (bool orTransportP)
    (.condEq tag (.constant 6) (quant allTransportP) (.condEq tag (.constant 7) (quant exTransportP)
      (.call F (.pair a (.pair d ctx))))))

private def outer (L R H F : Program) : Program :=
  Program.table (row L R H F) (.plus (.fst Program.par) .one) (.pair Program.k (.pair Program.acc (.snd Program.par)))

/-- Input is (bound, reference formula, depth, parameter). Returns the actual
native proof code at that cell. Bound is only a table-size parameter. -/
def transportFoldP (L R H F : Program) : Program :=
  let a := Program.fst (.snd .arg)
  let d := Program.fst (.snd (.snd .arg))
  let X := Program.snd (.snd (.snd .arg))
  .entry (byCode (outer L R H F) a (.pair (.fst .arg) X)) d

theorem transportFoldP_primrec (L R H F : Program) :
    Primrec (Native.run (transportFoldP L R H F)) := Native.run_primrec _

private def out (L R H F : Program) (B a d X : V) : V :=
  (transportFoldP L R H F).eval ⟪B,a,d,X⟫

set_option maxHeartbeats 1500000 in
private theorem out_exact (L R H F : Program) (B a d X : V) (hd : d ≤ B) :
    out L R H F B a d X = (row L R H F).eval ⟪d,⟪0,⟪a,tab (outer L R H F) a ⟪B,X⟫,X⟫⟫⟫ := by
  unfold out transportFoldP
  rw [Program.eval_entry,eval_below]
  simp only [Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_pair,pi₁_pair,pi₂_pair]
  conv_lhs =>
    simp only [outer,Program.table,Program.loop,Program.eval_call,Program.eval_pair,
      Program.eval_plus,Program.eval_one,Program.k,Program.acc,Program.par,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,pi₁_pair,pi₂_pair]
  change nth (tab (row L R H F) (B+1) ⟪a,tab (outer L R H F) a ⟪B,X⟫,X⟫) d = _
  rw [tab_entry _ _ _ _ (lt_succ_iff_le.mpr hd)]
  simp [row,Program.k,Program.par]

private theorem prev_exact (L R H F : Program) (B a b d X : V) (hb : b < a) :
    nth (nth (tab (outer L R H F) a ⟪B,X⟫) b) d = out L R H F B b d X := by
  unfold out transportFoldP
  rw [Program.eval_entry,eval_below,tab_entry _ _ _ _ hb]
  simp

/-- Exact local coordinate laws for replacing into an internally coded
template. The atom clause requires an actual PA derivation emitted by F,
not satisfaction of an arithmetic predicate or semantic consequence. -/
structure Coordinates (L R H F : Program) (B X : V) : Prop where
  legalL : ∀ a d : V, IsSemiformula ℒₒᵣ (d+1) a → IsFormula ℒₒᵣ (atNode L a d X)
  legalR : ∀ a d : V, IsSemiformula ℒₒᵣ (d+1) a → IsFormula ℒₒᵣ (atNode R a d X)
  legalH : ∀ d : V, IsFormula ℒₒᵣ (H.eval ⟪d,X⟫)
  shiftH : ∀ d : V, H.eval ⟪(d+1),X⟫ = shift ℒₒᵣ (H.eval ⟪d,X⟫)
  andL : ∀ a b d : V, IsSemiformula ℒₒᵣ (d+1) a → IsSemiformula ℒₒᵣ (d+1) b →
    atNode L (a ^⋏ b) d X = atNode L a d X ^⋏ atNode L b d X
  andR : ∀ a b d : V, IsSemiformula ℒₒᵣ (d+1) a → IsSemiformula ℒₒᵣ (d+1) b →
    atNode R (a ^⋏ b) d X = atNode R a d X ^⋏ atNode R b d X
  orL : ∀ a b d : V, IsSemiformula ℒₒᵣ (d+1) a → IsSemiformula ℒₒᵣ (d+1) b →
    atNode L (a ^⋎ b) d X = atNode L a d X ^⋎ atNode L b d X
  orR : ∀ a b d : V, IsSemiformula ℒₒᵣ (d+1) a → IsSemiformula ℒₒᵣ (d+1) b →
    atNode R (a ^⋎ b) d X = atNode R a d X ^⋎ atNode R b d X
  all : ∀ a d : V, IsSemiformula ℒₒᵣ ((d+1)+1) a → ∃ l r, IsSemiformula ℒₒᵣ 1 l ∧ IsSemiformula ℒₒᵣ 1 r ∧
    atNode L (^∀ a) d X = ^∀ l ∧ atNode R (^∀ a) d X = ^∀ r ∧
    atNode L a (d+1) X = free ℒₒᵣ l ∧ atNode R a (d+1) X = free ℒₒᵣ r
  ex : ∀ a d : V, IsSemiformula ℒₒᵣ ((d+1)+1) a → ∃ l r, IsSemiformula ℒₒᵣ 1 l ∧ IsSemiformula ℒₒᵣ 1 r ∧
    atNode L (^∃ a) d X = ^∃ l ∧ atNode R (^∃ a) d X = ^∃ r ∧
    atNode L a (d+1) X = free ℒₒᵣ l ∧ atNode R a (d+1) X = free ℒₒᵣ r
  leaf : ∀ a d : V, a+d ≤ B → IsSemiformula ℒₒᵣ (d+1) a → π₁ (a-1) < 4 →
    PA.DerivationOf (atNode F a d X) (transportContext (H.eval ⟪d,X⟫) (atNode L a d X) (atNode R a d X))

private theorem out_leaf (L R H F : Program) {B a d X : V} (hd : d ≤ B)
    (ha : π₁ (a-1) < 4) : out L R H F B a d X = atNode F a d X := by
  rw [out_exact _ _ _ _ _ _ _ _ hd]
  unfold row
  have h4 : π₁ (a-1) ≠ 4 := ne_of_lt ha
  have h5 : π₁ (a-1) ≠ 5 := ne_of_lt (ha.trans (by exact_mod_cast (by decide : (4:Nat) < 5)))
  have h6 : π₁ (a-1) ≠ 6 := ne_of_lt (ha.trans (by exact_mod_cast (by decide : (4:Nat) < 6)))
  have h7 : π₁ (a-1) ≠ 7 := ne_of_lt (ha.trans (by exact_mod_cast (by decide : (4:Nat) < 7)))
  simp [Program.par,Program.k,atNode,h4,h5,h6,h7]

private theorem out_and (L R H F : Program) {B p q d X : V} (hd : d ≤ B) :
    out L R H F B (p ^⋏ q) d X =
      andTransportP.eval ⟪H.eval ⟪d,X⟫,atNode L p d X,atNode L q d X,atNode R p d X,atNode R q d X,
        out L R H F B p d X,out L R H F B q d X⟫ := by
  rw [out_exact _ _ _ _ _ _ _ _ hd]
  have hp : p < p ^⋏ q := by simp
  have hq : q < p ^⋏ q := by simp
  simp [row,Program.k,Program.par,atNode,qqAnd,←prev_exact L R H F B (p ^⋏ q) p d X hp,
    ←prev_exact L R H F B (p ^⋏ q) q d X hq]

private theorem out_or (L R H F : Program) {B p q d X : V} (hd : d ≤ B) :
    out L R H F B (p ^⋎ q) d X =
      orTransportP.eval ⟪H.eval ⟪d,X⟫,atNode L p d X,atNode L q d X,atNode R p d X,atNode R q d X,
        out L R H F B p d X,out L R H F B q d X⟫ := by
  rw [out_exact _ _ _ _ _ _ _ _ hd]
  have hp : p < p ^⋎ q := by simp
  have hq : q < p ^⋎ q := by simp
  simp [row,Program.k,Program.par,atNode,qqOr,←prev_exact L R H F B (p ^⋎ q) p d X hp,
    ←prev_exact L R H F B (p ^⋎ q) q d X hq]

private theorem out_all (L R H F : Program) {B p d l r X : V} (hd : d ≤ B)
    (hl : atNode L (^∀ p) d X = ^∀ l) (hr : atNode R (^∀ p) d X = ^∀ r) :
    out L R H F B (^∀ p) d X =
      allTransportP.eval ⟪H.eval ⟪d,X⟫,l,r,out L R H F B p (d+1) X⟫ := by
  rw [out_exact _ _ _ _ _ _ _ _ hd]
  have hp : p < (^∀ p : V) := by simp
  simp only [atNode,qqAll] at hl hr
  simp [row,Program.k,Program.par,qqAll,hl,hr,
    ←prev_exact L R H F B (^∀ p) p (d+1) X hp]

private theorem out_ex (L R H F : Program) {B p d l r X : V} (hd : d ≤ B)
    (hl : atNode L (^∃ p) d X = ^∃ l) (hr : atNode R (^∃ p) d X = ^∃ r) :
    out L R H F B (^∃ p) d X =
      exTransportP.eval ⟪H.eval ⟪d,X⟫,l,r,out L R H F B p (d+1) X⟫ := by
  rw [out_exact _ _ _ _ _ _ _ _ hd]
  have hp : p < (^∃ p : V) := by simp
  simp only [atNode,qqEx] at hl hr
  simp [row,Program.k,Program.par,qqEx,hl,hr,
    ←prev_exact L R H F B (^∃ p) p (d+1) X hp]

set_option maxHeartbeats 1600000 in
theorem transportFoldP_checked {L R H F : Program} {B X : V} (c : Coordinates L R H F B X)
    (a d : V) (ha : IsSemiformula ℒₒᵣ (d+1) a) (hd : a+d ≤ B) :
    PA.DerivationOf ((transportFoldP L R H F).eval ⟪B,a,d,X⟫)
      (transportContext (H.eval ⟪d,X⟫) (atNode L a d X) (atNode R a d X)) := by
  have stepLeaf (p j : V) (hp : IsSemiformula ℒₒᵣ (j+1) p) (ht : π₁ (p-1) < 4)
      (hj : p+j ≤ B) :
      PA.DerivationOf (out L R H F B p j X)
        (transportContext (H.eval ⟪j,X⟫) (atNode L p j X) (atNode R p j X)) := by
    rw [out_leaf _ _ _ _ ((show j ≤ p+j by simp).trans hj) ht]
    exact c.leaf p j hj hp ht
  suffices G : ∀ (n p j : V), p < n → IsSemiformula ℒₒᵣ (j+1) p → p+j ≤ B →
      PA.DerivationOf (out L R H F B p j X)
        (transportContext (H.eval ⟪j,X⟫) (atNode L p j X) (atNode R p j X)) by
    exact G (a+1) a d (lt_add_one a) ha hd
  intro n
  induction n using paInd
  · letI : Language.DefinableFunction₄ ℒₒᵣ (out L R H F : V → V → V → V → V) := by unfold out; arith_def
    letI : Language.DefinableFunction₃ ℒₒᵣ (atNode L : V → V → V → V) := by unfold atNode; arith_def
    letI : Language.DefinableFunction₃ ℒₒᵣ (atNode R : V → V → V → V) := by unfold atNode; arith_def
    letI : Language.DefinableFunction₃ ℒₒᵣ (transportContext : V → V → V → V) := by
      letI : Language.DefinableFunction₁ ℒₒᵣ (neg ℒₒᵣ : V → V) := fromSigma
      unfold transportContext
      arith_def
    arith_def
  case z =>
    intro p j h
    exact (not_lt_of_ge (zero_le p) h).elim
  case step n ih =>
    intro a j hpa ha hBd
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hpa) with h | rfl
    · exact ih a j h ha hBd
    have hD : j ≤ B := (show j ≤ a+j by simp).trans hBd
    rcases ha.isUFormula.case with (⟨k,r,t,hr,ht,rfl⟩ | ⟨k,r,t,hr,ht,rfl⟩ |
        ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · apply stepLeaf _ _ ha _ hBd
      simp [qqRel]
    · apply stepLeaf _ _ ha _ hBd
      simp [qqNRel]
    · apply stepLeaf _ _ ha _ hBd
      simpa [qqVerum] using (show (2:V)<4 by exact_mod_cast (by decide : (2:Nat)<4))
    · apply stepLeaf _ _ ha _ hBd
      simpa [qqFalsum] using (show (3:V)<4 by exact_mod_cast (by decide : (3:Nat)<4))
    · have hh := (IsSemiformula.and (L:=ℒₒᵣ)).mp ha
      have hp' : p < p ^⋏ q := by simp
      have hq' : q < p ^⋏ q := by simp
      rw [out_and _ _ _ _ hD,c.andL p q j hh.1 hh.2,c.andR p q j hh.1 hh.2]
      exact andTransportP_checked (c.legalH j) (c.legalL p j hh.1) (c.legalL q j hh.2)
        (c.legalR p j hh.1) (c.legalR q j hh.2)
        (ih p j hp' hh.1 ((add_le_add_right hp'.le j).trans hBd))
        (ih q j hq' hh.2 ((add_le_add_right hq'.le j).trans hBd))
    · have hh := (IsSemiformula.or (L:=ℒₒᵣ)).mp ha
      have hp' : p < p ^⋎ q := by simp
      have hq' : q < p ^⋎ q := by simp
      rw [out_or _ _ _ _ hD,c.orL p q j hh.1 hh.2,c.orR p q j hh.1 hh.2]
      exact orTransportP_checked (c.legalH j) (c.legalL p j hh.1) (c.legalL q j hh.2)
        (c.legalR p j hh.1) (c.legalR q j hh.2)
        (ih p j hp' hh.1 ((add_le_add_right hp'.le j).trans hBd))
        (ih q j hq' hh.2 ((add_le_add_right hq'.le j).trans hBd))
    · have hh := (IsSemiformula.all (L:=ℒₒᵣ)).mp ha
      have hp' : p < (^∀ p : V) := by simp
      obtain ⟨l,r,hl,hr,eL,eR,efL,efR⟩ := c.all p j hh
      rw [out_all _ _ _ _ hD eL eR,eL,eR]
      have hb : p+(j+1) ≤ B := by
        rw [←add_assoc,add_right_comm p j 1]
        exact (add_le_add_right (lt_iff_succ_le.mp hp') j).trans hBd
      have ih' := ih p (j+1) hp' hh hb
      rw [c.shiftH j,efL,efR] at ih'
      exact allTransportP_checked (c.legalH j) hl hr ih'
    · have hh := (IsSemiformula.ex (L:=ℒₒᵣ)).mp ha
      have hp' : p < (^∃ p : V) := by simp
      obtain ⟨l,r,hl,hr,eL,eR,efL,efR⟩ := c.ex p j hh
      rw [out_ex _ _ _ _ hD eL eR,eL,eR]
      have hb : p+(j+1) ≤ B := by
        rw [←add_assoc,add_right_comm p j 1]
        exact (add_le_add_right (lt_iff_succ_le.mp hp') j).trans hBd
      have ih' := ih p (j+1) hp' hh hb
      rw [c.shiftH j,efL,efR] at ih'
      exact exTransportP_checked (c.legalH j) hl hr ih'

end
end PropSnd.NumeralRule.NativeEqualityTransportFoldPR
