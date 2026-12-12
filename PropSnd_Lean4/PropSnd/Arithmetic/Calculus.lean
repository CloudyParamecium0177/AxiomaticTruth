import PropSnd.Arithmetic.Code
import PropSnd.Arithmetic.LK

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Sequent

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

macro "useRule" i:num " at " t:term : tactic =>
  `(tactic| simpa [lkRules, Program.neg, Program.conj, Program.tag, Code.neg, Code.and]
      using (rule (L := _) lkRules[$i] (List.getElem_mem ..) $t))

private theorem Line.id (L : V → Prop) (a : V) :
    Healthy L ⟪(insert a (0 : V)),(insert a (0 : V))⟫ →
    Derives L ⟪(insert a (0 : V)),(insert a (0 : V))⟫ := by
  useRule 0 at ⟪(0:V),⟪(0:V),⟪a,(0:V)⟫⟫⟫

private theorem Line.wkL (L : V → Prop) (l r a : V) :
    Healthy L ⟪(insert a l),r⟫ →
    Derives L ⟪l,r⟫ →
    Derives L ⟪(insert a l),r⟫ := by
  useRule 1 at ⟪l,⟪r,⟪a,(0:V)⟫⟫⟫

private theorem Line.wkR (L : V → Prop) (l r a : V) :
    Healthy L ⟪l,(insert a r)⟫ →
    Derives L ⟪l,r⟫ →
    Derives L ⟪l,(insert a r)⟫ := by
  useRule 2 at ⟪l,⟪r,⟪a,(0:V)⟫⟫⟫

private theorem Line.notL (L : V → Prop) (l r a : V) :
    Healthy L ⟪(insert (Code.neg a) l),r⟫ →
    Derives L ⟪l,(insert a r)⟫ →
    Derives L ⟪(insert (Code.neg a) l),r⟫ := by
  useRule 3 at ⟪l,⟪r,⟪a,(0:V)⟫⟫⟫

private theorem Line.notR (L : V → Prop) (l r a : V) :
    Healthy L ⟪l,(insert (Code.neg a) r)⟫ →
    Derives L ⟪(insert a l),r⟫ →
    Derives L ⟪l,(insert (Code.neg a) r)⟫ := by
  useRule 4 at ⟪l,⟪r,⟪a,(0:V)⟫⟫⟫

private theorem Line.andL (L : V → Prop) (l r a b : V) :
    Healthy L ⟪(insert (Code.and a b) l),r⟫ →
    Derives L ⟪(insert a (insert b l)),r⟫ →
    Derives L ⟪(insert (Code.and a b) l),r⟫ := by
  useRule 5 at ⟪l,⟪r,⟪a,b⟫⟫⟫

private theorem Line.andR (L : V → Prop) (l r a b : V) :
    Healthy L ⟪l,(insert (Code.and a b) r)⟫ →
    Derives L ⟪l,(insert a r)⟫ →
    Derives L ⟪l,(insert b r)⟫ →
    Derives L ⟪l,(insert (Code.and a b) r)⟫ := by
  intro healthy h₁ h₂
  have h := rule (L := L) lkRules[6] (List.getElem_mem ..) ⟪l,⟪r,⟪a,b⟫⟫⟫
  simp [lkRules, Program.neg, Program.conj, Program.tag] at h
  exact h healthy h₁ h₂

private theorem Line.cut (L : V → Prop) (l r a : V) :
    Healthy L ⟪l,r⟫ →
    Derives L ⟪(insert a l),r⟫ →
    Derives L ⟪l,(insert a r)⟫ →
    Derives L ⟪l,r⟫ := by
  intro healthy h₁ h₂
  have h := rule (L := L) lkRules[7] (List.getElem_mem ..) ⟪l,⟪r,⟪a,(0:V)⟫⟫⟫
  simp [lkRules, Program.neg, Program.conj, Program.tag] at h
  exact h healthy h₁ h₂

namespace Context
variable {L : V → Prop}

noncomputable def left : List (Sign (Subtype L)) → V
  | [] => 0
  | .pos a :: g => insert a.val (left g)
  | .neg _ :: g => left g

noncomputable def right : List (Sign (Subtype L)) → V
  | [] => 0
  | .neg a :: g => insert a.val (right g)
  | .pos _ :: g => right g

noncomputable def code (g : List (Sign (Subtype L))) := ⟪left g, right g⟫

theorem mem_sides (x : V) (g : List (Sign (Subtype L))) :
    (x ∈ left g ↔ ∃ h : L x, Sign.pos ⟨x,h⟩ ∈ g) ∧
    (x ∈ right g ↔ ∃ h : L x, Sign.neg ⟨x,h⟩ ∈ g) := by
  induction g with
  | nil => simp [left, right, ←emptyset_def]
  | cons a g ih =>
    cases a with
    | pos a =>
      simp [left, right, ih.1, ih.2, Subtype.ext_iff]
      by_cases e : x = a.val
      · subst x; simp [a.property]
      · simp [e]
    | neg a =>
      simp [left, right, ih.1, ih.2, Subtype.ext_iff]
      by_cases e : x = a.val
      · subst x; simp [a.property]
      · simp [e]

theorem healthy (g : List (Sign (Subtype L))) : Healthy L (code g) := by
  intro x h
  simp only [code, pi₁_pair, pi₂_pair] at h
  rcases h with h | h
  · exact ((mem_sides x g).1.mp h).choose
  · exact ((mem_sides x g).2.mp h).choose

theorem extend (g h : List (Sign (Subtype L))) (d : Derives L (code g)) :
    Derives L (code (h ++ g)) := by
  induction h with
  | nil => exact d
  | cons a h ih =>
    cases a with
    | pos a => exact Line.wkL L _ _ _ (healthy (.pos a :: (h++g))) ih
    | neg a => exact Line.wkR L _ _ _ (healthy (.neg a :: (h++g))) ih

theorem weaken {g h : List (Sign (Subtype L))} (sub : ∀ x ∈ g, x ∈ h)
    (d : Derives L (code g)) : Derives L (code h) := by
  have e : code (h++g) = code h := by
    have sides (x : Sign (Subtype L)) : x ∈ h++g ↔ x ∈ h :=
      ⟨fun hx => (List.mem_append.mp hx).elim id (sub x), fun hx => List.mem_append_left _ hx⟩
    unfold code
    congr 1 <;> apply mem_ext <;> intro x
    · simp only [(mem_sides x _).1, sides]
    · simp only [(mem_sides x _).2, sides]
  exact e ▸ extend g h d

end Context

/-- Interpretation of finite schemata by actual internal proof vectors.
No hypothesis about provability occurs in this constructor. -/
noncomputable def calculus (L : V → Prop)
    (hn : ∀ x, L x → L (Code.neg x))
    (ha : ∀ x y, L x → L y → L (Code.and x y)) : Calculus (Subtype L) where
  not x := ⟨Code.neg x, hn _ x.property⟩
  and x y := ⟨Code.and x y, ha _ _ x.property y.property⟩
  refutes g := Derives L (Context.code g)
  ax := by
    intro g p ht hf
    apply Context.weaken (g := [.pos p, .neg p])
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact Line.id L p.val (Context.healthy [.pos p,.neg p])
  weaken := Context.weaken
  cut := by
    intro g p d e
    exact Line.cut L _ _ p.val (Context.healthy g) d e
  notL := by
    intro g p d
    exact Line.notL L _ _ p.val (Context.healthy (.pos ⟨_,hn _ p.property⟩ :: g)) d
  notR := by
    intro g p d
    exact Line.notR L _ _ p.val (Context.healthy (.neg ⟨_,hn _ p.property⟩ :: g)) d
  andL := by
    intro g p q d
    exact Line.andL L _ _ p.val q.val (Context.healthy (.pos ⟨_,ha _ _ p.property q.property⟩ :: g)) d
  andR := by
    intro g p q d e
    exact Line.andR L _ _ p.val q.val (Context.healthy (.neg ⟨_,ha _ _ p.property q.property⟩ :: g)) d e

end PropSnd.Arithmetic
