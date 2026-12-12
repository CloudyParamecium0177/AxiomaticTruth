import TruthLib.EAParsedIntervals

/-! Exact free occurrences at a parsed token subtree. Repeated binder names
are handled by containment, not by renaming. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def BindsAt (s i x : V) : Prop :=
  (tag s i = 9 ∨ tag s i = 10) ∧ name s i = x

def Uncaptured (s i j x : V) : Prop :=
  ∀ k ≤ i, InTree s i k → InTree s k j → ¬ BindsAt s k x

def FreeOcc (s i j x : V) : Prop :=
  InTree s i j ∧ tag s j = 1 ∧ name s j = x ∧ Uncaptured s i j x

def FreeSlot (s i x : V) : Prop := ∃ j ≤ i, FreeOcc s i j x

theorem inTree_trans_of_accepted {s i k j : V} (h : sort s i ≠ 0)
    (hk : InTree s i k) (hj : InTree s k j) : InTree s i j := by
  exact ⟨hj.1.trans hk.1, (parsed_nested s i h k hk.1 hk.2).2.trans hj.2⟩

theorem freeOcc_leaf {s i j x : V} (ha : arity s i = 0) :
    FreeOcc s i j x ↔ j = i ∧ tag s i = 1 ∧ name s i = x := by
  have he : endpoint s i = i+1 := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 ha
  have same : ∀ k, InTree s i k → k = i := by
    intro k hk
    exact le_antisymm hk.1 (le_of_add_le_add_right (he ▸ hk.2))
  constructor
  · intro h
    have hj := same j h.1
    exact ⟨hj,hj ▸ h.2.1,hj ▸ h.2.2.1⟩
  · rintro ⟨rfl,ht,hn⟩
    refine ⟨⟨le_rfl,endpoint_le _ _⟩,ht,hn,?_⟩
    intro k _ hk _
    rw [same k hk]
    simp [BindsAt,ht]

theorem freeOcc_unary {s i j x : V} (hi : 0 < i) (ha : arity s i = 1)
    (ht : tag s i ≠ 1) :
    FreeOcc s i j x ↔ FreeOcc s (left s i) j x ∧ ¬ BindsAt s i x := by
  constructor
  · intro h
    have hchild : InTree s (left s i) j := by
      rcases (inTree_unary hi ha).mp h.1 with rfl | hc
      · exact (ht h.2.1).elim
      · exact hc
    refine ⟨⟨hchild,h.2.1,h.2.2.1,?_⟩,
      h.2.2.2 i le_rfl ⟨le_rfl,endpoint_le _ _⟩ h.1⟩
    intro k hk hkc hkJ
    exact h.2.2.2 k (hk.trans (left_lt hi).le) ((inTree_unary hi ha).mpr (.inr hkc)) hkJ
  · rintro ⟨hc,hown⟩
    refine ⟨(inTree_unary hi ha).mpr (.inr hc.1),hc.2.1,hc.2.2.1,?_⟩
    intro k _ hk hj
    rcases (inTree_unary hi ha).mp hk with rfl | hk'
    · exact hown
    · exact hc.2.2.2 k hk'.1 hk' hj

theorem freeOcc_binary {s i j x : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) (ht : tag s i ≠ 1) (hb : ¬ BindsAt s i x)
    (hl : sort s (left s i) ≠ 0) (hr : sort s (right s i) ≠ 0) :
    FreeOcc s i j x ↔ FreeOcc s (left s i) j x ∨ FreeOcc s (right s i) j x := by
  constructor
  · intro h
    rcases (inTree_binary hi ha hu).mp h.1 with rfl | hL | hR
    · exact (ht h.2.1).elim
    · left
      refine ⟨hL,h.2.1,h.2.2.1,?_⟩
      intro k hk hk' hj
      exact h.2.2.2 k (hk.trans (left_lt hi).le) ((inTree_binary hi ha hu).mpr (.inr (.inl hk'))) hj
    · right
      refine ⟨hR,h.2.1,h.2.2.1,?_⟩
      intro k hk hk' hj
      exact h.2.2.2 k (hk.trans (right_lt hi hu).le) ((inTree_binary hi ha hu).mpr (.inr (.inr hk'))) hj
  · rintro (hL | hR)
    · refine ⟨(inTree_binary hi ha hu).mpr (.inr (.inl hL.1)),hL.2.1,hL.2.2.1,?_⟩
      intro k _ hk hj
      rcases (inTree_binary hi ha hu).mp hk with rfl | hkL | hkR
      · exact hb
      · exact hL.2.2.2 k hkL.1 hkL hj
      · exact (inTree_binary_disjoint hu hL.1 (inTree_trans_of_accepted hr hkR hj)).elim
    · refine ⟨(inTree_binary hi ha hu).mpr (.inr (.inr hR.1)),hR.2.1,hR.2.2.1,?_⟩
      intro k _ hk hj
      rcases (inTree_binary hi ha hu).mp hk with rfl | hkL | hkR
      · exact hb
      · exact (inTree_binary_disjoint hu (inTree_trans_of_accepted hl hkL hj) hR.1).elim
      · exact hR.2.2.2 k hkR.1 hkR hj

/-- Literal removal of the bound variable from the canonical free-slot domain. -/
theorem freeSlot_binder {s i x : V} (hi : 0 < i) (ha : arity s i = 1)
    (ht : tag s i = 9 ∨ tag s i = 10) :
    FreeSlot s i x ↔ FreeSlot s (left s i) x ∧ name s i ≠ x := by
  have ht1 : tag s i ≠ 1 := by rcases ht with h | h <;> simp [h]
  constructor
  · rintro ⟨j,_,hj⟩
    have h := (freeOcc_unary hi ha ht1).mp hj
    exact ⟨⟨j,h.1.1.1,h.1⟩,fun he => h.2 ⟨ht,he⟩⟩
  · rintro ⟨⟨j,hj,hc⟩,hn⟩
    exact ⟨j,hj.trans (left_lt hi).le,(freeOcc_unary hi ha ht1).mpr
      ⟨hc,fun h => hn h.2⟩⟩

theorem inTree_comp {k : ℕ} {ss ii jj : (Fin k → V) → V}
    (hs : LocallyDelta0Function ss) (hi : LocallyDelta0Function ii) (hj : LocallyDelta0Function jj) :
    LocallyDelta0 fun v => InTree (ss v) (ii v) (jj v) :=
  (LocallyDelta0.le hj hi).and
    (LocallyDelta0.le (endpoint_locallyDelta0.comp₂ hs hi) (LocallyDelta0Function.add_one hj))

theorem bindsAt_comp {k : ℕ} {ss ii xx : (Fin k → V) → V}
    (hs : LocallyDelta0Function ss) (hi : LocallyDelta0Function ii) (hx : LocallyDelta0Function xx) :
    LocallyDelta0 fun v => BindsAt (ss v) (ii v) (xx v) := by
  have ht := tag_locallyDelta0.comp₂ hs hi
  have hn := name_locallyDelta0.comp₂ hs hi
  exact ((LocallyDelta0.eq ht (.const 9)).or (LocallyDelta0.eq ht (.const 10))).and
    (LocallyDelta0.eq hn hx)

theorem freeOcc_comp {k : ℕ} {ss ii jj xx : (Fin k → V) → V}
    (hs : LocallyDelta0Function ss) (hi : LocallyDelta0Function ii)
    (hj : LocallyDelta0Function jj) (hx : LocallyDelta0Function xx) :
    LocallyDelta0 fun v => FreeOcc (ss v) (ii v) (jj v) (xx v) := by
  have hs' := hs.retraction Fin.succ
  have hi' := hi.retraction Fin.succ
  have hj' := hj.retraction Fin.succ
  have hx' := hx.retraction Fin.succ
  let h0 := LocallyDelta0Function.var (V := V) (0 : Fin (k+1))
  have hn := (LocallyDelta0.ball_le_function hi
    ((inTree_comp hs' hi' h0).imp ((inTree_comp hs' h0 hj').imp (bindsAt_comp hs' h0 hx').not)))
  exact (inTree_comp hs hi hj).and ((LocallyDelta0.eq (tag_locallyDelta0.comp₂ hs hj) (.const 1)).and
    ((LocallyDelta0.eq (name_locallyDelta0.comp₂ hs hj) hx).and hn))

theorem freeSlot_comp {k : ℕ} {ss ii xx : (Fin k → V) → V}
    (hs : LocallyDelta0Function ss) (hi : LocallyDelta0Function ii) (hx : LocallyDelta0Function xx) :
    LocallyDelta0 fun v => FreeSlot (ss v) (ii v) (xx v) :=
  LocallyDelta0.bexs_le_function hi
    (freeOcc_comp (hs.retraction Fin.succ) (hi.retraction Fin.succ) (.var 0) (hx.retraction Fin.succ))

end TruthLib.EATypedPrefix
