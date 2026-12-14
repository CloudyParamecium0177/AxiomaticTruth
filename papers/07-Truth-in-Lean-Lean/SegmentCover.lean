import Std

/-!
A supplement to Axiomatic Truth in Lean. The index type is the external
natural numbers. S n describes a subset of the union. E x d means that the
element x is coded by d. R x b describes the segment with parameter b.
-/

namespace SegmentCover

universe u
variable {X : Type u}

/-- Only the displayed finite-set and reflection properties are used. -/
structure System (X : Type u) where
  R : X → X → Prop
  E : X → X → Prop
  S : Nat → X → Prop
  mono : ∀ {m n x}, m ≤ n → S m x → S n x
  exhaust : ∀ x, ∃ n, S n x
  empty : ∀ n, ∃ d, S n d ∧ ∀ x, ¬ E x d
  adjoin : ∀ {n d a}, S n d → S n a →
    ∃ e, S n e ∧ ∀ x, E x e ↔ x = a ∨ E x d
  reflect : ∀ {n b d e}, S n b → S n d → S n e →
    (∀ x, S n x → R x b → (E x d ↔ E x e)) →
    ∀ x, R x b → (E x d ↔ E x e)

namespace System
variable (C : System X)

def Covered : Prop := ∀ b, ∃ n, ∀ x, C.R x b → C.S n x

def StageCoded (P : X → Prop) : Prop :=
  ∀ n b, C.S n b → ∃ d, C.S n d ∧ ∀ x, C.S n x → C.R x b → (C.E x d ↔ P x)

def Coded (P : X → Prop) : Prop :=
  ∀ b, ∃ d, ∀ x, C.R x b → (C.E x d ↔ P x)

def Stable (P : X → Prop) : Prop :=
  ∀ b, ∃ n d, C.S n b ∧ C.S n d ∧
    ∀ k, n ≤ k → ∀ x, C.S k x → C.R x b → (C.E x d ↔ P x)

theorem coded_iff_stable (P : X → Prop) : C.Coded P ↔ C.Stable P := by
  constructor
  · intro h b
    obtain ⟨d,hd⟩ := h b
    obtain ⟨m,hm⟩ := C.exhaust b
    obtain ⟨n,hn⟩ := C.exhaust d
    exact ⟨max m n,d,C.mono (Nat.le_max_left _ _) hm,
      C.mono (Nat.le_max_right _ _) hn,fun _ _ x _ => hd x⟩
  · intro h b
    obtain ⟨n,d,_,_,hd⟩ := h b
    refine ⟨d,fun x hx => ?_⟩
    obtain ⟨k,hk⟩ := C.exhaust x
    exact hd (max n k) (Nat.le_max_left _ _) x (C.mono (Nat.le_max_right _ _) hk) hx

theorem of_cover (h : C.Covered) (P : X → Prop) (hp : C.StageCoded P) : C.Coded P := by
  intro b
  obtain ⟨n,hn⟩ := h b
  obtain ⟨m,hm⟩ := C.exhaust b
  obtain ⟨d,_,hd⟩ := hp (max n m) b (C.mono (Nat.le_max_right _ _) hm)
  exact ⟨d,fun x hx => hd x (C.mono (Nat.le_max_left _ _) (hn x hx)) hx⟩

private theorem trace (f : Nat → X) (n l : Nat) :
    ∃ d, C.S n d ∧ ∀ x, C.E x d ↔ C.S n x ∧ ∃ j, j < l ∧ x = f j := by
  classical
  induction l with
  | zero =>
    obtain ⟨d,hd,he⟩ := C.empty n
    exact ⟨d,hd,by intro x; simp [he]⟩
  | succ l ih =>
    obtain ⟨d,hd,he⟩ := ih
    by_cases h : C.S n (f l)
    · obtain ⟨e,he',ht⟩ := C.adjoin hd h
      refine ⟨e,he',fun x => ?_⟩
      rw [ht,he]
      constructor
      · rintro (rfl | ⟨hx,j,hj,rfl⟩)
        · exact ⟨h,l,Nat.lt_succ_self _,rfl⟩
        · exact ⟨hx,j,Nat.lt_succ_of_lt hj,rfl⟩
      · rintro ⟨hx,j,hj,rfl⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
        · exact .inl rfl
        · exact .inr ⟨hx,j,lt,rfl⟩
    · refine ⟨d,hd,fun x => ?_⟩
      rw [he]
      constructor
      · rintro ⟨hx,j,hj,rfl⟩
        exact ⟨hx,j,Nat.lt_succ_of_lt hj,rfl⟩
      · rintro ⟨hx,j,hj,rfl⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
        · exact (h hx).elim
        · exact ⟨hx,j,lt,rfl⟩

/-- The counterexample has externally finite traces at all stages. -/
theorem sparse (b : X) (h : ∀ n, ∃ x, C.R x b ∧ ¬ C.S n x) :
    ∃ P, (∀ n, ∃ d, C.S n d ∧ ∀ x, C.E x d ↔ C.S n x ∧ P x) ∧
      C.StageCoded P ∧ ¬ C.Coded P := by
  classical
  let f n := Classical.choose (h n)
  have hf (n : Nat) : C.R (f n) b ∧ ¬ C.S n (f n) := Classical.choose_spec (h n)
  let P (x : X) := ∃ j, x = f j
  have ht (n : Nat) : ∃ d, C.S n d ∧ ∀ x, C.E x d ↔ C.S n x ∧ P x := by
    obtain ⟨d,hd,he⟩ := C.trace f n n
    refine ⟨d,hd,fun x => (he x).trans ?_⟩
    constructor
    · rintro ⟨hx,j,_,rfl⟩
      exact ⟨hx,j,rfl⟩
    · rintro ⟨hx,j,rfl⟩
      exact ⟨hx,j,Nat.lt_of_not_ge (fun le => (hf j).2 (C.mono le hx)),rfl⟩
  refine ⟨P,ht,?_,?_⟩
  · intro n _ _
    obtain ⟨d,hd,he⟩ := ht n
    exact ⟨d,hd,fun x hx _ => (he x).trans (and_iff_right hx)⟩
  · intro H
    obtain ⟨d,hd⟩ := H b
    obtain ⟨i,hi⟩ := C.exhaust b
    obtain ⟨j,hj⟩ := C.exhaust d
    let n := max i j
    obtain ⟨e,he,hE⟩ := ht n
    have eq := C.reflect (C.mono (Nat.le_max_left i j) hi)
      (C.mono (Nat.le_max_right i j) hj) he
      (fun x hx hr => (hd x hr).trans ((hE x).trans (and_iff_right hx)).symm)
    have m := (eq (f n) (hf n).1).mp ((hd _ (hf n).1).mpr ⟨n,rfl⟩)
    exact (hf n).2 ((hE _).mp m).1

theorem preservation_iff :
    (∀ P, C.StageCoded P → C.Coded P) ↔ C.Covered := by
  classical
  refine ⟨?_,C.of_cover⟩
  intro h b
  apply Classical.byContradiction
  intro bad
  have h' (n : Nat) : ∃ x, C.R x b ∧ ¬ C.S n x := by
    apply Classical.byContradiction
    intro contra
    exact bad ⟨n,fun x hx => Classical.byContradiction (fun hn => contra ⟨x,hx,hn⟩)⟩
  obtain ⟨P,_,hp,hn⟩ := C.sparse b h'
  exact hn (h P hp)

end System
end SegmentCover
#print axioms SegmentCover.System.preservation_iff
#print axioms SegmentCover.System.coded_iff_stable
