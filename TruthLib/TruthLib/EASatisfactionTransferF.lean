import TruthLib.EASatisfactionTransfer

namespace TruthLib.EASatisfactionTransfer

structure TargetSyntaxF {A C I : Type} (U : Target A) (K : Graphs A C) (F : I → C)
    (sk : A → I) (tag : I → Node I) : Prop where
  eqSent : ∀ l r, U.closedTerm l → U.closedTerm r → U.sent (U.eq l r)
  eqTag : ∀ l r, U.closedTerm l → U.closedTerm r → tag (sk (U.eq l r)) = .leaf
  eqVal : ∀ l r, U.closedTerm l → U.closedTerm r →
    (K.eqVal (U.eq l r) ↔ U.termValue l = U.termValue r)
  negSent : ∀ p, U.sent p → U.sent (U.neg p)
  negTag : ∀ p, U.sent p → ∃ i, tag (sk (U.neg p)) = .neg i ∧ F i = F (sk p)
  negGraph : ∀ p b, U.sent p → (K.negChild (U.neg p) b ↔ b = p)
  conjSent : ∀ p q, U.sent p → U.sent q → U.sent (U.conj p q)
  conjTag : ∀ p q, U.sent p → U.sent q → ∃ i j, tag (sk (U.conj p q)) = .conj i j ∧ F i = F (sk p) ∧ F j = F (sk q)
  conjGraph : ∀ p q b, U.sent p → U.sent q →
    (K.leftChild (U.conj p q) b ↔ b = p) ∧ (K.rightChild (U.conj p q) b ↔ b = q)
  disjSent : ∀ p q, U.sent p → U.sent q → U.sent (U.disj p q)
  disjTag : ∀ p q, U.sent p → U.sent q → ∃ i j, tag (sk (U.disj p q)) = .disj i j ∧ F i = F (sk p) ∧ F j = F (sk q)
  disjGraph : ∀ p q b, U.sent p → U.sent q →
    (K.leftChild (U.disj p q) b ↔ b = p) ∧ (K.rightChild (U.disj p q) b ↔ b = q)
  exSent : ∀ x p, U.quantified x p → U.sent (U.ex x p)
  exTag : ∀ x p, U.quantified x p → ∃ i, tag (sk (U.ex x p)) = .ex i ∧ F i = F (sk p)
  exGraph : ∀ x p n b, U.quantified x p →
    (K.instanceOf (U.ex x p) n b ↔ U.witness n ∧ b = U.inst x p n)
  allSent : ∀ x p, U.quantified x p → U.sent (U.all x p)
  allTag : ∀ x p, U.quantified x p → ∃ i, tag (sk (U.all x p)) = .all i ∧ F i = F (sk p)
  allGraph : ∀ x p n b, U.quantified x p →
    (K.instanceOf (U.all x p) n b ↔ U.witness n ∧ b = U.inst x p n)
  instSent : ∀ x p n, U.quantified x p → U.witness n → U.sent (U.inst x p n)
  instF : ∀ x p n, U.quantified x p → U.witness n → F (sk (U.inst x p n)) = F (sk p)

section
variable {A C I Env : Type} {K : Graphs A C}
variable {tag : I → Node I} {F : I → C} {R : C → Env → Prop}

theorem ct_of_one_node_F {U : Target A} {sk : A → I}
    (seed : A → Env) (hs : TargetSyntaxF U K F sk tag)
    (recu : ∀ i a, H F R seed i a ↔ match tag i with
      | .leaf => K.eqVal a
      | .neg p => ¬ ∃ b, K.negChild a b ∧ H F R seed p b
      | .conj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∧
                      (∃ b, K.rightChild a b ∧ H F R seed q b)
      | .disj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∨
                      (∃ b, K.rightChild a b ∧ H F R seed q b)
      | .ex p => ∃ n b, K.instanceOf a n b ∧ H F R seed p b
      | .all p => ∀ n b, K.instanceOf a n b → H F R seed p b) :
    CTClauses U (translated U sk F R seed) := by
  refine ⟨fun _ he => he.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l r hl hr
    have h := recu (sk (U.eq l r)) (U.eq l r)
    rw [hs.eqTag _ _ hl hr] at h
    simpa [translated,hs.eqSent _ _ hl hr,hs.eqVal _ _ hl hr] using h
  · intro p hp
    have h := recu (sk (U.neg p)) (U.neg p)
    obtain ⟨i, ht, hFi⟩ := hs.negTag _ hp
    rw [ht] at h
    simpa [translated,hs.negSent _ hp,hp,hs.negGraph _ _ hp,H,hFi] using h
  · intro p q hp hq
    have h := recu (sk (U.conj p q)) (U.conj p q)
    obtain ⟨i, j, ht, hFi, hFj⟩ := hs.conjTag _ _ hp hq
    rw [ht] at h
    have hL (b : A) := (hs.conjGraph p q b hp hq).1
    have hR (b : A) := (hs.conjGraph p q b hp hq).2
    simpa [translated,hs.conjSent _ _ hp hq,hp,hq,hL,hR,H,hFi,hFj] using h
  · intro p q hp hq
    have h := recu (sk (U.disj p q)) (U.disj p q)
    obtain ⟨i, j, ht, hFi, hFj⟩ := hs.disjTag _ _ hp hq
    rw [ht] at h
    have hL (b : A) := (hs.disjGraph p q b hp hq).1
    have hR (b : A) := (hs.disjGraph p q b hp hq).2
    simpa [translated,hs.disjSent _ _ hp hq,hp,hq,hL,hR,H,hFi,hFj] using h
  · intro x p hp
    have h := recu (sk (U.ex x p)) (U.ex x p)
    obtain ⟨i, ht, hFi⟩ := hs.exTag _ _ hp
    rw [ht] at h
    unfold translated
    simp only [hs.exSent _ _ hp, true_and]
    rw [h]
    constructor
    · rintro ⟨n,b,hn,hb⟩
      obtain ⟨hw,heq⟩ := (hs.exGraph _ _ _ _ hp).mp hn
      subst b
      exact ⟨n,hw,hs.instSent _ _ _ hp hw,by simpa [H,hFi,hs.instF _ _ _ hp hw] using hb⟩
    · rintro ⟨n,hn,_,hv⟩
      exact ⟨n, U.inst x p n, (hs.exGraph _ _ _ _ hp).mpr ⟨hn,rfl⟩,
        by simpa [H,hFi,hs.instF _ _ _ hp hn] using hv⟩
  · intro x p hp
    have h := recu (sk (U.all x p)) (U.all x p)
    obtain ⟨i, ht, hFi⟩ := hs.allTag _ _ hp
    rw [ht] at h
    unfold translated
    simp only [hs.allSent _ _ hp, true_and]
    rw [h]
    constructor
    · intro h' n hn
      refine ⟨hs.instSent _ _ _ hp hn, ?_⟩
      have hv := h' n (U.inst x p n) ((hs.allGraph _ _ _ _ hp).mpr ⟨hn,rfl⟩)
      simpa [H,hFi,hs.instF _ _ _ hp hn] using hv
    · intro h' n b hb
      obtain ⟨hn,rfl⟩ := (hs.allGraph _ _ _ _ hp).mp hb
      simpa [H,hFi,hs.instF _ _ _ hp hn] using (h' n hn).2

end

end TruthLib.EASatisfactionTransfer
