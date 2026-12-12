import TruthLib.EASatisfactionTransferReverse

namespace TruthLib.EASatisfactionTransfer

/-- Source truth evaluated by literal simultaneous closing using N-names.
The ∃ clause quantifies over source witness *names*, not over values or
numerals. G's singleton support is literal code restriction. -/
structure WitnessRead {A C N Env : Type} (S : Syntax A C) (R : C → Env → Prop)
    (name : Env → A → N) (number : N → A) (put : Env → A → N → Env)
    (W : N → Prop) : Prop where
  eq : ∀ e x y, (R (S.eq x y) e ↔ number (name e x) = number (name e y))
  neg : ∀ e p, (R (S.neg p) e ↔ ¬R p e)
  conj : ∀ e p q, (R (S.conj p q) e ↔ R p e ∧ R q e)
  disj : ∀ e p q, (R (S.disj p q) e ↔ R p e ∨ R q e)
  ex : ∀ e x p, (R (S.ex x p) e ↔ ∃ t, W t ∧ R p (put e x t))

section
variable {A C I N Env : Type} {S : Syntax A C} {K : Graphs A C}
variable {tag : I → Node I} {F G : I → C} {R : C → Env → Prop}
variable {name : Env → A → N} {number : N → A} {put : Env → A → N → Env}
variable {W : N → Prop}

variable (cl : WitnessRead S R name number put W)
variable (fg : FixedGraphs S K R (fun e x => number (name e x)))
variable (tm : Templates S K tag F G)
variable (Gname : ∀ i e e', name e S.y = name e' S.y → (R (G i) e ↔ R (G i) e'))
variable (seed : A → Env) (hseed : ∀ a, number (name (seed a) S.x) = a)
variable (rd : ∀ e x a, name (put e x a) x = a)
variable (keep : ∀ e x y a, x ≠ y → name (put e x a) y = name e y)
variable (hcover : ∀ a, ∃ t, W t ∧ number t = a)
variable (hxy : S.x ≠ S.y) (hxw : S.x ≠ S.w) (hyw : S.y ≠ S.w)

include cl tm rd keep hxy in
private theorem close_wrap (i : I) (e : Env) :
    R (F i) e ↔ ∃ t, W t ∧ number t = number (name e S.x) ∧ R (G i) (put e S.y t) := by
  rw [tm.wrap,cl.ex]
  apply exists_congr
  intro t
  rw [cl.conj,cl.eq,rd,keep _ _ _ _ hxy.symm]

include cl tm Gname hseed rd keep hxy in
private theorem guard_value (i : I) (e : Env) :
    R (F i) e ↔ H F R seed i (number (name e S.x)) := by
  unfold H
  rw [close_wrap cl tm rd keep hxy,close_wrap cl tm rd keep hxy,hseed]
  apply exists_congr
  intro t
  have h := Gname i (put e S.y t) (put (seed (number (name e S.x))) S.y t) (by rw [rd,rd])
  rw [h]

include cl tm Gname hseed rd keep hxy hcover in
private theorem witness_child {L : C} {rel : A → A → Prop}
    (readL : ∀ e, R L e ↔ rel (number (name e S.y)) (number (name e S.x)))
    (i : I) (e : Env) :
    R (child S (F i) L) e ↔ ∃ a, rel (number (name e S.y)) a ∧ H F R seed i a := by
  unfold child
  simp only [cl.ex,cl.conj,readL,guard_value cl tm Gname seed hseed rd keep hxy,rd,
    keep _ _ _ _ hxy]
  constructor
  · rintro ⟨t,_,ht,hr⟩
    exact ⟨number t,ht,hr⟩
  · rintro ⟨a,ha,hh⟩
    obtain ⟨t,hw,he⟩ := hcover a
    exact ⟨t,hw,he ▸ ha, he ▸ hh⟩

include cl fg tm Gname hseed rd keep hxy hxw hyw hcover in
private theorem witness_instances (i : I) (e : Env) (positive : Bool) :
    R (instanceBranch S K.J (if positive then F i else S.neg (F i))) e ↔
      ∃ n a, K.instanceOf (number (name e S.y)) n a ∧
        (if positive then H F R seed i a else ¬H F R seed i a) := by
  have hr (v : Env) : R (if positive then F i else S.neg (F i)) v ↔
      (if positive then H F R seed i (number (name v S.x))
       else ¬H F R seed i (number (name v S.x))) := by
    cases positive <;> simp [cl.neg,guard_value cl tm Gname seed hseed rd keep hxy]
  unfold instanceBranch
  simp only [cl.ex, cl.conj,hr,fg.inst,rd,keep _ _ _ _ hxy,keep _ _ _ _ hxw,keep _ _ _ _ hyw.symm]
  constructor
  · rintro ⟨nt,_,att,_,h1,h2⟩
    exact ⟨number nt,number att,h1,h2⟩
  · rintro ⟨n,a,h1,h2⟩
    obtain ⟨nt,hn,he⟩ := hcover n
    obtain ⟨att,ha,he'⟩ := hcover a
    refine ⟨nt,hn,att,ha, ?_,?_⟩
    · rwa [he,he']
    · rwa [he']

include cl fg tm Gname hseed rd keep hxy hxw hyw hcover in
theorem ct_one_node (i : I) (a : A) :
    H F R seed i a ↔ match tag i with
    | .leaf => K.eqVal a
    | .neg p => ¬∃ b, K.negChild a b ∧ H F R seed p b
    | .conj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∧
                    (∃ b, K.rightChild a b ∧ H F R seed q b)
    | .disj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∨
                    (∃ b, K.rightChild a b ∧ H F R seed q b)
    | .ex p => ∃ n b, K.instanceOf a n b ∧ H F R seed p b
    | .all p => ∀ n b, K.instanceOf a n b → H F R seed p b := by
  classical
  change R (F i) (seed a) ↔ _
  rw [close_wrap cl tm rd keep hxy,hseed]
  have reduce (rel : A → Prop) (hr : ∀ t, R (G i) (put (seed a) S.y t) ↔ rel (number t)) :
      (∃ t, W t ∧ number t = a ∧ R (G i) (put (seed a) S.y t)) ↔ rel a := by
    constructor
    · rintro ⟨t,_,he,h⟩
      exact he ▸ (hr t).mp h
    · intro h
      obtain ⟨t,ht,he⟩ := hcover a
      exact ⟨t,ht,he,(hr t).mpr (he ▸ h)⟩
  have hG := tm.node i
  cases ht : tag i with
  | leaf =>
    apply reduce
    intro t
    rw [ht] at hG
    rw [hG,fg.eq,rd]
  | neg p =>
    apply reduce
    intro t
    rw [ht] at hG
    rw [hG,cl.neg,witness_child cl tm Gname seed hseed rd keep hcover hxy fg.neg,rd]
  | conj p q =>
    apply reduce
    intro t
    rw [ht] at hG
    rw [hG,cl.conj,witness_child cl tm Gname seed hseed rd keep hcover hxy fg.left,
      witness_child cl tm Gname seed hseed rd keep hcover hxy fg.right,rd]
  | disj p q =>
    apply reduce
    intro t
    rw [ht] at hG
    rw [hG,cl.disj,witness_child cl tm Gname seed hseed rd keep hcover hxy fg.left,
      witness_child cl tm Gname seed hseed rd keep hcover hxy fg.right,rd]
  | ex p =>
    apply reduce
    intro t
    rw [ht] at hG
    have hp := witness_instances cl fg tm Gname seed hseed rd keep hcover hxy hxw hyw p (put (seed a) S.y t) true
    simpa [hG,rd] using hp
  | all p =>
    apply reduce
    intro t
    rw [ht] at hG
    have hp := witness_instances cl fg tm Gname seed hseed rd keep hcover hxy hxw hyw p (put (seed a) S.y t) false
    have hh : R (instanceBranch S K.J (S.neg (F p))) (put (seed a) S.y t) ↔
        ∃ n b, K.instanceOf (number t) n b ∧ ¬H F R seed p b := by simpa [rd] using hp
    rw [hG,cl.neg,hh]
    simp only [not_exists, not_and, Classical.not_not]

include cl fg tm Gname hseed rd keep hxy hxw hyw hcover in
/-- The source-witness comparison uses only the outer F guard, not REG. -/
theorem ct_to_ct {U : Target A} {sk : A → I} (hs : TargetSyntax U K sk tag) :
    CTClauses U (translated U sk F R seed) :=
  ct_of_one_node seed hs (ct_one_node cl fg tm Gname seed hseed rd keep hcover hxy hxw hyw)

end
section
variable {A C I N Env C' Env' Seq : Type} {S : Syntax A C} {K : Graphs A C}
variable {tag : I → Node I} {F G : I → C} {R : C → Env → Prop}
variable {name : Env → A → N} {number : N → A} {put : Env → A → N → Env}
variable {W : N → Prop}

/-- The reverse direction keeps the paper's two distinct operations: first
transfer the source truth to numeral witnesses by F/G, then close legal
formula-assignment pairs. No direct regularization of source names. -/
theorem ct_to_cs (cl : WitnessRead S R name number put W)
    (fg : FixedGraphs S K R (fun e x => number (name e x)))
    (tm : Templates S K tag F G)
    (Gname : ∀ i e e', name e S.y = name e' S.y → (R (G i) e ↔ R (G i) e'))
    (seed : A → Env) (hseed : ∀ a, number (name (seed a) S.x) = a)
    (rd : ∀ e x a, name (put e x a) x = a)
    (keep : ∀ e x y a, x ≠ y → name (put e x a) y = name e y)
    (hcover : ∀ a, ∃ t, W t ∧ number t = a)
    (hxy : S.x ≠ S.y) (hxw : S.x ≠ S.w) (hyw : S.y ≠ S.w)
    {U : Target A} {sk : A → I} (hs : TargetSyntax U K sk tag)
    (O : OpenSyntax A C' Env' Seq) (L : Closing O U) :
    CSClauses O (satisfaction O L (translated U sk F R seed)) :=
  ct_numeral_to_cs L (ct_to_ct cl fg tm Gname seed hseed rd keep hcover hxy hxw hyw hs)

end

end TruthLib.EASatisfactionTransfer
