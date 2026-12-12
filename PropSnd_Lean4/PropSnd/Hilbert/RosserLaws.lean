import PropSnd.Sequent

/-! Fixed Horn derivations from the three Rosser schemes. These use only
modus ponens and substitution. The first group follows a finite
condensed-detachment refutation of the negation of identity, with the
unifications written explicitly. -/
namespace PropSnd.Hilbert.Rosser
class Basis (F : Type _) where
  N : F → F
  K : F → F → F
  P : F → Prop
  r1 (a : F) : P (N (K a (N (K a a))))
  r2 (a b : F) : P (N (K (K a b) (N a)))
  r3 (a b c : F) : P (N (K (N (K a (N b))) (N (N (K (N (K b c)) (N (N (K c a))))))))
  mp (a b : F) : P (N (K a (N b))) → P a → P b

namespace Laws
open Basis
variable {F : Type _} [Basis F]

private theorem step8 (x1 x2 x3 : F) (h0 : P (N (K x3 (N x1)))) : P (N (K (N (K x1 x2)) (N (N (K x2 x3))))) :=
  (Basis.mp (N (K x3 (N x1))) (N (K (N (K x1 x2)) (N (N (K x2 x3))))) (Basis.r3 x3 x1 x2) h0)

theorem step9 (x1 x2 x3 : F) (h0 : P (N (K x2 (N x3)))) (h1 : P (N (K x3 x1))) : P (N (K x1 x2)) :=
  (Basis.mp (N (K x3 x1)) (N (K x1 x2)) (step8 x3 x1 x2 h0) h1)

private theorem step11 (x1 x2 : F) (h0 : P (N (K (K x2 x2) x1))) : P (N (K x1 x2)) :=
  (step9 x1 x2 (K x2 x2) (Basis.r1 x2) h0)

theorem step13 (x1 : F)  : P (N (K (N x1) x1)) :=
  (step11 (N x1) x1 (Basis.r2 x1 x1))

private theorem step14 (x1 x2 x3 : F) (h0 : P (N (K x2 x1))) : P (N (K x1 (K x2 x3))) :=
  (step9 x1 (K x2 x3) x2 (Basis.r2 x2 x3) h0)

private theorem step15 (x1 x2 : F) (h0 : P (N (K x2 x1))) : P (N (K x1 (N (N x2)))) :=
  (step9 x1 (N (N x2)) x2 (step13 (N x2)) h0)

private theorem step16 (x1 x2 x3 : F) (h0 : P (N (K x1 (K x3 x3)))) : P (N (K (K x1 x2) x3)) :=
  (step11 (K x1 x2) x3 (step14 (K x3 x3) x1 x2 h0))

private theorem step17 (x1 x2 : F) (h0 : P (N (K x1 (K x2 x2)))) : P (N (K (N (N x1)) x2)) :=
  (step11 (N (N x1)) x2 (step15 (K x2 x2) x1 h0))

private theorem step18 (x1 x2 : F) (h0 : P (N (K x2 (K x1 x1)))) : P (N (K x1 x2)) :=
  (step11 x1 x2 (step16 x2 x2 x1 h0))

theorem step19 (x1 x2 : F) (h0 : P (N (K x2 x1))) : P (N (K (N (N x1)) x2)) :=
  (step17 x1 x2 (step14 x1 x2 x2 h0))

private theorem step20 (x1 x2 x3 x4 : F) (h0 : P (N (K (N (K x3 x4)) x1))) (h1 : P (N (K x4 (N x2)))) : P (N (K x1 (N (K x2 x3)))) :=
  (step9 x1 (N (K x2 x3)) (N (K x3 x4)) (step8 x2 x3 x4 h1) h0)

private theorem step21 (x1 x2 : F) (h0 : P (N (K (K x1 x1) x2))) : P (N (K x1 (N (N x2)))) :=
  (step18 x1 (N (N x2)) (step19 x2 (K x1 x1) h0))

private theorem step22 (x1 x2 : F) (h0 : P (N (K x1 x2))) (h1 : P x2) : P (N x1) :=
  (Basis.mp x2 (N x1) (step15 x2 x1 h0) h1)

theorem step23 (x1 x2 x3 : F) (h0 : P (N (K x2 (N x3)))) : P (N (K (K x1 x2) (N (K x3 x1)))) :=
  (step20 (K x1 x2) x3 x1 x2 (step13 (K x1 x2)) h0)

theorem step24 (x1 : F)  : P (N (K x1 (N (N (N x1))))) :=
  (step21 x1 (N x1) (Basis.r2 x1 x1))

private theorem step25 (x1 : F) (h0 : P (N (K x1 x1))) : P (N x1) :=
  (step22 x1 (N (K x1 x1)) (Basis.r1 x1) h0)

private theorem step26 (x1 x2 x3 x4 : F) (h0 : P (N (K (K x4 x2) x1))) (h1 : P (N (K x3 (N x4)))) : P (N (K x1 (K x2 x3))) :=
  (step9 x1 (K x2 x3) (K x4 x2) (step23 x2 x3 x4 h1) h0)

private theorem step27 (x1 x2 : F) (h0 : P (N (K (N (N x2)) x1))) : P (N (K x1 x2)) :=
  (step9 x1 x2 (N (N x2)) (step24 x2) h0)

private theorem step28 (x1 x2 : F) (h0 : P (N (K x1 (K x1 x2)))) : P (N (K x1 x2)) :=
  (step25 (K x1 x2) (step14 (K x1 x2) x1 x2 h0))

private theorem step29 (x1 x2 x3 : F) (h0 : P (N (K x3 (N x1)))) : P (N (K (N x1) (K x2 x3))) :=
  (step26 (N x1) x2 x3 x1 (Basis.r2 x1 x2) h0)

private theorem step30 (x1 x2 x3 : F) (h0 : P (N (K x1 (N (N x3))))) : P (N (K (K x1 x2) x3)) :=
  (step27 (K x1 x2) x3 (step14 (N (N x3)) x1 x2 h0))

private theorem step31 (x1 x2 : F) (h0 : P (N (K x2 (N x1)))) : P (N (K (N x1) x2)) :=
  (step28 (N x1) x2 (step29 x1 (N x1) x2 h0))

private theorem step33 (x1 x2 : F) (h0 : P (N (K x2 (N (N x1))))) : P (N (K x1 x2)) :=
  (step11 x1 x2 (step30 x2 x2 x1 h0))

private theorem step34 (x1 : F)  : P (N (K (N x1) (N (N x1)))) :=
  (step31 x1 (N (N x1)) (step13 (N x1)))

theorem step36 (x1 : F)  : P (N (K x1 (N x1))) :=
  (step33 x1 (N x1) (step34 x1))


/-- External consequence relation on sentence parameters in a three-scheme basis. -/
private abbrev LeP (a b : F) := P (N (K a (N b)))

private theorem swapN {a b : F} (h : P (N (K a b))) : P (N (K b a)) :=
  step9 b a a (step36 _) h

private theorem chain {a b c : F} (ab : LeP a b) (bc : LeP b c) : LeP a c :=
  swapN (step9 (N c) a b ab bc)

private theorem contra {a b : F} (ab : LeP a b) : LeP (N b) (N a) :=
  swapN (step19 a (N b) (swapN ab))

private theorem dnElim (a : F) : LeP (N (N a)) a := step19 a (N a) (step13 a)

private theorem right (a b : F) : LeP (K a b) b :=
  chain (step23 a b b (step36 b)) (r2 b a)

private theorem pairUnder {g a b : F} (ga : LeP g a) (gb : LeP g b) : LeP g (K a b) :=
  chain (r1 g) (chain (step23 g g b gb) (step23 b g a ga))

private theorem inconsistent {g a : F} (ha : LeP g a) (hn : LeP g (N a)) : P (N g) :=
  Basis.mp _ _ (contra (pairUnder ha hn)) (step36 a)

private theorem introduceNeg {g a : F} (h : P (N (K g a))) : LeP g (N a) :=
  Basis.mp _ _ (contra (pairUnder (r2 g _) (chain (right g _) (dnElim a)))) h

open PropSnd.Sequent

private def signedTerm : Sign F → F
  | .pos a => a
  | .neg a => N a

private def refutes (s : List (Sign F)) :=
  ∀ w : F, (∀ a ∈ s, LeP w (signedTerm a)) → P (N w)

private theorem extend {s : List (Sign F)} {w u : F} {a : Sign F}
    (hwu : LeP u w) (h : ∀ x ∈ s, LeP w (signedTerm x)) (ha : LeP u (signedTerm a)) :
    ∀ x ∈ a :: s, LeP u (signedTerm x) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact chain hwu (h x hx)

private def calculus (F : Type _) [Basis F] : Calculus F where
  not := N
  and := K
  refutes := refutes
  ax := by
    intro g p hp hn w h
    exact inconsistent (h _ hp) (h _ hn)
  weaken := by
    intro g h incl pr w hw
    exact pr w fun a ha => hw _ (incl a ha)
  cut := by
    intro g p hpos hneg w h
    have wn : LeP w (N p) := introduceNeg (hpos (K w p) (extend (r2 _ _) h (right _ _)))
    exact hneg w (extend (step36 _) h wn)
  notL := by
    intro g p pr w h
    exact pr w (extend (step36 _) (fun a ha => h a (.tail _ ha)) (h (.pos (N p)) (.head _)))
  notR := by
    intro g p pr w h
    exact pr w (extend (step36 _) (fun a ha => h a (.tail _ ha)) (chain (h _ (.head _)) (dnElim _)))
  andL := by
    intro g a b pr w h
    have hab : LeP w (K a b) := h _ (.head _)
    exact pr w (extend (step36 _) (extend (step36 _) (fun x hx => h x (.tail _ hx))
      (chain hab (right _ _))) (chain hab (r2 _ _)))
  andR := by
    intro g a b pa pb w h
    have hbase := fun x (hx : x ∈ g) => h x (.tail _ hx)
    have ha : LeP w a := pa (K w (N a)) (extend (r2 _ _) hbase (right _ _))
    have hb : LeP w b := pb (K w (N b)) (extend (r2 _ _) hbase (right _ _))
    exact inconsistent (pairUnder ha hb) (h _ (.head _))

/-- Truth-table completeness for any fixed finite pattern follows from the pure
Rosser basis. The case splits use the existing checked sequent argument. -/
theorem tautology {n : Nat} (p : Pattern (Fin n)) (r : Fin n → F)
    (h : ∀ v, p.val v = true) : P (p.inst ⟨N, K⟩ r) := by
  let a := p.inst (calculus F).toConnectives r
  have pr : refutes [.neg a] := PropSnd.Sequent.tautology (calculus F) p r h
  apply Basis.mp (N (N a)) a (dnElim a)
  apply pr (N a)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact step36 _
  · cases hx

end Laws
end PropSnd.Hilbert.Rosser
