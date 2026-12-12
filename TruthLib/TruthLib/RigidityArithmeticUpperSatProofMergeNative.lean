import TruthLib.RigidityArithmeticUpperSatProofMergeStep

/-! Native PA proof of Boolean normalization along the actual stable
mixed schedule. The arithmetic induction traverses the internal
schedule backwards and its invariant is an accepted proof code. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 220000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option linter.style.haveILetI false

private noncomputable def normalizedMergeMatrix (d : Bool) (v w n p q : M) : M :=
  frontierBoolCode d (leftBody v w n p) (rightBody v w n q)

private theorem normalizedMergeMatrix_typed {d : Bool} {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    IsSemiformula ℒₒᵣ (len v+len w+n) (normalizedMergeMatrix d v w n p q) := by
  have hl : IsSemiformula ℒₒᵣ (len v+len w+n) (leftBody v w n p) := hp.subst (leftMatrix_slots v w n)
  have hr : IsSemiformula ℒₒᵣ (len v+len w+n) (rightBody v w n q) := hq.subst (rightMatrix_slots v w n)
  cases d <;> simp [normalizedMergeMatrix,frontierBoolCode,hl,hr]

private theorem frontierMatrix_bool_merge (d : Bool) {l m x i p q : M}
    (_hx : IsSemitermVec ℒₒᵣ l m x) (hp : IsSemiformula ℒₒᵣ l p)
    (hq : IsSemiformula ℒₒᵣ l q) :
    frontierMatrix x i (frontierBoolCode d p q) =
      frontierBoolCode d (frontierMatrix x i p) (frontierMatrix x i q) := by
  cases d
  · simp only [frontierMatrix,frontierBoolCode,ite_false,Bool.false_eq_true,
      shiftBy_or hp hq,substs_or (shiftBy_semiformula hp i).isUFormula (shiftBy_semiformula hq i).isUFormula]
  · simp only [frontierMatrix,frontierBoolCode,ite_true,
      shiftBy_and hp hq,substs_and (shiftBy_semiformula hp i).isUFormula (shiftBy_semiformula hq i).isUFormula]

private theorem frontierTerminal {d : Bool} {v w n p q x y z : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hx : FrontierVec position (schedule v w) 0 (len v) (len v) (len v+len w) n x)
    (hy : FrontierVec position (schedule v w) (len v) (len w) (len w) (len v+len w) n y)
    (hz : FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w)
        (len v+len w) (len v+len w) n z) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (frontierConclusion d v w (len v+len w) p q (normalizedMergeMatrix d v w n p q) x y z) := by
  let o := schedule v w
  let N := len v+len w
  have ho : len o=N := schedule_len v w
  have ho' : len (tags o)=N := by rw [tags_len,ho]
  have hs := stage_final_indices v w
  have hcl : ∀ j<len v, ∃ r<len o, slot o.[r] = 0+j := by
    intro j hj
    obtain ⟨r,hr,he⟩ := (schedule_covers v w).1 j hj
    exact ⟨r,hr,by simp [o,he,slot_entry]⟩
  have hcr : ∀ j<len w, ∃ r<len o, slot o.[r] = len v+j := by
    intro j hj
    obtain ⟨r,hr,he⟩ := (schedule_covers v w).2 j hj
    exact ⟨r,hr,by simp [o,he,slot_entry]⟩
  have hZ : FrontierVec frontierGlobalPosition o 0 (len o) (len o) (len o) n z := by
    rwa [ho]
  have hL : frontierMatrix z N (leftBody v w n p) = frontierMatrix x N p := by
    rw [←ho]
    exact frontierMatrix_terminal_transport hZ (by rwa [ho]) hcl hp
  have hR : frontierMatrix z N (rightBody v w n q) = frontierMatrix y N q := by
    rw [←ho]
    exact frontierMatrix_terminal_transport hZ (by rwa [ho]) hcr hq
  let T : Formula M ℒₒᵣ := ⟨frontierBoolCode d (frontierMatrix x N p) (frontierMatrix y N q), by
    have hl : IsSemiformula ℒₒᵣ 0 (frontierMatrix x N p) := by
      simpa [frontierMatrix] using (shiftBy_semiformula hp N).subst hx.typed
    have hr : IsSemiformula ℒₒᵣ 0 (frontierMatrix y N q) := by
      simpa [frontierMatrix] using (shiftBy_semiformula hq N).subst hy.typed
    cases d <;> simp [frontierBoolCode,hl,hr]⟩
  have hT : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ T 🡘 T := by
    generalize T = X
    cl_prover
  have hzEnd : suffix (tags o) N = 0 := by rw [←ho',suffix_all_used]
  unfold frontierConclusion
  rw [hs.1,hs.2]
  simp only [frontierForm,suffix_all_used,wrap_nil]
  rw [hzEnd,wrap_nil]
  have hu : IsSemitermVec ℒₒᵣ (N+n) 0 z := by simpa [N] using hz.typed
  have hlt : IsSemiformula ℒₒᵣ (N+n) (leftBody v w n p) := hp.subst (leftMatrix_slots v w n)
  have hrt : IsSemiformula ℒₒᵣ (N+n) (rightBody v w n q) := hq.subst (rightMatrix_slots v w n)
  rw [normalizedMergeMatrix,frontierMatrix_bool_merge (i:=N) d hu hlt hrt,hL,hR]
  exact tprovable_iff_provable.mp hT

private def NativeMergeAt (d : Bool) (v w n p q i : M) : Prop :=
  ∃ x y z,
    FrontierVec position (schedule v w) 0 (len v) (left (stage v w i)) i n x ∧
    FrontierVec position (schedule v w) (len v) (len w) (right (stage v w i)) i n y ∧
    FrontierVec frontierGlobalPosition (schedule v w) 0 (len v+len w) i i n z ∧
    Provable (𝗣𝗔 : ArithmeticTheory)
      (frontierConclusion d v w i p q (normalizedMergeMatrix d v w n p q) x y z)

private theorem nativeMergeAt_terminal {d : Bool} {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    NativeMergeAt d v w n p q (len v+len w) := by
  let N := len v+len w
  obtain ⟨x,hx⟩ := exists_frontierVec (pos:=position) (by infer_instance) (schedule v w) 0 (len v) (len v) N n
  obtain ⟨y,hy⟩ := exists_frontierVec (pos:=position) (by infer_instance) (schedule v w) (len v) (len w) (len w) N n
  obtain ⟨z,hz⟩ := exists_frontierVec (pos:=frontierGlobalPosition) (by infer_instance)
    (schedule v w) 0 N N N n
  refine ⟨x,y,z,?_,?_,hz,frontierTerminal hp hq hx hy hz⟩
  · simpa only [(stage_final_indices v w).1] using hx
  · simpa only [(stage_final_indices v w).2] using hy

private theorem nativeMergeAt_step {d : Bool} {v w n p q i : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (hi : i<len v+len w) (h : NativeMergeAt d v w n p q (i+1)) :
    NativeMergeAt d v w n p q i := by
  obtain ⟨x',y',z',hx',hy',hz',h⟩ := h
  obtain ⟨x,hx⟩ := exists_frontierVec (pos:=position) (by infer_instance) (schedule v w) 0 (len v)
    (left (stage v w i)) i n
  obtain ⟨y,hy⟩ := exists_frontierVec (pos:=position) (by infer_instance) (schedule v w) (len v) (len w)
    (right (stage v w i)) i n
  obtain ⟨z,hz⟩ := exists_frontierVec (pos:=frontierGlobalPosition) (by infer_instance)
    (schedule v w) 0 (len v+len w) i i n
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have hm := normalizedMergeMatrix_typed (d:=d) hp hq
  rcases stage_next v w i hi with ⟨hL,hL',hR',he⟩ | ⟨hR,hL',hR',he⟩
  · exact provable_frontier_step_left hi hL hL' hR' he hp hq hm hx hy hz hx' hy' hz' h
  · exact provable_frontier_step_right hi hR hL' hR' he hp hq hm hx hy hz hx' hy' hz' h

private theorem nativeMergeAt_initial {d : Bool} {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q)
    (h : NativeMergeAt d v w n p q 0) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) (frontierBoolCode d (wrap v p) (wrap w q)))
        (subst ℒₒᵣ (fvarVec n)
          (wrap (tags (schedule v w)) (normalizedMergeMatrix d v w n p q)))) := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := h
  have ho : len (tags (schedule v w)) = len v+len w := by rw [tags_len,schedule_len]
  have hl := frontier_formula_initial (v:=v) (by simpa using hx) hp
  have hr := frontier_formula_initial (v:=w) (by simpa using hy) hq
  have hm : IsSemiformula ℒₒᵣ (len (tags (schedule v w))+n) (normalizedMergeMatrix d v w n p q) := by
    rw [ho]
    exact normalizedMergeMatrix_typed hp hq
  have hz0 := frontier_formula_initial (p:=normalizedMergeMatrix d v w n p q)
    (v:=tags (schedule v w)) (by simpa [ho] using hz) hm
  have hl' := (wrap_semiformula v p n).mpr (by simpa [add_comm] using hp)
  have hr' := (wrap_semiformula w q n).mpr (by simpa [add_comm] using hq)
  unfold frontierConclusion frontierForm at h
  simp only [stage_zero,left_state,right_state,suffix_zero] at h
  rw [hl,hr,hz0] at h
  cases d
  · simpa [frontierBoolCode,substs_or hl'.isUFormula hr'.isUFormula] using h
  · simpa [frontierBoolCode,substs_and hl'.isUFormula hr'.isUFormula] using h


private theorem frontierForm_definable (v p : M) :
    𝚺ᴬ₁-Function₃ (fun j i x : M => frontierForm v j i x p) := by
  unfold frontierForm suffix frontierMatrix
  definability

private theorem frontierProof_definable (N v w : M) (F H J : M → M → M → M)
    (B : M → M → M) [𝚺ᴬ₁-Function₃ F] [𝚺ᴬ₁-Function₃ H] [𝚺ᴬ₁-Function₃ J] [𝚺ᴬ₁-Function₂ B] :
    𝚺ᴬ₁.Definable (fun a : Fin 4 → M => Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (B (F (left (stage v w (N-a 3))) (N-a 3) (a 2))
        (H (right (stage v w (N-a 3))) (N-a 3) (a 1))) (J (N-a 3) (N-a 3) (a 0)))) := by
  definability

private theorem nativeMergeAt_backwards_definable (d : Bool) (v w n p q : M) :
    𝚺ᴬ₁-Predicate (fun k : M => k≤len v+len w → NativeMergeAt d v w n p q (len v+len w-k)) := by
  let N := len v+len w
  let o := schedule v w
  let i (a : Fin 4 → M) := N-a 3
  let L : Fin 7 → (Fin 4 → M) → M :=
    ![(fun _ => o),(fun _ => 0),(fun _ => len v),(fun a => left (stage v w (i a))),i,(fun _ => n),(fun a => a 2)]
  let R : Fin 7 → (Fin 4 → M) → M :=
    ![(fun _ => o),(fun _ => len v),(fun _ => len w),(fun a => right (stage v w (i a))),i,(fun _ => n),(fun a => a 1)]
  let G : Fin 7 → (Fin 4 → M) → M :=
    ![(fun _ => o),(fun _ => 0),(fun _ => N),i,i,(fun _ => n),(fun a => a 0)]
  have hL : 𝚺ᴬ₁.Definable (fun a : Fin 4 → M =>
      FrontierVec position o 0 (len v) (left (stage v w (i a))) (i a) n (a 2)) := by
    have hf : ∀ j, 𝚺ᴬ₁.DefinableFunction (L j) := by
      simp only [L,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]
      repeat' apply And.intro
      all_goals try dsimp [i,N]
      all_goals definability
    simpa [L,Matrix.vecHead,Matrix.vecTail] using
      Bounding.HierarchySymbol.Definable.substitution (f:=L)
        (frontierVec_definable (pos:=position) (by infer_instance)) hf
  have hR : 𝚺ᴬ₁.Definable (fun a : Fin 4 → M =>
      FrontierVec position o (len v) (len w) (right (stage v w (i a))) (i a) n (a 1)) := by
    have hf : ∀ j, 𝚺ᴬ₁.DefinableFunction (R j) := by
      simp only [R,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]
      repeat' apply And.intro
      all_goals try dsimp [i,N]
      all_goals definability
    simpa [R,Matrix.vecHead,Matrix.vecTail] using
      Bounding.HierarchySymbol.Definable.substitution (f:=R)
        (frontierVec_definable (pos:=position) (by infer_instance)) hf
  have hG : 𝚺ᴬ₁.Definable (fun a : Fin 4 → M =>
      FrontierVec frontierGlobalPosition o 0 N (i a) (i a) n (a 0)) := by
    have hf : ∀ j, 𝚺ᴬ₁.DefinableFunction (G j) := by
      simp only [G,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero, and_true]
      repeat' apply And.intro
      all_goals try dsimp [i,N]
      all_goals definability
    simpa [G,Matrix.vecHead,Matrix.vecTail] using
      Bounding.HierarchySymbol.Definable.substitution (f:=G)
        (frontierVec_definable (pos:=frontierGlobalPosition) (by infer_instance)) hf
  have hPr : 𝚺ᴬ₁.Definable (fun a : Fin 4 → M =>
      Provable (𝗣𝗔 : ArithmeticTheory)
        (frontierConclusion d v w (i a) p q (normalizedMergeMatrix d v w n p q) (a 2) (a 1) (a 0))) := by
    let m := normalizedMergeMatrix d v w n p q
    let F := fun j i x : M => frontierForm v j i x p
    let H := fun j i y : M => frontierForm w j i y q
    let J := fun j i z : M => frontierForm (tags (schedule v w)) j i z m
    letI : 𝚺ᴬ₁-Function₃ F := frontierForm_definable v p
    letI : 𝚺ᴬ₁-Function₃ H := frontierForm_definable w q
    letI : 𝚺ᴬ₁-Function₃ J := frontierForm_definable _ m
    let B := frontierBoolCode (M:=M) d
    letI : 𝚺ᴬ₁-Function₂ B := by
      cases d
      · change 𝚺ᴬ₁-Function₂ (qqOr : M → M → M)
        infer_instance
      · change 𝚺ᴬ₁-Function₂ (qqAnd : M → M → M)
        infer_instance
    exact frontierProof_definable N v w F H J B
  apply Bounding.HierarchySymbol.Definable.imp
  · definability
  unfold NativeMergeAt
  apply Bounding.HierarchySymbol.Definable.exs
  apply Bounding.HierarchySymbol.Definable.exs
  apply Bounding.HierarchySymbol.Definable.exs
  exact hL.and (hR.and (hG.and hPr))

private theorem nativeMergeAt_all {d : Bool} {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    NativeMergeAt d v w n p q 0 := by
  let N := len v+len w
  have H : ∀ k≤N, NativeMergeAt d v w n p q (N-k) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · exact nativeMergeAt_backwards_definable d v w n p q
    case zero =>
      intro _
      simpa using nativeMergeAt_terminal (d:=d) hp hq
    case succ k ih =>
      intro hk
      have hlt : k < N := lt_iff_succ_le.mpr hk
      have hsub : N-(k+1)+1=N-k := by
        simpa using (Arithmetic.sub_succ_add_succ hlt (0:M))
      have ht : N-(k+1)<N := (lt_add_one _).trans_le (hsub.symm ▸ (Arithmetic.sub_le_self N k))
      apply nativeMergeAt_step hp hq ht
      rw [hsub]
      exact ih hlt.le
  simpa using H N le_rfl

/-- The exact current native compiler's scheduled conjunction is PA
provably equivalent after opening the same ambient arity on both
sides. Both prefix words may be arbitrary internally long mixed words. -/
theorem provable_native_mergedAnd {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) (wrap v p ^⋏ wrap w q))
        (subst ℒₒᵣ (fvarVec n) (mergedAnd v w n p q))) := by
  simpa [frontierBoolCode,normalizedMergeMatrix,mergedAnd] using
    nativeMergeAt_initial (v:=v) (w:=w) (n:=n) hp hq (nativeMergeAt_all (d:=true) (v:=v) (w:=w) (n:=n) hp hq)

/-- The disjunctive code is the pinned merger's actual output as well. -/
theorem provable_native_mergedOr {v w n p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hq : IsSemiformula ℒₒᵣ (len w+n) q) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) (wrap v p ^⋎ wrap w q))
        (subst ℒₒᵣ (fvarVec n) (mergedOr v w n p q))) := by
  simpa [frontierBoolCode,normalizedMergeMatrix,mergedOr] using
    nativeMergeAt_initial (v:=v) (w:=w) (n:=n) hp hq (nativeMergeAt_all (d:=false) (v:=v) (w:=w) (n:=n) hp hq)

end TruthLib.RigidityArithmeticUpper.SatBlock
