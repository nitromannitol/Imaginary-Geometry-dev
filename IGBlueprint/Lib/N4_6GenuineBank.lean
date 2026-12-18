import IGBlueprint.Lib.N4_6ClearArc

/-! A common relative neighborhood of a genuine bank point distinguishes
interior visits from real visits in both charts. Every real visit there has
the same prescribed cumulative force weight. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_6GenuineBank

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_6BankNhd

/-- A physical neighborhood of an open-bank point misses the outer crosscut,
and any point of the closed cap there is either interior or on the genuine
open bank. -/
theorem bank_neighborhood {C : Cap} (hC : C.valid) {x : ℝ} (hx : x ∈ Ioo C.l C.r) :
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧ ∀ z ∈ O ∩ closure (onSphere C.inside),
      z ∈ onSphere C.inside ∨ ∃ y ∈ Ioo C.l C.r, z = realPt y := by
  let U := {z : ℂ | z.re ∈ Ioo C.l C.r}
  let O := C.edge.traceᶜ ∩ pt '' U
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_re
  refine ⟨O,(N37_3.isCompact_trace C.edge).isClosed.isOpen_compl.inter
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU),
    ⟨base_not_mem_edge hC hx,⟨(x : ℂ),by simpa [U] using hx,rfl⟩⟩,?_⟩
  intro z hz
  by_cases h : z ∈ onSphere C.inside
  · exact Or.inl h
  · have hfr : z ∈ frontier (onSphere C.inside) := by
      rw [frontier,(isOpen_onSphere C.inside).interior_eq]
      exact ⟨hz.2,h⟩
    rw [frontier_of_valid hC] at hfr
    rcases hfr with hE | ⟨y,hy,rfl⟩
    · exact (hz.1.1 hE).elim
    · obtain ⟨w,hw,he⟩ := hz.1.2
      have hw' : w = (y : ℂ) := OnePoint.coe_injective he
      subst w
      exact Or.inr ⟨y,by simpa [U] using hw,rfl⟩

/-- On the common physical neighborhood a pair of receiving charts has the
same real-contact set, and each real contact reads the prescribed bank
weight. -/
theorem genuine_visits {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) :
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧ ∀ z ∈ O ∩ closure (onSphere C.inside),
      (A.f z ∈ half ∧ B.f z ∈ half) ∨
      ∃ y ∈ Ioo C.l C.r, z = realPt y ∧
        (∃ a ∈ s.ray, A.f z = realPt a ∧ a ∉ A.w.marks ∧ A.w.cum s |a| = v) ∧
        (∃ b ∈ s.ray, B.f z = realPt b ∧ b ∉ B.w.marks ∧ B.w.cum s |b| = v) := by
  obtain ⟨O,hO,hxO,hgeom⟩ := bank_neighborhood hC hx
  refine ⟨O,hO,hxO,?_⟩
  intro z hz
  rcases hgeom z hz with hi | ⟨y,hy,rfl⟩
  · exact Or.inl ⟨hA.2.2.2.1 hi,hB.2.2.2.1 hi⟩
  · exact Or.inr ⟨y,hy,rfl,hA.2.2.2.2.2.2.2.2 y hy,hB.2.2.2.2.2.2.2.2 y hy⟩

end IGBlueprint.Lib.N4_6GenuineBank
