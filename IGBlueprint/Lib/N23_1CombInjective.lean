import IGBlueprint.Lib.N23_1CoverFold
import IGBlueprint.Lib.N23_1Comb

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N23_1
open QuantumZipper (H Hbar)

/-- Repeated values of a lifted inverse boundary chart must enclose
an access to a terminal slit tip. The two unbounded sides of the
spine cannot be contained in the finite interval inside the fold. -/
theorem cover_boundary_repeat_encloses_tip {F : ℂ → ℂ} {U : Set ℂ}
    {B : ℝ → ℂ} {γ : ℤ → ℝ → ℂ} {a tip : ℤ → ℝ}
    (hBc : Continuous B) (hBi : Function.Injective B)
    (hBuL : ∀ b : ℝ, ¬ IsBounded (B '' Iio b)) (hBuR : ∀ b : ℝ, ¬ IsBounded (B '' Ioi b))
    (hγc : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (hγi : ∀ j, InjOn (γ j) (Icc 0 1))
    (hroot : ∀ j, γ j 0 = B (a j)) (hai : Function.Injective a)
    (hγB : ∀ j, Disjoint (γ j '' Ioc 0 1) (range B))
    (hpair : Pairwise fun j k => Disjoint (γ j '' Icc 0 1) (γ k '' Icc 0 1))
    (hc : ContinuousOn F Hbar) (hd : DifferentiableOn ℂ F H) (hb : BijOn F H U)
    (hmap : MapsTo F Hbar Hbar) (hUo : IsOpen U) (hUH : U ⊆ H)
    (hE : IsClosed (SpineSet B γ)) (hEH : SpineSet B γ ⊆ Hbar)
    (hfr : frontier U ⊆ SpineSet B γ) (hED : SpineSet B γ ⊆ Uᶜ)
    (hF : ∀ t : ℝ, F t ∈ SpineSet B γ)
    (hInf : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ))
    (htip : ∀ j, F (tip j : ℂ) = γ j 1)
    {x y : ℝ} (hxy : x < y) (hxyF : F x = F y) : ∃ j, tip j ∈ Ioo x y := by
  let E := SpineSet B γ
  let q := F x
  have hq : q ∈ E := hF x
  have hnconst := QuantumZipper.CA.Car.not_forall_eq_const_Ioo hd hb.injOn (fun _ _ => rfl) hc hxy q
  push_neg at hnconst
  obtain ⟨t,ht,htq⟩ := hnconst
  have htE : F t ∈ E \ {q} := ⟨hF t,htq⟩
  have havoid (z : ℂ) (hz : unboundedReach E q z) : F t ≠ z := by
    obtain ⟨Z,hZc,hZu,hZ,hzZ⟩ := hz
    rcases cover_fold hc hd hb hmap hUo hUH hE hEH hfr hED hInf hxy rfl hxyF.symm hZ hZc with h | h
    · intro he
      exact h t ht (he ▸ hzZ)
    · exact (hZu h.2).elim
  rcases spine_deleted_portions hBc hBi hBuL hBuR hγc hγi hroot hai hγB hpair hq with h | h
  · exact (havoid (F t) (h _ htE) rfl).elim
  · obtain ⟨j,r,hr,hqr,hZc,hZ,hreach⟩ := h
    have htZ : F t ∈ γ j '' Ioc r 1 := (hreach _ htE).resolve_right fun h => havoid _ h rfl
    rcases cover_fold hc hd hb hmap hUo hUH hE hEH hfr hED hInf hxy rfl hxyF.symm hZ hZc with h | h
    · exact (h t ht htZ).elim
    · have hjZ : F (tip j : ℂ) ∈ γ j '' Ioc r 1 := by rw [htip]; exact ⟨1,⟨hr.2,le_rfl⟩,rfl⟩
      have hjI : tip j ∈ Icc x y := by by_contra hn; exact h.1 (tip j) hn hjZ
      have hjq : F (tip j : ℂ) ≠ q := (hZ hjZ).2
      refine ⟨j,lt_of_le_of_ne hjI.1 ?_,lt_of_le_of_ne hjI.2 ?_⟩
      · intro he; exact hjq (by rw [←he])
      · intro he; exact hjq (by rw [he]; exact hxyF.symm)

end IGBlueprint.Lib.N23_1
