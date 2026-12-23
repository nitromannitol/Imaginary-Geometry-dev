import IGBlueprint.Lib.N65_3FinBiE

/-!
# Node 65.3, `PortStep`: charts of the half-plane which are good up to the reals

`Pchart F α`: a chart of the open half-plane into itself, continuous up to the boundary, with the lift `α`. The chart `Fo c` of a cut is one (`pchart_Fo`).
`Pchart.land`: near a real point at which the chart carries the reals along a passage, it satisfies `Land` and the passage is a `Wall` (the proof is the one of `land_joint`).
`Pchart.low`: the turns of the angle go into the lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_7Fin (Fo ta)
open IGBlueprint.Lib.N61_3Fin (Ag)

/-- A chart of the half-plane into itself, continuous up to the boundary. -/
structure Pchart (F : SphereMap) (α : ℂ → ℝ) : Prop where
  cont : ContinuousOn F (closure half)
  uni : IsUniformization F half (F '' half)
  sub : F '' half ⊆ half
  lift : Lift H (localCoord F) α

/-- **The chart of a cut.** -/
theorem pchart_Fo {c : OneCut} (hc : N49_1Fin.Cu c) : Pchart (Fo c) (ta c) := by
  obtain ⟨h1, h2, h3, -⟩ := N57_2Fin.out_chart hc
  exact ⟨N63_7Fin.Fo_cont hc, h1, h2, h3⟩

namespace Pchart

variable {F : SphereMap} {α : ℂ → ℝ} (h : Pchart F α)
include h

theorem pt_ {z : ℂ} (hz : z ∈ H) : F (pt z) = pt (localCoord F z) := (N59_1Fin.half_val (h.sub ⟨_, ⟨z, hz, rfl⟩, rfl⟩)).symm

theorem maps : MapsTo (localCoord F) H H := fun z hz => by
  obtain ⟨w, hw, e⟩ := h.sub ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [h.pt_ hz] at e
  have h1 : w = localCoord F z := N62_8Fin.pt_inj e
  exact (h1 ▸ hw : localCoord F z ∈ H)

theorem diff : DifferentiableOn ℂ (localCoord F) H := fun z hz =>
  (h.uni.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [h.pt_ hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

theorem inj : InjOn (localCoord F) H := fun z hz w hw e =>
  N62_8Fin.pt_inj (h.uni.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [h.pt_ hz, h.pt_ hw]; exact congrArg pt e))

/-- **The field in the chart**, with an angle. -/
theorem low (k c φ : ℝ) (g : HField) : shift (coordField hWin (localCoord F) α (chi k) g) ((φ + c) * chi k) =
    coordField hWin (localCoord F) (fun z => α z - c) (chi k) (shift g (φ * chi k)) := by
  have h2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := localCoord F) (g := fun z => -chi k * α z)
    (g' := fun z => -chi k * (α z - c)) h.diff h.inj h.maps (continuousOn_const.mul h.lift.1) (φ * chi k)
    (-(c * chi k)) (fun z _ => by ring) g
  refine Eq.trans ?_ h2.symm
  unfold coordField
  congr 1; ring

/-- **The chart near a real point with a wall.** -/
theorem land {R : Passage} {σ : Side} {x₁ δ : ℝ} {b : ℝ → ℝ} (hδ : 0 < δ)
    (hloc : R.localArc (b x₁)) (b1 : ContinuousOn b (Ioo (x₁ - δ) (x₁ + δ))) (b2 : StrictMonoOn (fun y => σ.opp.sign * b y) (Ioo (x₁ - δ) (x₁ + δ)))
    (b3 : ∀ y ∈ Ioo (x₁ - δ) (x₁ + δ), pt (R.pos (b y)) = F (realPt y)) :
    ∃ δ' > 0, Land hWin (localCoord F) α x₁ δ' ∧ Wall (localCoord F) R σ x₁ δ' b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set f := F with hf
  have hx : x₁ ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, l1, l2, l3, -⟩ := hloc
  obtain ⟨e, he, h5⟩ := Metric.eventually_nhds_iff.1 ((b1.continuousAt (Ioo_mem_nhds hx.1 hx.2)).eventually
    (Icc_mem_nhds (show b x₁ - η < b x₁ by linarith) (show b x₁ < b x₁ + η by linarith)))
  set δ' := min e δ with hδ'
  have hδ0 : 0 < δ' := lt_min he hδ
  have hsub : Ioo (x₁ - δ') (x₁ + δ') ⊆ Ioo (x₁ - δ) (x₁ + δ) :=
    Ioo_subset_Ioo (by linarith [min_le_right e δ]) (by linarith [min_le_right e δ])
  have hb : ∀ y ∈ Ioo (x₁ - δ') (x₁ + δ'), b y ∈ Icc (b x₁ - η) (b x₁ + η) := fun y hy => h5 (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1, min_le_left e δ], by linarith [hy.2, min_le_left e δ]⟩)
  have hinH : ∀ z ∈ H, f (pt z) ∈ half := fun z hz => h3 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hfin : ∀ z ∈ near x₁ δ', f (pt z) ≠ pole := by
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact half_pole (hinH z hz)
    · show f (realPt y) ≠ pole
      rw [← b3 y (hsub hy)]; exact OnePoint.coe_ne_infty _
  have hcl : ∀ z ∈ near x₁ δ', pt z ∈ closure half := by
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨z, hz, rfl⟩
    · exact frontier_subset_closure (N47_2Fin.realPt_front y)
  have hval : ∀ {z}, z ∈ near x₁ δ' → pt (localCoord f z) = f (pt z) := fun {z} hz => by
    show pt (value (f (pt z))) = _
    have := hfin z hz
    induction hq : f (pt z) using OnePoint.rec with
    | infty => exact absurd hq this
    | coe w => rfl
  have hreal : ∀ y ∈ Ioo (x₁ - δ') (x₁ + δ'), localCoord f (y : ℝ) = R.pos (b y) := fun y hy =>
    OnePoint.coe_injective ((hval (Or.inr ⟨y, hy, rfl⟩)).trans (b3 y (hsub hy)).symm)
  have hpU : pole ∉ f '' half := fun h => half_pole (h3 h) rfl
  have hbd : ∀ y ∈ Ioo (x₁ - δ') (x₁ + δ'), f (realPt y) ∉ f '' half := fun y hy =>
    N14_2Fin.boundary_notMem hpU ⟨h2, h1⟩ (hfin _ (Or.inr ⟨y, hy, rfl⟩))
  refine ⟨δ', hδ0, ⟨hδ0, fun z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_, h4⟩, ⟨b1.mono hsub, b2.mono hsub, fun y hy => ⟨l1 (hb y hy), hreal y hy⟩⟩⟩
  · have c1 : ContinuousWithinAt (fun z : ℂ => f (pt z)) (near x₁ δ') z :=
      (h1 _ (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => f (pt z)) (N4_5.continuousAt_value (hfin z hz)) c1
  · have key : ∀ z ∈ H, ∀ y ∈ Ioo (x₁ - δ') (x₁ + δ'), localCoord f z ≠ localCoord f (y : ℝ) := fun z hz y hy h => by
      have h6 := congrArg pt h
      rw [hval (Or.inl hz), hval (Or.inr ⟨y, hy, rfl⟩)] at h6
      exact hbd y hy ⟨_, ⟨z, hz, rfl⟩, h6⟩
    rintro z (hz | ⟨y, hy, rfl⟩) w (hw | ⟨y', hy', rfl⟩) h
    · have h6 := congrArg pt h
      rw [hval (Or.inl hz), hval (Or.inl hw)] at h6
      exact OnePoint.coe_injective (h2.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h6)
    · exact absurd h (key z hz y' hy')
    · exact absurd h.symm (key w hw y hy)
    · rw [hreal y hy, hreal y' hy'] at h
      have h6 := l3 (hb y hy) (hb y' hy') h
      have h7 := b2.injOn (hsub hy) (hsub hy') (show σ.opp.sign * b y = σ.opp.sign * b y' by rw [h6])
      rw [h7]
  · exact (h2.2.2.2.2 z ⟨z, hz, rfl⟩ (half_pole (hinH z hz))).differentiableWithinAt
  · obtain ⟨w, hw, e⟩ := hinH z hz
    show value (f (pt z)) ∈ H
    rw [← e]; exact hw

end Pchart

/-- Fields which agree stay so after a shift. -/
theorem ag_shift {O : Set ℂ} {g h : HField} (h1 : Ag O g h) (c : ℝ) : Ag O (shift g c) (shift h c) := fun ψ hψ => by
  rw [N21_2Fin.shift_apply, N21_2Fin.shift_apply, h1 ψ hψ]

end IGBlueprint.Lib.N65_3Fin
