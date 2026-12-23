import IGBlueprint.Lib.N65_3FinWal
import IGBlueprint.Lib.N64_3FinCha
import IGBlueprint.Lib.N14_2FinReturn

/-!
# Node 65.3: the cell chart is good up to the reals near the joint

`land_joint`: the chart `outChart d` of the cell, read in coordinates, satisfies `Land` near the landing point, and the ray along the old bank is a `Wall`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)

theorem half_pole {p : Sph} (h : p ∈ half) : p ≠ pole := by obtain ⟨z, -, rfl⟩ := h; exact OnePoint.coe_ne_infty z

/-- **The cell chart at the landing point.** -/
theorem land_joint {d : Fusion} (hC : Ck d.u (Fusion.r d).W (Fusion.time d)) {R : Passage} {σ : Side} {x₁ δ : ℝ} {b : ℝ → ℝ} (hδ : 0 < δ)
    (hloc : R.localArc (b x₁)) (b1 : ContinuousOn b (Ioo (x₁ - δ) (x₁ + δ))) (b2 : StrictMonoOn (fun y => σ.opp.sign * b y) (Ioo (x₁ - δ) (x₁ + δ)))
    (b3 : ∀ y ∈ Ioo (x₁ - δ) (x₁ + δ), pt (R.pos (b y)) = N64_3Fin.outChart d (realPt y)) :
    ∃ δ' > 0, Land hWin (localCoord (N64_3Fin.outChart d)) (N64_3Fin.outLift d) x₁ δ' ∧ Wall (localCoord (N64_3Fin.outChart d)) R σ x₁ δ' b := by
  obtain ⟨-, -, -, h1, h2, h3, h4, -, -⟩ := N64_3Fin.chartStep d hC
  set f := N64_3Fin.outChart d with hf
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

end IGBlueprint.Lib.N65_3Fin
