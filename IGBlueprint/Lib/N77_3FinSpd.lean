import IGBlueprint.Lib.N77_3FinTos
import IGBlueprint.Lib.N63_6FinCut

/-!
# Node 77.3: the chord of a ready word lands close to a middle path

`side_zero`: the restarted word has the sum zero at the points which the chart maps to the sides of the path.
`fd_pts`: the points of a path are close to the points of a close path. `disk_of`: a path up to its exit from a disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (loc realPt_not_half realPt_mem finish_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => unitInterval

/-- **Step 1.** -/
theorem side_zero : SideZero := by
  intro w a T s x hr hw h0 hT hx hh
  obtain ⟨W, -, hd, -, -, b3, b4, b5⟩ := hr.alive h0 hT
  have hg := hr.geo h0 hT
  have ho := b5 hw
  rw [b4] at ho ⊢
  rw [N8_2Fin.cum_pushed]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  refine ite_eq_right fun hle => ?_
  have hp1 : 0 ≤ s.sign * loc s W T p.1 := by
    have hm : (loc s W T p.1, p.2) ∈ (N7_3Fin.pushed w W T).atSide s := by
      rw [N7_3Fin.atSide_pushed]; exact List.mem_map.2 ⟨p, hp, rfl⟩
    exact side_nonneg ho hm
  rw [abs_side hp1, abs_side (le_of_lt hx)] at hle
  have hc : ContinuousAt (fun r : ℝ => a.zipChart T (realPt (s.sign * r))) (s.sign * x) :=
    (hg.cont.comp_continuous (cont_real.comp (continuous_const.mul continuous_id)) fun r => realPt_mem _).continuousAt
  have hxx : s.sign * (s.sign * x) = x := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have h1 : ∀ᶠ r in 𝓝 (s.sign * x), a.zipChart T (realPt (s.sign * r)) ∈ half :=
    hc.eventually (N1_1.isOpen_half.mem_nhds (by simpa only [hxx] using hh))
  have h1' : ∀ᶠ r in 𝓝[>] (s.sign * x), a.zipChart T (realPt (s.sign * r)) ∈ half := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, h2, h3⟩ := (h1'.and self_mem_nhdsWithin).exists
  obtain ⟨z, -, h4, h5⟩ := hd.surj (s := s) (m := p.1) (y := s.sign * r) (side_nonneg hw hp) (by
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hle.trans_lt h3)
  have h6 := b3 z h4
  rw [h5] at h6
  rw [h6] at h2
  exact realPt_not_half z h2

/-- The points of a path which is close to a beginning of `c`. -/
theorem fd_pts {c b : Curve} {s δ : ℝ} (hs : s ∈ 𝕀) (h : (c.part 0 s).fd b < δ) :
    (∀ p ∈ b.trace, ∃ t ∈ Icc 0 s, dist p (c.run t) < δ) ∧ dist b.finish (c.run s) < δ := by
  have hr : ∀ u ∈ 𝕀, (c.part 0 s).run u = c.run (s * u) := fun u hu => N17_1Fin.part_run c hs hu
  constructor
  · obtain ⟨e, he⟩ := fd_match h
    rintro _ ⟨u, hu, rfl⟩
    have h1 := he (e.symm ⟨u, hu⟩)
    rw [e.apply_symm_apply, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe, hr _ (e.symm ⟨u, hu⟩).2] at h1
    refine ⟨s * (e.symm ⟨u, hu⟩ : 𝕀), ⟨mul_nonneg hs.1 (e.symm ⟨u, hu⟩).2.1, mul_le_of_le_one_right hs.1 (e.symm ⟨u, hu⟩).2.2⟩, ?_⟩
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt h1
  · have h1 := (N17_2Ends.sdist_finish_le (c.part 0 s) b).trans_lt h
    rw [N31_6.finish_part] at h1
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt h1

/-- A path up to its exit from a disk. -/
theorem disk_of {X : Curve} {ρ : ℝ} (hρ : 0 < ρ) (h0 : X.start = pt 0) : (X.through (circ ρ)).trace ⊆ disk ρ := by
  have hT := N15_3G1Cut.firstTime_mem X (circ ρ)
  have hc := N17_2Window.continuous_run X
  have h1 : ∀ t ∈ Ico 0 (X.firstTime (circ ρ)), X.run t ∈ disk ρ := fun t ht => by
    have h2 : X.run t ∉ circ ρ := fun h =>
      absurd (N15_3G1Cut.firstTime_le ⟨ht.1, ht.2.le.trans hT.2⟩ h) (not_le.2 ht.2)
    exact image_mono ball_subset_closedBall (not_not.1 h2)
  rw [N6_3Fin.trace_through]
  rintro _ ⟨t, ht, rfl⟩
  rcases hT.1.eq_or_lt with h2 | h2
  · have : t = 0 := le_antisymm (h2 ▸ ht.2) ht.1
    rw [this, show X.run 0 = pt 0 from h0]
    exact pt_disk.2 (by rw [norm_zero]; exact hρ.le)
  · have h3 : t ∈ closure (Ico 0 (X.firstTime (circ ρ))) := by rw [closure_Ico h2.ne]; exact ht
    exact (disk_closed ρ).closure_subset_iff.2 (image_subset_iff.2 h1)
      ((image_closure_subset_closure_image hc) ⟨t, h3, rfl⟩)

end IGBlueprint.Lib.N77_3Fin.Sup
