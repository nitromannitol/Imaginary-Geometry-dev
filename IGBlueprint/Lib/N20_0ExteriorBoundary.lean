import IGBlueprint.Lib.N20_0ExteriorTip

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A boundary access of a generated radial chain is on the unit circle or on
the finite radial trace. -/
theorem radialInv_boundary_mem_trace_or_circle {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D) (hzD : z ∉ D) :
    radialInv W t z ∉ D ∨ ∃ u ∈ Icc 0 t, radialInv W t z = radialTip W u := by
  let R := radialDomain W t
  let K := radialTip W '' Icc 0 t
  let F := radialInv W t
  have hw := RadSew.contW hW t
  have hbij := RadGen.bijOn_radialInv hw
  have him : F '' D = R := hbij.image_eq
  have hR : R = connectedComponentIn (D \ K) 0 := hg.2.2.2.2.2
  have hf : F z ∈ closure R := by
    rw [← him]
    exact ((hg.1 z hz).mono subset_closure).mem_closure_image hz
  have hnot : F z ∉ R := him ▸ RadSew.not_mem_image_of_frontier hg.1 hbij.injOn
    (fun _ hs ho => RadGen.isOpen_image_radialInv hw ho hs) hz hzD
  by_cases hD : F z ∈ D
  · right
    by_contra! hK
    have hp : F z ∈ D \ K := ⟨hD, fun ⟨u, hu, he⟩ => hK u hu he.symm⟩
    have h0 : (0 : ℂ) ∈ R := radialInv_zero hw ▸ hbij.mapsTo (mem_ball_self one_pos)
    have hi : insert (F z) R ⊆ D \ K := insert_subset_iff.2
      ⟨hp, by rw [hR]; exact connectedComponentIn_subset _ _⟩
    have hc : IsPreconnected R := hR.symm ▸ isPreconnected_connectedComponentIn
    have hc' : IsPreconnected (insert (F z) R) := hc.subset_closure (subset_insert _ _)
      (insert_subset_iff.2 ⟨hf, subset_closure⟩)
    have hsub := hc'.subset_connectedComponentIn (mem_insert_of_mem _ h0) hi
    exact hnot (hR.symm ▸ hsub (mem_insert _ _))
  · exact Or.inl hD

/-- The frontier of a limiting exterior chart traces only the past ray, including
its entrance point. This makes the radial-domain boundary argument quantitative
at every earlier comparison cut. -/
theorem exterior_limit_boundary_mem_trace {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U)
    {F : ℝ → ℂ → ℂ} {η : ℝ → ℂ} (hη : ∀ t, η t = F t (cis (-U t)))
    (hF : ∀ t z, z ∈ closure D → z ≠ 0 → ‖F t z - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t)
    (hc : ∀ {s t : ℝ}, s ≤ t → ∀ z ∈ closure D, z ≠ 0 →
      F t z = F s (radialInv (exteriorDriver U s) (t - s).toNNReal z))
    {t : ℝ} {z : ℂ} (hz : z ∈ closure D) (hzD : z ∉ D) : F t z ∈ insert 0 (η '' Iic t) := by
  by_contra hnot
  have hval : 0 < ‖F t z‖ := norm_pos_iff.2 (fun h => hnot (h.symm ▸ mem_insert _ _))
  have hz₀ : z ≠ 0 := fun h => hzD (h ▸ mem_ball_self one_pos)
  have hlim : Tendsto (fun s : ℝ => 6 * Real.exp s) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (6 : ℝ)
  obtain ⟨s, hst, hs⟩ := ((eventually_le_atBot t).and (hlim.eventually (Iio_mem_nhds hval))).exists
  let u := (t - s).toNNReal
  let W := exteriorDriver U s
  let w := radialInv W u z
  have hW := continuous_exteriorDriver hU s
  have hgen := (hg s).2 u
  have hw := RadSew.radialInv_mem_closure hW hgen.1 hz
  have hw₀ := radialInv_nonzero_on_closure hW hgen hz hz₀
  have he : F t z = F s w := hc hst z hz hz₀
  rcases radialInv_boundary_mem_trace_or_circle hW hgen hz hzD with houter | ⟨v, hv, hv'⟩
  · have hw₁ : ‖w‖ = 1 := by
      have hu : ‖w‖ ≤ 1 := by
        change w ∈ closure (ball (0 : ℂ) 1) at hw
        rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hw
      exact hu.antisymm (le_of_not_gt fun h => houter (mem_ball_zero_iff.2 h))
    have hlead : ‖(Real.exp s : ℂ) / w‖ = Real.exp s := by
      rw [norm_div, hw₁, div_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hl : ‖F s w‖ ≤ 6 * Real.exp s := calc
      _ = ‖(F s w - (Real.exp s : ℂ) / w) + (Real.exp s : ℂ) / w‖ := by rw [sub_add_cancel]
      _ ≤ ‖F s w - (Real.exp s : ℂ) / w‖ + ‖(Real.exp s : ℂ) / w‖ := norm_add_le _ _
      _ ≤ 6 * Real.exp s := by linarith [hF s w hw hw₀, hlead]
    rw [← he] at hl
    exact (not_lt_of_ge hl) hs
  · let b := s + (v : ℝ)
    have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
    have hvt : (v : ℝ) ≤ t - s := hu ▸ NNReal.coe_le_coe.2 hv.2
    have hsb : s ≤ b := by dsimp [b]; linarith [v.2]
    have hbt : b ≤ t := by dsimp [b]; linarith
    have hb : (b - s).toNNReal = v := by
      rw [show b - s = (v : ℝ) by dsimp [b]; ring, Real.toNNReal_coe]
    have hcircle : cis (-U b) ∈ closure D := RadSew.mem_closure_D_cis _
    have hcircle₀ : cis (-U b) ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact zero_lt_one)
    have key := hc hsb (cis (-U b)) hcircle hcircle₀
    rw [hb] at key
    have hv'' : w = radialInv W v (cis (-U b)) := hv'
    rw [he, hv'', ← key, ← hη] at hnot
    exact hnot (mem_insert_of_mem _ ⟨b, mem_Iic.2 hbt, rfl⟩)

/-- An open connected image with frontier in the removed trace is the component
of each one of its points. -/
theorem component_eq_of_frontier {S : Type} [TopologicalSpace S] {T O : Set S} {p : S}
    (hO : IsOpen O) (hc : IsPreconnected O) (hp : p ∈ O) (hsub : O ⊆ Tᶜ)
    (hfront : frontier O ⊆ T) : O = connectedComponentIn Tᶜ p := by
  apply Subset.antisymm (hc.subset_connectedComponentIn hp hsub)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩ ?_
  intro z hz
  by_contra hn
  have hzf : z ∈ frontier O := by rw [frontier, hO.interior_eq]; exact ⟨hz.1, hn⟩
  exact (connectedComponentIn_subset _ _ hz.2) (hfront hzf)

end IGBlueprint.Lib.N20_0
