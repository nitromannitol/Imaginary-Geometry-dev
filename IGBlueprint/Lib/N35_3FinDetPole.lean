import IGBlueprint.Lib.N35_3FinDetOrd

/-!
# Node 35.3: a cut at which `∞` and the interior target are still together

The cut has a finite radial time, and a half disc at the point `1` is still in the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The inverse of the chart `diskToHalf v` on the half plane. -/
theorem diskChart35 {v : ℂ} (hv : v ∈ H) {z : ℂ} (hz : z ∈ H) :
    z - star v ≠ 0 ∧ (z - v)/(z - star v) ∈ D ∧
      diskToHalf v (pt ((z - v)/(z - star v))) = pt z ∧
      (z - v)/(z - star v) - 1 = (star v - v)/(z - star v) := by
  have hv0 : 0 < v.im := hv
  have h2 : 0 < z.im := hz
  have hden : z - star v ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im (sub_eq_zero.1 h)
    simp at h1
    linarith
  have hm : ‖(z - v)/(z - star v)‖ < 1 := by
    have h3 : ‖z - v‖ < ‖z - star v‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [mul_pos h2 hv0]
    rw [norm_div]
    exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) h3)).2 h3
  have h1 : (z - v)/(z - star v) ≠ 1 := by
    intro h
    rw [h, norm_one] at hm
    exact lt_irrefl _ hm
  have h3 : v - star v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h4 : 1 - (z - v)/(z - star v) = (v - star v)/(z - star v) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  refine ⟨hden, mem_ball_zero_iff.2 hm, ?_, ?_⟩
  · rw [diskToHalf_coe35 _ _ h1]
    congr 1
    rw [h4, div_eq_iff (div_ne_zero h3 hden)]
    field_simp
    ring
  · rw [← neg_sub, h4, ← neg_div, neg_sub]

theorem cutParamPole35 : CutParamPole35 := by
  intro r hr u hu t ht hav
  obtain ⟨hm, hc⟩ := map_path35 r hr u hu
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  obtain ⟨x, hx⟩ := hsur ⟨t, ht⟩
  have htx : (φ x : ℝ) = t := by rw [hx]
  have hpart : (r.path.map (diskToHalf u)).part 0 t
      = Curve.ofFun (fun s => diskToHalf u (diskPath35 r ((x:ℝ) * s))) := by
    rw [hm, ← htx, part_zero_ofFun35 hc hmo hsur hφ x]
    rfl
  obtain ⟨hpB, huB, A, ⟨z0, hz0, hA⟩, hpA, huA⟩ := hav
  have hGc : ContinuousOn (fun s => diskToHalf u (diskPath35 r ((x:ℝ) * s))) unitInterval :=
    hc.comp (continuous_const.mul continuous_id).continuousOn
      fun s hs => ⟨mul_nonneg x.2.1 hs.1, mul_le_one₀ x.2.2 hs.1 hs.2⟩
  have htr : ((r.path.map (diskToHalf u)).part 0 t).trace
      = (fun s => diskToHalf u (diskPath35 r ((x:ℝ) * s))) '' unitInterval := by
    rw [hpart, N5_2.trace_ofFun hGc]
  have hx1 : (x:ℝ) < 1 := by
    refine lt_of_le_of_ne x.2.2 fun h => huB ?_
    rw [htr]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    show diskToHalf u (diskPath35 r ((x:ℝ) * 1)) = pt u
    rw [mul_one, h, diskPath35, if_neg (lt_irrefl _), diskToHalf_zero35]
  have h1x : 0 < 1 - (x:ℝ) := by linarith
  set τ : ℝ≥0 := ((x:ℝ)/(1-x)).toNNReal with hτ
  have hτr : (τ:ℝ) = (x:ℝ)/(1-x) := Real.coe_toNNReal _ (div_nonneg x.2.1 h1x.le)
  have hxτ : (τ:ℝ)/(1+τ) = x := by
    rw [hτr]
    have : 1 + (x:ℝ)/(1-x) = 1/(1-x) := by
      field_simp
      ring
    rw [this]
    field_simp
  have hcut : (r.path.map (diskToHalf u)).part 0 t = radialCut35 r u τ := by
    rw [hpart, (radialCut_eq35 r hr u hu τ).2, hxτ]
  refine ⟨τ, hcut, ?_⟩
  have hB : IsCompact ((r.path.map (diskToHalf u)).part 0 t).trace := by
    rw [htr]
    exact isCompact_Icc.image_of_continuousOn hGc
  have htipB : ∀ s ∈ Icc (0:ℝ≥0) τ,
      diskToHalf u (pt (r.tip s)) ∈ ((r.path.map (diskToHalf u)).part 0 t).trace := by
    intro s hs
    rw [hcut, trace_radialCut35 hr hu]
    exact ⟨r.tip s, ⟨s, hs, rfl⟩, rfl⟩
  set B := ((r.path.map (diskToHalf u)).part 0 t).trace with hBdef
  -- the target is in the component itself
  have hO : IsOpen (H ∩ (fun z : ℂ => pt z) ⁻¹' Bᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (hB.isClosed.isOpen_compl.preimage OnePoint.continuous_coe)
  have huA' : pt u ∈ A := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO u ⟨hu, huB⟩
    have hopen : IsOpen ((fun z : ℂ => pt z) '' ball u ε) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 huA _ hopen ⟨u, mem_ball_self hε, rfl⟩
    have hpre : IsPreconnected ((fun z : ℂ => pt z) '' ball u ε) :=
      (convex_ball u ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hsub : (fun z : ℂ => pt z) '' ball u ε ⊆ half \ B := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, (hball hz).1, rfl⟩, (hball hz).2⟩
    have hy3 : y ∈ connectedComponentIn (half \ B) z0 := hA ▸ hy2
    have h5 := hpre.subset_connectedComponentIn hy1 hsub
    rw [← connectedComponentIn_eq hy3, ← hA] at h5
    exact h5 ⟨u, mem_ball_self hε, rfl⟩
  have hAsub : A ⊆ half \ B := hA ▸ connectedComponentIn_subset _ _
  have hApre : IsPreconnected A := hA ▸ isPreconnected_connectedComponentIn
  set C : Set ℂ := (fun z : ℂ => pt z) ⁻¹' A with hC
  have hCpre : IsPreconnected C := by
    refine hApre.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap fun p hp => ?_
    obtain ⟨z, _, hz⟩ := (hAsub hp).1
    exact ⟨z, hz⟩
  have hCH : ∀ z ∈ C, z ∈ H := by
    intro z hz
    obtain ⟨z', hz', he⟩ := (hAsub hz).1
    exact OnePoint.coe_injective he ▸ hz'
  set m : ℂ → ℂ := fun z => (z - u)/(z - star u) with hmdef
  set T : Set ℂ := radialTip r.W '' Icc 0 τ with hT
  have hsub : m '' C ⊆ D \ T := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, h1, h2, -⟩ := diskChart35 hu (hCH z hz)
    refine ⟨h1, ?_⟩
    rintro ⟨s, hs, hse⟩
    have h3 := htipB s hs
    have h4 : r.tip s = m z := hse
    rw [h4, show diskToHalf u (pt (m z)) = pt z from h2] at h3
    exact (hAsub hz).2 h3
  have hmc : ContinuousOn m C := fun z hz =>
    ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (diskChart35 hu (hCH z hz)).1).continuousWithinAt
  -- the half disc at `1`
  have hone : diskToHalf u (pt 1) = pole := by
    change (if (1:ℂ) = 1 then pole else _) = pole
    exact if_pos rfl
  have hopen1 : IsOpen {d : ℂ | diskToHalf u (pt d) ∉ B} :=
    hB.isClosed.isOpen_compl.preimage
      ((N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen1 1
    (show diskToHalf u (pt 1) ∉ B by rw [hone]; exact hpB)
  refine ⟨η, hη, ?_⟩
  have hNsub : ball (1:ℂ) η ∩ D ⊆ D \ T := by
    rintro d ⟨hd, hdD⟩
    refine ⟨hdD, ?_⟩
    rintro ⟨s, hs, hse⟩
    have h3 := htipB s hs
    have h4 : r.tip s = d := hse
    rw [h4] at h3
    exact hball hd h3
  have hNpre : IsPreconnected (ball (1:ℂ) η ∩ D) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  -- it meets the component, because `∞` is in the closure
  obtain ⟨d, hdN, hdC⟩ : ∃ d, d ∈ ball (1:ℂ) η ∩ D ∧ d ∈ m '' C := by
    set R : ℝ := ‖u‖ + ‖star u - u‖/η with hR
    have hKo : IsOpen ((fun z : ℂ => pt z) '' closedBall 0 R)ᶜ :=
      ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hpA _ hKo (by
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz)
    obtain ⟨z, hz, rfl⟩ := (hAsub hy2).1
    obtain ⟨h0, h1, -, h3⟩ := diskChart35 hu hz
    refine ⟨m z, ⟨?_, h1⟩, ⟨z, hy2, rfl⟩⟩
    rw [mem_ball, dist_eq_norm]
    show ‖(z - u)/(z - star u) - 1‖ < η
    have hzR : R < ‖z‖ := by
      by_contra h
      exact hy1 ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    have h5 : ‖star u - u‖/η < ‖z - star u‖ := by
      have := norm_sub_norm_le z (star u)
      rw [norm_star] at this
      linarith
    rw [h3, norm_div, div_lt_iff₀ (norm_pos_iff.2 h0)]
    rwa [div_lt_iff₀ hη, mul_comm] at h5
  have h0 : (0:ℂ) ∈ m '' C := ⟨u, huA', by simp [hmdef]⟩
  have hU : IsPreconnected (m '' C ∪ ball (1:ℂ) η ∩ D) :=
    IsPreconnected.union d hdC hdN (hCpre.image m hmc) hNpre
  have h6 := hU.subset_connectedComponentIn (Or.inl h0) (union_subset hsub hNsub)
  have hgen := (hr.2.1.2 τ (by rw [hr.1]; exact ENNReal.coe_lt_top)).2.2.2.2.2
  show _ ⊆ radialDomain r.W τ
  rw [hgen]
  exact subset_union_right.trans h6

end IGBlueprint.Lib.N35_3
