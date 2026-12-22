import IGBlueprint.Lib.N6_3LandCore

/-!
# Node 6.3: the landing interval and the launch neighbourhood of the corridor

IG.tex 2394-2398, in the excursion disk chart of the first line `c` over `y` (a right pocket `p`
with `p.chart (realPt 1) = realPt y`):

* `exists_landing_interval`: an open interval `J ⊆ (-∞, -1)` whose chart image (after the shift by
  the launch point `1`) lies in the chosen subarc `c.run '' (q1, q2)`; the opposite real ray is
  sent onto the open arc of the pocket, and `c` is simple.
* `exists_launch_nbhd`: a neighbourhood `U` of the launch whose real points are sent by the
  shifted chart to real points on the right of `0` and, moved back to `y`, off `I = [-M, y-e]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N6_3LandSet
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2L

/-- **The landing interval.** -/
theorem exists_landing_interval {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right)
    (hcs : c.Simple) {q1 q2 : ℝ} (h1 : p.first < q1) (h12 : q1 < q2) (h2 : q2 < p.last) :
    ∃ J : Set ℝ, IsOpen J ∧ IsConnected J ∧ J ⊆ Iio (-1) ∧
      ∀ j ∈ J, ∃ r ∈ Ioo q1 q2, p.chart (realPt (j + 1)) = c.run r := by
  have hf0 : 0 ≤ p.first := hp.1
  have hfl : p.first < p.last := hp.2.1
  have hl1 : p.last ≤ 1 := hp.2.2.1
  have hbank : bank p.chart p.side.opp = (p.arc c).openTrace := hp.2.2.2.2.2.2.2.1
  rw [Pocket.arc, N4_5B.openTrace_part hcs hf0 hfl hl1, hs] at hbank
  -- A point of the chosen subarc is the chart image of a point of the opposite ray.
  set r0 := (q1 + q2) / 2 with hr0
  have hr0m : r0 ∈ Ioo q1 q2 := ⟨by rw [hr0]; linarith, by rw [hr0]; linarith⟩
  have hd : 0 < p.last - p.first := sub_pos.2 hfl
  have hmem : c.run r0 ∈ bank p.chart Side.right.opp := by
    rw [hbank]
    refine ⟨(r0 - p.first) / (p.last - p.first), ⟨div_pos (by linarith [hr0m.1]) hd, ?_⟩, ?_⟩
    · rw [div_lt_one hd]
      linarith [hr0m.2]
    · congr 1
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']
      ring
  obtain ⟨_, ⟨z0, hz0, rfl⟩, hz0e⟩ := hmem
  have hz0n : z0 < 0 := by
    have h : (0 : ℝ) < Side.sign .left * z0 := hz0
    simp only [Side.sign] at h
    linarith
  -- The part of `c` outside the subarc is compact and misses `c.run r0`.
  set K := c.run '' (Icc 0 q1 ∪ Icc q2 1) with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run c)
  have hr0I : r0 ∈ unitInterval := ⟨by linarith [hr0m.1, h1, hf0], by linarith [hr0m.2, h2, hl1]⟩
  have hnK : c.run r0 ∉ K := by
    rintro ⟨r, hr, he⟩
    have hrI : r ∈ unitInterval := by
      rcases hr with hr | hr
      · exact ⟨hr.1, hr.2.trans (by linarith [h1, h2, hl1, h12])⟩
      · exact ⟨by linarith [hr.1, h12, h1, hf0], hr.2⟩
    have := hcs hrI hr0I he
    rcases hr with hr | hr
    · linarith [hr.2, hr0m.1]
    · linarith [hr.1, hr0m.2]
  -- Continuity of the chart along the real line.
  set g : ℝ → Sph := fun z => p.chart (realPt z) with hg
  have hgc : Continuous g :=
    (pocket_chart hp).1.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      (fun z => (N4_5B.realPt_mem_frontier z).1)
  have hopen : IsOpen (g ⁻¹' Kᶜ) := hKc.isClosed.isOpen_compl.preimage hgc
  have hz0K : z0 ∈ g ⁻¹' Kᶜ := by
    show p.chart (realPt z0) ∉ K
    rw [hz0e]
    exact hnK
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen z0 hz0K
  set δ' := min δ (-z0) with hδ'
  have hδ'p : 0 < δ' := lt_min hδ (by linarith)
  refine ⟨Ioo (z0 - δ' - 1) (z0 + δ' - 1), isOpen_Ioo, isConnected_Ioo (by linarith), ?_, ?_⟩
  · intro j hj
    have : δ' ≤ -z0 := min_le_right _ _
    exact lt_of_lt_of_le hj.2 (by linarith)
  · intro j hj
    have hzb : j + 1 ∈ Metric.ball z0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : δ' ≤ δ := min_le_left _ _
      constructor <;> linarith [hj.1, hj.2]
    have hnK' : g (j + 1) ∉ K := hball hzb
    have hneg : j + 1 ∈ Side.right.opp.ray := by
      show (0 : ℝ) < Side.sign .left * (j + 1)
      simp only [Side.sign]
      have : δ' ≤ -z0 := min_le_right _ _
      linarith [hj.2]
    have hb : g (j + 1) ∈ bank p.chart Side.right.opp := ⟨realPt (j + 1), ⟨j + 1, hneg, rfl⟩, rfl⟩
    rw [hbank] at hb
    obtain ⟨σ, hσ, hσe⟩ := hb
    set r := p.first + (p.last - p.first) * σ with hr
    have hrf : p.first < r := by
      rw [hr]
      nlinarith [hσ.1]
    have hrl : r < p.last := by
      rw [hr]
      nlinarith [hσ.2]
    refine ⟨r, ⟨?_, ?_⟩, hσe.symm⟩
    · by_contra hle
      exact hnK' ⟨r, Or.inl ⟨by linarith, not_lt.1 hle⟩, hσe⟩
    · by_contra hle
      exact hnK' ⟨r, Or.inr ⟨not_lt.1 hle, by linarith⟩, hσe⟩

/-- **The launch neighbourhood.** -/
theorem exists_launch_nbhd {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right)
    {y M e : ℝ} (h0 : p.chart (realPt 1) = realPt y) (he : 0 < e) :
    ∃ U : Region, U ∈ 𝓝 (pt 0) ∧ ∀ z ∈ U, z ∈ closure half → z ∉ half →
      translate ((1 : ℝ) : ℂ) z ∈ p.side.physicalRay ∧
        translate (y : ℂ) (embedAt p.chart 1 y z) ∉ realPt '' Icc (-M) (y - e) := by
  set G : Sph → Sph := fun z => translate (y : ℂ) (embedAt p.chart 1 y z) with hG
  have hGc : ContinuousOn G (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn
      ((N5_2.continuous_translate (-(y : ℂ))).comp_continuousOn ((pocket_chart hp).1.comp
        (N5_2.continuous_translate ((1 : ℝ) : ℂ)).continuousOn (translate_closure (by simp))))
  have hG0 : G (pt 0) = realPt y := by
    show translate (y : ℂ) (embedAt p.chart 1 y (pt 0)) = realPt y
    rw [embedAt_zero h0, N6_3LandCore.translate_pt_zero]
  set Iset := realPt '' Icc (-M) (y - e) with hI
  have hIc : IsClosed Iset :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hyI : realPt y ∉ Iset := by
    rintro ⟨x, hx, hxe⟩
    have : x = y := Complex.ofReal_injective (OnePoint.coe_injective hxe)
    linarith [hx.2]
  have hcl : pt 0 ∈ closure half := by
    have h := (N4_5B.realPt_mem_frontier 0).1
    rwa [show realPt 0 = pt 0 by simp [realPt]] at h
  have hV : G ⁻¹' Isetᶜ ∈ 𝓝[closure half] (pt 0) :=
    (hGc (pt 0) hcl).preimage_mem_nhdsWithin (hIc.isOpen_compl.mem_nhds (by rw [hG0]; exact hyI))
  obtain ⟨U1, hU1o, hU10, hU1⟩ := mem_nhdsWithin.1 hV
  set U2 : Region := pt '' Metric.ball (0 : ℂ) 1 with hU2
  have hU2o : IsOpen U2 := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hU20 : pt 0 ∈ U2 := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  refine ⟨U1 ∩ U2, (hU1o.inter hU2o).mem_nhds ⟨hU10, hU20⟩, ?_⟩
  rintro z ⟨hz1, w, hw, rfl⟩ hzc hzh
  refine ⟨?_, hU1 ⟨hz1, hzc⟩⟩
  -- A real point near the launch.
  have hwH : w ∈ QuantumZipper.Hbar := N1_1.mem_closure_half hzc
  have hwim : w.im = 0 := by
    have h1 : 0 ≤ w.im := hwH
    have h2 : ¬ (0 < w.im) := fun h => hzh ⟨w, h, rfl⟩
    linarith [not_lt.1 h2]
  have hwre : |w.re| < 1 := by
    have h := Metric.mem_ball.1 hw
    rw [dist_zero_right] at h
    exact lt_of_le_of_lt (Complex.abs_re_le_norm w) h
  rw [hs]
  refine ⟨w.re + 1, ?_, ?_⟩
  · show (0 : ℝ) < Side.sign .right * (w.re + 1)
    simp only [Side.sign, one_mul]
    linarith [(abs_lt.1 hwre).1]
  · show (((w.re + 1 : ℝ) : ℂ) : Sph) = OnePoint.map (fun z => z + ((1 : ℝ) : ℂ)) (w : Sph)
    rw [OnePoint.map_some]
    congr 1
    apply Complex.ext <;> simp [hwim]

end IGBlueprint.Lib.N6_3LandSet
