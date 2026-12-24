import IGBlueprint.Lib.PrintedR1DAnnulus

/-!
# R1D: the complement of finitely many continua, read in collar charts

`F` is closed, contains the real line and has finitely many components; those other than the component of `0` are
compact and have two points at least. `V` is the component of `z₀` (upper half plane) in the complement of `F`, and `u`
is harmonic on `V` with logarithmic growth. At each component `K` of `F` which meets the closure of `V` take a conformal
map of the disc, or of the punctured disc, onto the component `W` of the complement of `K`. If `u`, read in every such
map, tends to zero at all points of the circle off a finite set, then `u = 0` on `V` (`eqOn_zero_of_components`).

The steps: at the puncture a chart goes to infinity (`collar_chart_puncture`); a collar avoids every closed set off `K`
(`collar_chart_avoids`); so it lies in `V`, the collars cover `V` up to a compact set, and the distance to the boundary
of `V` is that to the boundary of `W`, up to a constant.
-/

set_option autoImplicit false

open Set Filter Topology Metric Complex InnerProductSpace Bornology

namespace IGBlueprint.PrintedIV

open SupercriticalConformalCovariance (IsConformalBijection)

variable {g : ℂ → ℂ} {D W K : Set ℂ} {z₀ : ℂ}

private theorem r1d_norm_set {s : Set ℝ} (hs : IsPreconnected s) (h0 : ∀ x ∈ s, 0 ≤ x) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ s} := by
  have e : {z : ℂ | ‖z‖ ∈ s} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) '' (s ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, trivial⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (h0 _ hp)] using hp
  rw [e]
  exact (hs.prod isPreconnected_univ).image _ (by fun_prop)

private theorem r1d_frontier {s : Set ℂ} (hs : IsPreconnected s) (hW : IsOpen W) (h1 : (s ∩ W).Nonempty)
    (h2 : ¬s ⊆ W) : (s ∩ frontier W).Nonempty := by
  by_contra h
  have hsub : s ⊆ W ∪ (closure W)ᶜ := fun x hx => by
    by_cases hc : x ∈ closure W
    · exact Or.inl (by_contra fun hn => h ⟨x, hx, hW.frontier_eq ▸ ⟨hc, hn⟩⟩)
    · exact Or.inr hc
  exact h2 (hs.subset_left_of_subset_union hW isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub h1)

private theorem r1d_collar_eq (r : ℝ) : ball (0 : ℂ) 1 \ closedBall 0 r = {z : ℂ | ‖z‖ ∈ Ioo r 1} := by
  ext z
  simp [and_comm]

/-- A preconnected set off the real line which has a point in the upper half plane lies in it. -/
private theorem r1d_im_pos {s : Set ℂ} (hs : IsPreconnected s) (hz₀ : z₀ ∈ s) (hi : 0 < z₀.im)
    (hR : ∀ z ∈ s, z ∉ range ofReal) : ∀ z ∈ s, 0 < z.im := by
  intro z hz
  by_contra h
  obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hz hz₀ continuous_im.continuousOn ⟨not_lt.1 h, hi.le⟩
  exact hR y hy ⟨y.re, Complex.ext (by simp) (by simp [hy0])⟩

/-- The component in the half plane off `U` is the component in the plane off `U` and the line. -/
theorem connectedComponentIn_upper_diff {U : Set ℂ} (hz₀ : 0 < z₀.im) (hU : z₀ ∉ U) :
    connectedComponentIn ({z : ℂ | 0 < z.im} \ U) z₀ = connectedComponentIn (U ∪ range ofReal)ᶜ z₀ := by
  have hz : z₀ ∈ (U ∪ range ofReal)ᶜ := by
    rintro (h | ⟨x, rfl⟩)
    · exact hU h
    · simp at hz₀
  have hzH : z₀ ∈ {z : ℂ | 0 < z.im} \ U := ⟨hz₀, hU⟩
  refine Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzH) ?_
    intro z h
    have h' := connectedComponentIn_subset _ _ h
    rintro (h1 | ⟨x, rfl⟩)
    · exact h'.2 h1
    · simpa using h'.1
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) ?_
    intro z h
    refine ⟨r1d_im_pos isPreconnected_connectedComponentIn (mem_connectedComponentIn hz) hz₀
      (fun y hy hr => connectedComponentIn_subset _ _ hy (Or.inr hr)) z h, fun h1 => ?_⟩
    exact connectedComponentIn_subset _ _ h (Or.inl h1)

private theorem r1d_nhds_le_map (hD : IsOpen D) (hg : DifferentiableOn ℂ g D) (hinj : InjOn g D) {w : ℂ} (hw : w ∈ D) :
    𝓝 (g w) ≤ map g (𝓝 w) := by
  refine (hg.analyticAt (hD.mem_nhds hw)).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
  have h1 : ∀ᶠ v in 𝓝[≠] w, v ∈ D ∧ g v = g w :=
    ((hD.eventually_mem hw).and hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨v, ⟨hvD, hv⟩, hne⟩ := (h1.and eventually_mem_nhdsWithin).exists
  exact hne (hinj hvD hw hv)

private theorem r1d_tendsto_preimage (hD : IsOpen D) (hg : DifferentiableOn ℂ g D) (hinj : InjOn g D) {α : Type*}
    {l : Filter α} {w : α → ℂ} {w₁ : ℂ} (hw₁ : w₁ ∈ D) (hw : ∀ᶠ n in l, w n ∈ D)
    (h : Tendsto (fun n => g (w n)) l (𝓝 (g w₁))) : Tendsto w l (𝓝 w₁) := by
  intro N hN
  have h1 : g '' (N ∩ D) ∈ 𝓝 (g w₁) :=
    r1d_nhds_le_map hD hg hinj hw₁ (image_mem_map (inter_mem hN (hD.mem_nhds hw₁)))
  refine mem_map.2 ?_
  filter_upwards [h h1, hw] with n hn hnD
  obtain ⟨v, hv, e⟩ := hn
  show w n ∈ N
  rw [← hinj hv.2 hnD e]
  exact hv.1

private theorem r1d_mem_of_closure (hK : IsClosed K) {x : ℂ} (hx : x ∈ closure (connectedComponentIn Kᶜ z₀))
    (hxK : x ∉ K) : x ∈ connectedComponentIn Kᶜ z₀ := by
  obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hx _ hK.isOpen_compl.connectedComponentIn
    (mem_connectedComponentIn (show x ∈ Kᶜ from hxK))
  rw [connectedComponentIn_eq hyW, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hxK

/-- **At a puncture a chart goes to infinity.** -/
theorem collar_chart_puncture (hK : IsClosed K) (hKc : IsPreconnected K) (hKn : K.Nontrivial)
    (hg : IsConformalBijection g (ball 0 1 \ {0}) (connectedComponentIn Kᶜ z₀)) :
    Tendsto g (𝓝[≠] 0) (cobounded ℂ) := by
  have hD : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hinj := hg.2.injOn
  -- the image of a small disc away from the puncture
  have hB : ball (1 / 2 : ℂ) (1 / 4) ⊆ ball 0 1 \ {0} := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w (1 / 2 : ℂ)
    have h2 := norm_le_norm_add_norm_sub' (1 / 2 : ℂ) w
    rw [norm_sub_rev (1 / 2 : ℂ) w] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun h0 => ?_⟩
    have h4 : ‖w‖ = 0 := by rw [mem_singleton_iff.1 h0, norm_zero]
    linarith
  have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := hB (mem_ball_self (by norm_num))
  obtain ⟨c, hc⟩ : ∃ c, c = g (1 / 2) := ⟨_, rfl⟩
  have hgB : g '' ball (1 / 2 : ℂ) (1 / 4) ∈ 𝓝 c :=
    hc ▸ r1d_nhds_le_map hD hg.1 hinj h12 (image_mem_map (ball_mem_nhds _ (by norm_num)))
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hgB
  have hN : ball (0 : ℂ) (1 / 4) \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hfar : ∀ w ∈ ball (0 : ℂ) (1 / 4) \ {0}, δ ≤ ‖g w - c‖ := by
    intro w hw
    by_contra h
    obtain ⟨v, hv, e⟩ := hδB (show g w ∈ ball c δ by rw [mem_ball, dist_eq_norm]; exact not_le.1 h)
    obtain rfl := hinj (hB hv) (hN hw) e
    have h1 := mem_ball_zero_iff.1 hw.1
    rw [mem_ball, dist_eq_norm] at hv
    have h2 := norm_le_norm_add_norm_sub' (1 / 2 : ℂ) v
    rw [norm_sub_rev (1 / 2 : ℂ) v] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hne : ∀ w ∈ ball (0 : ℂ) (1 / 4) \ {0}, g w - c ≠ 0 := fun w hw =>
    norm_pos_iff.1 (hδ.trans_le (hfar w hw))
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun w => (g w - c)⁻¹ := ⟨_, rfl⟩
  have hhd : DifferentiableOn ℂ h (ball 0 (1 / 4) \ {0}) := by
    rw [hh]
    exact ((hg.1.mono hN).sub_const c).inv hne
  have hhb : BddAbove (norm ∘ h '' (ball 0 (1 / 4) \ {0})) := by
    refine ⟨δ⁻¹, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hh, Function.comp_apply, norm_inv]
    exact inv_anti₀ hδ (hfar w hw)
  have h0N : ball (0 : ℂ) (1 / 4) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  have hG := Complex.differentiableOn_update_limUnder_of_bddAbove h0N hhd hhb
  obtain ⟨L, hL⟩ : ∃ L, L = limUnder (𝓝[≠] (0 : ℂ)) h := ⟨_, rfl⟩
  rw [← hL] at hG
  have hhL : Tendsto h (𝓝[≠] 0) (𝓝 L) := continuousAt_update_same.1 (hG.differentiableAt h0N).continuousAt
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) (1 / 4) \ {0} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds h0N) self_mem_nhdsWithin
  have hinv : ∀ w, g w = c + (h w)⁻¹ := fun w => by simp [hh]
  by_cases hL0 : L = 0
  · have h1 : Tendsto h (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hL0 ▸ hhL, ?_⟩
      filter_upwards [hev] with w hw
      rw [hh]
      exact inv_ne_zero (hne w hw)
    have h2 := tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp h1)
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun w => ?_)
      (tendsto_atTop_add_const_right _ (-‖c‖) h2))
    have h3 := norm_sub_le (g w) c
    have h4 : (h w)⁻¹ = g w - c := by simp [hh]
    simp only [Function.comp_apply, h4]
    linarith
  exfalso
  obtain ⟨k, hk⟩ : ∃ k, k = c + L⁻¹ := ⟨_, rfl⟩
  have hgk : Tendsto g (𝓝[≠] 0) (𝓝 k) := by
    rw [hk]
    exact ((hhL.inv₀ hL0).const_add c).congr fun w => (hinv w).symm
  obtain ⟨G, hGdef⟩ : ∃ G, G = Function.update g 0 k := ⟨_, rfl⟩
  have hGg : ∀ w, w ≠ 0 → G w = g w := fun w hw => by rw [hGdef, Function.update_of_ne hw]
  have hG0 : G 0 = k := by rw [hGdef, Function.update_self]
  have hGd : DifferentiableOn ℂ G (ball 0 (1 / 4)) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff h0N).1 ⟨?_, ?_⟩
    · exact (hg.1.mono hN).congr fun w hw => hGg w hw.2
    · rw [hGdef]
      exact continuousAt_update_same.2 hgk
  have hopen : 𝓝 (G 0) ≤ map G (𝓝 0) := by
    refine (hGd.analyticAt h0N).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hcon => ?_
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = k := by
      filter_upwards [hcon.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
      rw [← hGg w hw0, hw, hG0]
    obtain ⟨v, hv, hvk⟩ := (hev.and h1).exists
    have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ v :=
      (eventually_ne_nhds (Ne.symm hv.2)).filter_mono nhdsWithin_le_nhds
    obtain ⟨w, ⟨hw, hwk⟩, hwv⟩ := ((hev.and h1).and h2).exists
    exact hwv (hinj (hN hw) (hN hv) (hwk.trans hvk.symm))
  have hkc : k ∈ closure (connectedComponentIn Kᶜ z₀) :=
    mem_closure_of_tendsto hgk (hev.mono fun w hw => hg.2.mapsTo (hN hw))
  by_cases hkW : k ∈ connectedComponentIn Kᶜ z₀
  · obtain ⟨w₁, hw₁, e⟩ := hg.2.surjOn hkW
    have h1 : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 w₁) :=
      r1d_tendsto_preimage hD hg.1 hinj hw₁ (hev.mono fun w hw => hN hw) (e.symm ▸ hgk)
    exact hw₁.2 (tendsto_nhds_unique h1 (tendsto_id.mono_left nhdsWithin_le_nhds))
  have hkK : k ∈ K := by_contra fun h => hkW (r1d_mem_of_closure hK hkc h)
  obtain ⟨ε, hε, hεG⟩ := Metric.mem_nhds_iff.1 (hG0 ▸ hopen (image_mem_map h0N))
  -- `k` would be an isolated point of `K`
  have hiso : ∀ z ∈ K, z ∈ ball k ε → z = k := by
    intro z hzK hz
    obtain ⟨v, hv, e⟩ := hεG hz
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [← e, hG0]
    have : g v ∈ Kᶜ := connectedComponentIn_subset _ _ (hg.2.mapsTo (hN ⟨hv, hv0⟩))
    rw [← hGg v hv0, e] at this
    exact absurd hzK this
  obtain ⟨b, hb, hbk⟩ := hKn.exists_ne k
  have hbε : b ∉ ball k ε := fun h => hbk (hiso b hb h)
  have hbv : b ∈ (closedBall k (ε / 2))ᶜ := fun h =>
    hbε (mem_ball.2 ((mem_closedBall.1 h).trans_lt (half_lt_self hε)))
  obtain ⟨z, hzK, hz1, hz2⟩ := hKc (ball k ε) (closedBall k (ε / 2))ᶜ isOpen_ball isClosed_closedBall.isOpen_compl
    (fun z hz => by
      by_cases h : z ∈ ball k ε
      · exact Or.inl h
      · exact Or.inr fun h' => h (mem_ball.2 ((mem_closedBall.1 h').trans_lt (half_lt_self hε))))
    ⟨k, hkK, mem_ball_self hε⟩ ⟨b, hb, hbv⟩
  rw [hiso z hzK hz1] at hz2
  exact hz2 (mem_closedBall_self (half_pos hε).le)

/-- Points whose images tend to a point off `W` tend to the circle. -/
private theorem r1d_to_circle (hDf : D = ball 0 1 ∨ D = ball 0 1 \ {0}) (hK : IsClosed K) (hKc : IsPreconnected K)
    (hKn : K.Nontrivial) (hg : IsConformalBijection g D (connectedComponentIn Kᶜ z₀)) {w : ℕ → ℂ} (hw : ∀ n, w n ∈ D)
    {x : ℂ} (hx : Tendsto (fun n => g (w n)) atTop (𝓝 x)) (hxW : x ∉ connectedComponentIn Kᶜ z₀) :
    Tendsto (fun n => ‖w n‖) atTop (𝓝 1) := by
  have hD : IsOpen D := by
    rcases hDf with rfl | rfl
    exacts [isOpen_ball, isOpen_ball.sdiff isClosed_singleton]
  have hD1 : D ⊆ ball 0 1 := by
    rcases hDf with rfl | rfl
    exacts [subset_rfl, sdiff_subset]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ξ, hξ, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => w (ns n))
    fun n => ball_subset_closedBall (hD1 (hw _))
  have hxs : Tendsto (fun n => g (w (ns (φ n)))) atTop (𝓝 x) := hx.comp (hns.comp hφ.tendsto_atTop)
  refine ⟨φ, ?_⟩
  have h1 : ‖ξ‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hξ) (not_lt.1 fun h => ?_)
    by_cases hξD : ξ ∈ D
    · have h2 : Tendsto (fun n => g (w (ns (φ n)))) atTop (𝓝 (g ξ)) :=
        (hg.1.differentiableAt (hD.mem_nhds hξD)).continuousAt.tendsto.comp hlim
      exact hxW (tendsto_nhds_unique hxs h2 ▸ hg.2.mapsTo hξD)
    rcases hDf with rfl | rfl
    · exact hξD (mem_ball_zero_iff.2 h)
    have hξ0 : ξ = 0 := by_contra fun h0 => hξD ⟨mem_ball_zero_iff.2 h, h0⟩
    have h2 : Tendsto (fun n => w (ns (φ n))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hξ0 ▸ hlim, Eventually.of_forall fun n => (hw _).2⟩
    have h3 := tendsto_norm_cobounded_atTop.comp ((collar_chart_puncture hK hKc hKn hg).comp h2)
    exact not_tendsto_nhds_of_tendsto_atTop h3 _ hxs.norm
  rw [← h1]
  exact hlim.norm

private theorem r1d_eventually_collar {w : ℕ → ℂ} {D : Set ℂ} (hDf : D = ball 0 1 ∨ D = ball 0 1 \ {0})
    (hw : ∀ n, w n ∈ D) (h : Tendsto (fun n => ‖w n‖) atTop (𝓝 1)) {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, w n ∈ ball (0 : ℂ) 1 \ closedBall 0 r := by
  filter_upwards [h.eventually_const_lt hr] with n hn
  have h1 : w n ∈ ball (0 : ℂ) 1 := by
    rcases hDf with rfl | rfl
    exacts [hw n, (hw n).1]
  exact ⟨h1, fun hc => not_le.2 hn (mem_closedBall_zero_iff.1 hc)⟩

private theorem r1d_collar_sub (hDf : D = ball 0 1 ∨ D = ball 0 1 \ {0}) {r : ℝ} (hr : 0 ≤ r) :
    ball (0 : ℂ) 1 \ closedBall 0 r ⊆ D := by
  rcases hDf with rfl | rfl
  · exact sdiff_subset
  · exact sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_closedBall_self hr))

/-- A collar avoids a compact set which does not meet `K`. -/
private theorem r1d_avoids_compact (hDf : D = ball 0 1 ∨ D = ball 0 1 \ {0}) (hK : IsClosed K)
    (hg : IsConformalBijection g D (connectedComponentIn Kᶜ z₀)) {M : Set ℂ} (hM : IsCompact M) (hMK : Disjoint M K) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, g w ∉ M := by
  have hD : IsOpen D := by
    rcases hDf with rfl | rfl
    exacts [isOpen_ball, isOpen_ball.sdiff isClosed_singleton]
  have hD1 : D ⊆ ball 0 1 := by
    rcases hDf with rfl | rfl
    exacts [subset_rfl, sdiff_subset]
  obtain ⟨r, hr, h⟩ : ∃ r < (1 : ℝ), ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, g w ∉ M := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 2) < 1 := fun n => sub_lt_self _ (by positivity)
    have h0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 - 1 / (n + 2) := fun n => by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    choose w hw hwM using fun n => hcon _ (hlt n)
    have hwD : ∀ n, w n ∈ D := fun n => r1d_collar_sub hDf (h0 n) (hw n)
    have h1 : Tendsto (fun n => ‖w n‖) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2)) atTop (𝓝 1) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using this.const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n => ?_) fun n => ?_
      · exact le_of_lt (not_le.1 fun hc => (hw n).2 (mem_closedBall_zero_iff.2 hc))
      · exact (mem_ball_zero_iff.1 (hw n).1).le
    obtain ⟨x, hxM, φ, hφ, hlim⟩ := hM.tendsto_subseq hwM
    have hxc : x ∈ closure (connectedComponentIn Kᶜ z₀) :=
      mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hg.2.mapsTo (hwD _))
    have hxW : x ∈ connectedComponentIn Kᶜ z₀ := r1d_mem_of_closure hK hxc (disjoint_left.1 hMK hxM)
    obtain ⟨w₁, hw₁, e⟩ := hg.2.surjOn hxW
    have h3 : Tendsto (fun n => w (φ n)) atTop (𝓝 w₁) :=
      r1d_tendsto_preimage hD hg.1 hg.2.injOn hw₁ (Eventually.of_forall fun n => hwD _) (e.symm ▸ hlim)
    have h4 := tendsto_nhds_unique (h1.comp hφ.tendsto_atTop) h3.norm
    exact (mem_ball_zero_iff.1 (hD1 hw₁)).ne h4.symm
  filter_upwards [Ioo_mem_nhdsLT hr] with r' hr' w hw
  exact h w ⟨hw.1, fun hc => hw.2 (closedBall_subset_closedBall hr'.1.le hc)⟩

/-- **A collar avoids every closed set off `K`**, if this set or `K` is compact. -/
theorem collar_chart_avoids (hDf : D = ball 0 1 ∨ D = ball 0 1 \ {0}) (hK : IsClosed K) (hKc : IsPreconnected K)
    (hKn : K.Nontrivial) (hg : IsConformalBijection g D (connectedComponentIn Kᶜ z₀)) {M : Set ℂ}
    (hM : IsClosed M) (hMK : Disjoint M K) (hc : IsCompact M ∨ IsCompact K) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, g w ∉ M := by
  rcases hc with hMc | hKcpt
  · exact r1d_avoids_compact hDf hK hg hMc hMK
  have hD : IsOpen D := by
    rcases hDf with rfl | rfl
    exacts [isOpen_ball, isOpen_ball.sdiff isClosed_singleton]
  -- `g` is bounded on a collar
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, ‖g w‖ ≤ R := by
    by_cases hWb : IsBounded (connectedComponentIn Kᶜ z₀)
    · obtain ⟨R, hR⟩ := hWb.exists_norm_le
      refine ⟨R, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr w hw
      exact hR _ (hg.2.mapsTo (r1d_collar_sub hDf hr.1.le hw))
    obtain ⟨R₀, hR₀, hKR⟩ := hKcpt.isBounded.subset_ball_lt 0 (0 : ℂ)
    have hO : IsPreconnected {z : ℂ | ‖z‖ ∈ Ioi R₀} :=
      r1d_norm_set isPreconnected_Ioi fun x hx => (hR₀.trans hx).le
    obtain ⟨y, hyW, hyR⟩ : ∃ y ∈ connectedComponentIn Kᶜ z₀, R₀ < ‖y‖ := by
      by_contra h
      push Not at h
      exact hWb (isBounded_closedBall.subset fun y hy => mem_closedBall_zero_iff.2 (h y hy))
    have hOW : {z : ℂ | ‖z‖ ∈ Ioi R₀} ⊆ connectedComponentIn Kᶜ z₀ := by
      rw [connectedComponentIn_eq hyW]
      refine hO.subset_connectedComponentIn hyR fun z hz hzK => ?_
      exact lt_asymm (mem_ball_zero_iff.1 (hKR hzK)) hz
    have hS : sphere (0 : ℂ) (R₀ + 1) ⊆ connectedComponentIn Kᶜ z₀ := fun z hz => hOW (by
      show R₀ < ‖z‖
      rw [mem_sphere_zero_iff_norm.1 hz]
      exact lt_add_one _)
    have hSK : Disjoint (sphere (0 : ℂ) (R₀ + 1)) K :=
      disjoint_left.2 fun z hz hzK => connectedComponentIn_subset _ _ (hS hz) hzK
    refine ⟨R₀ + 1, ?_⟩
    filter_upwards [r1d_avoids_compact hDf hK hg (isCompact_sphere _ _) hSK, Ioo_mem_nhdsLT one_pos] with r hr hr01
    have hsub := r1d_collar_sub hDf hr01.1.le
    have hA : IsPreconnected (ball (0 : ℂ) 1 \ closedBall 0 r) := by
      rw [r1d_collar_eq]
      exact r1d_norm_set isPreconnected_Ioo fun x hx => (hr01.1.trans hx.1).le
    have hcont : ContinuousOn (fun w => ‖g w‖) (ball (0 : ℂ) 1 \ closedBall 0 r) := (hg.1.continuousOn.mono hsub).norm
    by_contra hcon
    push Not at hcon
    obtain ⟨w₁, hw₁, hbig⟩ := hcon
    -- then the whole collar is outside the circle
    have hout : ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, R₀ + 1 < ‖g w‖ := by
      intro w hw
      by_contra h
      obtain ⟨v, hv, e⟩ := hA.intermediate_value hw hw₁ hcont ⟨not_lt.1 h, hbig.le⟩
      exact hr v hv (mem_sphere_zero_iff_norm.2 e)
    have hne : (frontier (connectedComponentIn Kᶜ z₀)).Nonempty := by
      obtain ⟨k, hk⟩ := hKn.nonempty
      exact nonempty_frontier_iff.2 ⟨⟨y, hyW⟩, fun h => connectedComponentIn_subset Kᶜ z₀ (h ▸ mem_univ k) hk⟩
    obtain ⟨x, hx⟩ := hne
    rw [hK.isOpen_compl.connectedComponentIn.frontier_eq] at hx
    have hxK : x ∈ K := by_contra fun h => hx.2 (r1d_mem_of_closure hK hx.1 h)
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hx.1
    choose w hwD hwy using fun n => hg.2.surjOn (hy n)
    have hlim : Tendsto (fun n => g (w n)) atTop (𝓝 x) := hyx.congr fun n => (hwy n).symm
    have h1 := r1d_to_circle hDf hK hKc hKn hg hwD hlim hx.2
    have h2 : R₀ + 1 ≤ ‖x‖ :=
      ge_of_tendsto hlim.norm ((r1d_eventually_collar hDf hwD h1 hr01.2).mono fun n hn => (hout _ hn).le)
    have h3 := mem_ball_zero_iff.1 (hKR hxK)
    linarith
  filter_upwards [hR, r1d_avoids_compact hDf hK hg (M := M ∩ closedBall 0 R)
    ((isCompact_closedBall _ _).inter_left hM) (hMK.mono_left inter_subset_left)] with r h1 h2 w hw hwM
  exact h2 w hw ⟨hwM, mem_closedBall_zero_iff.2 (h1 w hw)⟩

/-- The chart at a continuum which contains the real line has no puncture. -/
private theorem r1d_no_puncture (hK : IsClosed K) (hKc : IsPreconnected K) (hKn : K.Nontrivial)
    (hKR : range ofReal ⊆ K) (hz₀ : 0 < z₀.im)
    (hg : IsConformalBijection g (ball 0 1 \ {0}) (connectedComponentIn Kᶜ z₀)) : False := by
  have hz₀K : z₀ ∈ Kᶜ := fun h => by
    have : z₀ ∈ connectedComponentIn Kᶜ z₀ := by
      have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by norm_num
      have h2 := hg.2.mapsTo h1
      have h3 : z₀ ∈ Kᶜ := by
        by_contra h3
        rw [connectedComponentIn_eq_empty h3] at h2
        exact h2
      exact mem_connectedComponentIn h3
    exact connectedComponentIn_subset _ _ this h
  have hpos : ∀ z ∈ connectedComponentIn Kᶜ z₀, 0 < z.im :=
    r1d_im_pos isPreconnected_connectedComponentIn (mem_connectedComponentIn hz₀K) hz₀
      fun z hz hr => connectedComponentIn_subset _ _ hz (hKR hr)
  have h0 : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, g w ≠ 0 := fun w hw h => by
    have := hpos _ (hg.2.mapsTo hw)
    rw [h] at this
    simp at this
  obtain ⟨H, hH⟩ : ∃ H, H = Function.update (fun w => (g w)⁻¹) 0 0 := ⟨_, rfl⟩
  have hHg : ∀ w, w ≠ 0 → H w = (g w)⁻¹ := fun w hw => by rw [hH, Function.update_of_ne hw]
  have hH0 : H 0 = 0 := by rw [hH, Function.update_self]
  have h1N : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff h1N).1 ⟨?_, ?_⟩
    · exact (hg.1.inv h0).congr fun w hw => hHg w hw.2
    · rw [hH]
      exact continuousAt_update_same.2 (tendsto_inv₀_cobounded.comp (collar_chart_puncture hK hKc hKn hg))
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) 1 \ {0} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds h1N) self_mem_nhdsWithin
  have hopen : 𝓝 (H 0) ≤ map H (𝓝 0) := by
    refine (hHd.analyticAt h1N).eventually_constant_or_nhds_le_map_nhds.resolve_left fun hcon => ?_
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w = H 0 := hcon.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw, e⟩ := (hev.and h1).exists
    rw [hHg w hw.2, hH0, inv_eq_zero] at e
    exact h0 w hw e
  obtain ⟨ε, hε, hεH⟩ := Metric.mem_nhds_iff.1 (hH0 ▸ hopen (image_mem_map h1N))
  have hz : ((ε / 2 : ℝ) : ℂ) * I ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨w, hw, e⟩ := hεH hz
  have hw0 : w ≠ 0 := fun h => by
    rw [h, hH0] at e
    have := congrArg Complex.im e
    simp at this
    linarith
  rw [hHg w hw0, inv_eq_iff_eq_inv] at e
  have h1 := hpos _ (hg.2.mapsTo (show w ∈ ball (0 : ℂ) 1 \ {0} from ⟨hw, hw0⟩))
  rw [e, mul_inv, Complex.inv_I, ← Complex.ofReal_inv] at h1
  simp at h1
  exact absurd h1 (not_lt.2 (by positivity))

/-- **The gluing.** A harmonic function of logarithmic growth on a component of the complement of finitely many
continua, with boundary value zero in every chart at every one of them, is zero. -/
theorem eqOn_zero_of_components {F : Set ℂ} (hF : IsClosed F) (hR : range ofReal ⊆ F)
    (hfin : (connectedComponentIn F '' F).Finite)
    (hO : ∀ a ∈ F, a ∉ connectedComponentIn F 0 →
      IsCompact (connectedComponentIn F a) ∧ (connectedComponentIn F a).Nontrivial)
    (hz₀ : z₀ ∉ F) (hz₀i : 0 < z₀.im) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (connectedComponentIn Fᶜ z₀))
    (hgrowth : ∃ C : ℝ, ∀ z ∈ connectedComponentIn Fᶜ z₀, |u z| ≤ C * (1 + Real.log (1 + ‖z‖)
      + Real.log (1 + (infDist z (frontier (connectedComponentIn Fᶜ z₀)))⁻¹)))
    (hbd : ∀ a ∈ closure (connectedComponentIn Fᶜ z₀) ∩ F, ∀ D : Set ℂ, D = ball 0 1 ∨ D = ball 0 1 \ {0} →
      ∀ g : ℂ → ℂ, IsConformalBijection g D (connectedComponentIn (connectedComponentIn F a)ᶜ z₀) →
      ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q → Tendsto (fun w => u (g w)) (𝓝[D] ξ) (𝓝 0)) :
    EqOn u 0 (connectedComponentIn Fᶜ z₀) := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = connectedComponentIn Fᶜ z₀ := ⟨_, rfl⟩
  rw [← hVdef] at hu hgrowth hbd ⊢
  have hVo : IsOpen V := hVdef ▸ hF.isOpen_compl.connectedComponentIn
  have hzV : z₀ ∈ V := hVdef ▸ mem_connectedComponentIn hz₀
  have hVc : IsPreconnected V := hVdef ▸ isPreconnected_connectedComponentIn
  have hVF : V ⊆ Fᶜ := hVdef ▸ connectedComponentIn_subset _ _
  have hfrV : frontier V = closure V \ V := hVo.frontier_eq
  have hfrF : frontier V ⊆ F := fun y hy => by
    rw [hfrV] at hy
    refine by_contra fun h => hy.2 ?_
    rw [hVdef] at hy ⊢
    exact r1d_mem_of_closure hF hy.1 h
  -- the components
  have h0F : (0 : ℂ) ∈ F := hR ⟨0, ofReal_zero⟩
  have hK₀R : range ofReal ⊆ connectedComponentIn F 0 :=
    (isPreconnected_range continuous_ofReal).subset_connectedComponentIn ⟨0, ofReal_zero⟩ hR
  have hcl : ∀ a ∈ F, IsClosed (connectedComponentIn F a) := fun a ha =>
    isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ha)) (hF.closure_subset_iff.2 (connectedComponentIn_subset _ _)))
  have hnt : ∀ a ∈ F, (connectedComponentIn F a).Nontrivial := fun a ha => by
    by_cases h : a ∈ connectedComponentIn F 0
    · rw [← connectedComponentIn_eq h]
      exact ⟨0, hK₀R ⟨0, ofReal_zero⟩, 1, hK₀R ⟨1, ofReal_one⟩, zero_ne_one⟩
    · exact (hO a ha h).2
  have hzK : ∀ a, z₀ ∉ connectedComponentIn F a := fun a h => hz₀ (connectedComponentIn_subset _ _ h)
  have hVW : ∀ a, V ⊆ connectedComponentIn (connectedComponentIn F a)ᶜ z₀ := fun a =>
    hVc.subset_connectedComponentIn hzV fun v hv h => hVF hv (connectedComponentIn_subset _ _ h)
  -- the other components
  obtain ⟨M, hM⟩ : ∃ M : ℂ → Set ℂ, M = fun a => ⋃₀ (connectedComponentIn F '' F \ {connectedComponentIn F a}) :=
    ⟨_, rfl⟩
  have hMcl : ∀ a, IsClosed (M a) := fun a => by
    rw [hM]
    refine (hfin.subset sdiff_subset).isClosed_sUnion ?_
    rintro _ ⟨⟨b, hb, rfl⟩, -⟩
    exact hcl b hb
  have hFM : ∀ a, F ⊆ connectedComponentIn F a ∪ M a := fun a y hy => by
    by_cases h : connectedComponentIn F y = connectedComponentIn F a
    · exact Or.inl (h ▸ mem_connectedComponentIn hy)
    · rw [hM]
      exact Or.inr ⟨_, ⟨⟨y, hy, rfl⟩, h⟩, mem_connectedComponentIn hy⟩
  have hMK : ∀ a, Disjoint (M a) (connectedComponentIn F a) := fun a => by
    refine disjoint_left.2 fun y hy hya => ?_
    rw [hM] at hy
    obtain ⟨_, ⟨⟨b, -, rfl⟩, hne⟩, hyb⟩ := hy
    exact hne ((connectedComponentIn_eq hyb).trans (connectedComponentIn_eq hya).symm)
  have hMc : ∀ a ∈ connectedComponentIn F 0, IsCompact (M a) := fun a ha => by
    rw [hM]
    refine (hfin.subset sdiff_subset).isCompact_sUnion ?_
    rintro _ ⟨⟨b, hb, rfl⟩, hne⟩
    refine (hO b hb fun h => hne ?_).1
    exact (connectedComponentIn_eq h).symm.trans (connectedComponentIn_eq ha)
  -- the charts at the components which meet the closure of `V`
  obtain ⟨S, hS⟩ : ∃ S : Set (Set ℂ), S = connectedComponentIn F '' (closure V ∩ F) := ⟨_, rfl⟩
  have : Finite S := (hfin.subset (hS ▸ image_mono inter_subset_right)).to_subtype
  have hpick : ∀ i : S, ∃ a ∈ closure V ∩ F, connectedComponentIn F a = i.1 := fun i => by
    have h := i.2
    simp only [hS] at h ⊢
    exact h
  choose a ha haS using hpick
  have hchart := fun i : S => exists_collar_chart (hcl _ (ha i).2) isPreconnected_connectedComponentIn
    (hnt _ (ha i).2) (hzK (a i))
  choose D hDf g hg htr using hchart
  -- on a collar: into `V`, and the growth
  obtain ⟨C, hC⟩ := hgrowth
  have hone : ∀ i : S, ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ r ∧ MapsTo (g i) (ball 0 1 \ closedBall 0 r) V ∧
      ∃ C' : ℝ, ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, |u (g i w)| ≤ C' * (1 + Real.log (1 / (1 - ‖w‖))) := by
    intro i
    have haF := (ha i).2
    have hcpt : IsCompact (M (a i)) ∨ IsCompact (connectedComponentIn F (a i)) := by
      by_cases h : a i ∈ connectedComponentIn F 0
      · exact Or.inl (hMc _ h)
      · exact Or.inr (hO _ haF h).1
    obtain ⟨δ, hδ, hδK, hδc⟩ : ∃ δ > 0, Disjoint (cthickening δ (M (a i))) (connectedComponentIn F (a i)) ∧
        (IsCompact (cthickening δ (M (a i))) ∨ IsCompact (connectedComponentIn F (a i))) := by
      rcases hcpt with h | h
      · obtain ⟨δ, hδ, hd⟩ := (hMK (a i)).exists_cthickenings h (hcl _ haF)
        exact ⟨δ, hδ, hd.mono_right (self_subset_cthickening _), Or.inl h.cthickening⟩
      · obtain ⟨δ, hδ, hd⟩ := (hMK (a i)).symm.exists_cthickenings h (hMcl _)
        exact ⟨δ, hδ, (hd.mono_left (self_subset_cthickening _)).symm, Or.inr h⟩
    have hav := collar_chart_avoids (hDf i) (hcl _ haF) isPreconnected_connectedComponentIn (hnt _ haF) (hg i)
      isClosed_cthickening hδK hδc
    have hgood : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ r ∧ MapsTo (g i) (ball 0 1 \ closedBall 0 r) V ∧
        ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, g i w ∉ cthickening δ (M (a i)) := by
      filter_upwards [hav, Ioo_mem_nhdsLT one_pos] with r hr hr01
      have hsub := r1d_collar_sub (hDf i) hr01.1.le
      refine ⟨hr01.1.le, ?_, hr⟩
      have himF : g i '' (ball 0 1 \ closedBall 0 r) ⊆ Fᶜ := by
        rintro _ ⟨w, hw, rfl⟩ hF'
        rcases hFM (a i) hF' with h | h
        · exact connectedComponentIn_subset _ _ ((hg i).2.mapsTo (hsub hw)) h
        · exact hr w hw (self_subset_cthickening _ h)
      have hA : IsPreconnected (ball (0 : ℂ) 1 \ closedBall 0 r) := by
        rw [r1d_collar_eq]
        exact r1d_norm_set isPreconnected_Ioo fun x hx => (hr01.1.trans hx.1).le
      have himc := hA.image (g i) ((hg i).1.continuousOn.mono hsub)
      -- the collar meets `V`
      obtain ⟨y, hyV, hya⟩ := mem_closure_iff_seq_limit.1 (ha i).1
      choose w hwD hwy using fun n => (hg i).2.surjOn (hVW (a i) (hyV n))
      have hlim : Tendsto (fun n => g i (w n)) atTop (𝓝 (a i)) := hya.congr fun n => (hwy n).symm
      have haW : a i ∉ connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀ := fun h =>
        connectedComponentIn_subset _ _ h (mem_connectedComponentIn haF)
      have h1 := r1d_to_circle (hDf i) (hcl _ haF) isPreconnected_connectedComponentIn (hnt _ haF) (hg i) hwD hlim haW
      obtain ⟨n, hn⟩ := (r1d_eventually_collar (hDf i) hwD h1 hr01.2).exists
      have hmeet : g i (w n) ∈ g i '' (ball 0 1 \ closedBall 0 r) := mem_image_of_mem _ hn
      have h2 := himc.subset_connectedComponentIn hmeet himF
      rw [hwy n] at h2
      have h3 : connectedComponentIn Fᶜ (y n) = V := by
        have h4 := hyV n
        rw [hVdef] at h4 ⊢
        exact (connectedComponentIn_eq h4).symm
      exact mapsTo_iff_image_subset.2 (h3 ▸ h2)
    obtain ⟨r, ⟨hr0, hrV, hrM⟩, hr1⟩ := (hgood.and (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))).exists
    have hbound : ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, |u (g i w)| ≤ |C| * (1 + Real.log (1 + δ⁻¹)) *
        (1 + Real.log (1 + ‖g i w‖)
          + Real.log (1 + (infDist (g i w)
            (frontier (connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀)))⁻¹)) := by
      intro w hw
      obtain ⟨x, hx⟩ : ∃ x, x = g i w := ⟨_, rfl⟩
      rw [← hx]
      have hxV : x ∈ V := hx ▸ hrV hw
      have hxW := hVW (a i) hxV
      have hWo : IsOpen (connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀) :=
        (hcl _ (ha i).2).isOpen_compl.connectedComponentIn
      have hcross : ∀ y, y ∉ connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀ →
          (segment ℝ x y ∩ frontier (connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀)).Nonempty :=
        fun y hy => r1d_frontier (convex_segment x y).isPreconnected hWo
          ⟨x, left_mem_segment _ _ _, hxW⟩ fun h => hy (h (right_mem_segment _ _ _))
      obtain ⟨d, hd⟩ : ∃ d, d = infDist x (frontier (connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀)) :=
        ⟨_, rfl⟩
      rw [← hd]
      have haW : a i ∉ connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀ := fun h =>
        connectedComponentIn_subset _ _ h (mem_connectedComponentIn haF)
      have hfrne : (frontier (connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀)).Nonempty :=
        (hcross _ haW).mono inter_subset_right
      have hd0 : 0 < d := by
        rw [hd]
        refine (isClosed_frontier.notMem_iff_infDist_pos hfrne).1 fun h => ?_
        rw [hWo.frontier_eq] at h
        exact h.2 hxW
      have hVne : (frontier V).Nonempty :=
        nonempty_frontier_iff.2 ⟨⟨x, hxV⟩, fun h => hVF (h ▸ mem_univ (0 : ℂ)) h0F⟩
      have hmin : min d δ ≤ infDist x (frontier V) := by
        refine (le_infDist hVne).2 fun y hy => ?_
        rcases hFM (a i) (hfrF hy) with h | h
        · refine (min_le_left _ _).trans ?_
          have hyW : y ∉ connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀ := fun h' =>
            connectedComponentIn_subset _ _ h' h
          obtain ⟨z, hzs, hzf⟩ := hcross y hyW
          rw [hd]
          refine (infDist_le_dist_of_mem hzf).trans ?_
          have h5 := dist_add_dist_of_mem_segment hzs
          linarith [dist_nonneg (x := z) (y := y)]
        · refine (min_le_right _ _).trans (le_of_lt (not_le.1 fun hle => hrM w hw ?_))
          rw [← hx]
          exact mem_cthickening_of_dist_le x y δ _ h hle
      have hm0 : 0 < min d δ := lt_min hd0 hδ
      have hinv : (infDist x (frontier V))⁻¹ ≤ (min d δ)⁻¹ := inv_anti₀ hm0 hmin
      have hdV : 0 ≤ (infDist x (frontier V))⁻¹ := inv_nonneg.2 infDist_nonneg
      have hdi : 0 ≤ d⁻¹ := (inv_pos.2 hd0).le
      have hδi : 0 ≤ δ⁻¹ := (inv_pos.2 hδ).le
      have hmm : (min d δ)⁻¹ ≤ d⁻¹ + δ⁻¹ := by
        rcases min_choice d δ with h | h <;> rw [h] <;> linarith
      have hlog : Real.log (1 + (infDist x (frontier V))⁻¹) ≤ Real.log (1 + d⁻¹) + Real.log (1 + δ⁻¹) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        nlinarith [mul_nonneg hdi hδi]
      have hl1 : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
      have hl2 : 0 ≤ Real.log (1 + d⁻¹) := Real.log_nonneg (le_add_of_nonneg_right hdi)
      have hl3 : 0 ≤ Real.log (1 + δ⁻¹) := Real.log_nonneg (le_add_of_nonneg_right hδi)
      have hl4 : 0 ≤ Real.log (1 + (infDist x (frontier V))⁻¹) := Real.log_nonneg (le_add_of_nonneg_right hdV)
      refine (hC x hxV).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
      nlinarith [mul_nonneg hl3 (add_nonneg hl1 hl2)]
    obtain ⟨r', C', hr'0, hrr', hr'1, hb'⟩ := htr i u _ r hr1 hbound
    filter_upwards [Ioo_mem_nhdsLT hr'1] with s hs
    have hsub : ball (0 : ℂ) 1 \ closedBall 0 s ⊆ ball 0 1 \ closedBall 0 r' :=
      sdiff_subset_sdiff_right (closedBall_subset_closedBall hs.1.le)
    refine ⟨hr'0.trans hs.1.le, ?_, C', fun w hw => hb' w (hsub hw)⟩
    exact hrV.mono_left (hsub.trans (sdiff_subset_sdiff_right (closedBall_subset_closedBall hrr')))
  obtain ⟨r, hr, hr1⟩ := ((eventually_all.2 hone).and
    (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))).exists
  have hr1' : r < 1 := hr1
  have hsub : ∀ i : S, ∀ ρ, r ≤ ρ → ball (0 : ℂ) 1 \ closedBall 0 ρ ⊆ D i := fun i ρ hρ =>
    r1d_collar_sub (hDf i) ((hr i).1.trans hρ)
  have hDo : ∀ i : S, IsOpen (D i) := fun i => by
    rcases hDf i with h | h <;> rw [h]
    exacts [isOpen_ball, isOpen_ball.sdiff isClosed_singleton]
  refine eqOn_zero_of_collar_charts hVo hu g hr1' (fun i => (hg i).1.mono (hsub i r le_rfl)) (fun i => (hr i).2.1)
    ?_ (fun i => (hr i).2.2) ?_
  swap
  · intro i
    obtain ⟨Q, hQ, hQb⟩ := hbd (a i) (ha i) (D i) (hDf i) (g i) (hg i)
    refine ⟨Q, hQ, fun q hq hqQ => ?_⟩
    have h1 : 𝓝[D i] q = 𝓝[ball 0 1] q := by
      have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hq]; exact one_ne_zero)
      rcases hDf i with h | h <;> rw [h]
      rw [Set.sdiff_eq, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hq0))]
    exact h1 ▸ hQb q hq hqQ
  -- the cover
  intro ρ hρ hρ1
  obtain ⟨N, hN⟩ : ∃ N, N = V \ ⋃ i : S, g i '' (ball 0 1 \ closedBall 0 ρ) := ⟨_, rfl⟩
  refine ⟨N, hN ▸ sdiff_subset, ?_, by rw [hN, Set.sdiff_sdiff_right_self]; exact inter_subset_right⟩
  have hopen : ∀ i : S, IsOpen (g i '' (ball 0 1 \ closedBall 0 ρ)) := fun i => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact r1d_nhds_le_map (hDo i) (hg i).1 (hg i).2.injOn (hsub i ρ hρ hw)
      (image_mem_map ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hw))
  have hNcl : IsClosed N := by
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxV : x ∈ V
    · rw [hN]
      refine ⟨hxV, fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ (hopen i) hi
      rw [hN] at hy2
      exact hy2.2 (mem_iUnion.2 ⟨i, hy1⟩)
    exfalso
    have hxcl : x ∈ closure V := closure_mono (hN ▸ sdiff_subset) hx
    have hxF : x ∈ F := hfrF (by rw [hfrV]; exact ⟨hxcl, hxV⟩)
    obtain ⟨i, hi⟩ : ∃ i : S, i.1 = connectedComponentIn F x :=
      ⟨⟨_, hS ▸ mem_image_of_mem _ ⟨hxcl, hxF⟩⟩, rfl⟩
    have hxK : x ∈ connectedComponentIn F (a i) := by
      rw [haS i, hi]
      exact mem_connectedComponentIn hxF
    have hxW : x ∉ connectedComponentIn (connectedComponentIn F (a i))ᶜ z₀ := fun h =>
      connectedComponentIn_subset _ _ h hxK
    obtain ⟨y, hyN, hyx⟩ := mem_closure_iff_seq_limit.1 hx
    have hyV : ∀ n, y n ∈ V := fun n => by
      have := hyN n
      rw [hN] at this
      exact this.1
    choose w hwD hwy using fun n => (hg i).2.surjOn (hVW (a i) (hyV n))
    have hlim : Tendsto (fun n => g i (w n)) atTop (𝓝 x) := hyx.congr fun n => (hwy n).symm
    have h1 := r1d_to_circle (hDf i) (hcl _ (ha i).2) isPreconnected_connectedComponentIn (hnt _ (ha i).2) (hg i)
      hwD hlim hxW
    obtain ⟨n, hn⟩ := (r1d_eventually_collar (hDf i) hwD h1 hρ1).exists
    have h2 := hyN n
    rw [hN] at h2
    exact h2.2 (mem_iUnion.2 ⟨i, w n, hn, hwy n⟩)
  refine Metric.isCompact_of_isClosed_isBounded hNcl ?_
  by_cases hVb : IsBounded V
  · exact hVb.subset (hN ▸ sdiff_subset)
  -- an unbounded `V` reaches the component of the line
  obtain ⟨x, hxcl, hxK₀⟩ : ∃ x ∈ closure V, x ∈ connectedComponentIn F 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨R, hR0, hRM⟩ := (hMc 0 (mem_connectedComponentIn h0F)).isBounded.subset_closedBall_lt 0 (0 : ℂ)
    have hOc : IsPreconnected {z : ℂ | ‖z‖ ∈ Ioi R} :=
      r1d_norm_set isPreconnected_Ioi fun x hx => (hR0.trans hx).le
    obtain ⟨y, hyV, hyR⟩ : ∃ y ∈ V, R < ‖y‖ := by
      by_contra h
      push Not at h
      exact hVb (isBounded_closedBall.subset fun y hy => mem_closedBall_zero_iff.2 (h y hy))
    have hOV : {z : ℂ | ‖z‖ ∈ Ioi R} ⊆ V := by
      intro z hz
      by_contra hzV'
      obtain ⟨t, htO, htf⟩ := r1d_frontier hOc hVo ⟨y, hyR, hyV⟩ fun h => hzV' (h hz)
      rcases hFM 0 (hfrF htf) with h | h
      · rw [hfrV] at htf
        exact hcon t htf.1 h
      · exact not_le.2 htO (mem_closedBall_zero_iff.1 (hRM h))
    have h1 : ((R + 1 : ℝ) : ℂ) ∈ V := hOV (by
      show R < ‖((R + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact lt_add_one R)
    exact hVF h1 (hR ⟨_, rfl⟩)
  have hxF : x ∈ F := connectedComponentIn_subset _ _ hxK₀
  obtain ⟨i, hi⟩ : ∃ i : S, i.1 = connectedComponentIn F x := ⟨⟨_, hS ▸ mem_image_of_mem _ ⟨hxcl, hxF⟩⟩, rfl⟩
  have hiK₀ : connectedComponentIn F (a i) = connectedComponentIn F 0 := by
    rw [haS i, hi, ← connectedComponentIn_eq hxK₀]
  have hDball : D i = ball 0 1 := by
    refine (hDf i).resolve_right fun h => ?_
    have hgi := hg i
    rw [h] at hgi
    exact r1d_no_puncture (hcl _ (ha i).2) isPreconnected_connectedComponentIn (hnt _ (ha i).2) (hiK₀ ▸ hK₀R) hz₀i hgi
  have hcont : ContinuousOn (g i) (closedBall 0 ρ) := (hg i).1.continuousOn.mono (by
    rw [hDball]
    exact closedBall_subset_ball hρ1)
  refine ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn hcont).isBounded.subset fun y hy => ?_
  rw [hN] at hy
  obtain ⟨w, hw, e⟩ := (hg i).2.surjOn (hVW (a i) hy.1)
  refine ⟨w, by_contra fun h => hy.2 (mem_iUnion.2 ⟨i, w, ⟨hDball ▸ hw, h⟩, e⟩), e⟩

end IGBlueprint.PrintedIV
