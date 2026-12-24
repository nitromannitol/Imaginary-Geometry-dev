import IGBlueprint.Lib.N11_4MiddleRoot
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N60_1FinNst

/-!
# Node 11.4: the gate of a chart from a physical gate whose sides lie on walls

A wall of the region of a chord may have the region on both sides, so that the chart is not injective
on the closed half plane and a point of a wall has two preimages.  A physical gate `W`, mapping the
open rectangle into the region and the two rails to the walls, still has one continuous preimage:
at a point of a rail the preimages of the nearby points of the rectangle have one limit.  The
cluster set is connected (the half-discs are), lies in the preimage of one point on the circle, and
that preimage contains no arc.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.HydroBdry

/-- A chord of the circle: the sides of the line through `cis s` and `cis t`. -/
def chordSide (s t : ℝ) (w : ℂ) : ℝ := ((starRingEnd ℂ) (cis t - cis s) * (w - cis s)).im

theorem continuous_chordSide (s t : ℝ) : Continuous (chordSide s t) := by
  unfold chordSide
  fun_prop

theorem cis_sub (u v : ℝ) :
    cis u - cis v = 2 * I * (Real.sin ((u - v) / 2) : ℂ) * cis ((u + v) / 2) := by
  have h : ∀ a : ℝ, cis a = (Real.cos a : ℂ) + (Real.sin a : ℂ) * I := fun a => by
    unfold cis
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have eu : u = (u + v) / 2 + (u - v) / 2 := by ring
  have ev : v = (u + v) / 2 - (u - v) / 2 := by ring
  set m := (u + v) / 2
  set d := (u - v) / 2
  rw [h u, h v, h m, eu, ev, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  push_cast
  linear_combination (-2 * Complex.sin (m : ℂ) * Complex.sin (d : ℂ)) * Complex.I_sq

theorem chordSide_cis (s t θ : ℝ) :
    chordSide s t (cis θ) =
      4 * Real.sin ((t - s) / 2) * Real.sin ((θ - s) / 2) * Real.sin ((θ - t) / 2) := by
  unfold chordSide
  rw [cis_sub t s, cis_sub θ s]
  have e : (starRingEnd ℂ) (cis ((t + s) / 2)) * cis ((θ + s) / 2) = cis ((θ - t) / 2) := by
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e1 : ∀ a b X Y : ℂ, (starRingEnd ℂ) a = a → (starRingEnd ℂ) b = b →
      (starRingEnd ℂ) (2 * I * a * X) * (2 * I * b * Y) = 4 * a * b * ((starRingEnd ℂ) X * Y) := by
    intro a b X Y ha hb
    simp only [map_mul, ha, hb, Complex.conj_I, map_ofNat]
    linear_combination (-4 * a * b * (starRingEnd ℂ) X * Y) * Complex.I_sq
  have e2 : (starRingEnd ℂ) (2 * I * (Real.sin ((t - s) / 2) : ℂ) * cis ((t + s) / 2)) *
      (2 * I * (Real.sin ((θ - s) / 2) : ℂ) * cis ((θ + s) / 2)) =
      ((4 * Real.sin ((t - s) / 2) * Real.sin ((θ - s) / 2) : ℝ) : ℂ) * cis ((θ - t) / 2) := by
    rw [e1 _ _ _ _ (Complex.conj_ofReal _) (Complex.conj_ofReal _), e, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have him : (cis ((θ - t) / 2)).im = Real.sin ((θ - t) / 2) := by
    unfold cis
    exact Complex.exp_ofReal_mul_I_im _
  rw [e2, Complex.im_ofReal_mul, him]

/-- Two points of the circle, the second counterclockwise from the first. -/
theorem exists_args {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧ cis α = x ∧ cis β = y := by
  have hc : ∀ w : ℂ, ‖w‖ = 1 → cis w.arg = w := fun w hw => by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw, Complex.ofReal_one, one_mul] at this
  have hper : ∀ a : ℝ, cis (a + 2 * π) = cis a := fun a => by
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have hne : x.arg ≠ y.arg := fun e => hxy (by rw [← hc x hx, ← hc y hy, e])
  have h1 := Complex.neg_pi_lt_arg x
  have h2 := Complex.arg_le_pi x
  have h3 := Complex.neg_pi_lt_arg y
  have h4 := Complex.arg_le_pi y
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x.arg, y.arg, h, by linarith, hc x hx, hc y hy⟩
  · exact ⟨x.arg, y.arg + 2 * π, by linarith, by linarith, hc x hx, by rw [hper, hc y hy]⟩

/-- **The cluster set is one point.**  `F` is continuous on the closed disc, takes the value `p`
nowhere inside and on no arc.  If `F ∘ φ` tends to `p` along a set whose small pieces at `z₀` are
connected, then `φ` has a limit. -/
theorem exists_limit_preimage {F : ℂ → Sph} {p : Sph} (hF : ContinuousOn F (closedBall 0 1))
    (hp : ∀ w ∈ ball (0 : ℂ) 1, F w ≠ p)
    (hna : ∀ s t : ℝ, s < t → ¬∀ θ ∈ Ioo s t, F (cis θ) = p)
    {R : Set ℂ} {z₀ : ℂ} {φ : ℂ → ℂ} [NeBot (𝓝[R] z₀)]
    (hR : ∀ ε > 0, IsPreconnected (R ∩ ball z₀ ε)) (hφ : ContinuousOn φ R)
    (hm : MapsTo φ R (ball 0 1)) (hlim : Tendsto (F ∘ φ) (𝓝[R] z₀) (𝓝 p)) :
    ∃ w, ‖w‖ = 1 ∧ F w = p ∧ Tendsto φ (𝓝[R] z₀) (𝓝 w) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hmem : ∀ᶠ z in 𝓝[R] z₀, φ z ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ball_subset_closedBall (hm hz)
  -- the value of `F` at a cluster point
  have hval : ∀ w ∈ closedBall (0 : ℂ) 1, MapClusterPt w (𝓝[R] z₀) φ → F w = p := by
    intro w hw hc
    have h1 : ClusterPt w (map φ (𝓝[R] z₀) ⊓ 𝓟 (closedBall 0 1)) := by
      rw [inf_of_le_left (le_principal_iff.2 (mem_map.2 hmem))]
      exact hc
    have h2 : NeBot (𝓝[closedBall 0 1] w ⊓ map φ (𝓝[R] z₀)) := by
      have e : 𝓝[closedBall 0 1] w ⊓ map φ (𝓝[R] z₀) =
          𝓝 w ⊓ (map φ (𝓝[R] z₀) ⊓ 𝓟 (closedBall 0 1)) := by
        rw [nhdsWithin, inf_assoc, inf_comm (𝓟 _)]
      rw [e]
      exact h1
    have h3 : Tendsto F (𝓝[closedBall 0 1] w ⊓ map φ (𝓝[R] z₀)) (𝓝 (F w)) :=
      (hF w hw).mono_left inf_le_left
    have h4 : Tendsto F (𝓝[closedBall 0 1] w ⊓ map φ (𝓝[R] z₀)) (𝓝 p) :=
      (tendsto_map'_iff.2 hlim).mono_left inf_le_right
    exact tendsto_nhds_unique h3 h4
  have hsph : ∀ w ∈ closedBall (0 : ℂ) 1, F w = p → ‖w‖ = 1 := by
    intro w hw e
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h => ?_)
    exact hp w (mem_ball_zero_iff.2 h) e
  obtain ⟨x, hxK, hx⟩ : ∃ x ∈ closedBall (0 : ℂ) 1, MapClusterPt x (𝓝[R] z₀) φ :=
    hK.exists_mapClusterPt (le_principal_iff.2 (mem_map.2 hmem))
  have hFx := hval x hxK hx
  refine ⟨x, hsph x hxK hFx, hFx, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun y hyK hy => ?_⟩
  by_contra hne
  have hFy := hval y hyK hy
  obtain ⟨α, β, hαβ, hβ, hα, hβ'⟩ :=
    exists_args (hsph x hxK hFx) (hsph y hyK hFy) (Ne.symm hne)
  have hex : ∀ a b : ℝ, a < b → ∃ θ ∈ Ioo a b, F (cis θ) ≠ p := fun a b hab => by
    by_contra h
    push Not at h
    exact hna a b hab h
  obtain ⟨s, hs, hFs⟩ := hex α β hαβ
  obtain ⟨t, ht, hFt⟩ := hex β (α + 2 * π) hβ
  have hst : 0 < Real.sin ((t - s) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2])
  have hper : cis (α + 2 * π) = x := by
    rw [← hα]
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have hpos : 0 < chordSide s t x := by
    rw [← hper, chordSide_cis]
    have h1 : 0 < Real.sin ((α + 2 * π - s) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2, hs.2]) (by linarith [hs.1])
    have h2 : 0 < Real.sin ((α + 2 * π - t) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [hs.1, hs.2, ht.1])
    positivity
  have hneg : chordSide s t y < 0 := by
    rw [← hβ', chordSide_cis]
    have h1 : 0 < Real.sin ((β - s) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1])
    have h2 : Real.sin ((β - t) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.1]) (by linarith [ht.2, hαβ])
    exact mul_neg_of_pos_of_neg (by positivity) h2
  -- the chord between `cis s` and `cis t` stays away from the preimage of `p`
  set C : Set ℂ := closedBall 0 1 ∩ {w | chordSide s t w = 0} with hC
  have hCc : IsCompact C := hK.inter_right (isClosed_eq (continuous_chordSide s t) continuous_const)
  have hpC : p ∉ F '' C := by
    rintro ⟨w, ⟨hwK, hw0⟩, e⟩
    have h1 := hsph w hwK e
    have hw : cis w.arg = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [h1, Complex.ofReal_one, one_mul] at this
    have h2 : chordSide s t (cis w.arg) = 0 := by
      rw [hw]
      exact hw0
    rw [chordSide_cis] at h2
    have h3 : ∀ u : ℝ, Real.sin ((w.arg - u) / 2) = 0 → cis w.arg = cis u := fun u h => by
      have := cis_sub w.arg u
      rw [h, Complex.ofReal_zero, mul_zero, zero_mul] at this
      exact sub_eq_zero.1 this
    rcases mul_eq_zero.1 h2 with h4 | h4
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact hst.ne' (by linarith)
      · exact hFs (by rw [← h3 s h5, hw, e])
    · exact hFt (by rw [← h3 t h4, hw, e])
  have hV : (F '' C)ᶜ ∈ 𝓝 p :=
    (hCc.image_of_continuousOn (hF.mono inter_subset_left)).isClosed.isOpen_compl.mem_nhds hpC
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hlim hV)
  have hfr : ∀ q : ℂ, MapClusterPt q (𝓝[R] z₀) φ → ∀ U ∈ 𝓝 q, ∃ z ∈ R ∩ ball z₀ ε, φ z ∈ U := by
    intro q hq U hU
    have h1 : ∀ᶠ z in 𝓝[R] z₀, z ∈ R ∩ ball z₀ ε :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε))
    obtain ⟨z, h2, h3⟩ := ((mapClusterPt_iff_frequently.1 hq U hU).and_eventually h1).exists
    exact ⟨z, h3, h2⟩
  obtain ⟨z₁, hz₁, h₁⟩ := hfr x hx _ ((continuous_chordSide s t).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds hpos))
  obtain ⟨z₂, hz₂, h₂⟩ := hfr y hy _ ((continuous_chordSide s t).continuousAt.preimage_mem_nhds
    (Iio_mem_nhds hneg))
  have hcont : ContinuousOn (fun z => chordSide s t (φ z)) (R ∩ ball z₀ ε) :=
    (continuous_chordSide s t).comp_continuousOn (hφ.mono inter_subset_left)
  obtain ⟨z, hz, h0⟩ := (hR ε hε).intermediate_value hz₂ hz₁ hcont
    (show (0 : ℝ) ∈ Icc (chordSide s t (φ z₂)) (chordSide s t (φ z₁)) from
      ⟨le_of_lt h₂, le_of_lt h₁⟩)
  have h5 : F (φ z) ∈ (F '' C)ᶜ := hsub ⟨hz.2, hz.1⟩
  exact h5 ⟨φ z, ⟨ball_subset_closedBall (hm hz.1), h0⟩, rfl⟩

theorem convex_rect : Convex ℝ rect := by
  have e : rect = (Complex.reCLM ⁻¹' Ioo (-4) 4) ∩ (Complex.imCLM ⁻¹' Ioo 0 1) := by
    ext z
    show |z.re| < 4 ∧ z.im ∈ Ioo 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Ioo 0 1
    rw [abs_lt]
    rfl
  rw [e]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

theorem withRails_subset_closure : withRails ⊆ closure rect := by
  intro z hz
  have hc : (1 / 2 : ℂ) * I = rCenter := by
    unfold rCenter
    ring
  have h : openSegment ℝ z rCenter ⊆ rect := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have e1 : (a • z + b • rCenter).re = a * z.re := by
      simp [rCenter]
    have e2 : (a • z + b • rCenter).im = a * z.im + b * (1 / 2) := by
      simp [rCenter]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, abs_mul, abs_of_pos ha]
      have h1 : a * |z.re| ≤ 1 * |z.re| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith [hz.1]
    · rw [e2]
      have := mul_nonneg ha.le hz.2.1
      linarith
    · rw [e2]
      have := mul_le_mul_of_nonneg_left hz.2.2 ha.le
      linarith
  have h2 : z ∈ closure (openSegment ℝ z rCenter) := by
    rw [closure_openSegment]
    exact left_mem_segment ℝ z rCenter
  exact closure_mono h h2

/-- **A physical gate with its rails on walls is a gate of the chart.** -/
theorem exists_rails {d : ChordData} (hd : d.good) {W : ℂ → Sph} (hWc : ContinuousOn W withRails)
    (hWi : InjOn W withRails) (hin : MapsTo W rect d.region)
    (hrail : ∀ z ∈ withRails \ rect, W z ∉ d.region ∧ W z ≠ d.goal ∧
      ∀ m ∈ insert (0 : ℝ) d.w.marks, W z ≠ d.f (realPt m)) :
    ∃ g : Gate, Rails g d ∧ EqOn (d.f ∘ g) W withRails := by
  obtain ⟨-, hf, hΩ⟩ := hd
  have hsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hbij := hf.1.2.2.1
  -- the preimage in the open rectangle
  set G : ℂ → ℂ := fun w => value (d.f (pt w)) with hG
  set U : Set ℂ := {w : ℂ | 0 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hmemH : ∀ w ∈ U, pt w ∈ IGBlueprint.half := fun w hw => ⟨w, hw, rfl⟩
  have hfin : ∀ y ∈ d.region, y = pt (value y) := fun y hy => by
    obtain ⟨w, -, rfl⟩ := hΩ hy
    rfl
  have hGf : ∀ w ∈ U, d.f (pt w) = pt (G w) := fun w hw => hfin _ (hbij.mapsTo (hmemH w hw))
  have hGd : DifferentiableOn ℂ G U := fun w hw => by
    refine (hf.1.2.2.2.2 w (hmemH w hw) fun e => ?_).differentiableWithinAt
    rw [hGf w hw] at e
    exact OnePoint.coe_ne_infty _ e
  have hGi : InjOn G U := fun w hw v hv e => by
    have : d.f (pt w) = d.f (pt v) := by rw [hGf w hw, hGf v hv, e]
    exact OnePoint.coe_injective (hbij.injOn (hmemH w hw) (hmemH v hv) this)
  have hGinv := Lib.N27_5.exit_differentiableOn_inv hUo hGd hGi
  set φ : ℂ → ℂ := fun z => Function.invFunOn G U (value (W z)) with hφ
  have hpre : ∀ z ∈ rect, value (W z) ∈ G '' U := by
    intro z hz
    obtain ⟨q, ⟨w, hw, rfl⟩, e⟩ := hbij.surjOn (hin hz)
    exact ⟨w, hw, congrArg value e⟩
  have hφU : ∀ z ∈ rect, φ z ∈ U := fun z hz => Function.invFunOn_mem (hpre z hz)
  have hfφ : ∀ z ∈ rect, d.f (pt (φ z)) = W z := fun z hz => by
    rw [hGf _ (hφU z hz), Function.invFunOn_eq (hpre z hz)]
    exact (hfin _ (hin hz)).symm
  have hvW : ContinuousOn (fun z => value (W z)) rect := by
    intro z hz
    have h1 : ContinuousAt value (W z) := by
      rw [hfin _ (hin hz)]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (f := W) h1 ((hWc.mono hsub) z hz)
  have hφc : ContinuousOn φ rect := hGinv.continuousOn.comp hvW hpre
  -- the same in the disc
  have hextD : Extended (d.f ∘ T.symm) disc d.region := Lib.N60_1Fin.ext_symm hf
  set F : ℂ → Sph := fun w => d.f (T.symm (pt w)) with hFdef
  have hTcl : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := by
    intro w hw
    have h1 : closedBall (0 : ℂ) 1 = closure (ball (0 : ℂ) 1) :=
      (closure_ball _ one_ne_zero).symm
    rw [h1] at hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hw)
  have hFc : ContinuousOn F (closedBall 0 1) :=
    hextD.2.comp OnePoint.continuous_coe.continuousOn hTcl
  have hTT : ∀ q : Sph, q ∈ IGBlueprint.half → ∃ w ∈ ball (0 : ℂ) 1, T q = pt w := by
    intro q hq
    have h1 : T q ∈ disc := by
      rw [← T_image_half]
      exact mem_image_of_mem _ hq
    obtain ⟨w, hw, e⟩ := h1
    exact ⟨w, hw, e.symm⟩
  set ψ : ℂ → ℂ := fun z => value (T (pt (φ z))) with hψ
  have hψm : MapsTo ψ rect (ball 0 1) := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hTT _ (hmemH _ (hφU z hz))
    show value (T (pt (φ z))) ∈ ball (0 : ℂ) 1
    rw [e]
    exact hw
  have hψT : ∀ z ∈ rect, pt (ψ z) = T (pt (φ z)) := by
    intro z hz
    obtain ⟨w, -, e⟩ := hTT _ (hmemH _ (hφU z hz))
    show pt (value (T (pt (φ z)))) = T (pt (φ z))
    rw [e]
    rfl
  have hψc : ContinuousOn ψ rect := by
    intro z hz
    have h1 : ContinuousAt value (T (pt (φ z))) := by
      rw [← hψT z hz]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    have h2 : ContinuousWithinAt (fun z => T (pt (φ z))) rect z :=
      (T.continuous.comp OnePoint.continuous_coe).continuousAt.comp_continuousWithinAt (hφc z hz)
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => T (pt (φ z))) h1 h2
  have hFψ : ∀ z ∈ rect, F (ψ z) = W z := fun z hz => by
    show d.f (T.symm (pt (ψ z))) = W z
    rw [hψT z hz, Homeomorph.symm_apply_apply]
    exact hfφ z hz
  -- the limit at a point of a rail
  set g₀ : ℂ → Sph := fun z => pt (φ z) with hg₀
  have hrl : ∀ z₀ ∈ withRails \ rect, ∃ x : ℝ, (∃ s : Side, x ∈ s.ray) ∧ x ∉ d.w.marks ∧
      d.f (realPt x) = W z₀ ∧ Tendsto g₀ (𝓝[rect] z₀) (𝓝 (realPt x)) := by
    intro z₀ hz₀
    obtain ⟨hout, hgoal, hmk⟩ := hrail z₀ hz₀
    have : NeBot (𝓝[rect] z₀) :=
      mem_closure_iff_nhdsWithin_neBot.1 (withRails_subset_closure hz₀.1)
    have hp : ∀ w ∈ ball (0 : ℂ) 1, F w ≠ W z₀ := by
      intro w hw e
      exact hout (e ▸ hextD.1.2.2.1.mapsTo (mem_image_of_mem pt hw))
    have hna : ∀ s t : ℝ, s < t → ¬∀ θ ∈ Ioo s t, F (cis θ) = W z₀ := fun s t hst h =>
      ArcNonconstancy.not_const_on_arc hextD hst (W z₀) h
    have hlim : Tendsto (F ∘ ψ) (𝓝[rect] z₀) (𝓝 (W z₀)) := by
      refine ((hWc z₀ hz₀.1).mono hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hFψ z hz).symm
    obtain ⟨w, hw1, hFw, hψw⟩ := exists_limit_preimage hFc hp hna
      (fun ε _ => (convex_rect.inter (convex_ball _ _)).isPreconnected) hψc hψm hlim
    have hcl : T.symm (pt w) ∈ closure IGBlueprint.half := by
      have h1 : T.symm '' disc = IGBlueprint.half := by
        rw [← T_image_half, ← image_comp]
        simp
      rw [← h1, ← T.symm.image_closure]
      exact mem_image_of_mem _ (hTcl w (mem_closedBall_zero_iff.2 hw1.le))
    have hnh : T.symm (pt w) ∉ IGBlueprint.half := fun h =>
      hout (hFw ▸ hbij.mapsTo h)
    have hg : Tendsto g₀ (𝓝[rect] z₀) (𝓝 (T.symm (pt w))) := by
      have h1 : Tendsto (fun z => T.symm (pt (ψ z))) (𝓝[rect] z₀) (𝓝 (T.symm (pt w))) :=
        ((T.symm.continuous.comp OnePoint.continuous_coe).tendsto w).comp hψw
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hψT z hz, Homeomorph.symm_apply_apply]
    have hreal : ∃ x : ℝ, T.symm (pt w) = realPt x := by
      by_cases h : T.symm (pt w) = pole
      · exact absurd (show W z₀ = d.goal by
          rw [← hFw]
          show d.f (T.symm (pt w)) = d.f pole
          rw [h]) hgoal
      · obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 h
        have hy' : pt y = T.symm (pt w) := hy
        rw [← hy'] at hcl hnh ⊢
        have him : y.im = 0 := by
          have h1 : 0 ≤ y.im := by
            have h2 : y ∈ closure {z : ℂ | 0 < z.im} := by
              rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
              exact hcl
            rw [Complex.closure_setOfPred_lt_im] at h2
            exact h2
          exact le_antisymm (not_lt.1 fun hpos => hnh ⟨y, hpos, rfl⟩) h1
        refine ⟨y.re, ?_⟩
        show pt y = pt (y.re : ℂ)
        exact congrArg pt (Complex.ext (by simp) (by simp [him]))
    obtain ⟨x, hx⟩ := hreal
    have hfx : d.f (realPt x) = W z₀ := by
      rw [← hx]
      exact hFw
    have hxm : x ∉ insert (0 : ℝ) d.w.marks := fun h => hmk x h hfx.symm
    have hx0 : x ≠ 0 := fun h => hxm (h ▸ mem_insert _ _)
    refine ⟨x, ?_, fun h => hxm (mem_insert_of_mem _ h), hfx, hx ▸ hg⟩
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, by show 0 < Side.left.sign * x; simp [Side.sign, Side.select]; linarith⟩
    · exact ⟨.right, by show 0 < Side.right.sign * x; simp [Side.sign, Side.select]; linarith⟩
  have hg₀c : ContinuousOn g₀ rect := OnePoint.continuous_coe.comp_continuousOn hφc
  set g : Gate := extendFrom rect g₀ with hgdef
  have hgr : ∀ z ∈ rect, g z = g₀ z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hg₀c z hz)
  have hgc : ContinuousOn g withRails := by
    refine continuousOn_extendFrom withRails_subset_closure fun z hz => ?_
    by_cases h : z ∈ rect
    · exact ⟨g₀ z, hg₀c z h⟩
    · obtain ⟨x, -, -, -, ht⟩ := hrl z ⟨hz, h⟩
      exact ⟨_, ht⟩
  have hgx : ∀ z ∈ withRails \ rect, ∃ x : ℝ, (∃ s : Side, x ∈ s.ray) ∧ x ∉ d.w.marks ∧
      d.f (realPt x) = W z ∧ g z = realPt x := by
    intro z hz
    obtain ⟨x, hs, hm, hfx, ht⟩ := hrl z hz
    have : NeBot (𝓝[rect] z) :=
      mem_closure_iff_nhdsWithin_neBot.1 (withRails_subset_closure hz.1)
    exact ⟨x, hs, hm, hfx, extendFrom_eq (withRails_subset_closure hz.1) ht⟩
  have heq : EqOn (d.f ∘ g) W withRails := by
    intro z hz
    by_cases h : z ∈ rect
    · show d.f (g z) = W z
      rw [hgr z h]
      exact hfφ z h
    · obtain ⟨x, -, -, hfx, e⟩ := hgx z ⟨hz, h⟩
      show d.f (g z) = W z
      rw [e]
      exact hfx
  refine ⟨g, ⟨hgc, fun a ha b hb e => hWi ha hb ?_, fun z hz => ?_, fun z hz => ?_⟩, heq⟩
  · rw [← heq ha, ← heq hb]
    exact congrArg d.f e
  · rw [hgr z hz]
    exact hmemH _ (hφU z hz)
  · obtain ⟨x, ⟨s, hs⟩, hm, -, e⟩ := hgx z hz
    exact ⟨s, x, hs, e, hm⟩

end IGBlueprint.Lib.N11_4
