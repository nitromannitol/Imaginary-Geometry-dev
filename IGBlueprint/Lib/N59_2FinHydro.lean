import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N29_4FinTail

/-!
# Node 59.2: the hydrodynamic chart of a half-path is a `Chart`

`argDeriv_eq` follows `N29_4Fin.argDeriv_eq`, but at one time only, without `HalfPath.valid`.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec7 N29_4Fin
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {t : NNReal}

/-- The data at one time. -/
structure HydroAt (a : HalfPath) (t : NNReal) : Prop where
  hull : IsHPHull (Kf a t)
  ext : a.exterior t = QH \ Kf a t
  hydro : Hydro.IsHydro (QH \ Kf a t) (a.cap t) (a.f t)

section
variable (ha : HydroAt a t)
include ha

theorem mapOut_at : IsMapOut (Kf a t) (Gf a t) := ConformalImage.isMapOut_mapOut ha.hull

theorem canon_at : IsCanonicalDerivLog (Kf a t) (Gf a t) (Lf a t) :=
  isCanonicalDerivLog_canonDerivLog ha.hull

theorem g_eq_at {z : ℂ} (hz : z ∈ QH \ Kf a t) : a.g t z = Gf a t z :=
  N29_3M.localCoord_inverseOn_eq_of_isMapOut ha.hull ha.hydro (mapOut_at ha) hz

theorem argOf_canon {z : ℂ} (hz : z ∈ QH \ Kf a t) : ArgOf (Lf a t z).im (deriv (Gf a t) z) := by
  have hL := canon_at ha
  have h1 := hL.1.2 z hz
  refine ⟨by rw [← h1]; exact Complex.exp_ne_zero _, ?_⟩
  have h2 : ‖deriv (Gf a t) z‖ = Real.exp (Lf a t z).re := by rw [← h1, Complex.norm_exp]
  rw [h2]
  conv_lhs => rw [← h1, ← Complex.re_add_im (Lf a t z)]
  rw [Complex.exp_add, Complex.ofReal_exp]
  rfl

theorem argDeriv_eq_at {z : ℂ} (hz : z ∈ QH \ Kf a t) : a.argDeriv t z = (Lf a t z).im := by
  have hK := ha.hull
  have hg := mapOut_at ha
  have hL := canon_at ha
  have hop : IsOpen (a.exterior t) := by rw [ha.ext]; exact hK.isOpen
  have hz' : z ∈ a.exterior t := by rw [ha.ext]; exact hz
  have hder : ∀ z ∈ a.exterior t, deriv (a.g t) z = deriv (Gf a t) z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hop.mem_nhds hz) fun w hw =>
      g_eq_at ha (by rwa [ha.ext] at hw))
  have key : ∀ z ∈ a.exterior t, ArgOf (Lf a t z).im (deriv (a.g t) z) := fun z hz => by
    rw [hder z hz]; exact argOf_canon ha (by rwa [ha.ext] at hz)
  have hex : ∃ h : ℂ → ℝ, Lift (a.exterior t) (a.g t) h ∧
      Tendsto h (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := by
    refine ⟨fun z => (Lf a t z).im, ⟨?_, key⟩, ?_⟩
    · rw [ha.ext]; exact Complex.continuous_im.comp_continuousOn hL.1.1.continuousOn
    · rw [ha.ext]
      have := (Complex.continuous_im.tendsto _).comp (canon_tendsto_zero hK hg hL)
      simpa [Function.comp_def] using this
  have hsp : Lift (a.exterior t) (a.g t) (a.argDeriv t) ∧
      Tendsto (a.argDeriv t) (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0) := Classical.epsilon_spec hex
  have hc : IsPreconnected (a.exterior t) := by rw [ha.ext]; exact hK.isConnected.isPreconnected
  obtain ⟨n, hn⟩ := Restart.exists_int_eqOn_of_exp_eq (F₁ := fun z => (a.argDeriv t z : ℂ) * I)
    (F₂ := fun z => ((Lf a t z).im : ℂ) * I) hc
    ((Complex.continuous_ofReal.comp_continuousOn hsp.1.1).mul continuousOn_const)
    ((Complex.continuous_ofReal.comp_continuousOn (by
      rw [ha.ext]; exact Complex.continuous_im.comp_continuousOn hL.1.1.continuousOn)).mul
        continuousOn_const)
    (fun z hz => by
      have h1 := (hsp.1.2 z hz).2
      have h2 := (key z hz).2
      have h3 : (‖deriv (a.g t) z‖ : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact (hsp.1.2 z hz).1
      exact mul_left_cancel₀ h3 (h1.symm.trans h2))
  have hreal : ∀ z ∈ a.exterior t, a.argDeriv t z = (Lf a t z).im + n * (2 * Real.pi) := fun z hz => by
    have := congrArg Complex.im (hn z hz)
    simpa using this
  have : (cocompact ℂ ⊓ 𝓟 (a.exterior t)).NeBot := by
    rw [ha.ext, ← Metric.cobounded_eq_cocompact]; exact hK.neBot
  have h1 := hsp.2.sub ((Complex.continuous_im.tendsto _).comp (canon_tendsto_zero hK hg hL)
    |>.mono_left (by rw [ha.ext]))
  have h2 : Tendsto (fun z => a.argDeriv t z - (Complex.im ∘ Lf a t) z)
      (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 (n * (2 * Real.pi))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [hreal w hw, Function.comp_apply]; ring
  have h3 := tendsto_nhds_unique h2 h1
  rw [hreal z hz', h3]; simp

theorem conf_at : SupercriticalConformalCovariance.IsConformalBijection (localCoord (a.f t)) QH (QH \ Kf a t) :=
  Hydro.isConformalBijection_localCoord ha.hydro.1.1

theorem f_pt {z : ℂ} (hz : z ∈ QH) : a.f t (pt z) = pt (localCoord (a.f t) z) := by
  obtain ⟨w, -, h⟩ := ha.hydro.1.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [Hydro.localCoord_pt h.symm]; exact h.symm

theorem bdd_at : ∃ M : ℝ, ∀ z ∈ QH, ‖localCoord (a.f t) z - z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (mapOut_at ha).exists_norm_sub_le ha.hull
  refine ⟨M, fun z hz => ?_⟩
  have h1 := hM _ ((conf_at ha).2.mapsTo hz)
  rw [(Hydro.isHydro_unique ha.hull rfl ha.hydro).2 _ (mapOut_at ha) z hz] at h1
  rwa [norm_sub_rev]

omit ha in
theorem pt_mem_closure {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half :=
  image_closure_subset_closure_image (f := (OnePoint.some : ℂ → Sph)) OnePoint.continuous_coe
    ⟨z, mem_closure_uh hz, rfl⟩

theorem f_ne_pole {z : ℂ} (hz : 0 ≤ z.im) : a.f t (pt z) ≠ pole := by
  intro h
  obtain ⟨M, hM⟩ := bdd_at ha
  have h1 : Tendsto (fun w => a.f t (pt w)) (𝓝[H] z) (𝓝 pole) := by
    rw [← h]
    refine (ha.hydro.1.2 _ (pt_mem_closure hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨w, hw, rfl⟩
  have h2 : (OnePoint.some '' closedBall (0 : ℂ) (‖z‖ + 1 + M))ᶜ ∈ 𝓝 pole :=
    ((OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl).mem_nhds
      (fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty _ hw)
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hz)
  obtain ⟨w, hw1, hw2, hw3⟩ := ((h1.eventually h2).and (Filter.Eventually.and
    (self_mem_nhdsWithin) (nhdsWithin_le_nhds (ball_mem_nhds z one_pos)))).exists
  refine hw1 ⟨localCoord (a.f t) w, ?_, (f_pt ha hw2).symm⟩
  rw [mem_closedBall_zero_iff]
  have h3 := hM w hw2
  have h4 : ‖w‖ ≤ ‖z‖ + 1 := by
    have := mem_ball.1 hw3
    rw [dist_eq_norm] at this
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  calc ‖localCoord (a.f t) w‖ = ‖w + (localCoord (a.f t) w - w)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem f_pt' {z : ℂ} (hz : 0 ≤ z.im) : a.f t (pt z) = pt (localCoord (a.f t) z) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (f_ne_pole ha hz)
  rw [Hydro.localCoord_pt hw.symm]; exact hw.symm

theorem cont_at : ContinuousOn (localCoord (a.f t)) Hc := by
  intro z hz
  have h1 : ContinuousWithinAt (fun w => a.f t (pt w)) Hc z :=
    (ha.hydro.1.2 _ (pt_mem_closure hz)).comp OnePoint.continuous_coe.continuousWithinAt
      fun w hw => pt_mem_closure hw
  have h2 : ContinuousAt value (a.f t (pt z)) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (f_ne_pole ha hz)
    rw [← hw]
    exact (OnePoint.continuousAt_coe).2 continuousAt_id
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => a.f t (pt w)) h2 h1

theorem Gf_f {z : ℂ} (hz : z ∈ QH) : Gf a t (localCoord (a.f t) z) = z :=
  (Hydro.isHydro_unique ha.hull rfl ha.hydro).2 _ (mapOut_at ha) z hz

/-- **The hydrodynamic chart.** -/
theorem chart_of_hydro {x : ℝ} {b : ℂ} (hx : localCoord (a.f t) x = b)
    (hs : ∀ y : ℝ, localCoord (a.f t) y = b → y = x) :
    Chart (QH \ Kf a t) b x (localCoord (a.f t)) (a.g t)
      (fun z => -a.argDeriv t (localCoord (a.f t) z)) := by
  have hbij := (conf_at ha).2
  have hd := (conf_at ha).1
  have hEo : IsOpen (QH \ Kf a t) := ha.hull.isOpen
  have hθ : ∀ z ∈ QH, -a.argDeriv t (localCoord (a.f t) z) = -(Lf a t (localCoord (a.f t) z)).im :=
    fun z hz => by rw [argDeriv_eq_at ha (hbij.mapsTo hz)]
  have hgl : ∀ z ∈ QH, a.g t (localCoord (a.f t) z) = z := fun z hz => by
    rw [g_eq_at ha (hbij.mapsTo hz), Gf_f ha hz]
  have hLc : ContinuousOn (fun w => (Lf a t w).im) (QH \ Kf a t) :=
    Complex.continuous_im.comp_continuousOn (canon_at ha).1.1.continuousOn
  refine ⟨hEo, diff_subset, cont_at ha, hd, hbij.mapsTo, ?_, ?_, hgl, ?_, hx, hs, bdd_at ha, ⟨?_, ?_⟩, ?_⟩
  · exact ((mapOut_at ha).1.1).congr fun z hz => g_eq_at ha hz
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    rw [hgl z hz]; exact hz
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    rw [hgl z hz]
  · exact ((hLc.comp hd.continuousOn hbij.mapsTo).neg).congr hθ
  · intro z hz
    show ArgOf (-a.argDeriv t (localCoord (a.f t) z)) _
    rw [hθ z hz]
    have h1 := argOf_canon ha (hbij.mapsTo hz)
    have h2 := ((mapOut_at ha).1.1.differentiableAt (hEo.mem_nhds (hbij.mapsTo hz))).hasDerivAt
    have h3 := (hd.differentiableAt (isOpen_uh.mem_nhds hz)).hasDerivAt
    have h4 : HasDerivAt (fun z => z) (deriv (Gf a t) (localCoord (a.f t) z) *
        deriv (localCoord (a.f t)) z) z := by
      refine (h2.comp z h3).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_uh.mem_nhds hz] with w hw using (Gf_f ha hw).symm
    have h5 := h4.unique (hasDerivAt_id' z)
    have h6 : deriv (localCoord (a.f t)) z = (deriv (Gf a t) (localCoord (a.f t) z))⁻¹ :=
      eq_inv_of_mul_eq_one_right h5
    rw [h6]
    exact N25_6Fin.argOf_inv h1
  · rintro y hy ⟨r, hr, hr'⟩
    set w := localCoord (a.f t) y with hw
    have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hy])
    have hdis : Disjoint (ball ((w.re : ℝ) : ℂ) r) (Kf a t) := by
      rw [Set.disjoint_left, ← hwr]
      intro v hv hvK
      exact (hr' ⟨hv, ha.hull.1 hvK⟩).2 hvK
    have h1 := IsCanonicalDerivLog.tendsto_im_nhdsWithin_zero ha.hull (canon_at ha) (mapOut_at ha) hr hdis
    have h2 : Tendsto (localCoord (a.f t)) (𝓝[H] (y : ℂ)) (𝓝[QH] ((w.re : ℝ) : ℂ)) := by
      rw [← hwr]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((cont_at ha) y (by show (0:ℝ) ≤ (y : ℂ).im; simp)).tendsto.mono_left
          (nhdsWithin_mono _ H_sub)
      · filter_upwards [self_mem_nhdsWithin] with z hz using (hbij.mapsTo hz).1
    have h3 := (h1.comp h2).neg
    rw [neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hθ z hz).symm

end

end IGBlueprint.Lib.N59_2Fin
