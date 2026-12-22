import IGBlueprint.Lib.HydroTrack

/-!
# The inverse of a mapping-out function up to the line (node 34.4)

For an `ℍ`-hull which is the filling of a locally connected continuum meeting the line, the
inverse of a mapping-out function extends continuously to the closed half-plane, stays at bounded
distance from the identity, takes values on the line outside the hull exterior, and tends to
infinity at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint InteractingSLE IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

theorem exists_bdry_ext {K A : Set ℂ} (hK : IsHPHull K) (hA : IsCompact A) (hAc : IsConnected A)
    (hAl : LocConn A) (hAim : ∀ z ∈ A, 0 ≤ z.im) {a : ℂ} (haA : a ∈ A) (ha : a.im = 0)
    (hKA : fillH A = K) {g : ℂ → ℂ} (hg : IsMapOut K g) :
    ∃ h : ℂ → ℂ, ContinuousOn h Hbar ∧ EqOn h (Function.invFunOn g (H \ K)) H ∧
      DifferentiableOn ℂ h H ∧ InjOn h H ∧ h '' H = H \ K ∧
      (∀ x : ℝ, h x ∉ H \ K) ∧ Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ) := by
  have hl := IGBlueprint.Lib.HydroTrack.locallyConnectedSpace_frontier hA hAc hAl hAim haA ha
  rw [hKA] at hl
  obtain ⟨f, hf⟩ := IGBlueprint.Lib.HydroBdry.exists_isHydro hK hl
  have hinv := (IGBlueprint.Lib.Hydro.isHydro_unique hK rfl hf).2 g hg
  have hF : IsConformalBijection (localCoord f) H (H \ K) :=
    IGBlueprint.Lib.Hydro.isConformalBijection_localCoord (E := H \ K) hf.1.1
  set h := localCoord f with hh
  obtain ⟨M, hM⟩ := hg.exists_norm_sub_le hK
  have hdisp : ∀ z ∈ H, ‖h z - z‖ ≤ M := fun z hz => by
    have := hM (h z) (hF.2.mapsTo hz)
    rwa [hinv z hz, norm_sub_rev] at this
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  -- continuity up to the line, read through the sphere
  have hcl : ∀ x ∈ Hbar, pt x ∈ closure half := by
    intro x hx
    have hx' : x ∈ closure H := by
      have : closure H = Hbar := Complex.closure_setOf_lt_im 0
      rwa [this]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, hx', rfl⟩
  have hfc : ContinuousOn (fun z => f (pt z)) Hbar :=
    hf.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  have hptH : ∀ z ∈ H, f (pt z) = pt (h z) := by
    intro z hz
    obtain ⟨w, -, hw⟩ := hf.1.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
    rw [← hw]
    exact congrArg pt (IGBlueprint.Lib.Hydro.localCoord_pt hw.symm).symm
  have hfin : ∀ x ∈ Hbar, ∃ w : ℂ, f (pt x) = pt w := by
    intro x hx
    have hne : (𝓝[H] x).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : closure H = Hbar := Complex.closure_setOf_lt_im 0
      rwa [this]
    have hc : Tendsto (fun z => f (pt z)) (𝓝[H] x) (𝓝 (f (pt x))) :=
      (hfc x hx).tendsto.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => le_of_lt hz)
    have hcpt : IsClosed (pt '' closedBall (0:ℂ) (‖x‖ + 1 + M)) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hev : ∀ᶠ z in 𝓝[H] x, f (pt z) ∈ pt '' closedBall (0:ℂ) (‖x‖ + 1 + M) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos)] with z hz hz1
      rw [hptH z hz]
      refine ⟨h z, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hz1
      have h1 := hdisp z hz
      have h2 := norm_le_norm_add_norm_sub' (h z) z
      have h3 := norm_le_norm_add_norm_sub' z x
      linarith
    obtain ⟨w, -, hw⟩ := hcpt.mem_of_tendsto hc hev
    exact ⟨w, hw.symm⟩
  have hcont : ContinuousOn h Hbar := by
    have hco : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
    rw [hco.continuousOn_iff]
    refine hfc.congr fun x hx => ?_
    obtain ⟨w, hw⟩ := hfin x hx
    show pt (h x) = f (pt x)
    rw [hw, hh, IGBlueprint.Lib.Hydro.localCoord_pt hw]
  have hEq : EqOn h (Function.invFunOn g (H \ K)) H := by
    intro z hz
    have hsurj : z ∈ g '' (H \ K) := hg.1.2.surjOn hz
    refine hg.1.2.injOn (hF.2.mapsTo hz) (Function.invFunOn_mem hsurj) ?_
    rw [hinv z hz, Function.invFunOn_eq hsurj]
  have himg : h '' H = H \ K := hF.2.image_eq
  refine ⟨h, hcont, hEq, hF.1, hF.2.injOn, himg, ?_, ?_⟩
  · intro x hx
    have hxb : (x:ℂ) ∈ Hbar := show (0:ℝ) ≤ (x:ℂ).im by simp
    have hne : (𝓝[H] (x:ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : closure H = Hbar := Complex.closure_setOf_lt_im 0
      rwa [this]
    have h1 : Tendsto h (𝓝[H] (x:ℂ)) (𝓝 (h x)) :=
      (hcont x hxb).tendsto.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => le_of_lt hz)
    have hgc : ContinuousAt g (h x) :=
      (hg.1.1.continuousOn).continuousAt (hK.2.2.1.mem_nhds hx)
    have h2 : Tendsto (fun z => g (h z)) (𝓝[H] (x:ℂ)) (𝓝 (g (h x))) := hgc.tendsto.comp h1
    have h3 : Tendsto (fun z => g (h z)) (𝓝[H] (x:ℂ)) (𝓝 (x:ℂ)) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hinv z hz).symm
    have h4 : g (h x) = x := tendsto_nhds_unique h2 h3
    have h5 : g (h x) ∈ H := hg.1.2.mapsTo hx
    rw [h4] at h5
    have h6 : (0:ℝ) < (x:ℂ).im := h5
    simp at h6
  · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun z : ℂ => ‖z‖ + -M) (cobounded ℂ ⊓ 𝓟 H) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    have h2 := hdisp z hz
    have h3 := norm_le_norm_add_norm_sub (h z) z
    linarith

end IGBlueprint.Lib.N34_4
