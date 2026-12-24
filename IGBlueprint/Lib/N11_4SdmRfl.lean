import IGBlueprint.Lib.N11_4RnoSid
import IGBlueprint.Lib.N79_1EdgeReflect

/-! # Node 11.4, seen twins: a change of charts at the boundary increases

`grow`: a univalent map from a half ball into the half-plane which has a finite real limit at the centre and only limit points in a set without an interval, all real,
at every boundary point, has boundary values near the centre, and they are continuous and strictly increasing. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo (pt_inj pt_open)
open InteractingSLE.R16 (IsRealBoundaryConformal)
open InteractingSLE.R16.IsRealBoundaryConformal

/-- The two rules for limits on the sphere of functions with values in the plane. -/
theorem lim_pt {α : Type*} {F : Filter α} {ψ : α → ℂ} {y : ℂ} : Tendsto (fun a => pt (ψ a)) F (𝓝 (pt y)) ↔ Tendsto ψ F (𝓝 y) :=
  ⟨fun h => (N4_5.continuousAt_value (OnePoint.coe_ne_infty y)).tendsto.comp h, fun h => pt_open.continuous.continuousAt.tendsto.comp h⟩

theorem mem_ballR {x y r : ℝ} : (y : ℂ) ∈ ball (x : ℂ) r ↔ y ∈ Ioo (x - r) (x + r) := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **A function with few limit points converges.** The limit points at `x` are real and lie in a set without intervals. -/
theorem lim_thin {ψ : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hc : ContinuousOn ψ (ball (x : ℂ) r ∩ H)) {T : Set ℝ}
    (hT : ∀ a b : ℝ, a < b → ∃ c ∈ Ioo a b, c ∉ T) (h : ∀ 𝒱 : Ultrafilter ℂ, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) → ∀ y : ℂ, Tendsto ψ 𝒱 (𝓝 y) → ∃ t ∈ T, y = (t : ℂ))
    {𝒰 : Filter ℂ} [𝒰.NeBot] (h𝒰 : 𝒰 ≤ 𝓝[H] (x : ℂ)) {y : ℝ} (hy : Tendsto ψ 𝒰 (𝓝 (y : ℂ))) : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc1, hcT⟩ := hT (y - ε / 2) y (by linarith)
  obtain ⟨d, hd1, hdT⟩ := hT y (y + ε / 2) (by linarith)
  set U : Set ℂ := {z | z.re ∈ Ioo c d ∧ z.im ∈ Ioo (-(ε / 2)) (ε / 2)} with hU
  have hUo : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  set C : Set ℂ := {z | z.re ∈ Icc c d ∧ z.im ∈ Icc (-(ε / 2)) (ε / 2)} with hC
  have hCc : IsClosed C := (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  have hUC : U ⊆ C := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hCb : IsCompact C := by
    refine (isCompact_closedBall (y : ℂ) ε).of_isClosed_subset hCc fun z hz => ?_
    rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - (y : ℂ)).re| ≤ ε / 2 := by
      rw [Complex.sub_re, Complex.ofReal_re, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2, hc1.1, hd1.2]
    have h2 : |(z - (y : ℂ)).im| ≤ ε / 2 := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_le]; exact hz.2
    linarith
  have h1 : ∀ᶠ ζ in 𝓝[H] (x : ℂ), ψ ζ ∉ C \ U := by
    by_contra hn
    have : (𝓝[H] (x : ℂ) ⊓ 𝓟 {ζ | ¬ ψ ζ ∉ C \ U}).NeBot := frequently_iff_neBot.1 (not_eventually.1 hn)
    obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[H] (x : ℂ) ⊓ 𝓟 {ζ | ¬ ψ ζ ∉ C \ U})
    have h2 : ∀ᶠ ζ in (𝒱 : Filter ℂ), ψ ζ ∈ C \ U := by
      have h3 : ∀ᶠ ζ in (𝒱 : Filter ℂ), ¬ ψ ζ ∉ C \ U := (h𝒱.trans inf_le_right) (mem_principal_self _)
      exact h3.mono fun ζ h => not_not.1 h
    obtain ⟨z, hz, hz'⟩ := (hCb.diff hUo).ultrafilter_le_nhds (𝒱.map ψ) (le_principal_iff.2 (mem_map.2 h2))
    obtain ⟨t, ht, rfl⟩ := h 𝒱 (h𝒱.trans inf_le_left) z hz'
    have h3 : t ∈ Icc c d := by simpa using hz.1.1
    refine hz.2 ⟨?_, by simp; linarith⟩
    rw [Complex.ofReal_re]
    exact ⟨lt_of_le_of_ne h3.1 fun e => hcT (e ▸ ht), lt_of_le_of_ne h3.2 fun e => hdT (e ▸ ht)⟩
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hr₁ : 0 < min r r' := lt_min hr hr'
  set B := ball (x : ℂ) (min r r') ∩ H with hB
  have hBn : B ∈ 𝓝[H] (x : ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr₁)) self_mem_nhdsWithin
  have hpre : IsPreconnected (ψ '' B) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
    (hc.mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))))
  have hyU : (y : ℂ) ∈ U := ⟨by simpa using ⟨hc1.2, hd1.1⟩, by simp; linarith⟩
  obtain ⟨ζ₀, h2, h3⟩ := ((hy.eventually (hUo.mem_nhds hyU)).and (h𝒰 hBn)).exists
  have h4 : ψ '' B ⊆ U := hpre.subset_left_of_subset_union hUo hCc.isOpen_compl (disjoint_left.2 fun z h1 h2 => h2 (hUC h1)) (by
    rintro _ ⟨ζ, hζ, rfl⟩
    by_cases h5 : ψ ζ ∈ C
    · exact Or.inl (by_contra fun h6 => hb ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩ ⟨h5, h6⟩)
    · exact Or.inr h5) ⟨_, mem_image_of_mem _ h3, h2⟩
  filter_upwards [hBn] with ζ hζ
  have h5 := h4 (mem_image_of_mem ψ hζ)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have h6 : |(ψ ζ - (y : ℂ)).re| < ε / 2 := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt]; constructor <;> linarith [h5.1.1, h5.1.2, hc1.1, hd1.2]
  have h7 : |(ψ ζ - (y : ℂ)).im| < ε / 2 := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_lt]; exact h5.2
  linarith

/-- Boundary values which exist everywhere are continuous. -/
theorem land_cont {F : ℂ → Sph} {Λ : ℝ → Sph} (h : ∀ x : ℝ, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (Λ x))) : Continuous Λ := by
  refine continuous_iff_continuousAt.2 fun x => (closed_nhds_basis (Λ x)).tendsto_right_iff.2 fun V hV => ?_
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((h x).eventually hV.1)
  filter_upwards [Ioo_mem_nhds (show x - r < x by linarith) (show x < x + r by linarith)] with x' hx'
  have : (𝓝[H] (x' : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x'
  refine hV.2.mem_of_tendsto (h x') ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ballR.2 hx'))] with ζ h1 h2 using hb ⟨h2, h1⟩

theorem grow {ψ : ℂ → ℂ} {x₀ y₀ r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ ψ (ball (x₀ : ℂ) r ∩ H)) (hi : InjOn ψ (ball (x₀ : ℂ) r ∩ H))
    (hu : ∀ ζ ∈ ball (x₀ : ℂ) r ∩ H, 0 < (ψ ζ).im) (h0 : Tendsto ψ (𝓝[H] (x₀ : ℂ)) (𝓝 (y₀ : ℂ)))
    (hF : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), ∃ F : Set ℝ, (∀ a b : ℝ, a < b → ∃ c ∈ Ioo a b, c ∉ F) ∧ ∀ 𝒱 : Ultrafilter ℂ, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) → ∀ y : ℂ,
      Tendsto ψ 𝒱 (𝓝 y) → ∃ t ∈ F, y = (t : ℂ)) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ f : ℝ → ℝ, f x₀ = y₀ ∧ ContinuousOn f (Ioo (x₀ - ρ) (x₀ + ρ)) ∧ StrictMonoOn f (Ioo (x₀ - ρ) (x₀ + ρ)) ∧
      ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (f x : ℂ)) := by
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhdsWithin_iff.1 (h0.eventually (closedBall_mem_nhds _ one_pos))
  set ρ := min r r' with hρ
  have hρ0 : 0 < ρ := lt_min hr hr'
  set B := ball (x₀ : ℂ) ρ with hB
  have hs : B ∩ H ⊆ ball (x₀ : ℂ) r ∩ H := inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
  have hev : ∀ {x : ℝ}, x ∈ Ioo (x₀ - ρ) (x₀ + ρ) → ∀ᶠ ζ in 𝓝[H] (x : ℂ), ζ ∈ B ∩ H := fun {x} hx =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ballR.2 hx))) self_mem_nhdsWithin
  -- the limits
  have hl : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), ∃ t : ℝ, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (t : ℂ)) := fun x hx => by
    obtain ⟨F, hFf, hFl⟩ := hF x ⟨by linarith [hx.1, min_le_left r r'], by linarith [hx.2, min_le_left r r']⟩
    obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (x₀ : ℂ)) (ε := ρ)) _ (mem_ballR.2 hx)
    have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
    obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[H] (x : ℂ))
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (y₀ : ℂ) 1).ultrafilter_le_nhds (𝒱.map ψ) (le_principal_iff.2 (mem_map.2 (by
      filter_upwards [h𝒱 (hev hx)] with ζ hζ using hb ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩)))
    obtain ⟨t, -, rfl⟩ := hFl 𝒱 h𝒱 z hz
    exact ⟨t, lim_thin he ((hd.continuousOn.mono hs).mono (inter_subset_inter_left _ heb)) hFf hFl h𝒱 hz⟩
  have hnb : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => N4_5X.nhdsWithin_QH_neBot x
  set S : Set ℂ := QuantumZipper.H ∩ B with hS
  have hSo : IsOpen S := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hcl : QuantumZipper.Hbar ∩ B ⊆ closure S := by
    rintro z ⟨h1, h2⟩
    have h3 : z ∈ closure QuantumZipper.H := by
      show z ∈ closure {w : ℂ | (0 : ℝ) < w.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact h1
    rw [hS, inter_comm]
    exact isOpen_ball.inter_closure ⟨h2, h3⟩
  have hSw : ∀ x : ℝ, 𝓝[S] (x : ℂ) ≤ 𝓝[H] (x : ℂ) := fun x => nhdsWithin_mono _ fun z hz => hz.1
  have hdS : DifferentiableOn ℂ ψ S := hd.mono fun z hz => hs ⟨hz.2, hz.1⟩
  have hre : ∀ z ∈ B, z.im = 0 → z = ((z.re : ℝ) : ℂ) ∧ z.re ∈ Ioo (x₀ - ρ) (x₀ + ρ) := fun z hz h => by
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    exact ⟨e, mem_ballR.1 (e ▸ hz)⟩
  have hex : ∀ z ∈ QuantumZipper.Hbar ∩ B, ∃ v, Tendsto ψ (𝓝[S] z) (𝓝 v) := by
    rintro z ⟨h1, h2⟩
    have h1' : (0 : ℝ) ≤ z.im := h1
    rcases h1'.lt_or_eq with h | h
    · exact ⟨ψ z, hdS.continuousOn z ⟨h, h2⟩⟩
    · obtain ⟨e, hx⟩ := hre z h2 h.symm
      obtain ⟨t, ht⟩ := hl _ hx
      rw [e]; exact ⟨_, ht.mono_left (hSw _)⟩
  set φ := extendFrom S ψ with hφ
  have hφS : ∀ ζ ∈ S, φ ζ = ψ ζ := fun ζ hζ => extendFrom_eq (subset_closure hζ) (hdS.continuousOn ζ hζ)
  have hφr : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), ∀ t : ℝ, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (t : ℂ)) → φ x = t := fun x hx t ht =>
    extendFrom_eq (hcl ⟨by show (0 : ℝ) ≤ (x : ℂ).im; simp, mem_ballR.2 hx⟩) (ht.mono_left (hSw _))
  have hc : IsRealBoundaryConformal φ x₀ ρ := by
    refine ⟨hdS.congr hφS, continuousOn_extendFrom hcl hex, fun z hz h => ?_, fun ζ hζ => ?_, fun a ha b hb e => ?_⟩
    · obtain ⟨e, hx⟩ := hre z hz h
      obtain ⟨t, ht⟩ := hl _ hx
      rw [e, hφr _ hx t ht]; exact Complex.ofReal_im _
    · rw [hφS ζ hζ]; exact hu ζ (hs ⟨hζ.2, hζ.1⟩)
    · rw [hφS a ha, hφS b hb] at e
      exact hi (hs ⟨ha.2, ha.1⟩) (hs ⟨hb.2, hb.1⟩) e
  set f : ℝ → ℝ := fun x => (φ x).re with hf
  have hfl : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (f x : ℂ)) := fun x hx => by
    obtain ⟨t, ht⟩ := hl x hx
    have : f x = t := by simp [hf, hφr x hx t ht]
    rwa [this]
  have hD := hc.differentiableOn_schwarzReflect
  have hsr : ∀ x : ℝ, QuantumZipper.CA.schwarzReflect φ (x : ℂ) = φ x := fun x => by simp [QuantumZipper.CA.schwarzReflect]
  have hdf : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), HasDerivAt f (deriv (QuantumZipper.CA.schwarzReflect φ) (x : ℂ)).re x := fun x hx => by
    have h1 := (hD.differentiableAt (isOpen_ball.mem_nhds (mem_ballR.2 hx))).hasDerivAt
    have h2 := h1.real_of_complex
    simpa only [hsr] using h2
  have hpos : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), 0 < (deriv (QuantumZipper.CA.schwarzReflect φ) (x : ℂ)).re := fun x hx => by
    exact (hc.deriv_schwarzReflect_pos (mem_ballR.2 hx)).2
  have hfc : ContinuousOn f (Ioo (x₀ - ρ) (x₀ + ρ)) := fun x hx => (hdf x hx).continuousAt.continuousWithinAt
  refine ⟨ρ, hρ0, min_le_left _ _, f, ?_, hfc, ?_, fun x hx => ?_⟩
  · have hx₀ : x₀ ∈ Ioo (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
    exact_mod_cast tendsto_nhds_unique (hfl x₀ hx₀) h0
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hfc fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hdf x hx).deriv]; exact hpos x hx
  · exact tendsto_nhdsWithin_iff.2 ⟨hfl x hx, by filter_upwards [hev hx] with ζ hζ using hu ζ (hs hζ)⟩

end IGBlueprint.Lib.N11_4Sdm
