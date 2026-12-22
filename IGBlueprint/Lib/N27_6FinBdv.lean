import IGBlueprint.Lib.N27_1FinBdv

/-!
# Node 27.6: the conditional mean in a local chart

`exists_mean_chart`: the harmonic mean of a grounded field, read in any conformal chart of an upper
half-disk whose real points leave the complement of the past, has the boundary values of the exterior
mean at points of the past and those of the original mean at the boundary of the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_1Fin

/-- A conformal chart of an upper half-disk into `A`; real points leave the compact sets of `A`. -/
structure Loc (A : Set ℂ) (f : ℂ → ℂ) (x r : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ f (H ∩ ball (x : ℂ) r)
  inj : InjOn f (H ∩ ball (x : ℂ) r)
  maps : MapsTo f (H ∩ ball (x : ℂ) r) A
  leaves : ∀ t ∈ Ioo (x - r) (x + r), ∀ L ⊆ A, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L

theorem Loc.shrink {A : Set ℂ} {f : ℂ → ℂ} {x r y s : ℝ} (h : Loc A f x r) (hs : 0 < s)
    (hb : ball (y : ℂ) s ⊆ ball (x : ℂ) r) (hI : Ioo (y - s) (y + s) ⊆ Ioo (x - r) (x + r)) : Loc A f y s :=
  ⟨hs, h.diff.mono (inter_subset_inter_right _ hb), h.inj.mono (inter_subset_inter_right _ hb),
    h.maps.mono_left (inter_subset_inter_right _ hb), fun t ht => h.leaves t (hI ht)⟩

/-- A local chart whose points near `x` lie in the open set `O` maps a smaller half-disk into `O`. -/
theorem Loc.into {A O : Set ℂ} {f : ℂ → ℂ} {x r : ℝ} (h : Loc A f x r)
    (hO : ∀ᶠ u in 𝓝[H] (x : ℂ), f u ∈ O) :
    ∃ s > 0, Loc A f x s ∧ MapsTo f (H ∩ ball (x : ℂ) s) (A ∩ O) := by
  obtain ⟨V, hV, h1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hO
  obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhds_iff.1 hV
  have hb : ball (x : ℂ) (min r₁ r) ⊆ ball (x : ℂ) r := ball_subset_ball (min_le_right _ _)
  refine ⟨min r₁ r, lt_min hr₁ h.pos, h.shrink (lt_min hr₁ h.pos) hb fun t ht =>
    ⟨by linarith [ht.1, min_le_right r₁ r], by linarith [ht.2, min_le_right r₁ r]⟩, fun u hu =>
    ⟨h.maps ⟨hu.1, hb hu.2⟩, h1 ⟨h2 (ball_subset_ball (min_le_left _ _) hu.2), hu.1⟩⟩⟩

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {U : Window} {m : ℂ → ℝ}

/-- **The boundary values of the conditional mean in local charts.** -/
theorem exists_mean_chart (hg : e.geometricTo T) (hτ : τ ≤ T) (hadm : ZBAdmissible U)
    (hKU : e.trace τ ⊆ points U) (hm : Harmonic (points U) m) {M : Fld U} (hM : e.grounded p m τ M) :
    ∃ g : ℂ → ℝ, Harmonic (points U \ e.trace τ) g ∧
      (∀ φ : Test U, tsupport φ ⊆ points U \ e.trace τ → M φ = ∫ z, g z * φ z) ∧
      ∀ {f : ℂ → ℂ} {x r : ℝ}, Loc (points U \ e.trace τ) f x r →
        ((∃ w ∈ e.trace τ, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 w)) → (∀ u ∈ H ∩ ball (x : ℂ) r, f u ∈ ext (e.trace τ)) →
          Tendsto (fun u => g (f u) - e.extMean p τ (f u)) (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
        ((∀ L ⊆ points U, IsCompact L → ∀ᶠ u in 𝓝[H] (x : ℂ), f u ∉ L) →
          Tendsto (fun u => g (f u) - m (f u)) (𝓝[H] (x : ℂ)) (𝓝 0)) := by
  have hH : Hull (e.trace τ) := hull_trace hg hτ
  have hKc : IsCompact (e.trace τ) := hH.comp
  have hK := hKc.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hKc hKU
  obtain ⟨g, S, hgh, hgM, hgS⟩ := exists_mean hK hm hadm hψ hM
  have hb := hM.1.1
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  have hψc : IsCompact (tsupport ψ) := hψ.2.1
  let A : Window := ⟨points U \ e.trace τ, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := fun z hz => hz.1
  refine ⟨g, hgh, hgM, fun {f x r} C => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨w, hw, h1⟩ hext
    obtain ⟨s, hs, C', h3⟩ := C.into (h1.eventually (hO.mem_nhds (hKO hw)))
    have h5 := bank_point (A := A) hadm hAU S (W := (points U \ e.trace τ) ∩ O)
      (d := fun z => g z - e.mean p τ z) inter_subset_left
      (fun z hz => (hgh z hz.1).sub (hb z hz.1.2)) (fun φ hφ => by
        refine Eq.trans ?_ (hgS φ (hφ.trans inter_subset_left))
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show (g z - e.mean p τ z) * φ z = (g z - (m z + ψ z * (e.mean p τ z - m z))) * φ z
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · rw [hO1 (hφ hz).2]; ring
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]) hs C'.diff C'.inj h3
      (fun t ht L hL hLc => C'.leaves t ht L hL hLc)
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) C.pos)] with u hu hu'
    have h6 : f u ∈ e.exterior τ := by rw [(ray_trace hg hτ).2.1]; exact hext u ⟨hu, hu'⟩
    show g _ - e.mean p τ _ = _
    rw [show e.mean p τ (f u) = e.extMean p τ (f u) from ite_eq_left h6]
  · obtain ⟨s, hs, C', h3⟩ := C.into (O := (tsupport ψ)ᶜ) (hw _ hψ.2.2.1 hψc)
    exact bank_point (A := A) hadm hAU S (W := (points U \ e.trace τ) ∩ (tsupport ψ)ᶜ)
      (d := fun z => g z - m z) inter_subset_left
      (fun z hz => (hgh z hz.1).sub (hm z hz.1.1)) (fun φ hφ => by
        refine Eq.trans ?_ (hgS φ (hφ.trans inter_subset_left))
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show (g z - m z) * φ z = (g z - (m z + ψ z * (e.mean p τ z - m z))) * φ z
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · rw [image_eq_zero_of_notMem_tsupport (hφ hz).2]; ring
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]) hs C'.diff C'.inj h3
      (fun t ht L hL hLc => C'.leaves t ht L hL hLc)

end IGBlueprint.Lib.N27_6Fin
