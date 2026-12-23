import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Foundations.Loewner.CapacityEstimates

/-!
# Node 18.1: a maximum principle with a null set of real boundary points

`G` is a bounded open part of the half-plane, `β ≥ 0` is harmonic on `G` and tends to at least one at
its boundary points outside the real line. A harmonic function with values at most one, small near the
good real boundary points, is at most `β` up to a small error, whatever it does at a null set of real
points. The estimate only looks at a compact part of `G`, so it applies to sequences.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N18_1Fin

/-- The harmonic measure of a set of real points. -/
def hmSet (O : Set ℝ) (z : ℂ) : ℝ := (harmonicMeasureH z O).toReal

theorem hmSet_nonneg (O : Set ℝ) (z : ℂ) : 0 ≤ hmSet O z := ENNReal.toReal_nonneg

theorem hmSet_harmonic {O : Set ℝ} (hO : IsOpen O) : InnerProductSpace.HarmonicOnNhd (hmSet O) H :=
  PrimeEnd.harmonicOnNhd_harmonicMeasureH hO.measurableSet

theorem hmSet_small (w : ℂ) (hw : w ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ O : Set ℝ, MeasurableSet O → volume O ≤ δ → hmSet O w ≤ ε := by
  have hy : 0 < w.im := hw
  have hp := Real.pi_pos
  refine ⟨ENNReal.ofReal (ε * (π * w.im)), ENNReal.ofReal_pos.2 (by positivity), fun O hO hv => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  unfold harmonicMeasureH
  rw [withDensity_apply _ hO]
  have h1 : ∫⁻ x in O, ENNReal.ofReal (poissonKernelH w x) ≤
      ∫⁻ _x in O, ENNReal.ofReal (1 / (π * w.im)) := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    refine poissonKernelH_le_inv' hy ?_ hy.le
    have := Complex.abs_im_le_norm (w - x)
    simp only [sub_im, ofReal_im, sub_zero] at this
    exact (le_abs_self _).trans this
  refine h1.trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right hv _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- At a point of the open set the harmonic measure tends to one. -/
theorem hmSet_near {O : Set ℝ} (hO : IsOpen O) {x : ℝ} (hx : x ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[H] (x : ℂ), 1 - ε ≤ hmSet O z := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO x hx
  rw [Real.ball_eq_Ioo] at hsub
  have key : ∀ s : ℝ, s ≠ x → Tendsto (fun z : ℂ => arg (z - s)) (𝓝[H] (x : ℂ))
      (𝓝 (if x < s then π else 0)) := by
    intro s hs
    have h1 : Tendsto (fun z : ℂ => z - s) (𝓝[H] (x : ℂ)) (𝓝[{w : ℂ | 0 ≤ w.im}] ((x - s : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ => z - s) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - s)) :=
          (continuous_id.sub continuous_const).tendsto _
        rw [← ofReal_sub] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : 0 < z.im := hz
        simpa using this.le
    split_ifs with h
    · have h2 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero
        (z := ((x - s : ℝ) : ℂ)) (by simpa using h) (by simp)).tendsto
      rw [Complex.arg_ofReal_of_neg (by linarith)] at h2
      exact h2.comp h1
    · have h3 : 0 < x - s := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h) hs)
      have h2 := (Complex.continuousAt_arg (x := ((x - s : ℝ) : ℂ)) (Or.inl (by simpa using h3))).tendsto
      rw [Complex.arg_ofReal_of_nonneg h3.le] at h2
      exact h2.comp (h1.mono_right nhdsWithin_le_nhds)
  have h1 := ((key (x + r) (by linarith)).sub (key (x - r) (by linarith))).div_const π
  rw [ite_eq_left (by linarith), ite_eq_right (by linarith), sub_zero, div_self Real.pi_ne_zero] at h1
  filter_upwards [h1.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)), self_mem_nhdsWithin]
    with z hz hzH
  have := isProbabilityMeasure_harmonicMeasureH hzH
  have h2 : (harmonicMeasureH z (Ioo (x - r) (x + r))).toReal ≤ hmSet O z :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [harmonicMeasureH_Ioo hzH (by linarith), ENNReal.toReal_ofReal'] at h2
  exact hz.le.trans ((le_max_left _ _).trans h2)

/-- **The maximum principle**, seen from a compact part of the domain. -/
theorem max_compact {G : Set ℂ} (hG : IsOpen G) (hGH : G ⊆ H) (hGb : Bornology.IsBounded G)
    {β : ℂ → ℝ} (hβ : InnerProductSpace.HarmonicOnNhd β G) (hβ0 : ∀ ζ ∈ G, 0 ≤ β ζ)
    {N : Set ℝ} (hN : volume N = 0) {ρ : ℝ → ℝ}
    (hbd : ∀ p ∈ closure G, p ∉ G → (∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[G] p, 1 - ε ≤ β ζ) ∨
      ∃ x : ℝ, p = x ∧ (x ∈ N ∨ 0 < ρ x))
    {w : ℂ} (hw : w ∈ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, (∀ x ∈ F, 0 < ρ x ∧ (x : ℂ) ∈ closure G ∧ (x : ℂ) ∉ G) ∧ ∃ K ⊆ G, IsCompact K ∧
      ∀ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u K → (∀ ζ ∈ K, u ζ ≤ 1) →
        (∀ ζ ∈ K, ∀ x ∈ F, ζ ∈ closedBall (x : ℂ) (ρ x) → u ζ ≤ ε) → u w ≤ β w + 3 * ε := by
  classical
  obtain ⟨δ, hδ, hsmall⟩ := hmSet_small w (hGH hw) hε
  obtain ⟨O, hNO, hO, hOv⟩ := N.exists_isOpen_lt_of_lt δ (by rwa [hN])
  set P : ℂ → ℝ := hmSet O with hP
  have hPw : P w ≤ ε := hsmall O hO.measurableSet hOv.le
  have hPh := hmSet_harmonic hO
  -- the cover of the boundary
  have hC : IsCompact (closure G \ G) :=
    (hGb.isCompact_closure).of_isClosed_subset (isClosed_closure.sdiff hG) sdiff_subset
  let Good : ℂ → Prop := fun p => ∃ x : ℝ, p = x ∧ 0 < ρ x
  have hcov : ∀ p ∈ closure G \ G, ∃ U ∈ 𝓝 p, (Good p → U = ball p (ρ p.re)) ∧
      (¬ Good p → ∀ ζ ∈ U ∩ G, 1 - ε ≤ β ζ + P ζ) := by
    intro p hp
    by_cases hg : Good p
    · obtain ⟨x, rfl, hx⟩ := hg
      exact ⟨ball (x : ℂ) (ρ x), ball_mem_nhds _ hx, fun _ => by simp, fun h => absurd ⟨x, rfl, hx⟩ h⟩
    · have h1 : ∀ᶠ ζ in 𝓝[G] p, 1 - ε ≤ β ζ + P ζ := by
        rcases hbd p hp.1 hp.2 with h | ⟨x, rfl, hx | hx⟩
        · filter_upwards [h ε hε] with ζ h2 using h2.trans (le_add_of_nonneg_right (hmSet_nonneg _ _))
        · filter_upwards [(hmSet_near hO (hNO hx) hε).filter_mono (nhdsWithin_mono _ hGH),
            self_mem_nhdsWithin] with ζ h2 h3
          exact h2.trans (le_add_of_nonneg_left (hβ0 ζ h3))
        · exact absurd ⟨x, rfl, hx⟩ hg
      obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
      exact ⟨U, hU, fun h => absurd h hg, fun _ ζ hζ => hsub hζ⟩
  choose! U hU hUg hUb using hcov
  obtain ⟨t, ht, htc⟩ := hC.elim_nhds_subcover (fun p => interior (U p)) fun p hp =>
    interior_mem_nhds.2 (hU p hp)
  set K : Set ℂ := closure G \ ⋃ p ∈ t, interior (U p) with hK
  have hKc : IsCompact K := hGb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff (isOpen_biUnion fun p _ => isOpen_interior)) sdiff_subset
  have hKG : K ⊆ G := by
    intro ζ hζ
    by_contra h
    refine hζ.2 ?_
    obtain ⟨p, hp, hpζ⟩ := mem_iUnion₂.1 (htc ⟨hζ.1, h⟩)
    exact mem_iUnion₂.2 ⟨p, hp, hpζ⟩
  set F : Finset ℝ := (t.filter Good).image Complex.re with hF
  have hFspec : ∀ x ∈ F, (x : ℂ) ∈ t ∧ 0 < ρ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hpt, y, rfl, hy⟩ := Finset.mem_filter.1 hp
    simpa using ⟨hpt, hy⟩
  refine ⟨F, fun x hx => ⟨(hFspec x hx).2, (ht _ (hFspec x hx).1).1, (ht _ (hFspec x hx).1).2⟩,
    insert w K, insert_subset hw hKG, hKc.insert w, fun u hu hu1 huF => ?_⟩
  set Q : ℂ → ℝ := fun ζ => β ζ + P ζ with hQ
  have hQh : InnerProductSpace.HarmonicOnNhd Q G := fun ζ hζ => (hβ ζ hζ).add (hPh ζ (hGH hζ))
  have hQc : ContinuousOn Q G := fun ζ hζ => (hQh ζ hζ).1.continuousAt.continuousWithinAt
  set B : Set ℂ := ⋃ x ∈ F, closedBall (x : ℂ) (ρ x) with hB
  have hBc : IsClosed B := F.finite_toSet.isClosed_biUnion fun x _ => isClosed_closedBall
  set Ω : Set ℂ := (G ∩ Q ⁻¹' Iio (1 - ε)) \ B with hΩ
  have hΩo : IsOpen Ω := (hQc.isOpen_inter_preimage hG isOpen_Iio).sdiff hBc
  have hΩK : Ω ⊆ K := by
    intro ζ hζ
    refine ⟨subset_closure hζ.1.1, fun h => ?_⟩
    obtain ⟨p, hp, hpζ⟩ := mem_iUnion₂.1 h
    have h1 := interior_subset hpζ
    by_cases hg : Good p
    · have h2 := hUg p (ht p hp) hg
      obtain ⟨x, rfl, hx⟩ := hg
      rw [h2] at h1
      exact hζ.2 (mem_iUnion₂.2 ⟨x, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hp, x, rfl, hx⟩, rfl⟩,
        ball_subset_closedBall h1⟩)
    · exact absurd (hUb p (ht p hp) hg ζ ⟨h1, hζ.1.1⟩) (not_le.2 hζ.1.2)
  have hcl : closure Ω ⊆ K := closure_minimal hΩK hKc.isClosed
  have hQ0 : ∀ ζ ∈ G, 0 ≤ Q ζ := fun ζ hζ => add_nonneg (hβ0 ζ hζ) (hmSet_nonneg _ _)
  have hQw : Q w ≤ β w + ε := by simp only [hQ]; linarith
  by_cases hwB : w ∈ B
  · obtain ⟨x, hx, hxw⟩ := mem_iUnion₂.1 hwB
    have := huF w (mem_insert _ _) x hx hxw
    linarith [hβ0 w hw]
  by_cases hwQ : Q w < 1 - ε
  · have hwΩ : w ∈ Ω := ⟨⟨hw, hwQ⟩, hwB⟩
    have hf : InnerProductSpace.HarmonicOnNhd (fun ζ => u ζ - Q ζ - ε) Ω := fun ζ hζ =>
      ((hu ζ (mem_insert_of_mem _ (hΩK hζ))).sub (hQh ζ hζ.1.1)).sub (InnerProductSpace.harmonicAt_const ε)
    have := le_zero_of_harmonicOnNhd_of_subset_H hΩo (fun ζ hζ => hGH hζ.1.1) hf ⟨1, ?_⟩ ?_ w hwΩ
    · linarith
    · rintro _ ⟨ζ, hζ, rfl⟩
      have h1 := hu1 ζ (mem_insert_of_mem _ (hΩK hζ))
      have h2 := hQ0 ζ hζ.1.1
      simp only
      linarith
    · intro q hq hqΩ ε' hε'
      have hqK := hcl hq
      have hqG := hKG hqK
      have hc : ContinuousAt (fun ζ => u ζ - Q ζ - ε) q :=
        ((hu q (mem_insert_of_mem _ hqK)).1.continuousAt.sub (hQh q hqG).1.continuousAt).sub
          continuousAt_const
      have hv : u q - Q q - ε ≤ 0 := by
        by_cases hqB : q ∈ B
        · obtain ⟨x, hx, hxq⟩ := mem_iUnion₂.1 hqB
          have := huF q (mem_insert_of_mem _ hqK) x hx hxq
          linarith [hQ0 q hqG]
        · have h1 : 1 - ε ≤ Q q := not_lt.1 fun h => hqΩ ⟨⟨hqG, h⟩, hqB⟩
          linarith [hu1 q (mem_insert_of_mem _ hqK)]
      exact ((hc.eventually (gt_mem_nhds (show u q - Q q - ε < ε' by linarith))).filter_mono
        nhdsWithin_le_nhds).mono fun ζ h => h.le
  · have := hu1 w (mem_insert _ _)
    linarith [not_lt.1 hwQ]

/-- The maximum principle for one function. -/
theorem max_single {G : Set ℂ} (hG : IsOpen G) (hGH : G ⊆ H) (hGb : Bornology.IsBounded G)
    {β : ℂ → ℝ} (hβ : InnerProductSpace.HarmonicOnNhd β G) (hβ0 : ∀ ζ ∈ G, 0 ≤ β ζ)
    {N : Set ℝ} (hN : volume N = 0) {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u G)
    (hu1 : ∀ ζ ∈ G, u ζ ≤ 1)
    (hbd : ∀ p ∈ closure G, p ∉ G → (∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[G] p, 1 - ε ≤ β ζ) ∨
      ∃ x : ℝ, p = x ∧ (x ∈ N ∨ ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[G] p, u ζ ≤ ε))
    {w : ℂ} (hw : w ∈ G) : u w ≤ β w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  have h1 : ∀ x : ℝ, ∃ r : ℝ, (0 < r ∨ ¬ ∀ᶠ ζ in 𝓝[G] (x : ℂ), u ζ ≤ ε / 3) ∧
      ∀ ζ ∈ G, 0 < r → ζ ∈ closedBall (x : ℂ) r → u ζ ≤ ε / 3 := by
    intro x
    by_cases h : ∀ᶠ ζ in 𝓝[G] (x : ℂ), u ζ ≤ ε / 3
    · obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
      obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
      exact ⟨r, Or.inl hr, fun ζ hζ _ hb => hsub ⟨hr' hb, hζ⟩⟩
    · exact ⟨0, Or.inr h, fun _ _ h0 => absurd h0 (lt_irrefl _)⟩
  choose ρ hρ hρu using h1
  obtain ⟨F, hF, K, hKG, -, hK⟩ := max_compact hG hGH hGb hβ hβ0 hN (ρ := ρ) (fun p hp hpG => by
    rcases hbd p hp hpG with h | ⟨x, rfl, hx | hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, rfl, Or.inl hx⟩
    · exact Or.inr ⟨x, rfl, Or.inr ((hρ x).resolve_right (not_not.2 (hx _ hε3)))⟩) hw hε3
  have := hK u (fun ζ hζ => hu ζ (hKG hζ)) (fun ζ hζ => hu1 ζ (hKG hζ))
    fun ζ hζ x hx hb => hρu x ζ (hKG hζ) (hF x hx).1 hb
  linarith

end IGBlueprint.Lib.N18_1Fin
