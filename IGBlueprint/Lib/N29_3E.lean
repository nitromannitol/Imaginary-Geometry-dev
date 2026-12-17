import IGBlueprint.Lib.N29_3

/-!
# Node 29.3: support ends at time zero and on capacity flats

(IG.tex, Lemma "Real marks on a growing hull", lines 12231-12268.)

* `localCoord_inverseOn_eq`, `re_limUnder_eq`, `sSup_zero`, `limUnder_mul_zero`: at time zero the
  exterior is `ℍ`, the hydro map is the identity there, the outermost swallowed point is `0`, and
  surviving images and support ends are the identity and `0`;
* `exists_ge_of_fillH_eq`, `sSup_eq_of_fillH_eq`: on a flat of the filling (so on a capacity flat,
  by `N29_3.fillH_eq_of_kappa_eq`) no new outer real point is reached, because interior visits are
  dense in time and an outer real point has a half-collar joined to `∞` off the earlier track.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_3E

open IGBlueprint InteractingSLE

local notation "QH" => QuantumZipper.H

/-! ### Time zero -/

/-- A hydro map of the whole half-plane fixes every point of it. -/
theorem pt_eq_of_isHydro_H {c : ℝ≥0} {f : SphereMap} (hf : Hydro.IsHydro QH c f) {z : ℂ}
    (hz : z ∈ QH) : f (pt z) = pt z := by
  have h := (Hydro.isHydro_unique isHPHull_empty (sdiff_empty (s := QH)).symm hf).2 id
    isMapOut_empty_id z hz
  obtain ⟨w, -, hw⟩ := hf.1.1.2.2.1.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [← hw]
  have h2 := Hydro.localCoord_pt hw.symm
  rw [h2] at h
  rw [show w = z from h]

/-- At time zero, the inverse in the chart is the identity on `ℍ`. -/
theorem localCoord_inverseOn_eq {c : ℝ≥0} {f : SphereMap} (hf : Hydro.IsHydro QH c f) {z : ℂ}
    (hz : z ∈ QH) : localCoord (InverseOn f half) z = z := by
  have hfz := pt_eq_of_isHydro_H hf hz
  have hex : ∃ x, x ∈ half ∧ f x = pt z := ⟨pt z, ⟨z, hz, rfl⟩, hfz⟩
  have hs := Classical.epsilon_spec hex
  have h : InverseOn f half (pt z) = pt z :=
    hf.1.1.2.2.1.injOn hs.1 ⟨z, hz, rfl⟩ (hs.2.trans hfz.symm)
  show value (InverseOn f half (pt z)) = z
  rw [h]
  rfl

theorem real_mem_closure_H (x : ℝ) : (x : ℂ) ∈ closure QH := by
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]
  simp

/-- Boundary values of the identity. -/
theorem re_limUnder_eq {G : ℂ → ℂ} (hG : ∀ z ∈ QH, G z = z) (x : ℝ) :
    (limUnder (𝓝[QH] (x : ℂ)) G).re = x := by
  have : (𝓝[QH] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_mem_closure_H x)
  have h : Tendsto G (𝓝[QH] (x : ℂ)) (𝓝 (x : ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (hG z hz).symm)
  rw [h.limUnder_eq]
  simp

/-- At time zero the outermost swallowed point is `0`. -/
theorem sSup_zero {η : ℝ≥0 → ℂ} (h0 : η 0 = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    sSup {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 0} = 0 := by
  have : {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 0} = {0} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨-, u, hu, hur⟩
      have : u = 0 := le_antisymm hu.2 hu.1
      rw [this, h0] at hur
      have h1 : σ * r = 0 := by exact_mod_cast hur.symm
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hσ
      · exact h
    · rintro rfl
      exact ⟨le_rfl, 0, ⟨le_rfl, le_rfl⟩, by rw [h0]; simp⟩
  rw [this, csSup_singleton]

/-- The support end at time zero. -/
theorem limUnder_mul_zero (σ : ℝ) : limUnder (𝓝[>] (0 : ℝ)) (fun r => σ * r) = 0 := by
  have h : Tendsto (fun r : ℝ => σ * r) (𝓝[>] 0) (𝓝 (σ * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul continuous_id).tendsto 0)
  rw [h.limUnder_eq, mul_zero]

/-! ### No new outer real point on a flat -/

section Flat

variable {η : ℝ≥0 → ℂ} (hc : Continuous η) (hd : Dense (η ⁻¹' QH))

theorem sq_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem abs_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- A half-collar beyond an outer real level, joined to `∞`, misses the filling. -/
theorem collar_notMem_fillH {A : Set ℂ} (hA : IsCompact A) {σ r δ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 < δ) (hdis : Disjoint (thickening δ A) (thickening δ {z : ℂ | z.im = 0 ∧ r ≤ σ * z.re}))
    {z : ℂ} (hz : z ∈ {z : ℂ | 0 < z.im ∧ z.im < δ / 2 ∧ r - δ / 2 < σ * z.re}) :
    z ∉ fillH A := by
  set S := {z : ℂ | 0 < z.im ∧ z.im < δ / 2 ∧ r - δ / 2 < σ * z.re} with hS
  have hσσ := sq_sign hσ
  have hσa := abs_sign hσ
  -- every point of `S` is near the outer real ray, hence off `A`
  have hoff : ∀ w ∈ S, w ∉ A := by
    intro w hw hwA
    refine Set.disjoint_left.1 hdis (self_subset_thickening hδ A hwA) ?_
    rw [mem_thickening_iff]
    by_cases hre : r ≤ σ * w.re
    · refine ⟨(w.re : ℂ), ⟨by simp, by simpa using hre⟩, ?_⟩
      rw [Complex.dist_eq]
      have : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hw.1]
      linarith [hw.2.1]
    · push Not at hre
      refine ⟨((σ * r : ℝ) : ℂ), ⟨by simp, ?_⟩, ?_⟩
      · simp only [Complex.ofReal_re]
        rw [← mul_assoc, hσσ, one_mul]
      · calc dist w ((σ * r : ℝ) : ℂ) ≤ |w.re - σ * r| + |w.im| := by
              rw [Complex.dist_eq]
              refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
              simp
          _ = |σ * w.re - r| + w.im := by
              rw [abs_of_pos hw.1]
              congr 1
              rw [show σ * w.re - r = σ * (w.re - σ * r) by rw [mul_sub, ← mul_assoc, hσσ, one_mul],
                abs_mul, hσa, one_mul]
          _ < δ := by
              rw [abs_of_neg (by linarith)]
              linarith [hw.2.1, hw.2.2]
  have hlin : IsLinearMap ℝ (fun w : ℂ => σ * w.re) :=
    ⟨fun x y => by simp [mul_add], fun c x => by simp only [Complex.smul_re, smul_eq_mul]; ring⟩
  have hconv : Convex ℝ S :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter
      ((convex_halfSpace_lt Complex.imLm.isLinear (δ / 2)).inter (convex_halfSpace_gt hlin _))
  have hunb : ¬ Bornology.IsBounded S := by
    intro hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    set w : ℂ := ((σ * (|r| + |M| + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I
    have hw : w ∈ S := by
      simp only [hS, mem_ofPred_eq, w, Complex.add_im, Complex.add_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im]
      refine ⟨by linarith, by linarith, ?_⟩
      simp only [mul_zero, mul_one, sub_zero, add_zero]
      rw [← mul_assoc, hσσ, one_mul]
      linarith [le_abs_self r, abs_nonneg M]
    have h1 := hM w hw
    have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have h3 : |w.re| = |r| + |M| + 1 := by
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [abs_mul, hσa, one_mul, abs_of_pos (by positivity)]
    linarith [le_abs_self M, abs_nonneg r]
  intro hzK
  rcases hzK.2 with hcl | hbd
  · exact hoff z hz (hA.isClosed.closure_eq ▸ hcl)
  · apply hunb
    refine hbd.subset (hconv.isPreconnected.subset_connectedComponentIn hz ?_)
    intro w hw
    refine ⟨hw.1, ?_⟩
    rw [hA.isClosed.closure_eq]
    exact hoff w hw

include hc hd in
/-- **No new outer real point on a flat.** -/
theorem exists_ge_of_fillH_eq {t u : ℝ≥0}
    (hf : fillH (η '' Icc 0 t) = fillH (η '' Icc 0 u)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 u) :
    ∃ r', r ≤ r' ∧ 0 ≤ r' ∧ ((σ * r' : ℝ) : ℂ) ∈ η '' Icc 0 t := by
  by_contra hno
  push Not at hno
  have hσσ := sq_sign hσ
  set A := η '' Icc 0 t
  have hA : IsCompact A := N29_3.isCompact_image hc t
  set F := {z : ℂ | z.im = 0 ∧ r ≤ σ * z.re}
  have hF : IsClosed F :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have hAF : Disjoint A F := by
    rw [Set.disjoint_left]
    intro z hzA hzF
    have hz : z = ((σ * (σ * z.re) : ℝ) : ℂ) := by
      rw [← mul_assoc, hσσ, one_mul]
      exact Complex.ext (by simp) (by simp [hzF.1])
    exact hno (σ * z.re) hzF.2 (hr0.trans hzF.2) (hz ▸ hzA)
  obtain ⟨δ, hδ, hdis⟩ := hAF.exists_thickenings hA hF
  obtain ⟨v, hv, hvr⟩ := hr
  have hvt : t < v := by
    by_contra h
    push Not at h
    exact hno r le_rfl hr0 ⟨v, ⟨hv.1, h⟩, hvr⟩
  have hv0 : 0 < v := lt_of_le_of_lt zero_le hvt
  obtain ⟨δ', hδ', hδ'c⟩ := Metric.continuousAt_iff.1 hc.continuousAt (δ / 2) (by positivity)
  have hcl : v ∈ closure (Iio v) := by
    rw [closure_Iio' (show (Iio v).Nonempty from ⟨0, hv0⟩)]; exact mem_Iic.2 le_rfl
  obtain ⟨w₀, hw₀⟩ := mem_closure_iff_nhds.1 hcl (ball v δ') (ball_mem_nhds v hδ')
  obtain ⟨w, ⟨hwb, hwv⟩, hwH⟩ := hd.inter_open_nonempty (ball v δ' ∩ Iio v)
    (isOpen_ball.inter isOpen_Iio) ⟨w₀, hw₀⟩
  have hdist : dist (η w) (η v) < δ / 2 := hδ'c hwb
  rw [hvr] at hdist
  have hH : 0 < (η w).im := hwH
  have hwS : η w ∈ {z : ℂ | 0 < z.im ∧ z.im < δ / 2 ∧ r - δ / 2 < σ * z.re} := by
    have him : |(η w).im| < δ / 2 := by
      have := Complex.abs_im_le_norm (η w - ((σ * r : ℝ) : ℂ))
      rw [← Complex.dist_eq] at this
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      linarith
    have hre : |(η w).re - σ * r| < δ / 2 := by
      have := Complex.abs_re_le_norm (η w - ((σ * r : ℝ) : ℂ))
      rw [← Complex.dist_eq] at this
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    refine ⟨hH, (abs_lt.1 him).2, ?_⟩
    have h2 : σ * (η w).re - r = σ * ((η w).re - σ * r) := by
      rw [mul_sub, ← mul_assoc, hσσ, one_mul]
    have h3 : |σ * (η w).re - r| < δ / 2 := by
      rw [h2, abs_mul, abs_sign hσ, one_mul]; exact hre
    linarith [(abs_lt.1 h3).1]
  apply collar_notMem_fillH hA hσ hδ hdis hwS
  rw [hf]
  refine ⟨hH, Or.inl (subset_closure ⟨w, ⟨zero_le, (le_of_lt hwv).trans hv.2⟩, rfl⟩)⟩

include hc hd in
/-- **The outermost swallowed point is constant on a flat of the filling.** -/
theorem sSup_eq_of_fillH_eq (h0 : η 0 = 0) {t u : ℝ≥0} (htu : t ≤ u)
    (hf : fillH (η '' Icc 0 t) = fillH (η '' Icc 0 u)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sSup {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 t} =
      sSup {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 u} := by
  have hbdd : ∀ s : ℝ≥0, BddAbove {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 s} := by
    intro s
    obtain ⟨M, hM⟩ := (N29_3.isCompact_image hc s).isBounded.exists_norm_le
    refine ⟨M, fun r hr => ?_⟩
    have := hM _ hr.2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sign hσ, one_mul] at this
    exact (le_abs_self r).trans this
  have hne : ∀ s : ℝ≥0, ({r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 s}).Nonempty :=
    fun s => ⟨0, le_rfl, 0, ⟨le_rfl, zero_le⟩, by rw [h0]; simp⟩
  refine le_antisymm (csSup_le_csSup (hbdd u) (hne t) ?_) (csSup_le (hne u) ?_)
  · rintro r ⟨hr0, hr⟩
    exact ⟨hr0, image_mono (Icc_subset_Icc le_rfl htu) hr⟩
  · rintro r ⟨hr0, hr⟩
    obtain ⟨r', hrr', hr'0, hr'⟩ := exists_ge_of_fillH_eq hc hd hf hσ hr0 hr
    exact hrr'.trans (le_csSup (hbdd t) ⟨hr'0, hr'⟩)

end Flat

/-! ### From flats and continuity in capacity to a function of capacity -/

/-- A process constant on the flats of a clock `κ` and continuous along `κ` is a function of `κ`,
continuous on its range (the shape of `HalfPath.capContinuous`). -/
theorem exists_continuousOn_comp {κ : ℝ≥0 → ℝ≥0} {b : ℝ≥0 → ℝ}
    (hflat : ∀ t u, κ t = κ u → b t = b u)
    (hcont : ∀ t, Tendsto b (comap κ (𝓝 (κ t))) (𝓝 (b t))) :
    ∃ c : ℝ≥0 → ℝ, ContinuousOn c (range κ) ∧ b = c ∘ κ := by
  classical
  set c : ℝ≥0 → ℝ := fun y => if h : ∃ t, κ t = y then b h.choose else 0 with hc
  have hck : ∀ t, c (κ t) = b t := fun t => by
    have h : ∃ t', κ t' = κ t := ⟨t, rfl⟩
    rw [hc]; simp only [dif_pos h]
    exact hflat _ _ h.choose_spec
  refine ⟨c, ?_, funext fun t => (hck t).symm⟩
  rintro _ ⟨t, rfl⟩
  show Tendsto c (𝓝[range κ] (κ t)) (𝓝 (c (κ t)))
  rw [nhdsWithin, ← map_comap, tendsto_map'_iff, hck]
  have : c ∘ κ = b := funext hck
  rw [this]
  exact hcont t

end IGBlueprint.Lib.N29_3E
