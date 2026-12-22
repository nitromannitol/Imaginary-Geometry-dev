import IGBlueprint.Lib.N27_3K6Visit

/-!
# K6, part A.6: a visit contradicts the bound of the observable

One path. Let `x_k < x_j` be right marks, `x_j` passive (weight zero) and next to `x_k`, and let the weights up to
`x_k` sum to `S ≤ -2`. If the trace visits the open interval between `x_j` and the next mark, then the picture `LowPic`
holds at some rational time, and `(V^j - W)/(V^j - V^k)` is unbounded on it: otherwise the energy bound for the
difference of the two marks would keep `V^j - V^k` away from zero, while both marks collide with the driver.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.GB7a InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (rhoY)

/-- `H(log o - log e) < K` bounds the ratio `(o + e)/e`. -/
theorem add_le_of_hH_lt {o e K : ℝ} (ho : 0 < o) (he : 0 < e) (h : hH (Real.log o - Real.log e) < K) :
    o + e ≤ Real.exp (Real.exp K) * e := by
  have h1 : 1 + Real.exp (Real.log o - Real.log e) = (o + e) / e := by
    rw [Real.exp_sub, Real.exp_log ho, Real.exp_log he]
    field_simp
    ring
  unfold hH at h
  rw [h1] at h
  have hu : 0 < (o + e) / e := by positivity
  have hd : 0 < 1 + Real.log ((o + e) / e) := by
    have : 1 ≤ (o + e) / e := by rw [le_div_iff₀ he]; linarith
    linarith [Real.log_nonneg this]
  have h2 := (Real.log_lt_iff_lt_exp hd).1 h
  have h3 : Real.log ((o + e) / e) < Real.exp K := by linarith
  have h4 := (Real.log_lt_iff_lt_exp hu).1 h3
  exact ((div_lt_iff₀ he).1 h4).le

/-- **The gap of two marks with bounded ratio and bounded energy does not close.** -/
theorem gap_lower_bound {o u : ℝ → ℝ} {q t : ℝ} (hqt : q ≤ t) (hoc : ContinuousOn o (Icc q t))
    (huc : ContinuousOn u (Icc q t)) (ho : ∀ s ∈ Icc q t, 0 < o s) (hou : ∀ s ∈ Icc q t, o s < u s)
    (heq : ∀ s ∈ Icc q t, u s - o s = u q - o q + ∫ r in q..s, (2 / u r - 2 / o r))
    {M C : ℝ} (hM : ∀ s ∈ Icc q t, u s ≤ M * (u s - o s)) (hC : ∫ s in q..t, (1 / o s - 1 / u s) ^ 2 ≤ C) :
    Real.log (u q - o q) - 2 * M ^ 2 * C ≤ Real.log (u t - o t) := by
  have hu : ∀ s ∈ Icc q t, 0 < u s := fun s hs => (ho s hs).trans (hou s hs)
  have he : ∀ s ∈ Icc q t, 0 < u s - o s := fun s hs => sub_pos.2 (hou s hs)
  have hgc : ContinuousOn (fun r => 2 / u r - 2 / o r) (Icc q t) :=
    (continuousOn_const.div huc fun s hs => (hu s hs).ne').sub
      (continuousOn_const.div hoc fun s hs => (ho s hs).ne')
  have hEc : ContinuousOn (fun s => Real.log (u s - o s)) (Icc q t) := (huc.sub hoc).log fun s hs => (he s hs).ne'
  have hdc : ContinuousOn (fun s => -2 / (o s * u s)) (Icc q t) :=
    continuousOn_const.div (hoc.mul huc) fun s hs => (mul_pos (ho s hs) (hu s hs)).ne'
  have hder : ∀ x ∈ Ioo q t, HasDerivAt (fun s => Real.log (u s - o s)) (-2 / (o x * u x)) x := by
    intro x hx
    have hxI : x ∈ Icc q t := ⟨hx.1.le, hx.2.le⟩
    have hnh : Icc q t ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hint : IntervalIntegrable (fun r => 2 / u r - 2 / o r) volume q x :=
      (hgc.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have h1 : HasDerivAt (fun s => u q - o q + ∫ r in q..s, (2 / u r - 2 / o r)) (2 / u x - 2 / o x) x := by
      refine (intervalIntegral.integral_hasDerivAt_right hint ?_ (hgc.continuousAt hnh)).const_add _
      exact hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono
        (by rw [nhdsWithin_eq_nhds.2 hnh])
    have h2 : HasDerivAt (fun s => u s - o s) (2 / u x - 2 / o x) x :=
      h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnh fun s hs => heq s hs)
    refine (h2.log (he x hxI).ne').congr_deriv ?_
    have a1 := (ho x hxI).ne'
    have a2 := (hu x hxI).ne'
    have a3 := (he x hxI).ne'
    field_simp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hqt hEc hder
    (hdc.intervalIntegrable_of_Icc hqt)
  have hsqc : ContinuousOn (fun s => (1 / o s - 1 / u s) ^ 2) (Icc q t) :=
    ((continuousOn_const.div hoc fun s hs => (ho s hs).ne').sub
      (continuousOn_const.div huc fun s hs => (hu s hs).ne')).pow 2
  have hle : ∫ s in q..t, -(2 * M ^ 2) * (1 / o s - 1 / u s) ^ 2 ≤ ∫ s in q..t, -2 / (o s * u s) := by
    refine intervalIntegral.integral_mono_on hqt ((continuousOn_const.mul hsqc).intervalIntegrable_of_Icc hqt)
      (hdc.intervalIntegrable_of_Icc hqt) fun s hs => ?_
    have a1 := ho s hs
    have a2 := hu s hs
    have a3 := hou s hs
    have a4 := hM s hs
    have e1 : (1 / o s - 1 / u s) ^ 2 = (u s - o s) ^ 2 / (o s ^ 2 * u s ^ 2) := by field_simp
    have e2 : u s ^ 2 ≤ M ^ 2 * (u s - o s) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ a2.le a4 2
    rw [e1, neg_mul, neg_div, neg_le_neg_iff, div_le_iff₀ (mul_pos a1 a2)]
    have e3 : 2 * M ^ 2 * ((u s - o s) ^ 2 / (o s ^ 2 * u s ^ 2)) * (o s * u s) =
        2 * (M ^ 2 * (u s - o s) ^ 2) / (o s * u s) := by field_simp
    rw [e3, le_div_iff₀ (mul_pos a1 a2)]
    nlinarith
  rw [hFTC, intervalIntegral.integral_const_mul] at hle
  have h5 : 2 * M ^ 2 * ∫ s in q..t, (1 / o s - 1 / u s) ^ 2 ≤ 2 * M ^ 2 * C :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  linarith

variable {nL nR : ℕ} {Ω : Type*} {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {k j₀ : Fin nR} {S : ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {ω : Ω} {η : ℝ≥0 → ℂ}

/-- **A visit beyond the passive mark gives a picture on which the observable is unbounded.** -/
theorem exists_lowPic_of_visit (hκ : 0 < κ) (h : Sec2.IsForcePath xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) (ζ ω)) (hord : IsOrderedForceWord xL xR)
    (hη : IsGeneratingTrace (W · ω) (ζ ω) η) (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ ω})
    (hlimζ : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ ω → ∃ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
      Tendsto (fun t => (W t ω, fun i => VL i t ω, fun i => VR i t ω)) (𝓝[<] T) (𝓝 (w₀, vL₀, vR₀)))
    (hkj : xR k < xR j₀) (hbet : ∀ j, xR j ≤ xR j₀ → xR j ≤ xR k ∨ j = j₀) (hρ : ρR j₀ = 0)
    (hSdef : S = ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ xR k), ρR i) (hS : S ≤ -2)
    {a' : ℝ} (hnext : ∀ j, xR j₀ < xR j → a' ≤ xR j)
    (hvis : ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω ∧ ∃ y ∈ Ioo (xR j₀) a', η t = y) :
    ∃ (q : ℚ) (T : ℝ≥0) (C : ℕ), LowPic κ ρL xR ρR k j₀ S W VL VR ζ (q : ℝ).toNNReal C ω T ∧
      ¬ ∃ K : ℝ, ∀ t : ℝ≥0, (q : ℝ).toNNReal ≤ t → t < T → VR k t ω < VR j₀ t ω ∧ hY W VR k j₀ ω t < K := by
  classical
  obtain ⟨q, T, hq0, hqT, hTζ, hoff, hbey, hen, hcoll⟩ :=
    exists_restart_of_visit (k := j₀) h hord hη hinj hlimζ hnext hvis
  have hjk : j₀ ≠ k := fun e => by rw [e] at hkj; exact lt_irrefl _ hkj
  have hltζ : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < ζ ω := fun t ht => (ENNReal.coe_lt_coe.2 ht).trans_le hTζ
  have hqN : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hqle : ∀ t : ℝ≥0, (q : ℝ).toNNReal ≤ t → (q : ℝ) ≤ t := fun t ht => by
    rw [← hqN]; exact NNReal.coe_le_coe.2 ht
  -- the marks up to `x_{j₀}`
  have hfil : Finset.univ.filter (fun j => xR j ≤ xR j₀) =
      insert j₀ (Finset.univ.filter (fun j => xR j ≤ xR k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj => (hbet j hj).symm, fun hj => hj.elim (fun e => by rw [e]) fun hj => hj.trans hkj.le⟩
  have hj₀ : j₀ ∉ Finset.univ.filter (fun j => xR j ≤ xR k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hkj
  -- the inner gap is positive
  have hpos : ∀ t : ℝ≥0, t < T → W t ω < VR k t ω := by
    intro t ht
    refine lt_of_le_of_ne (h.w_le_vR (hltζ t ht) k) fun he => ?_
    refine h.not_threshold (hltζ t ht) (Or.inr ?_)
    have hsub : ∀ j, VR j t ω = W t ω ↔ xR j ≤ xR k ∨ (j = j₀ ∧ VR j₀ t ω = W t ω) := by
      intro j
      constructor
      · intro hj
        by_cases hjj : j = j₀
        · exact Or.inr ⟨hjj, by rw [← hjj]; exact hj⟩
        · refine Or.inl ?_
          by_contra hcon
          have : xR j₀ < xR j := by
            by_contra h1
            exact (hbet j (not_lt.1 h1)).elim hcon hjj
          exact absurd hj (hbey t ht j this).ne'
      · rintro (hj | ⟨rfl, hj⟩)
        · refine le_antisymm ?_ (h.w_le_vR (hltζ t ht) j)
          have hle : VR j t ω ≤ VR k t ω := by
            rcases hj.lt_or_eq with hlt | heq
            · exact h.monotone_vR (hltζ t ht) (not_lt.1 fun hkj' => absurd hlt (not_lt.2 (hord.2.2.1 hkj'.le)))
            · exact (G12.eq_of_forceEq_right h heq (hltζ t ht)).le
          exact hle.trans he.ge
        · exact hj
    have hsum : ∑ j ∈ Finset.univ.filter (fun j => VR j t ω = W t ω), ρR j = S := by
      rw [hSdef, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjj : j = j₀
      · rw [hjj, hρ, ite_self, ite_self]
      · have := hsub j
        simp only [hjj, false_and, or_false] at this
        simp only [this]
    show ∑ j ∈ Finset.univ.filter (fun j => VR j t ω = W t ω), ρR j ≤ -2
    rw [hsum]; exact hS
  -- the drift energy
  obtain ⟨C₁, hC₁⟩ := hen (Sum.elim ρL fun j => ρR j - lowRefW xR ρR k j₀ S j) (by
    simp only [Sum.elim_inr]
    rw [hfil, Finset.sum_insert hj₀, Finset.sum_sub_distrib, ← hSdef]
    have e1 : lowRefW xR ρR k j₀ S j₀ = 0 := by simp [lowRefW, hjk, hρ]
    have e2 : ∑ j ∈ Finset.univ.filter (fun j => xR j ≤ xR k), lowRefW xR ρR k j₀ S j = S := by
      have e : ∀ j ∈ Finset.univ.filter (fun j => xR j ≤ xR k), lowRefW xR ρR k j₀ S j =
          if j = k then S else 0 := fun j hj => by
        have hj' : xR j ≠ xR j₀ := ((Finset.mem_filter.1 hj).2.trans_lt hkj).ne
        simp only [lowRefW, hj', ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
      simp
    rw [e1, e2, hρ]; ring)
  obtain ⟨C₂, hC₂⟩ := hen (Sum.elim 0 fun j => (if j = k then 1 else 0) - if j = j₀ then 1 else 0) (by
    simp only [Sum.elim_inr]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [hkj.le])
  refine ⟨q, T, ⌈C₁ / κ⌉₊, ⟨?_, hTζ, hpos, fun t hqt ht => hoff t (hqle t hqt) ht, fun t hqt ht => ?_⟩, ?_⟩
  · rw [← NNReal.coe_lt_coe, hqN]; exact hqT
  · have hb := hC₁ t (hqle t hqt) ht
    have hκC : C₁ ≤ κ * (⌈C₁ / κ⌉₊ : ℝ) := by
      have := Nat.le_ceil (C₁ / κ)
      rw [div_le_iff₀ hκ] at this
      linarith
    rw [hqN]
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s _ => ?_)) (hb.trans hκC)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← neg_sq]
    congr 1
    unfold lowD
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← div_neg, neg_sub]
    · exact Finset.sum_congr rfl fun j _ => by rw [← div_neg, neg_sub]
  · rintro ⟨K, hK⟩
    set o : ℝ → ℝ := fun s => VR k s.toNNReal ω - W s.toNNReal ω with ho
    set u : ℝ → ℝ := fun s => VR j₀ s.toNNReal ω - W s.toNNReal ω with hu
    set M := Real.exp (Real.exp K)
    have hqT' : (q : ℝ).toNNReal < T := by rw [← NNReal.coe_lt_coe, hqN]; exact hqT
    set D := Real.log (u q - o q) - 2 * M ^ 2 * C₂ with hD
    -- the gap stays above `e^D`
    have hlow : ∀ t : ℝ≥0, (q : ℝ).toNNReal ≤ t → t < T → Real.exp D ≤ VR j₀ t ω - VR k t ω := by
      intro t hqt ht
      have hqt' := hqle t hqt
      have hs0 : ∀ s ∈ Icc (q : ℝ) t, 0 ≤ s := fun s hs => hq0.le.trans hs.1
      have hsN : ∀ s ∈ Icc (q : ℝ) t, (q : ℝ).toNNReal ≤ s.toNNReal ∧ s.toNNReal < T := fun s hs =>
        ⟨Real.toNNReal_le_toNNReal hs.1, by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hs0 s hs)]
          exact hs.2.trans_lt (NNReal.coe_lt_coe.2 ht)⟩
      have hmaps : MapsTo Real.toNNReal (Icc (q : ℝ) t) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := fun r hr =>
        hltζ _ (hsN r hr).2
      have hcw : ContinuousOn (fun r : ℝ => W r.toNNReal ω) (Icc (q : ℝ) t) :=
        h.continuousOn_w.comp continuous_real_toNNReal.continuousOn hmaps
      have hcv : ∀ j, ContinuousOn (fun r : ℝ => VR j r.toNNReal ω) (Icc (q : ℝ) t) := fun j =>
        (h.continuousOn_vR j).comp continuous_real_toNNReal.continuousOn hmaps
      have hint : ∀ j, ∀ s ∈ Icc (q : ℝ) t,
          IntervalIntegrable (fun r : ℝ => 2 / (VR j r.toNNReal ω - W r.toNNReal ω)) volume 0 s := fun j s hs => by
        have := h.intervalIntegrable_forceR (hltζ _ (hsN s hs).2) j
        rwa [Real.coe_toNNReal _ (hs0 s hs)] at this
      have hV : ∀ j, ∀ s ∈ Icc (q : ℝ) t, VR j s.toNNReal ω = VR j (q : ℝ).toNNReal ω +
          ∫ r in (q : ℝ)..s, 2 / (VR j r.toNNReal ω - W r.toNNReal ω) := fun j s hs => by
        have hqI : (q : ℝ) ∈ Icc (q : ℝ) t := ⟨le_rfl, hqt'⟩
        have h1 := h.vR_eq (hltζ _ (hsN s hs).2) j
        have h2 := h.vR_eq (hltζ _ (hsN q hqI).2) j
        rw [Real.coe_toNNReal _ (hs0 s hs)] at h1
        rw [Real.coe_toNNReal _ hq0.le] at h2
        rw [h1, h2, ← intervalIntegral.integral_interval_sub_left (hint j s hs) (hint j q hqI)]
        ring
      have hbd := gap_lower_bound (o := o) (u := u) (q := q) (t := t) (M := M) (C := C₂) hqt'
        ((hcv k).sub hcw) ((hcv j₀).sub hcw)
        (fun s hs => sub_pos.2 (hpos _ (hsN s hs).2))
        (fun s hs => sub_lt_sub_right (hK _ (hsN s hs).1 (hsN s hs).2).1 _)
        (fun s hs => by
          have hi := fun j => (hint j q ⟨le_rfl, hqt'⟩).symm.trans (hint j s hs)
          have e := intervalIntegral.integral_sub (hi j₀) (hi k)
          simp only [ho, hu]
          rw [e, hV j₀ s hs, hV k s hs]
          ring)
        (fun s hs => by
          have h1 := hpos _ (hsN s hs).2
          have h2 := hK _ (hsN s hs).1 (hsN s hs).2
          have h3 := add_le_of_hH_lt (sub_pos.2 h1) (sub_pos.2 h2.1) h2.2
          simp only [ho, hu]
          have e1 : VR j₀ s.toNNReal ω - W s.toNNReal ω - (VR k s.toNNReal ω - W s.toNNReal ω) =
            VR j₀ s.toNNReal ω - VR k s.toNNReal ω := by ring
          rw [e1]
          linarith)
        (by
          refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s _ => ?_)) (hC₂ t hqt' ht)
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_div, Finset.sum_const_zero, zero_add,
            sub_div, Finset.sum_sub_distrib, ite_div, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ho, hu])
      have hgap := (hK t hqt ht).1
      have e2 : u t - o t = VR j₀ t ω - VR k t ω := by
        simp only [ho, hu, Real.toNNReal_coe]; ring
      rw [e2] at hbd
      calc Real.exp D ≤ Real.exp (Real.log (VR j₀ t ω - VR k t ω)) := Real.exp_le_exp.2 hbd
        _ = _ := Real.exp_log (sub_pos.2 hgap)
    -- but both marks collide with the driver
    have hlim : Tendsto (fun t => VR j₀ t ω - VR k t ω) (𝓝[<] T) (𝓝 0) := by
      have := (hcoll j₀ le_rfl).sub (hcoll k hkj.le)
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      ring
    have hne : (𝓝[<] T).NeBot := Sec2.IsForcePath.neBot_nhdsLT (lt_of_le_of_lt zero_le hqT')
    have hev : ∀ᶠ t in 𝓝[<] T, Real.exp D ≤ VR j₀ t ω - VR k t ω := by
      filter_upwards [Ico_mem_nhdsLT hqT'] with t ht
      exact hlow t ht.1 ht.2
    exact absurd (ge_of_tendsto hlim hev) (not_le.2 (Real.exp_pos D))

end IGBlueprint.Lib.N27_3K6
