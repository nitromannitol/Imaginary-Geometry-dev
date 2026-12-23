import IGBlueprint.Lib.N79_1FedPckDet
import IGBlueprint.Lib.N5_2ReversePocket
import IGBlueprint.Lib.N6_5FinSide

/-!
# Node 79.1, the pocket theorem: the side of the foot

`foot_side`: a curve `D` starts at the real point `g` near the contact `y = c u`, runs through the open half-plane off `c`, and first meets `c` at the time `r`. For `u < r` the
point `g` is beyond `y`, seen from the root; for `r < u` it is before `y`. Here `c` need not end at the pole: it is a piece of a chord (`CompletionData`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order gap_left left_contacts height_abs)

local notation "I" => unitInterval

variable {c d : Curve} {σ : Side}

/-- The case of a chord. -/
theorem side_chord (hd : Good d) {u y g : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hy : 0 ≤ σ.sign * y) (hg : 0 < σ.sign * g) (e : d.run u = realPt y) (hgd : realPt g ∉ d.trace)
    {D : ℝ → Sph} (hD : ContinuousOn D I) (h0 : D 0 = realPt g) (hin : ∀ t ∈ I, D t ∈ closure half) (hav : ∀ w ∈ Ico (0:ℝ) 1, D w ∉ d.trace)
    {r : ℝ} (hr : r ∈ I) (h1 : D 1 = d.run r) (hh : D 1 ∈ half) : (u < r → |y| < |g|) ∧ (r < u → |g| < |y|) := by
  obtain ⟨q, hq⟩ := N6_5Fin.exists_pocket hd hgd
  have hs : q.side = σ := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) hg
  have h2 := N5_2Fin.stay hq.1 hD (h0 ▸ hq.2.1) hin ⟨zero_le_one, le_rfl⟩ hav
  have hrq : r ∈ Icc q.first q.last := by
    rcases N6_6Region.closed_cases hq.1 h2 with h | h | ⟨w, hw, h⟩
    · exact absurd (h1 ▸ ⟨r, hr, rfl⟩) (N6_6Region.dom_in hq.1 h).2
    · obtain ⟨b, -, hb⟩ := hq.1.2.2.2.2.2.1 h
      exact absurd (hb ▸ hh) (real_not_half b)
    · exact hd.1 ⟨hq.1.1.trans hw.1, hw.2.trans hq.1.2.2.1⟩ hr (h.trans h1) ▸ hw
  have huc : u ∈ contacts σ d := ⟨⟨hu.1, hu.2.le⟩, by rw [mem_preimage, e]; exact mem_shore hy⟩
  have hgap := disjoint_left.1 (gap_left hd hq.1 hs)
  obtain ⟨c1, c2⟩ := left_contacts hq.1 hs
  have hord := contact_order (σ := σ) hd
  obtain ⟨-, b1, b2⟩ := base_abs hd hq.1 hq.2.1
  have hyg : |y| ≠ |g| := fun h => hgd (by
    have : y = g := by
      have h3 := sign_abs' hy; have h4 := sign_abs' hg.le
      have h5 : σ.sign * y = σ.sign * g := by rw [h3, h4, h]
      cases σ <;> simp only [Side.sign] at h5 <;> linarith
    rw [← this, ← e]; exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩)
  have hf1 : q.first < 1 := hq.1.2.1.trans_le hq.1.2.2.1
  rcases le_or_gt u q.first with h | h
  · refine ⟨fun _ => ?_, fun h3 => absurd (hrq.1.trans_lt h3) (not_lt.2 h)⟩
    obtain ⟨a, -, ha⟩ := contact_real hd c1 hf1
    have h3 := hord.monotoneOn huc c1 h
    simp only [Function.comp, e, ha] at h3
    refine lt_of_le_of_lt ?_ (b1 a ha)
    by_contra hn
    exact absurd (height_abs (not_le.1 hn)) (not_lt.2 h3)
  · have h4 : q.last ≤ u := by
      by_contra hn; exact hgap ⟨h, not_le.1 hn⟩ huc
    refine ⟨fun h3 => absurd (h3.trans_le hrq.2) (not_lt.2 h4), fun _ => ?_⟩
    obtain ⟨a, -, ha⟩ := contact_real hd c2 (h4.trans_lt hu.2)
    have h3 := hord.monotoneOn c2 huc h4
    simp only [Function.comp, e, ha] at h3
    refine lt_of_lt_of_le (b2 a ha) ?_
    by_contra hn
    exact absurd (height_abs (not_le.1 hn)) (not_lt.2 h3)

/-- **The added part of a completion is on the ray of the end of the curve.** -/
theorem added_side (hd : Good d) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) {b g : ℝ} (hb : d.run τ = realPt b)
    (hadd : ∀ w ∈ Ioo τ 1, ∃ a : ℝ, d.run w = realPt a) {w : ℝ} (hw : w ∈ Ioo τ 1) (hg : d.run w = realPt g) : 0 < b * g := by
  have hpole : ∀ s ∈ Icc τ w, d.run s ≠ pole := fun s hs h => by
    have : s = 1 := hd.1 ⟨hτ.1.le.trans hs.1, hs.2.trans hw.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans (show pole = d.run 1 from hd.2.2.1.symm))
    linarith [hs.2, hw.2]
  have hreal : ∀ s ∈ Icc τ w, ∃ a : ℝ, d.run s = realPt a := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact ⟨b, h ▸ hb⟩
    · exact hadd s ⟨h, hs.2.trans_lt hw.2⟩
  have hc : ContinuousOn (fun s => (value (d.run s)).re) (Icc τ w) := fun s hs => by
    have h1 : ContinuousAt value (d.run s) := by
      obtain ⟨a, ha⟩ := hreal s hs
      rw [ha]
      exact N1_1.continuousAt_value _
    exact (Complex.continuous_re.continuousAt.comp (h1.comp (N62_6Fin.run_c d).continuousAt)).continuousWithinAt
  have hne : ∀ s ∈ Icc τ w, (value (d.run s)).re ≠ 0 := fun s hs h => by
    obtain ⟨a, ha⟩ := hreal s hs
    have ha0 : a = 0 := by rw [ha] at h; exact h
    have : s = 0 := hd.1 ⟨hτ.1.le.trans hs.1, hs.2.trans hw.2.le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [ha, ha0, show d.run 0 = pt 0 from hd.2.1]; simp [realPt])
    linarith [hs.1, hτ.1]
  have e1 : (value (d.run τ)).re = b := by rw [hb]; rfl
  have e2 : (value (d.run w)).re = g := by rw [hg]; rfl
  by_contra hn
  have hiv := intermediate_value_uIcc (a := τ) (b := w) (f := fun s => (value (d.run s)).re) (by rwa [uIcc_of_le hw.1.le])
  have h0 : (0:ℝ) ∈ uIcc (value (d.run τ)).re (value (d.run w)).re := by
    rw [e1, e2, mem_uIcc]
    rcases le_total b 0 with h | h
    · rcases le_or_gt 0 g with h' | h'
      · exact .inl ⟨h, h'⟩
      · rcases h.eq_or_lt with h2 | h2
        · exact .inr ⟨h'.le, h2.symm.le⟩
        · exact absurd (mul_pos_of_neg_of_neg h2 h') hn
    · rcases le_or_gt g 0 with h' | h'
      · exact .inr ⟨h', h⟩
      · rcases h.eq_or_lt with h2 | h2
        · exact .inl ⟨h2.symm.le, h'.le⟩
        · exact absurd (mul_pos h2 h') hn
  obtain ⟨s, hs, hs0⟩ := hiv h0
  rw [uIcc_of_le hw.1.le] at hs
  exact hne s hs hs0

/-- **The side of the foot.** -/
theorem foot_side (hc : N5_2.CompletionData c) {u y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hy : y ≠ 0) (e : c.run u = realPt y) :
    ∃ δ > 0, ∀ (D : ℝ → Sph) (a t g r : ℝ), ContinuousOn D I → (∀ t ∈ I, D t ∈ closure half) → 0 ≤ a → a < t → t ≤ 1 → D a = realPt g → |g - y| < δ → D a ∉ c.trace →
      (∀ w ∈ Ioo a t, D w ∈ half ∧ D w ∉ c.trace) → r ∈ I → D t = c.run r → D t ∈ half → (u < r → 0 < (g - y) * y) ∧ (r < u → (g - y) * y < 0) := by
  obtain ⟨d, hds, hdh, τ, hτ, hpre, hsub, hadd⟩ := hc
  have hd : Good d := ⟨hds, hdh⟩
  have hrun : ∀ r ∈ I, c.run r = d.run (τ * r) := fun r hr => by rw [← hpre, N5_2.normalized_prefix_run ⟨hτ.1.le, hτ.2⟩ hr]
  obtain ⟨σ, hσ⟩ : ∃ s : Side, 0 < s.sign * y := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have huI := Ioo_subset_Icc_self hu
  have hτu : τ * u < τ := by nlinarith [hτ.1, hu.2]
  -- the end of the curve, when it is on the ray, is at a positive distance beyond `y`
  obtain ⟨δ₁, hδ₁, hend⟩ : ∃ δ₁ > 0, ∀ b : ℝ, d.run τ = realPt b → 0 < σ.sign * b → |y| + δ₁ ≤ |b| := by
    by_cases h : ∃ b : ℝ, d.run τ = realPt b ∧ 0 < σ.sign * b
    · obtain ⟨b, hb, hbs⟩ := h
      have h1 := contact_order (σ := σ) hd (a := τ * u) (b := τ) ⟨⟨mul_nonneg hτ.1.le hu.1.le, hτu.le.trans hτ.2⟩, by rw [mem_preimage, ← hrun u huI, e]; exact mem_shore hσ.le⟩
        ⟨⟨hτ.1.le, hτ.2⟩, by rw [mem_preimage, hb]; exact mem_shore hbs.le⟩ hτu
      simp only [Function.comp, ← hrun u huI, e, hb] at h1
      have h2 := abs_of_height h1
      refine ⟨|b| - |y|, by linarith, fun b' hb' _ => ?_⟩
      have : b = b' := by rw [hb] at hb'; exact_mod_cast OnePoint.coe_injective hb'
      rw [← this]; linarith
    · exact ⟨1, one_pos, fun b hb hbs => absurd ⟨b, hb, hbs⟩ h⟩
  refine ⟨min δ₁ |y|, lt_min hδ₁ (abs_pos.2 hy), fun D a t g r hD hin ha hat ht hg hgy hgc hfree hr hDt hh => ?_⟩
  have hgy1 := hgy.trans_le (min_le_left _ _)
  have hgy2 := hgy.trans_le (min_le_right _ _)
  have hgσ : 0 < σ.sign * g := by
    have h1 := sign_abs' hσ.le
    have h2 := (abs_lt.1 hgy2)
    cases σ <;> simp only [Side.sign] at * <;> linarith
  have hprod : (g - y) * y = (|g| - |y|) * |y| := by
    rw [← sign_abs' hσ.le, ← sign_abs' hgσ.le]
    have := N6_6.sign_mul_self σ
    linear_combination (-(g - y) * y) * this
  have hy0 : 0 < |y| := abs_pos.2 hy
  suffices H : (u < r → |y| < |g|) ∧ (r < u → |g| < |y|) by
    rw [hprod]
    exact ⟨fun h => mul_pos (sub_pos.2 (H.1 h)) hy0, fun h => mul_neg_of_neg_of_pos (sub_neg.2 (H.2 h)) hy0⟩
  have hsame : 0 ≤ y * g := by
    have := N6_6.sign_mul_self σ
    have h1 := mul_pos hσ hgσ
    have h2 : σ.sign * y * (σ.sign * g) = y * g := by linear_combination (y * g) * this
    linarith
  by_cases hgd : realPt g ∈ d.trace
  · -- the foot is on the added part
    have hgn : realPt g ∉ c.trace := hg ▸ hgc
    rcases hadd _ ⟨hgd, hgn⟩ with h | ⟨a', h, hh'⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    have hag : g = a' := by exact_mod_cast OnePoint.coe_injective h
    rw [← hag] at hh'
    have h1 : |y| < |g| := hh' y (e ▸ ⟨u, huI, rfl⟩) hsame
    refine ⟨fun _ => h1, fun _ => ?_⟩
    exfalso
    obtain ⟨w, hw, hwg⟩ := hgd
    have hwτ : τ < w := by
      by_contra hn
      refine hgn ⟨w / τ, ⟨div_nonneg hw.1 hτ.1.le, (div_le_one hτ.1).2 (not_lt.1 hn)⟩, ?_⟩
      rw [hrun _ ⟨div_nonneg hw.1 hτ.1.le, (div_le_one hτ.1).2 (not_lt.1 hn)⟩, mul_div_cancel₀ _ hτ.1.ne', hwg]
    have hw1 : w < 1 := lt_of_le_of_ne hw.2 fun h => by
      rw [h, show d.run 1 = pole from hd.2.2.1] at hwg; exact OnePoint.infty_ne_coe _ hwg
    have hout : ∀ s ∈ Ioo τ 1, ∃ a : ℝ, d.run s = realPt a := fun s hs => by
      have hsI : s ∈ I := ⟨hτ.1.le.trans hs.1.le, hs.2.le⟩
      have hsc : d.run s ∉ c.trace := by
        rintro ⟨v, hv, hv'⟩
        rw [hrun v hv] at hv'
        have := hd.1 ⟨mul_nonneg hτ.1.le hv.1, (mul_le_of_le_one_right hτ.1.le hv.2).trans hτ.2⟩ hsI hv'
        have := mul_le_of_le_one_right hτ.1.le hv.2
        linarith [hs.1]
      rcases hadd _ ⟨⟨s, hsI, rfl⟩, hsc⟩ with h | ⟨a, h, -⟩
      · have : s = 1 := hd.1 hsI ⟨zero_le_one, le_rfl⟩ (h.trans (show pole = d.run 1 from hd.2.2.1.symm))
        linarith [hs.2]
      · exact ⟨a, h⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, d.run τ = realPt b := by
      have hK : IsClosed {q : Sph | q ∉ half} := (OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im)).isClosed_compl
      have h2 : d.run τ ∈ {q : Sph | q ∉ half} := by
        refine hK.mem_of_tendsto ((N62_6Fin.run_c d).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi τ))) ?_
        filter_upwards [Ioo_mem_nhdsGT (hwτ.trans hw1)] with s hs
        obtain ⟨a, ha⟩ := hout s hs
        rw [ha]; exact real_not_half a
      refine (half_or_real (hd.2.2.2 ⟨τ, ⟨hτ.1.le, hτ.2⟩, rfl⟩) fun h => ?_).resolve_left h2
      have : τ = 1 := hd.1 ⟨hτ.1.le, hτ.2⟩ ⟨zero_le_one, le_rfl⟩ (h.trans (show pole = d.run 1 from hd.2.2.1.symm))
      linarith
    have hbg := added_side hd hτ hb hout ⟨hwτ, hw1⟩ hwg
    have hbσ : 0 < σ.sign * b := by cases σ <;> simp only [Side.sign] at hgσ ⊢ <;> nlinarith
    have h3 := hend b hb hbσ
    have h4 : |b| < |g| := hh' b (by
      have : c.run 1 = realPt b := by rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one, hb]
      exact this ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hbg.le
    have h5 : |g| - |y| ≤ |g - y| := abs_sub_abs_le_abs_sub g y
    linarith
  · have hm : ∀ w ∈ I, a + (t - a) * w ∈ I := fun w hw => ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
    have hav : ∀ w ∈ Ico (0:ℝ) 1, D (a + (t - a) * w) ∉ d.trace := fun w hw hwd => by
      rcases hw.1.eq_or_lt with h | h
      · rw [← h, mul_zero, add_zero, hg] at hwd; exact hgd hwd
      · obtain ⟨h1, h2⟩ := hfree (a + (t - a) * w) ⟨by nlinarith, by nlinarith [hw.2]⟩
        rcases hadd _ ⟨hwd, h2⟩ with h3 | ⟨a', h3, -⟩
        · rw [h3] at h1; obtain ⟨z, -, hz⟩ := h1; exact OnePoint.coe_ne_infty _ hz
        · rw [h3] at h1; exact real_not_half _ h1
    have h1 := side_chord hd (u := τ * u) (r := τ * r) (D := fun w => D (a + (t - a) * w)) ⟨mul_nonneg hτ.1.le hu.1.le, hτu.trans_le hτ.2⟩ hσ.le hgσ (by rw [← hrun u huI, e]) hgd
      (hD.comp (by fun_prop) hm) (by simpa using hg) (fun w hw => hin _ (hm w hw)) hav
      ⟨mul_nonneg hτ.1.le hr.1, (mul_le_of_le_one_right hτ.1.le hr.2).trans hτ.2⟩ (by show D (a + (t - a) * 1) = _; rw [← hrun r hr, ← hDt]; congr 1; ring)
      (by show D (a + (t - a) * 1) ∈ _; rw [show a + (t - a) * 1 = t by ring]; exact hh)
    exact ⟨fun h => h1.1 (mul_lt_mul_of_pos_left h hτ.1), fun h => h1.2 (mul_lt_mul_of_pos_left h hτ.1)⟩

end IGBlueprint.Lib.N79_1Fed
