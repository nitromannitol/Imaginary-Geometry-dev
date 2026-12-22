import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1BankShrink

/-! Shrinking an incident Jordan bank retains the frozen one-sided access condition. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arcInt)

namespace IGBlueprint.Lib.N30_1ShrinkAccess

private theorem image_diameter_mul {r : ℝ} (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' (Complex.ofReal '' Ioo (-1) 1) =
      Complex.ofReal '' Ioo (-r) r := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨r * t, ⟨?_, ?_⟩, by push_cast; rfl⟩
    · simpa using mul_lt_mul_of_pos_left ht.1 hr
    · simpa using mul_lt_mul_of_pos_left ht.2 hr
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Complex.ofReal (t / r), ⟨t / r, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (lt_div_iff₀ hr).mpr (by simpa using ht.1)
    · exact (div_lt_iff₀ hr).mpr (by simpa using ht.2)
    · change (r : ℂ) * (↑(t / r) : ℂ) = (t : ℂ)
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr.ne']

/-- Positive scaling sends a unit half-disk to the half-disk of the given radius. -/
theorem image_halfDisk_mul {r : ℝ} (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' (H ∩ D) = H ∩ ball (0 : ℂ) r := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change 0 < ((r : ℂ) * x).im
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
        mul_pos hr hx.1
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx.2) hr
  · rintro ⟨hzH, hzB⟩
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    refine ⟨(r⁻¹ : ℝ) * z, ⟨?_, ?_⟩, ?_⟩
    · change 0 < ((↑r⁻¹ : ℂ) * z).im
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
        mul_pos (inv_pos.mpr hr) hzH
    · change (↑r⁻¹ : ℂ) * z ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        mul_comm, ← div_eq_mul_inv, div_lt_one hr]
      exact mem_ball_zero_iff.mp hzB
    · change (r : ℂ) * ((↑r⁻¹ : ℂ) * z) = z
      rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hr', one_mul]

/-- If an approach eventually uses an incident Jordan side, any sufficiently small diameter
that lies on the original arc gives a one-sided access for that actual recorded subarc. -/
theorem oneSidedAccess_of_restricted_bank {c : Curve} {w : ℝ → ℂ} {O A : Set ℂ}
    {f : ℂ → ℂ} {x : ℂ} {e : ℂ ≃ₜ ℂ} {r : ℝ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hr : 0 < r) (hr1 : r ≤ 1) (he0 : e 0 = f x)
    (hdiam : MapsTo (e ∘ Complex.ofReal) (Icc (-r) r) (arcInt w))
    (hside : e '' (H ∩ D) ⊆ A) (hfx : ContinuousWithinAt f O x)
    (hev : ∀ᶠ z in 𝓝[O] x, f z ∈ e '' (H ∩ D))
    (hrecord : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      (c.part s t).Simple ∧ pt ⁻¹' (c.part s t).openTrace = arcInt (N30_1Disk.sub w s t)) :
    oneSidedAccess c A O f x := by
  let d := Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  let G := d.trans e
  have hG0 : G 0 = f x := by change e ((r : ℂ) * 0) = f x; rw [mul_zero, he0]
  have hGdiam : G '' (Complex.ofReal '' Ioo (-1) 1) = (e ∘ Complex.ofReal) '' Ioo (-r) r := by
    calc
      _ = e '' ((fun z : ℂ => (r : ℂ) * z) '' (Complex.ofReal '' Ioo (-1) 1)) :=
        (image_image e _ _).symm
      _ = _ := by
        rw [image_diameter_mul hr]
        exact image_image e Complex.ofReal _
  have hGface : G '' (H ∩ D) = e '' (H ∩ ball (0 : ℂ) r) := by
    calc
      _ = e '' ((fun z : ℂ => (r : ℂ) * z) '' (H ∩ D)) := (image_image e _ _).symm
      _ = _ := by rw [image_halfDisk_mul hr]
  obtain ⟨s, t, hs, hst, ht, heSub⟩ := N30_1BankShrink.exists_subarc_of_embedded_interval
    hwc hwi (by linarith) (e.continuous.comp Complex.continuous_ofReal).continuousOn
    (e.injective.comp Complex.ofReal_injective).injOn hdiam
  obtain ⟨hc, htrace⟩ := hrecord s t hs hst ht
  refine ⟨G, s, t, hs, hst, ht, hc, hG0, hGdiam.trans (heSub.trans htrace.symm), ?_, ?_⟩
  · rw [hGface]
    exact (image_mono (inter_subset_inter_right _ (ball_subset_ball hr1))).trans hside
  · have hlim : Tendsto (e.symm ∘ f) (𝓝[O] x) (𝓝 0) := by
      have h := (e.symm.continuous.continuousAt (x := f x)).tendsto.comp hfx.tendsto
      rwa [← he0, e.symm_apply_apply] at h
    have hnear := hlim (ball_mem_nhds (0 : ℂ) hr)
    rw [hGface]
    filter_upwards [hev, hnear] with z hz hz'
    obtain ⟨u, hu, he⟩ := hz
    refine ⟨u, ⟨hu.1, ?_⟩, he⟩
    change e.symm (f z) ∈ ball (0 : ℂ) r at hz'
    rwa [← he, e.symm_apply_apply] at hz'

end IGBlueprint.Lib.N30_1ShrinkAccess
