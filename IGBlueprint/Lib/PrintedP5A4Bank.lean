import IGBlueprint.Lib.PrintedP5A4Germ
import IGBlueprint.Lib.PrintedP5A4Odd

/-!
# IG IV, Theorem 1.7: the means on the banks

* `bank_against`: a mean `M` on a set inside the set of a local record `(R, A', M')`, given a σ-field which
  contains the record, agrees with `M'` at the banks of `A'` seen from the smaller set.
* `chart_zoom`: a chart at a bank point, made small: its half disk is mapped into a given neighbourhood.
* `tendsto_of_zoom`: a limit for the small chart is a limit for the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib LQGMetric

section Bank

variable {p : Seed} {b : Background} {X : Type} [MeasurableSpace X] {R : Fld b.U → X} {A' A : Fld b.U → Window}
  {M' M : Fld b.U → Fld b.U}

/-- **The mean on a smaller set agrees with the mean of a record at its banks.** -/
theorem bank_against (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (m : LocalRecord b R A' M')
    (ha : ∀ᵐ h ∂b.law, b.allowed (A' h) ∧ IsCompact (b.wall (A' h)) ∧ IsConnected (b.wall (A' h)))
    (G : Iic (inferInstance : MeasurableSpace (Fld b.U)))
    (hle : (readSigma b.law fun h => (R h, b.gauge.pin (M' h))) ≤ G.1)
    (hM : SplitMean b b.law G.1 id A M) (hsub : ∀ h, points (A h) ⊆ points (A' h)) :
    ∀ᵐ h ∂b.law, ∀ (f : ℂ → ℂ) (r : ℝ), N30_4Fin.Chart f r →
      (∀ y ∈ Ioo (-r) r, f (y : ℂ) ∈ b.wall (A' h)) → MapsTo f (halfDisk r) (points (A h)) → ∀ y ∈ Ioo (-r) r,
        Tendsto (fun w => hvalue (M h) (f w) - hvalue (M' h) (f w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hbv := valid_core hb hk
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  obtain ⟨hR, f, hf, hfR⟩ := m.reads
  have hpin : AEMeasurable (fun h => b.gauge.pin (M' h)) b.law := m.mean.2.2.1.1
  have hinf : (fun h => A' h ⊓ A h) = A := funext fun h => inf_eq_right.2 (hsub h)
  have hm' : SplitMean b b.law G.1 id (fun h => A' h ⊓ A h) M := by
    rw [hinf]
    exact hM
  have h := N30_4Fin.core_conf (P := b.law) (b := b) (h := id) (M₁ := M') (M' := M) (M := M) (A₁ := A')
    (A := A) (R₁ := fun h => (R h, b.gauge.pin (M' h))) (G := G.1) G.2 hle aemeasurable_id
    m.mean hm' (ae_of_all _ fun _ _ => rfl) (hR.prodMk hpin) (a := fun r => f r.1) (hf.comp measurable_fst)
    hfR (ha.mono fun _ h => h.1.1) (ha.mono fun _ h => ⟨h.2.1.isClosed, h.2.2.isPreconnected⟩)
  filter_upwards [h, hM.2.2.2.1, m.mean.2.2.2.1, ha] with x hx hMx hMx' hax
  intro f r hc hw hmaps y hy
  have t := hx (hsub x) f r hc hw hmaps y hy
  refine t.congr' ?_
  have hO : IsOpen (points (A x)) := (A x).isOpen
  obtain ⟨g, hg, hr⟩ := hMx
  obtain ⟨g', hg', hr'⟩ := hMx'
  have hOU : points (A x) ⊆ points b.U := (hsub x).trans hax.1.1
  have hg'' := hg'.mono (hsub x)
  have hr'' : Represents (M' x) (points (A x)) g' := fun φ hφ => hr' φ (hφ.trans (hsub x))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (y : ℂ) (ε := r - |y|)
    (by have := abs_lt.2 ⟨hy.1, hy.2⟩; linarith))] with w hwH hwb
  have hwr : w ∈ halfDisk r := by
    refine ⟨hwH, mem_ball_zero_iff.2 ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwb
    have h2 := norm_le_norm_add_norm_sub' w (y : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have hfw := hmaps hwr
  show hvalue (M x - M' x) (f w) = hvalue (M x) (f w) - hvalue (M' x) (f w)
  rw [N27_3K1.hvalue_sub hO hOU hg hg'' hr hr'' hfw, N26_2.hvalue_eq hO hOU hg'' hr'' hfw,
    N26_2.hvalue_eq hO hOU hg hr hfw]

end Bank

section Zoom

variable {f : ℂ → ℂ} {r : ℝ}

/-- The map which puts the unit half disk at the point `y` of the diameter, with size `d`. -/
def zoom (y d : ℝ) (w : ℂ) : ℂ := (y : ℂ) + (d : ℂ) * w

theorem zoom_real (y d t : ℝ) : zoom y d (t : ℂ) = ((y + d * t : ℝ) : ℂ) := by
  unfold zoom
  push_cast
  ring

theorem continuous_zoom (y d : ℝ) : Continuous (zoom y d) := by
  unfold zoom
  fun_prop

theorem zoom_maps {y d : ℝ} (hd : 0 < d) (h : |y| + d ≤ r) : MapsTo (zoom y d) (halfDisk 1) (halfDisk r) := by
  intro w hw
  have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
  refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
  · show 0 < (zoom y d w).im
    have hw1 : 0 < w.im := hw.1
    simp only [zoom, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    exact mul_pos hd hw1
  · calc ‖zoom y d w‖ ≤ ‖(y : ℂ)‖ + ‖(d : ℂ) * w‖ := norm_add_le _ _
      _ = |y| + d * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
      _ < |y| + d := by
        have := mul_lt_mul_of_pos_left h1 hd
        linarith
      _ ≤ r := h

theorem zoom_param {y d t : ℝ} (hd : 0 < d) (h : |y| + d ≤ r) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    y + d * t ∈ Ioo (-r) r := by
  have h1 : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
  have h2 : |y + d * t| < r := by
    calc |y + d * t| ≤ |y| + |d * t| := abs_add_le _ _
      _ = |y| + d * |t| := by rw [abs_mul, abs_of_pos hd]
      _ < |y| + d := by
        have := mul_lt_mul_of_pos_left h1 hd
        linarith
      _ ≤ r := h
  exact abs_lt.1 h2

/-- **A small chart.** -/
theorem chart_zoom (hf : N30_4Fin.Chart f r) {y : ℝ} (hy : y ∈ Ioo (-r) r) {V : Set ℂ} (hV : IsOpen V)
    (hfV : f (y : ℂ) ∈ V) :
    ∃ d : ℝ, 0 < d ∧ |y| + d ≤ r ∧ N30_4Fin.Chart (f ∘ zoom y d) 1 ∧ MapsTo (f ∘ zoom y d) (halfDisk 1) V := by
  have hyc : (y : ℂ) ∈ closure (halfDisk r) := N30_4Fin.real_mem_closure hy
  obtain ⟨e, he, hnear⟩ := Metric.mem_nhdsWithin_iff.1
    ((hf.cont (y : ℂ) hyc).preimage_mem_nhdsWithin (hV.mem_nhds hfV))
  have hry : 0 < r - |y| := by
    have := abs_lt.2 ⟨hy.1, hy.2⟩
    linarith
  set d := min (e / 2) ((r - |y|) / 2) with hd'
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hde : d < e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdr : |y| + d ≤ r := by
    have := min_le_right (e / 2) ((r - |y|) / 2)
    linarith
  have hm := zoom_maps hd hdr
  have hmc : MapsTo (zoom y d) (closure (halfDisk 1)) (closure (halfDisk r)) := hm.closure (continuous_zoom y d)
  refine ⟨d, hd, hdr, ⟨one_pos, ?_, ?_, ?_⟩, fun w hw => ?_⟩
  · exact hf.cont.comp (continuous_zoom y d).continuousOn hmc
  · refine hf.inj.comp (fun a _ c _ hac => ?_) hmc
    unfold zoom at hac
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hd.ne') (add_left_cancel hac)
  · refine hf.diff.comp ?_ hm
    unfold zoom
    fun_prop
  · have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
    refine hnear ⟨?_, subset_closure (hm hw)⟩
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖zoom y d w - y‖ < e
    unfold zoom
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    calc d * ‖w‖ ≤ d * 1 := mul_le_mul_of_nonneg_left h1.le hd.le
      _ < e := by rwa [mul_one]

/-- **Back to the chart.** -/
theorem tendsto_of_zoom {E : Type} [TopologicalSpace E] {g : ℂ → E} {l : Filter E} {y d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun w => g (zoom y d w)) (𝓝[IGBlueprint.H] ((0 : ℝ) : ℂ)) l) :
    Tendsto g (𝓝[IGBlueprint.H] (y : ℂ)) l := by
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hb : Tendsto (fun w : ℂ => (w - y) / d) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[IGBlueprint.H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun w : ℂ => (w - y) / d := by fun_prop
      have := hc.tendsto (y : ℂ)
      rw [sub_self, zero_div] at this
      rw [Complex.ofReal_zero]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : 0 < w.im := hw
      show 0 < ((w - y) / d).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw' hd
  refine (h.comp hb).congr fun w => ?_
  show g (zoom y d ((w - y) / d)) = g w
  unfold zoom
  rw [mul_div_cancel₀ _ hdc, add_sub_cancel]

end Zoom

end IGBlueprint.PrintedP5
