import IGBlueprint.Lib.N43_3FinRsmMea
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N29_8FibFree
import IGBlueprint.Lib.N9_8U

/-!
# Node 43.3, `MeanStep`: the mean at the real line, and its growth

`ae_line`: at a real point which the arc does not touch, off the changes, the mean has the boundary value (25.5, in the form
`N29_8Fin.odd_of`, against the field without observation). `ae_grow`: the logarithmic bound along every bank chart
(`N29_8Fin.chart_log`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rsm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (odd_of odd_lim chart_log)
open IGBlueprint.Lib.N29_8Fib (shift_chart)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem gff (hb : b.valid) : GFF b.law id b.mean := N25_2.gff_gffLaw N7_1F.hWin_adm (mean_loc hb)

/-- The field without observation. -/
theorem center (hb : b.valid) :
    GreenGiven b.law ⊥ (fun h : HField => id h - regular hWin b.mean) (fun _ => 0) (points ∘ fun _ => hWin) := by
  have h := gff hb
  have h1 : GFF b.law (fun h : HField => id h - regular hWin b.mean) (fun _ => 0) := by
    refine ⟨h.1, N25_2.measurable_fld_iff.2 fun ψ =>
      ((LQGMetric.measurable_distOn_apply ψ).comp h.2.1).sub measurable_const, ?_⟩
    have h2 : (fun (φ : HTest) (ω : HField) => (id ω - regular hWin b.mean) φ - ∫ z, (0 : ℝ) * φ z) =
        fun (φ : HTest) (ω : HField) => ω φ - ∫ z, b.mean z * φ z := by
      funext φ ω
      simp only [zero_mul, integral_zero, sub_zero]
      show (id ω : HField) φ - regular hWin _ φ = _
      rw [N25_2.regular_apply (mean_loc hb)]; rfl
    rw [h2]; exact h.2.2
  have h3 := N26_1Fin.gff_green N7_1F.hWin_adm (locallyIntegrableOn_const (0 : ℝ)) h1
  rw [N25_2.regular_zero] at h3
  exact h3

theorem complement_le (h : HField) : (run k θ b z).complement h ≤ hWin := N25_1Fin.outside_le _ _ _ _

/-- **The mean minus the mean without observation** tends to zero at the free line. -/
theorem ae_free (hb : b.valid) {M : HField → HField} {G : MeasurableSpace HField}
    (hG : G ≤ LQGMetric.DistOn.measurableSpace hWin)
    (hMh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (points ((run k θ b z).complement h)))
    (hgr : @GreenGiven hWin HField (LQGMetric.DistOn.measurableSpace hWin) b.law G (fun h => id h - M h) (fun _ => 0)
      (points ∘ (run k θ b z).complement)) :
    ∀ᵐ h ∂b.law, ∀ u ρ : ℝ, 0 < ρ → H ∩ ball (u : ℂ) ρ ⊆ points ((run k θ b z).complement h) →
      Tendsto (fun v => hvalue (M h) v - b.mean v) (𝓝[H] (u : ℂ)) (𝓝 0) := by
  have hP : IsProbabilityMeasure b.law := (gff hb).1
  set m := b.mean with hm
  have hmh : Harmonic H m := (N25_6Fin.mean_spec hb).1
  let B : HField → Window := (run k θ b z).complement
  have hle : ∀ x, ∀ v ∈ points (B x), v ∈ H := fun x v hv => complement_le x hv
  have hd : ∀ᵐ x ∂b.law, HarmonicDist ((id x - regular hWin m) - (id x - M x)) (points (B x)) ∧
      ∀ v ∈ points (B x), hvalue ((id x - regular hWin m) - (id x - M x)) v = hvalue (M x) v - m v := by
    filter_upwards [hMh] with x hx
    have hv0 := N30_2Fin.HD.value (U := hWin) (B x).isOpen (hle x) hx
    have h1 : (id x - regular hWin m) - (id x - M x) = M x - regular hWin m := by abel
    have h2 : Harmonic (points (B x)) m := fun z hz => hmh z (hle x z hz)
    have h3 : Represents (regular hWin m) (points (B x)) m := fun ψ _ => N25_2.regular_apply (mean_loc hb) ψ
    rw [h1]
    refine ⟨⟨fun z => hvalue (M x) z - m z, fun z hz => (hv0.1 z hz).sub (h2 z hz), fun ψ hψ => ?_⟩,
      fun v hv => N27_3K1.hvalue_sub (U := hWin) (B x).isOpen (hle x) hv0.1 h2 hv0.2 h3 hv⟩
    show M x ψ - regular hWin m ψ = _
    rw [hv0.2 ψ hψ, h3 ψ hψ, ← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (hv0.1 z (hψ hz)).1.continuousAt
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (h2 z (hψ hz)).1.continuousAt
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ x ∂b.law,
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((id x - regular hWin m) - (id x - M x)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := fun q hq =>
    odd_of (G₁ := ⊥) (G := G) (P := b.law) (D₁ := fun x => id x - regular hWin m) (D := fun x => id x - M x)
      (A := fun _ => hWin) (B := B) (f := fun _ w => ((q.1 : ℝ) : ℂ) + w) (r := (q.2 : ℝ))
      ⟨bot_le, hG, ae_of_all _ fun x => ⟨hle x, le_rfl⟩, center hb, hgr, hd.mono fun x hx => hx.1,
        ⟨aemeasurable_const, fun A hA => ⟨(fun _ => fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) ⁻¹' A,
          @measurable_const _ _ _ ⊥ _ A hA, ae_of_all _ fun x => Iff.rfl⟩⟩,
        ae_of_all _ fun _ => shift_chart _ hq⟩
  have hall : ∀ᵐ x ∂b.law, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) →
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((id x - regular hWin m) - (id x - M x)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.2 : ℝ)
    · filter_upwards [hodd q hq] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall, hd] with x h1 h2 u ρ hρ hsub
  obtain ⟨x₀, hx₀⟩ := exists_rat_btwn (show u < u + ρ / 4 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ρ / 4 < ρ / 2 by linarith)
  have hr0 : 0 < (r : ℝ) := by linarith [hr.1]
  have hux : |u - x₀| < ρ / 4 := by rw [abs_lt]; constructor <;> linarith [hx₀.1, hx₀.2]
  have hmaps : MapsTo (fun w : ℂ => (((x₀ : ℝ)) : ℂ) + w) (halfDisk (r : ℝ)) (points (B x)) := fun w hw => by
    refine hsub ⟨(shift_chart (x₀ : ℝ) hr0).2.2.2.1 hw, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have h3 : ((x₀ : ℝ) : ℂ) + w - u = w - ((u - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h3]
    have h4 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have h5 : ‖((u - x₀ : ℝ) : ℂ)‖ = |u - x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le w ((u - x₀ : ℝ) : ℂ), hr.2]
  have h3 := odd_lim (h1 (x₀, r) hr0 hmaps ((|u - x₀| + r) / 2) ⟨by positivity, by simp only; linarith [hr.1]⟩)
    (x := u - x₀) (by linarith [hr.1])
  have h4 : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] ((u - x₀ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝 (u : ℂ)) (𝓝 ((u : ℂ) - ((x₀ : ℝ) : ℂ))) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [Complex.ofReal_sub]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < y.im := hy
      show 0 < (y - ((x₀ : ℝ) : ℂ)).im
      simpa using this
  refine (h3.comp h4).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with y hy hy2
  simp only [Function.comp_apply, add_sub_cancel]
  exact h2.2 y (hsub ⟨hy, hy2⟩)

theorem ae_line (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hS : SplitMean (.proper hWin b.mean) b.law (readSigma b.law fun h => ((run k θ b z).R h, M h)) id (run k θ b z).complement M) :
    ∀ᵐ h ∂b.law, ∀ x : ℝ, x ∉ b.changes → (x : ℂ) ∉ (halfPath k θ b z h).finiteTrace →
      Tendsto (hvalue (M h)) (𝓝[H] (x : ℂ)) (𝓝 (b.value x)) := by
  filter_upwards [ae_free (θ := θ) (z := z) hb (N42_1Fin.readSigma_le _) hS.2.2.2.1 hS.2.2.2.2, ae_complement (θ := θ) hk hb hz] with h h1 h2 x hx hxc
  obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 (N9_8.isClosed_finiteTrace (halfPath k θ b z h)).isOpen_compl x hxc
  have h4 := h1 x ρ hρ (by rw [h2]; exact fun w hw => ⟨hw.1, h3 hw.2⟩)
  have h5 := h4.add ((N25_6Fin.mean_spec hb).2.2 x (by simpa using hx))
  rw [zero_add] at h5
  exact h5.congr fun w => by ring

/-- **The growth.** -/
theorem ae_grow (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hg : GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (points ∘ (run k θ b z).complement))
    (hMh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (points ((run k θ b z).complement h))) :
    ∀ᵐ h ∂b.law, ∀ g r, bankChart (H \ (halfPath k θ b z h).finiteTrace) r g → chartBound (hvalue (M h) ∘ g) r := by
  have hP := isProb_law hk hb
  refine chart_log (readSigma b.law (halfRay k θ b z)) (h := id) (m := b.mean) half_greenian.1 (N25_6Fin.mean_spec hb).1 (gff hb)
    ⟨N42_1Fin.readSigma_le _, ⟨hg.1, hg.2.1⟩, fun φ => ?_⟩ ?_ (N25_6Fin.mean_spec hb).2.1
  · exact N4_5M.condExp_of_greenGiven hg (ae_of_all _ fun h => ⟨((run k θ b z).complement h).isOpen, complement_le h⟩) φ
      (N26_1Fin.gff_integrable (gff hb) φ)
  · filter_upwards [hMh, ae_complement (θ := θ) hk hb hz] with h h1 h2
    exact ⟨N9_8.isClosed_finiteTrace _, h2 ▸ h1⟩

end IGBlueprint.Lib.N43_3Fin.Rsm
