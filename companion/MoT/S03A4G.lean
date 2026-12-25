import MoT.S03A4E
import MoT.S03A4F

/-!
# A4, part G: the length in the new chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A4

open MoT.S03A3 MoT.S03A2 MoT.S03A1B MoT.Anc

variable {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}

theorem isAvg_edge : IsAvg edgeBump where
  smooth := S10.edgeBump_smooth
  nonneg := S10.edgeBump_nonneg
  mass := S10.edgeBump_integral
  supp := fun z hz => S10.edgeBump_zero (by
    have h1 := norm_sub_norm_le z (Complex.I / 2)
    have h2 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    rw [h2] at h1; linarith)

/-- The boundary values have a positive derivative at each point of the edge. -/
theorem edge_strict (hJ : FlatEdge U J) (h : EdgeChart ψ V U I J g) {x : ℝ} (hx : x ∈ I) :
    HasStrictDerivAt g (deriv g x) x ∧ 0 < deriv g x := by
  obtain ⟨Ψ, ρ, r, -, H⟩ := exists_refl hJ h hx
  have := H.edge_deriv (edge_inj hJ h) h.1.inj H.center
  exact ⟨this.1, this.2.1⟩

theorem edge_cont (hJ : FlatEdge U J) (h : EdgeChart ψ V U I J g) : ContinuousOn g I := fun _ hx =>
  (edge_strict hJ h hx).1.hasDerivAt.continuousAt.continuousWithinAt

theorem edge_isChart (hJ : FlatEdge U J) (h : EdgeChart ψ V U I J g) :
    Chart volume I J g (fun x => ENNReal.ofReal (Real.exp (1 * Real.log (deriv g x)))) fun x => Real.log (deriv g x) where
  openV := h.2.1.1
  maps := fun x hx => (h.2.2 x hx).1
  cont := edge_cont hJ h
  inj := edge_inj hJ h
  opn := fun B hB ho => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := edge_strict hJ h (hB hx)
    rw [← h1.map_nhds_eq h2.ne']
    exact image_mem_map (ho.mem_nhds hx)
  contL := fun x₀ hx₀ => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.log ?_ (edge_strict hJ h hx₀).2.ne')
    obtain ⟨Ψ, ρ, r, -, H⟩ := exists_refl hJ h hx₀
    have hB : Metric.ball (x₀ : ℂ) ρ ∈ 𝓝 (x₀ : ℂ) := Metric.isOpen_ball.mem_nhds H.center
    have h1 : ContinuousAt (fun x : ℝ => (deriv Ψ x).re) x₀ :=
      Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := deriv Ψ) (f := fun x : ℝ => (x : ℂ))
        (H.diff.analyticAt hB).deriv.continuousAt Complex.continuous_ofReal.continuousAt)
    refine h1.congr ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hB] with x hx
    rw [(H.edge_deriv (edge_inj hJ h) h.1.inj hx).2.2, Complex.ofReal_re]
  jac := fun B hB hBm F _ => by
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hBm (fun x hx => (edge_strict hJ h (hB hx)).1.hasDerivAt.hasDerivWithinAt)
      ((edge_inj hJ h).mono hB)]
    refine setLIntegral_congr_fun hBm fun x hx => ?_
    have hp := (edge_strict hJ h (hB hx)).2
    rw [one_mul, Real.exp_log hp, abs_of_pos hp]

theorem locData_edge (γ : ℝ) (hJ : FlatEdge U J) (hψ : EdgeChart ψ V U I J g) {h : Fld U} (H : Sk03.EdgeTest J h) {x₀ : ℝ} (hx : x₀ ∈ I) :
    LocData (edgeS γ) edgeBump ψ V U h I g (fun x => Real.log (deriv g x)) x₀ := by
  obtain ⟨Ψ, ρ₀, r₀, hr₀, R⟩ := exists_refl hJ hψ hx
  have hd := fun x hx' => R.edge_deriv (edge_inj hJ hψ) hψ.1.inj (x := x) hx'
  have hne : deriv Ψ (x₀ : ℂ) ≠ 0 := by
    rw [(hd x₀ R.center).2.2]; exact Complex.ofReal_ne_zero.2 (hd x₀ R.center).2.1.ne'
  obtain ⟨ρ₁, C, hN⟩ := exists_nice (R.diff.analyticAt (Metric.isOpen_ball.mem_nhds R.center)) hne
  obtain ⟨r₁, hr₁, hW, hT⟩ := H (g x₀) (hψ.2.2 x₀ hx).1
  have hx0 : Ψ (x₀ : ℂ) = (g x₀ : ℂ) := (R.real x₀ R.center).2
  obtain ⟨C₀, hO⟩ := OT_of_unif hW (p := (g x₀ : ℂ)) (r := min r₀ r₁) (Metric.ball_subset_ball (min_le_right _ _)) (fun w hw => by
    have h1 : w ∈ points U ∩ Metric.ball (g x₀ : ℂ) r₀ := ⟨hw.1, Metric.ball_subset_ball (min_le_left _ _) hw.2⟩
    rw [R.flat] at h1
    exact ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2, h1.2⟩) hT
  have hb : Metric.ball (x₀ : ℂ) (min ρ₀ ρ₁) ⊆ Metric.ball (x₀ : ℂ) ρ₀ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨Ψ, min ρ₀ ρ₁, C, min r₀ r₁, C₀, lt_min hr₀ hr₁, ⟨hψ.1, hN.mono (lt_min R.pos hN.pos) (min_le_right _ _),
    fun w hw hV => R.eqOn w (hb hw) ((R.dom w (hb hw)).1 hV), fun w hw hV hU => ?_⟩, ?_, fun x hxI hx' => ?_⟩
  · have h1 : Ψ w ∈ points U ∩ Metric.ball (g x₀ : ℂ) r₀ := ⟨hU, R.old w (hb hw)⟩
    rw [R.flat] at h1
    exact hV ((R.dom w (hb hw)).2 (R.upper (hb hw) h1.2))
  · show OT h (Ψ (x₀ : ℂ)) (min r₀ r₁) C₀
    rw [hx0]; exact hO
  · obtain ⟨-, h2, h3⟩ := hd x (hb hx')
    have h4 : ‖deriv Ψ (x : ℂ)‖ = deriv g x := by rw [h3, Complex.norm_real, Real.norm_of_nonneg h2.le]
    refine ⟨(R.real x (hb hx')).2, congrArg Real.log h4, fun u => ?_⟩
    show edgeBump (deriv Ψ (x : ℂ) / ‖deriv Ψ (x : ℂ)‖ * u) = edgeBump u
    rw [h4, h3, div_self (Complex.ofReal_ne_zero.2 h2.ne'), one_mul]

theorem edgeTest_chg (γ : ℝ) (hJ : FlatEdge U J) (hψ : EdgeChart ψ V U I J g) {h : Fld U} (H : Sk03.EdgeTest J h) :
    Sk03.EdgeTest I (chg γ V ψ h) := by
  intro x₀ hx
  obtain ⟨Ψ, ρ, C, r, C₀, hr, hL, hO, -⟩ := locData_edge γ hJ hψ H hx
  obtain ⟨r', hr', -, C', hO'⟩ := chg_OT γ hL hr hO
  obtain ⟨r₁, hr₁, he⟩ := hψ.2.1.2 x₀ hx
  have hW : halfBallW x₀ (min r' r₁) ≤ V := fun w hw => by
    have h1 : w ∈ Metric.ball (x₀ : ℂ) r₁ ∩ {z | 0 < z.im} := ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
    rw [← he] at h1
    exact h1.1
  exact ⟨min r' r₁, lt_min hr' hr₁, hW, unif_of_OT hW (Metric.ball_subset_ball (min_le_left _ _)) hO'⟩

theorem gamma_Q_edge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by linear_combination (1 / 2) * gamma_Q hγ

/-- **Change of chart for the length**, from the three properties of the field. -/
theorem edge_main {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hJ : FlatEdge U J) {h : Fld U} (h1 : Vg J (edgeSeq γ h) (edgeLen γ J h))
    (h2 : Bd (edgeS γ) volume h J) (h3 : Sk03.EdgeTest J h) (hψ : EdgeChart ψ V U I J g) :
    Vg I (edgeSeq γ (chg γ V ψ h)) (edgeLen γ I (chg γ V ψ h)) ∧ Bd (edgeS γ) volume (chg γ V ψ h) I ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ h) B = edgeLen γ J h (g '' B) := by
  have hc := edge_isChart hJ hψ
  have hFV := edgeS_fits γ hψ.2.1
  have hFU := edgeS_fits γ hJ
  have H := sch_cmp (S := edgeS γ) (γ := γ) (d := 1) (b := γ ^ 2 / 4) (I := logEnergy (evenPart edgeBump)) isAvg_edge edge_scale hFV hFU
    hc.maps hc.cont hc.contL (fun s => rfl) (gamma_Q_edge hγ) fun t₀ ht₀ => locData_edge γ hJ hψ h3 ht₀
  obtain ⟨ν, hν, hB⟩ := limit_chart hc (meas_den' h) (meas_den' _) H (bd_iff.1 h2) ((edge_rep γ h J).locFin hFU) (hasAvg hFU (edge_rep γ h J))
    (hasAvg hFV (edge_rep γ (chg γ V ψ h) I)) h1
  have e : edgeLen γ I (chg γ V ψ h) = ν := (edgeLen_spec hν).unique hψ.2.1.1 hν
  rw [e]
  exact ⟨hν, bd_iff.2 (bands_chart hc (meas_den' h) (meas_den' _) H (bd_iff.1 h2)), hB⟩

end MoT.S03A4
