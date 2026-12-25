import MoT.S11C3F
import MoT.S11C1E
import MoT.S11J

/-!
# 11.C3, part G: one side at a finite height

`side_data`: the transition `ψ` of 11.J carries the zoom at the root into the field in the normalized chart of the complete chord, and it
carries lengths into lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical ENNReal

namespace MoT.S11C3

open Anc Sk11 S13C2 S11ZA2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ : ℝ} {𝒢 : Set Curve} {s : Side} {c : Curve} {η : ℝ → ℂ} {p r ρ R : ℝ}

theorem ss (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]

theorem real_hbar (x : ℝ) : (x : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ (x : ℂ).im; simp

/-- The time on the curve at the distance `x` in the normalized chart, on the side of the curve. -/
def Pick.clk (S : Pick γ 𝒢) (s : Side) (p : ℝ) (c : Curve) (x : ℝ) : ℝ := S.tim s c (S.lam s c p * x)

theorem open_cut (s : Side) (U : ℝ) : IsOpen (S11J.cutPlane s U) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))

theorem H_cut (s : Side) (U : ℝ) : H ⊆ S11J.cutPlane s U := fun z hz => Or.inl (ne_of_gt (show 0 < z.im from hz))

/-- The image of a bank under an increasing map. -/
theorem image_bk (t : Side) {g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hc : ContinuousOn g (Icc 0 x)) (hm : StrictMonoOn g (Icc 0 x)) (h0 : g 0 = 0) :
    (fun v => t.sign * g (t.sign * v)) '' bk t x = bk t (g x) := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : t.sign * v ∈ Icc (0 : ℝ) x := ⟨hv.1.le, hv.2⟩
    refine ⟨?_, ?_⟩
    · rw [ss, ← h0]; exact hm ⟨le_rfl, hx⟩ hv' hv.1
    · rw [ss]; exact hm.monotoneOn hv' ⟨hx, le_rfl⟩ hv.2
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc hx hc (show t.sign * w ∈ Icc (g 0) (g x) by rw [h0]; exact ⟨h1.le, h2⟩)
    refine ⟨t.sign * v, ⟨?_, by rw [ss]; exact hv.2⟩, by show t.sign * g (t.sign * (t.sign * v)) = w; rw [ss, e, ss]⟩
    rw [ss]
    refine lt_of_le_of_ne hv.1 fun h => ?_
    rw [← h, h0] at e; exact h1.ne e

/-- The open part of the bank `t` up to the distance `M`. -/
def obk (t : Side) (M : ℝ) : Set ℝ := {v | 0 < t.sign * v ∧ t.sign * v < M}

theorem open_obk (t : Side) (M : ℝ) : IsOpen (obk t M) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter (isOpen_lt (continuous_const.mul continuous_id) continuous_const)

/-- **Lengths in two charts.** `Z` is the zoom at `x₀` of a field with the rule of the length, `ψ` a chart which is real on the two banks. -/
theorem len_two {h : HField} {E : Set ℝ} (H : EdgeRule γ hWin E h) {x₀ ε b : ℝ} (hε : 0 < ε) {ψ : ℂ → ℂ} {g : ℝ → ℝ} {I I' B : Set ℝ}
    (hψ : Conf ψ hWin hWin) (hI : IsOpen I) (hI' : IsOpen I') (hg : ∀ x ∈ I, x₀ + ε * g x ∈ E ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)))
    (hE : ∀ v ∈ I', x₀ + ε * v ∈ E) (hB : B ⊆ I) (hBm : MeasurableSet B) (hB' : g '' B ⊆ I') (hBm' : MeasurableSet (g '' B)) :
    qLenOn γ I (chg γ hWin ψ (rescale γ ε b (atRoot γ x₀ h))) B = qLenOn γ I' (rescale γ ε b (atRoot γ x₀ h)) (g '' B) := by
  rw [S11C1.zoom_len H hε b hI' hE hB' hBm', S11C1.zoom_aff γ x₀ hε, S11C1.chg_shift hψ, chg_comp γ (S11C1.conf_aff hε x₀) hψ, S11T.qLenOn_shift hI,
    Measure.smul_apply, smul_eq_mul]
  have hc : EdgeChart ((fun z : ℂ => (x₀ : ℂ) + ε * z) ∘ ψ) hWin hWin I E fun v => x₀ + ε * g v := by
    refine ⟨⟨(S11C1.conf_aff hε x₀).diff.comp hψ.diff hψ.maps, (S11C1.conf_aff hε x₀).inj.comp hψ.inj hψ.maps,
      (S11C1.conf_aff hε x₀).maps.comp hψ.maps⟩, S11C1.flat hI, fun x hx => ⟨(hg x hx).1, ?_⟩⟩
    have h1 : Continuous fun z : ℂ => (x₀ : ℂ) + ε * z := by fun_prop
    have h2 := (h1.tendsto (g x : ℂ)).comp (hg x hx).2
    simpa using h2
  rw [S11C1.rule0 H hc hB hBm, image_image]

variable {S : Pick γ 𝒢} {J : HField} {T M : ℝ} {Ft : ℂ → ℂ}

/-- **The transition at a finite height.** -/
theorem transit (hx : (J, c) ∈ S.Ev ρ R) (hη : IsSimpleChord η) (hpar : Par η c) (hR : 0 < R) (hT : 0 < T) (hbig : R < ‖η T‖) (s : Side)
    (hFt : S11J.SlitChart η T s (nrm γ R J s) Ft) :
    ∃ (u : ℝ → ℝ) (ψ : ℂ → ℂ), ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ u 0 = 0 ∧ Tendsto u atTop atTop ∧
      (∀ t, 0 ≤ t → S.cht s (nrm γ R J s) c ((-(s.sign * u t) : ℝ) : ℂ) = η t) ∧ ρ ≤ u T ∧
      S11J.Transition s (u T) (S.cht s (nrm γ R J s) c) Ft ψ := by
  obtain ⟨h1, h2, h3, -⟩ := S.spec hx.1 hη hpar s (nrm_pos γ R J s)
  obtain ⟨-, -, -, -, u, uc, um, u0, ut, hu, hψ⟩ := S11J.two_charts hη s (nrm_pos γ R J s) h1
  obtain ⟨ψ, hψ⟩ := hψ T hT Ft hFt
  have hu' : ∀ t, 0 ≤ t → S.cht s (nrm γ R J s) c ((-(s.sign * u t) : ℝ) : ℂ) = η t := fun t ht => (h3 _ (real_hbar _)).symm.trans (hu t ht)
  refine ⟨u, ψ, uc, um, u0, ut, hu', ?_, hψ⟩
  by_contra hcon
  have h4 := h2 _ (real_hbar (-(s.sign * u T)))
  rw [hu' T hT.le] at h4
  have h0 : 0 ≤ u T := by rw [← u0]; exact um.monotoneOn (mem_Ici.2 le_rfl) hT.le hT.le
  have hn : ‖((-(s.sign * u T) : ℝ) : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_sign, abs_of_nonneg h0]; exact not_le.1 hcon
  have hne : (𝓝[H] ((-(s.sign * u T) : ℝ) : ℂ)).NeBot := S11C1.neBot_real _
  have h5 : ‖η T‖ ≤ R / 2 := by
    refine le_of_tendsto h4.norm ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn))] with z hz hz'
    exact Pick.ev_bound hx hη hpar s hz (mem_ball_zero_iff.1 hz')
  linarith

/-- The two clocks of the curve. -/
theorem clk_eq (hc : c ∈ 𝒢) (hη : IsSimpleChord η) (hpar : Par η c) (s : Side) (hp : 0 < p) {θ : ℝ → ℝ} (h2 : θ '' Ici 0 = Ico 0 1)
    (h3 : ∀ t, 0 ≤ t → c.run (θ t) = pt (η t)) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (e : S.cht s p c ((-(s.sign * v) : ℝ) : ℂ) = η t) :
    S.clk s p c v = θ t := by
  obtain ⟨-, -, h, w, hw, hF, hu⟩ := S.spec hc hη hpar s hp
  have h4 := hw.time hη hpar (S.lam_pos s c p) h2 h3 hv ht (by rw [hF]; exact (h _ (real_hbar _)).trans e)
  rw [hu] at h4
  exact h4

/-- The boundary distance of the transition on the side of the curve. -/
def gd (s : Side) (ψ : ℂ → ℂ) (x : ℝ) : ℝ := s.opp.sign * (ψ ((s.opp.sign * x : ℝ) : ℂ)).re

section Gd

variable {U : ℝ} {F ψ : ℂ → ℂ}

theorem gd_mem (s : Side) {x : ℝ} (hx : x < U) : -U < s.sign * (s.opp.sign * x) := by
  rw [sign_opp, neg_mul, mul_neg, ss]; linarith

theorem gd_zero (hψ : S11J.Transition s U F Ft ψ) : gd s ψ 0 = 0 := by
  unfold gd; rw [mul_zero, Complex.ofReal_zero, hψ.zero]; simp

theorem gd_mono (hψ : S11J.Transition s U F Ft ψ) : StrictMonoOn (gd s ψ) (Iio U) := by
  intro x hx y hy hxy
  have h1 := gd_mem s hx
  have h2 := gd_mem s hy
  have h3 := hψ.mono (a := s.opp.sign * x) h1 (b := s.opp.sign * y) h2
  have h4 := hψ.mono (a := s.opp.sign * y) h2 (b := s.opp.sign * x) h1
  simp only at h3 h4
  unfold gd
  cases s
  · simp only [Side.opp, Side.sign, one_mul] at *; exact h3 hxy
  · simp only [Side.opp, Side.sign] at *; linarith [h4 (by linarith)]

theorem gd_cont (hψ : S11J.Transition s U F Ft ψ) : ContinuousOn (gd s ψ) (Iio U) := by
  refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hψ.diff.continuousOn.comp (by fun_prop) fun x hx => Or.inr ?_))
  have := gd_mem s hx
  rwa [Complex.ofReal_re]

theorem gd_eq (hψ : S11J.Transition s U F Ft ψ) {x : ℝ} (hx : x < U) : ((s.opp.sign * gd s ψ x : ℝ) : ℂ) = ψ ((s.opp.sign * x : ℝ) : ℂ) := by
  unfold gd; rw [ss]
  exact Complex.ext rfl (hψ.real _ (gd_mem s hx)).symm

theorem gd_bdry (hψ : S11J.Transition s U F Ft ψ) {x : ℝ} (hx : x < U) :
    extendFrom H Ft ((s.opp.sign * gd s ψ x : ℝ) : ℂ) = extendFrom H F ((s.opp.sign * x : ℝ) : ℂ) := by
  have h := hψ.bdry _ (gd_mem s hx)
  rw [← gd_eq hψ hx] at h
  refine extendFrom_eq ?_ h
  have : (𝓝[H] ((s.opp.sign * gd s ψ x : ℝ) : ℂ)).NeBot := S11C1.neBot_real _
  exact mem_closure_iff_nhdsWithin_neBot.2 this

end Gd

theorem gd_lt {u : ℝ → ℝ} {F ψ : ℂ → ℂ} (hη : IsSimpleChord η) (uc : ContinuousOn u (Ici 0)) (u0 : u 0 = 0) (hT : 0 < T)
    (hu : ∀ t, 0 ≤ t → extendFrom H F ((s.opp.sign * u t : ℝ) : ℂ) = η t) (hψ : S11J.Transition s (u T) F Ft ψ) (hM0 : 0 < M)
    (hM : extendFrom H Ft ((s.opp.sign * M : ℝ) : ℂ) = η T) : ∀ x, 0 < x → x < u T → gd s ψ x < M := by
  intro x hx0 hx
  by_contra hcon
  obtain ⟨x0, hx0', e⟩ := intermediate_value_Icc hx0.le ((gd_cont hψ).mono fun v hv => hv.2.trans_lt hx)
    (show M ∈ Icc (gd s ψ 0) (gd s ψ x) from ⟨by rw [gd_zero hψ]; exact hM0.le, not_lt.1 hcon⟩)
  have h1 : x0 < u T := hx0'.2.trans_lt hx
  obtain ⟨t0, ht0, rfl⟩ := intermediate_value_Icc hT.le (uc.mono fun v hv => hv.1) (show x0 ∈ Icc (u 0) (u T) from ⟨by rw [u0]; exact hx0'.1, h1.le⟩)
  have h2 := gd_bdry hψ h1
  rw [e, hM, hu t0 ht0.1] at h2
  rw [hη.2.2.1 (show T ∈ Ici (0 : ℝ) from hT.le) ht0.1 h2] at h1
  exact lt_irrefl _ h1

theorem conf_chart {p : ℝ} (h : S11J.SlitChart η T s p Ft) : Conf Ft hWin hWin := ⟨h.diff, h.bij.injOn, fun _ hz => (h.bij.mapsTo hz).1⟩

theorem conf_trans {U : ℝ} {F ψ : ℂ → ℂ} (hψ : S11J.Transition s U F Ft ψ) : Conf ψ hWin hWin :=
  ⟨hψ.diff.mono (H_cut s U), hψ.inj.mono (H_cut s U), hψ.mem⟩

/-- **One side at a finite height**: the field in the chart of the complete chord is the image of the zoom `Z` under `ψ`; the lengths near the
root are lengths of `Z`. -/
theorem side_len (hx : (J, c) ∈ S.Ev ρ R) {U : ℝ} (hρ : ρ ≤ U) {ψ : ℂ → ℂ}
    (hFt : S11J.SlitChart η T s (nrm γ R J s) Ft) (hψ : S11J.Transition s U (S.cht s (nrm γ R J s) c) Ft ψ)
    (hM0 : 0 < M) (hlt : ∀ x, 0 < x → x < U → gd s ψ x < M)
    {h : HField} {E : Set ℝ} (H : EdgeRule γ hWin E h) {x₀ ε b : ℝ} (hε : 0 < ε) (hE : ∀ v : ℝ, v ≠ 0 → s.opp.sign * v < M → x₀ + ε * v ∈ E)
    (hZ : rescale γ ε b (atRoot γ x₀ h) = chg γ hWin Ft J) :
    S.X s (nrm γ R J s) (J, c) = chg γ hWin ψ (rescale γ ε b (atRoot γ x₀ h)) ∧
    ∀ x, 0 < x → x < ρ → (Gauge.len s.opp).size γ (Metric.ball 0 ρ) (S.X s (nrm γ R J s) (J, c)) x =
      qLenOn γ (obk s.opp M) (rescale γ ε b (atRoot γ x₀ h)) (bk s.opp (gd s ψ x)) := by
  have e1 : S.X s (nrm γ R J s) (J, c) = chg γ hWin ψ (rescale γ ε b (atRoot γ x₀ h)) := by
    rw [S.X_eq hx.1, hZ, chg_comp γ (conf_chart hFt) (conf_trans hψ)]
    have e2 : EqOn (S.cht s (nrm γ R J s) c) (Ft ∘ ψ) (points hWin) := fun z hz => (hψ.comp z hz).symm
    exact S03S2.chg_congr' γ e2 J
  refine ⟨e1, fun x hx0 hxρ => ?_⟩
  have hxU : x < U := hxρ.trans_le hρ
  have him : (fun v : ℝ => (ψ v).re) '' bk s.opp x = bk s.opp (gd s ψ x) := by
    rw [← image_bk s.opp hx0.le ((gd_cont hψ).mono fun v hv => hv.2.trans_lt hxU) ((gd_mono hψ).mono fun v hv => hv.2.trans_lt hxU) (gd_zero hψ)]
    refine image_congr fun v _ => ?_
    unfold gd; rw [ss, ss]
  have hJw : ∀ v ∈ Jw (Metric.ball (0 : ℂ) ρ), |v| < ρ := fun v hv => by
    have := mem_ball_zero_iff.1 hv.2; rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hval : ∀ v : ℝ, |v| < ρ → (ψ v).re = s.opp.sign * gd s ψ (s.opp.sign * v) := fun v _ => by unfold gd; rw [ss, ss]
  rw [size_eq, e1, edgeLen_half]
  rw [← him]
  refine len_two H hε (conf_trans hψ) (open_Jw Metric.isOpen_ball) (open_obk _ _) (fun v hv => ⟨hE _ ?_ ?_, ?_⟩)
    (fun v hv => hE v (fun h => ?_) hv.2) (fun v hv => ⟨bk_ne hv, ?_⟩) (measurableSet_bk _ _) ?_ ?_
  · have h1 : s.opp.sign * v ∈ Iio U := ((le_abs_self _).trans_eq (abs_sign _ _)).trans_lt ((hJw v hv).trans_le hρ)
    have h0 : (0 : ℝ) ∈ Iio U := (abs_nonneg v).trans_lt ((hJw v hv).trans_le hρ)
    rw [hval v (hJw v hv)]
    intro h2
    have h3 : gd s ψ (s.opp.sign * v) = gd s ψ 0 := by rw [gd_zero hψ, ← ss s.opp (gd s ψ (s.opp.sign * v)), h2, mul_zero]
    have h4 := (gd_mono hψ).injOn h1 h0 h3
    exact hv.1 (by rw [← ss s.opp v, h4, mul_zero])
  · have h1 : s.opp.sign * v ∈ Iio U := ((le_abs_self _).trans_eq (abs_sign _ _)).trans_lt ((hJw v hv).trans_le hρ)
    have h0 : (0 : ℝ) ∈ Iio U := (abs_nonneg v).trans_lt ((hJw v hv).trans_le hρ)
    rw [hval v (hJw v hv), ss]
    rcases le_or_gt (s.opp.sign * v) 0 with h2 | h2
    · refine ((gd_mono hψ).monotoneOn h1 h0 h2).trans_lt ?_
      rw [gd_zero hψ]; exact hM0
    · exact hlt _ h2 h1
  · have h1 : s.opp.sign * v ∈ Iio U := ((le_abs_self _).trans_eq (abs_sign _ _)).trans_lt ((hJw v hv).trans_le hρ)
    have h2 : (v : ℂ) ∈ S11J.cutPlane s U := Or.inr (by
      have := gd_mem s h1; rwa [ss] at this)
    have h3 := ((hψ.diff.continuousOn.continuousAt ((open_cut s U).mem_nhds h2)).tendsto).mono_left (nhdsWithin_le_nhds (s := points hWin))
    have h4 := gd_eq hψ h1
    rw [ss] at h4
    rwa [← h4, ← hval v (hJw v hv)] at h3
  · have h1 := hv.1; rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (bk_abs hv).trans_lt hxρ
  · rw [him]; exact fun v hv => ⟨hv.1, hv.2.trans_lt (hlt x hx0 hxU)⟩
  · rw [him]; exact measurableSet_bk _ _

end MoT.S11C3
