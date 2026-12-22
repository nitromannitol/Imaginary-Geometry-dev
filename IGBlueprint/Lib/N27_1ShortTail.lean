import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N27_1_LiveLift
import IGBlueprint.Lib.N27_1_ProjectLift
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N19_2Ker
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.CurveRepMeasurable

/-!
Shared facts for the matching pieces of node 27.1: a short tail of a ray has no
self-intersection and carries lifted secants, and two curves at matching cost zero that are
constant on no interval differ by an increasing reparametrization.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

variable {U : Window} {z : ℂ} {γ : Ray}

theorem re_expSlope_pos {d : ℂ} (hd : d ≠ 0) (him : |d.im| < π/2) :
    0 < ((Complex.exp d - 1) / d).re := by
  have hI : ∫ x in (0:ℝ)..1, Complex.exp (d * x) = (Complex.exp d - 1) / d := by
    rw [integral_exp_mul_complex hd]
    simp
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (d * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (d * x)).intervalIntegrable _ _
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at h2
  rw [← hI, ← h2]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun x : ℝ => (Complex.exp (d * x)).re).intervalIntegrable _ _)
    (fun x hx => ?_) one_pos
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : (d * (x:ℂ)).im = d.im * x := by simp
  have h3 : |d.im * x| < π/2 := by
    rw [abs_mul, abs_of_pos hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2.le).trans_lt him
  rw [h1]
  exact abs_lt.1 h3

/-- A tail of a regular ray that is short seen from the seed has lifted secants and no
self-intersection. -/
theorem short_secants (h : regular U z γ) {k θ : ℝ} {J : Set ℝ}
    (hJ : J ⊆ (Passage.ray U z γ k θ).I) (hJc : J.OrdConnected)
    (hS : smallTail z ((Passage.ray U z γ k θ).pos '' J)) :
    liftedSecants J (Passage.ray U z γ k θ).pos (Passage.ray U z γ k θ).arg ∧
      InjOn (Passage.ray U z γ k θ).pos J := by
  set a := Passage.logLine (around U z) γ (.flow k 0 0) θ 0 with ha
  have hb : Passage.ray U z γ k θ = a.project z := rfl
  rw [hb] at hJ hS ⊢
  have hav : a.pos = Ray.logPath (around U z) γ := by
    funext t
    show deck 0 (Ray.logPath (around U z) γ t) = _
    simp [deck]
  have hreg := h.2.2.2.2
  unfold regularLog at hreg
  obtain ⟨ho, hn, hd, hc, hi, ht, hexp⟩ := hreg
  have haI : a.I = {t | Ray.live (around U z) γ t} := rfl
  have hac : ContinuousOn a.pos a.I := by rw [hav]; exact hc
  have hai : InjOn a.pos a.I := by rw [hav]; exact hi
  have haa : liftedSecants a.I a.pos a.arg := by
    have h1 := (LiveLift (I := a.I) (v := a.pos) ho hn hd hac hai (by rw [hav]; exact ht)).1
    exact h1
  have hJa : J ⊆ a.I := hJ
  obtain ⟨p, q, r, hr, hfar, hsub⟩ := hS
  set c : ℂ := (p:ℂ) + (q:ℂ)*Complex.I with hcdef
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have hw : ∀ s ∈ J, ‖Complex.exp (a.pos s) - (c - z)‖ < r := by
    intro s hs
    have h1 := hsub ⟨s, hs, rfl⟩
    rw [mem_ball, dist_eq_norm] at h1
    have h2 : (a.project z).pos s - c = Complex.exp (a.pos s) - (c - z) := by
      show Complex.exp (a.pos s) + z - c = _
      ring
    rwa [h2] at h1
  have hfar' : 10*(r:ℝ) < ‖c - z‖ := by rw [← dist_eq_norm]; exact hfar
  have hcos : ∀ s ∈ J, ∀ t ∈ J, 0 < Real.cos ((a.pos t - a.pos s).im) := by
    intro s hs t ht'
    have h1 := hw s hs
    have h2 := hw t ht'
    have h3 : 9*(r:ℝ) < ‖Complex.exp (a.pos s)‖ := by
      have h4 := norm_sub_norm_le (c - z) (Complex.exp (a.pos s))
      rw [norm_sub_rev (c - z) (Complex.exp (a.pos s))] at h4
      linarith
    have h5 : ‖Complex.exp (a.pos t) - Complex.exp (a.pos s)‖ < 2*r := by
      have h6 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (a.pos t)) (c - z)
        (Complex.exp (a.pos s))
      rw [norm_sub_rev (c - z)] at h6
      linarith
    have h7 : ‖Complex.exp (a.pos t - a.pos s) - 1‖ < 1 := by
      rw [Complex.exp_sub, div_sub_one (Complex.exp_ne_zero _), norm_div,
        div_lt_one (norm_pos_iff.2 (Complex.exp_ne_zero _))]
      linarith
    have h8 : 0 < (Complex.exp (a.pos t - a.pos s)).re := by
      have h9 := (Complex.abs_re_le_norm (Complex.exp (a.pos t - a.pos s) - 1)).trans_lt h7
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h9
      linarith [h9.1]
    rw [Complex.exp_re] at h8
    exact pos_of_mul_pos_right h8 (Real.exp_pos _).le
  have him : ∀ s ∈ J, ∀ t ∈ J, |(a.pos t - a.pos s).im| < π/2 := by
    intro s hs t ht'
    set φ := fun u => (a.pos u - a.pos s).im with hφ
    have hφc : ContinuousOn φ J :=
      Complex.continuous_im.comp_continuousOn ((hac.mono hJa).sub continuousOn_const)
    have h0 : φ s = 0 := by simp [hφ]
    have hpre : IsPreconnected J := hJc.isPreconnected
    have hpi := Real.pi_pos
    rw [abs_lt]
    constructor
    · by_contra hcon
      have h1 : -(π/2) ∈ Icc (φ t) (φ s) :=
        ⟨not_lt.1 hcon, by rw [h0]; linarith⟩
      obtain ⟨u, hu, hu'⟩ := hpre.intermediate_value ht' hs hφc h1
      have h2 : 0 < Real.cos (φ u) := hcos s hs u hu
      rw [hu', Real.cos_neg, Real.cos_pi_div_two] at h2
      exact lt_irrefl _ h2
    · by_contra hcon
      have h1 : π/2 ∈ Icc (φ s) (φ t) :=
        ⟨by rw [h0]; linarith, not_lt.1 hcon⟩
      obtain ⟨u, hu, hu'⟩ := hpre.intermediate_value hs ht' hφc h1
      have h2 : 0 < Real.cos (φ u) := hcos s hs u hu
      rw [hu', Real.cos_pi_div_two] at h2
      exact lt_irrefl _ h2
  constructor
  · refine ProjectLift hJa haa (hac.mono hJa) (hai.mono hJa) (fun s hs t ht' hst => ?_) z
    exact re_expSlope_pos (sub_ne_zero.2 ((hai.mono hJa).ne ht' hs hst.ne')) (him s hs t ht')
  · intro s hs t ht' hst
    have h1 : Complex.exp (a.pos s) = Complex.exp (a.pos t) := by
      have h2 : Complex.exp (a.pos s) + z = Complex.exp (a.pos t) + z := hst
      exact add_right_cancel h2
    have h3 : Complex.exp (a.pos t - a.pos s) = 1 := by
      rw [Complex.exp_sub, ← h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h3
    have h4 := him s hs t ht'
    rw [hn'] at h4
    have h5 : ((n:ℂ) * (2 * (π:ℂ) * Complex.I)).im = (n:ℝ) * (2*π) := by simp
    rw [h5] at h4
    have h6 : n = 0 := by
      by_contra h7
      have h8 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h7
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)] at h4
      nlinarith [Real.pi_pos]
    rw [h6] at hn'
    simp only [Int.cast_zero, zero_mul] at hn'
    exact ((hai.mono hJa) ht' hs (sub_eq_zero.1 hn')).symm

theorem tendsto_two {f : Sph → Sph → ℝ} (hf : Continuous fun p : Sph × Sph => f p.1 p.2)
    {F : Filter ℕ} {a b : ℕ → Sph} {x y : Sph} (ha : Tendsto a F (𝓝 x))
    (hb : Tendsto b F (𝓝 y)) : Tendsto (fun n => f (a n) (b n)) F (𝓝 (f x y)) :=
  (hf.tendsto (x, y)).comp (ha.prodMk_nhds hb)

theorem eq_of_close {F : Filter ℕ} [F.NeBot] {a b : ℕ → Sph} {x y : Sph}
    (ha : Tendsto a F (𝓝 x)) (hb : Tendsto b F (𝓝 y))
    (h0 : Tendsto (fun n => sdist (a n) (b n)) F (𝓝 0)) : y = x :=
  N19_2.eq_of_sdist_eq_zero
    (tendsto_nhds_unique (tendsto_two (f := sdist) N17_2Moves.continuous_sdist ha hb) h0)

/-- Two curves at matching cost zero that are constant on no interval differ by an increasing
reparametrization. -/
theorem exists_orderIso_of_matchCost {p q : RawCurve} (h : matchCost p q = 0)
    (hp : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, p t = p a)
    (hq : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, q t = q a) :
    ∃ φ : unitInterval ≃o unitInterval, ∀ u, q (φ u) = p u := by
  have he (n : ℕ) : ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (p u) (q (e u)) < 1 / ((n:ℝ)+1) :=
    N1_2.exists_match h (by positivity)
  choose e he using he
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFt : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (f : ℕ → unitInterval) : ∃ x, Tendsto f F (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (F.map f) (by simp)
    exact ⟨x, hx⟩
  choose φ hφ using fun u => hlim (fun n => e n u)
  choose ψ hψ using fun v => hlim (fun n => (e n).symm v)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hFt
  have hsd (f g : ℕ → unitInterval) (x y : unitInterval) (hf : Tendsto f F (𝓝 x))
      (hg : Tendsto g F (𝓝 y)) (hb : ∀ n, sdist (p (f n)) (q (g n)) < 1 / ((n:ℝ)+1)) :
      q y = p x :=
    eq_of_close ((p.continuous.tendsto x).comp hf) ((q.continuous.tendsto y).comp hg)
      (squeeze_zero (fun n => N17_2Far.sdist_nonneg _ _) (fun n => (hb n).le) h0)
  have hqφ (u) : q (φ u) = p u :=
    hsd (fun _ => u) (fun n => e n u) u (φ u) tendsto_const_nhds (hφ u) (fun n => he n u)
  have hpψ (v) : q v = p (ψ v) :=
    hsd (fun n => (e n).symm v) (fun _ => v) (ψ v) v (hψ v) tendsto_const_nhds
      (fun n => by
        have h1 := he n ((e n).symm v)
        rwa [(e n).apply_symm_apply] at h1)
  have hφm : Monotone φ := fun u u' huu =>
    le_of_tendsto_of_tendsto' (hφ u) (hφ u') fun n => (e n).monotone huu
  have hψm : Monotone ψ := fun v v' hvv =>
    le_of_tendsto_of_tendsto' (hψ v) (hψ v') fun n => (e n).symm.monotone hvv
  have hφs : StrictMono φ := by
    intro u u' huu
    refine lt_of_le_of_ne (hφm huu.le) fun heq => hp u u' huu fun t ht => ?_
    have h1 : φ t = φ u := le_antisymm (heq ▸ hφm ht.2) (hφm ht.1)
    rw [← hqφ t, h1, hqφ u]
  have hψs : StrictMono ψ := by
    intro v v' hvv
    refine lt_of_le_of_ne (hψm hvv.le) fun heq => hq v v' hvv fun t ht => ?_
    have h1 : ψ t = ψ v := le_antisymm (heq ▸ hψm ht.2) (hψm ht.1)
    rw [hpψ t, h1, ← hpψ v]
  have hinv (v) : φ (ψ v) = v := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun v' hv => ?_
      refine le_of_tendsto (hφ (ψ v)) ?_
      filter_upwards [(hψ v').eventually (lt_mem_nhds (hψs hv))] with n hn
      have h1 := (e n).monotone hn.le
      rwa [(e n).apply_symm_apply] at h1
    · refine le_of_forall_lt_imp_le_of_dense fun v' hv => ?_
      refine ge_of_tendsto (hφ (ψ v)) ?_
      filter_upwards [(hψ v').eventually (gt_mem_nhds (hψs hv))] with n hn
      have h1 := (e n).monotone hn.le
      rwa [(e n).apply_symm_apply] at h1
  exact ⟨hφs.orderIsoOfRightInverse φ ψ hinv, hqφ⟩

/-- A curve read along the exponential clock of a locally injective path is constant on no
interval. -/
theorem nowhere_const {p : RawCurve} {f : ℝ → ℂ} {t : ℝ}
    (hp : ∀ u : unitInterval, 0 < (u:ℝ) → p u = pt (f (t + Real.log u)))
    (hf : ∀ r ≤ t, ∃ d : ℝ, 0 < d ∧ InjOn f (Icc (r-d) (r+d))) :
    ∀ a b : unitInterval, a < b → ¬ ∀ x ∈ Icc a b, p x = p a := by
  intro a b hab hcon
  have hab' : (a:ℝ) < b := hab
  have ha0 : 0 ≤ (a:ℝ) := a.2.1
  have hb1 : (b:ℝ) ≤ 1 := b.2.2
  set s1 : ℝ := (2*a + b)/3 with hs1
  set s2 : ℝ := (a + 2*b)/3 with hs2
  have h1pos : 0 < s1 := by rw [hs1]; linarith
  have h12 : s1 < s2 := by rw [hs1, hs2]; linarith
  have h2le : s2 ≤ 1 := by rw [hs2]; linarith
  set r1 := t + Real.log s1 with hr1
  set r2 := t + Real.log s2 with hr2
  have hr12 : r1 < r2 := by
    have := Real.log_lt_log h1pos h12
    linarith
  have hr1t : r1 ≤ t := by
    have := Real.log_nonpos h1pos.le (h12.le.trans h2le)
    linarith
  obtain ⟨d, hd, hinj⟩ := hf r1 hr1t
  set r' := min r2 (r1 + d) with hr'
  have h1' : r1 < r' := lt_min hr12 (by linarith)
  set s' : ℝ := Real.exp (r' - t) with hs'
  have hls : t + Real.log s' = r' := by rw [hs', Real.log_exp]; ring
  have hs1' : s1 ≤ s' := by
    rw [← Real.exp_log h1pos, hs']
    exact Real.exp_le_exp.2 (by linarith)
  have hs2' : s' ≤ s2 := by
    rw [← Real.exp_log (h1pos.trans h12), hs']
    exact Real.exp_le_exp.2 (by have := min_le_left r2 (r1+d); linarith)
  have hmem (s : ℝ) (h3 : s1 ≤ s) (h4 : s ≤ s2) : s ∈ unitInterval ∧
      (a:ℝ) ≤ s ∧ s ≤ b := by
    refine ⟨⟨h1pos.le.trans h3, h4.trans h2le⟩, ?_, ?_⟩
    · rw [hs1] at h3; linarith
    · rw [hs2] at h4; linarith
  have m1 := hmem s1 le_rfl h12.le
  have m' := hmem s' hs1' hs2'
  have e1 := hcon ⟨s1, m1.1⟩ ⟨m1.2.1, m1.2.2⟩
  have e' := hcon ⟨s', m'.1⟩ ⟨m'.2.1, m'.2.2⟩
  have e := e'.trans e1.symm
  rw [hp ⟨s', m'.1⟩ (Real.exp_pos _), hp ⟨s1, m1.1⟩ h1pos] at e
  have e2 : f r' = f r1 := by
    have e3 := OnePoint.coe_injective e
    change f (t + Real.log s') = f (t + Real.log s1) at e3
    rwa [hls] at e3
  have h5 := hinj ⟨by linarith, min_le_right _ _⟩ ⟨by linarith, by linarith⟩ e2
  exact h1'.ne' h5

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
