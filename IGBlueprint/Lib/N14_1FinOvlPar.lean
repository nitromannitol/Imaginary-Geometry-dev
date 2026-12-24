import IGBlueprint.Lib.N14_1FinOvlGph
import IGBlueprint.Lib.N14_1FinTstArc

/-!
# Node 14.1, the overlap: curves close to a graph

`Par G T q`: the raw curve `G` is the graph of `q`, and `T s` is the time of the level `s`. `par_noReturn`: a curve close to `G` makes no
return. `par_arc`: if `q = θ` on `[-9a/4, 9a/4]`, the window arc of a chord close to `G` is close to the radial arc at the angle `θ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N10_8Fin (high_not_low)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A raw curve which is a graph. -/
structure Par (G : RawCurve) (T : ℝ → unitInterval) (q : ℝ → ℝ) : Prop where
  cont : Continuous T
  mono : StrictMono T
  all : ∀ x, x = 0 ∨ x = 1 ∨ ∃ s, T s = x
  pts : ∀ s, G (T s) = logPoint ⟨s, q s⟩
  zero : G 0 = pt 0
  one : G 1 = pole

variable {G : RawCurve} {T : ℝ → unitInterval} {q : ℝ → ℝ} {y : Curve} {ε a θ ρ : ℝ}

theorem high_log (h : ℝ) (z : ℂ) : high h (logPoint z) ↔ h < z.re := by
  unfold high
  rw [N10_7Fin.level_logPoint]
  exact ⟨fun h1 => h1.elim (fun h2 => absurd h2 log_ne.2) fun h2 => h2.2, fun h1 => Or.inr ⟨log_ne.1, h1⟩⟩

theorem low_log (h : ℝ) (z : ℂ) : low h (logPoint z) ↔ z.re < h := by
  unfold low
  rw [N10_7Fin.level_logPoint]
  exact ⟨fun h1 => h1.elim (fun h2 => absurd h2 log_ne.1) fun h2 => h2.2, fun h1 => Or.inr ⟨log_ne.2, h1⟩⟩

theorem not_high_zero (h : ℝ) : ¬ high h (pt 0) := fun h1 => high_not_low h1 (Or.inl rfl)
theorem not_low_pole (h : ℝ) : ¬ low h pole := fun h1 => high_not_low (Or.inl rfl) h1

/-- A matching of the times. -/
theorem exists_iso (h : (Curve.ofRaw G).fd y < ε) : ∃ E : unitInterval ≃o unitInterval, ∀ s, dist (y.run (E s)) (G s) < ε := by
  rw [← N17_2Chart.ofRaw_rep y, CurveBorel.fd_ofRaw] at h
  obtain ⟨E, hE⟩ := CurveBorel.exists_mc_lt h
  refine ⟨E, fun s => ?_⟩
  rw [N17_2Chart.run_coe, dist_comm]
  exact ((CurveBorel.dist_le_sdist _ _).trans (CurveBorel.le_mc _ _ E s)).trans_lt hE

/-- A closed set and an open set around it. -/
theorem margin {K O : Set Sph} (hK : IsClosed K) (hO : IsOpen O) (h : K ⊆ O) : ∃ ε > 0, ∀ x ∈ K, ∀ y, dist x y < ε → y ∈ O := by
  obtain ⟨ε, hε, h1⟩ := hK.isCompact.exists_thickening_subset_open hO h
  exact ⟨ε, hε, fun x hx y hy => h1 (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; exact hy⟩)⟩

/-- **No return.** -/
theorem par_noReturn (P : Par G T q) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ε > 0, ∀ y : Curve, (Curve.ofRaw G).fd y < ε → noReturn b d y := by
  obtain ⟨ε₁, h1, H1⟩ := margin (N10_9Fin.isClosed_not_low (b + d)) (N14_1.isOpen_high b)
    fun p hp => N10_9Fin.Ts.not_low_high (by linarith) hp
  obtain ⟨ε₂, h2, H2⟩ := margin (N10_9Fin.isClosed_not_high (b - d)) (N14_1.isOpen_low b) fun p hp => by
    by_contra h3; exact hp (N10_9Fin.Ts.not_low_high (by linarith) h3)
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun y hy u v hu huv hv hh hl => ?_⟩
  obtain ⟨E, hE⟩ := exists_iso hy
  have iu : u ∈ unitInterval := ⟨hu, huv.le.trans hv⟩
  have iv : v ∈ unitInterval := ⟨hu.trans huv.le, hv⟩
  set s := E.symm ⟨u, iu⟩
  set t := E.symm ⟨v, iv⟩
  have hst : s < t := E.symm.strictMono (show (⟨u, iu⟩ : unitInterval) < ⟨v, iv⟩ from huv)
  have e1 : ((E s : unitInterval) : ℝ) = u := by simp [s]
  have e2 : ((E t : unitInterval) : ℝ) = v := by simp [t]
  have k1 : high b (G s) := H1 _ (high_not_low hh) _ (by rw [← e1]; exact (hE s).trans_le (min_le_left _ _))
  have k2 : low b (G t) := H2 _ (fun h3 => high_not_low h3 hl) _ (by rw [← e2]; exact (hE t).trans_le (min_le_right _ _))
  rcases P.all s with h3 | h3 | ⟨x, h3⟩
  · rw [h3, P.zero] at k1; exact not_high_zero _ k1
  · rw [h3] at hst; exact absurd hst (not_lt.2 (show t ≤ 1 from t.2.2))
  rcases P.all t with h4 | h4 | ⟨z, h4⟩
  · rw [h4] at hst; exact absurd hst (not_lt.2 (show 0 ≤ s from s.2.1))
  · rw [h4, P.one] at k2; exact not_low_pole _ k2
  rw [← h3, P.pts, high_log] at k1
  rw [← h4, P.pts, low_log] at k2
  rw [← h3, ← h4, P.mono.lt_iff_lt] at hst
  have k1' : b < x := k1
  have k2' : z < b := k2
  linarith

/-- A point of `G` close to a point of the level `ℓ`. -/
theorem par_level (P : Par G T q) (ℓ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ p ∈ atLevel ℓ, ∀ x, dist p (G x) < ε → ∃ s, T s = x ∧ |s - ℓ| < κ := by
  obtain ⟨ε, hε, H⟩ := margin (N14_1.isClosed_atLevel ℓ) ((N14_1.isOpen_high (ℓ - κ)).inter (N14_1.isOpen_low (ℓ + κ)))
    fun p hp => ⟨N10_9Fin.Ts.not_low_high (by linarith) hp.2, by
      by_contra h3; exact hp.1 (N10_9Fin.Ts.not_low_high (by linarith) h3)⟩
  refine ⟨ε, hε, fun p hp x hx => ?_⟩
  obtain ⟨h1, h2⟩ := H p hp _ hx
  rcases P.all x with rfl | rfl | ⟨s, rfl⟩
  · rw [P.zero] at h1; exact absurd h1 (not_high_zero _)
  · rw [P.one] at h2; exact absurd h2 (not_low_pole _)
  · have h1' := (high_log _ _).1 (P.pts s ▸ h1 : high (ℓ - κ) (logPoint ⟨s, q s⟩))
    have h2' := (low_log _ _).1 (P.pts s ▸ h2 : low (ℓ + κ) (logPoint ⟨s, q s⟩))
    have h3 : ℓ - κ < s := h1'
    have h4 : s < ℓ + κ := h2'
    exact ⟨s, rfl, abs_lt.2 ⟨by linarith, by linarith⟩⟩

theorem continuous_line (f : ℝ → ℝ) (hf : Continuous f) (θ : ℝ) : Continuous fun t : ℝ => logPoint ⟨f t, θ⟩ := by
  refine N14_1FinTst.continuous_logPoint.comp ?_
  have h1 : (fun t : ℝ => (⟨f t, θ⟩ : ℂ)) = fun t : ℝ => (f t : ℂ) + (θ : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h1]
  exact (Complex.continuous_ofReal.comp hf).add continuous_const

/-- A matching from a monotone change of the time. -/
theorem fd_mono {P Q : RawCurve} {σ : unitInterval → unitInterval} (h1 : Continuous σ) (h2 : StrictMono σ) (h3 : σ 0 = 0) (h4 : σ 1 = 1)
    (h : ∀ s, sdist (P s) (Q (σ s)) ≤ ε) : (Curve.ofRaw P).fd (Curve.ofRaw Q) ≤ ε := by
  have hs : Function.Surjective σ := fun x =>
    mem_range_of_exists_le_of_exists_ge h1 ⟨0, by rw [h3]; exact x.2.1⟩ ⟨1, by rw [h4]; exact x.2.2⟩
  rw [CurveBorel.fd_ofRaw]
  exact (CurveBorel.matchCost_le_mc _ _ (h2.orderIsoOfSurjective σ hs)).trans (CurveBorel.mc_le _ _ _ h)

/-- **The window arc.** -/
theorem par_arc (P : Par G T q) (ha : 0 < a) (hq : ∀ s, |s| ≤ 9 * a / 4 → q s = θ) (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ y : Curve, halfChord y → (Curve.ofRaw G).fd y < ε → dist (arc (2 * a) y) (N14_1FinTst.radial a θ) < ρ := by
  -- the radial line is uniformly continuous
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (continuous_line id continuous_id θ).continuousOn (s := Icc (-(3 * a)) (3 * a))
  obtain ⟨κ₀, hκ₀, h1⟩ := Metric.uniformContinuousOn_iff.1 hu (ρ / 8) (by linarith)
  set κ := min (κ₀ / 2) (a / 4) with hκd
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  have κ1 : κ < κ₀ := (min_le_left _ _).trans_lt (by linarith)
  have κ2 : κ ≤ a / 4 := min_le_right _ _
  obtain ⟨ε₁, e1, H1⟩ := par_level P (-(2 * a)) hκ
  obtain ⟨ε₂, e2, H2⟩ := par_level P (2 * a) hκ
  refine ⟨min (ρ / 8) (min ε₁ ε₂), lt_min (by linarith) (lt_min e1 e2), fun y hc hy => ?_⟩
  obtain ⟨E, hE⟩ := exists_iso hy
  obtain ⟨u, t, hu0, hut, ht1, l1, l2, -, -, -, e⟩ := arc_eq_part hc (show 0 < 2 * a by linarith)
  have iu : u ∈ unitInterval := ⟨hu0, hut.le.trans ht1⟩
  have it : t ∈ unitInterval := ⟨hu0.trans hut.le, ht1⟩
  have eu : ((E (E.symm ⟨u, iu⟩) : unitInterval) : ℝ) = u := by simp
  have et : ((E (E.symm ⟨t, it⟩) : unitInterval) : ℝ) = t := by simp
  obtain ⟨s₁, a1, b1⟩ := H1 _ l1 (E.symm ⟨u, iu⟩) (by
    have g := hE (E.symm ⟨u, iu⟩)
    rw [eu] at g; exact g.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨s₂, a2, b2⟩ := H2 _ l2 (E.symm ⟨t, it⟩) (by
    have g := hE (E.symm ⟨t, it⟩)
    rw [et] at g; exact g.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [← a1] at eu
  rw [← a2] at et
  have hs : s₁ < s₂ := by
    rw [← P.mono.lt_iff_lt, a1, a2]
    exact E.symm.strictMono (show (⟨u, iu⟩ : unitInterval) < ⟨t, it⟩ from hut)
  have b1' := abs_lt.1 b1
  have b2' := abs_lt.1 b2
  have htu : 0 < t - u := by linarith
  -- the change of the time
  set ℓ : ℝ → ℝ := fun x => s₁ + (s₂ - s₁) * x with hℓ
  have hℓm : StrictMono ℓ := fun x x' h => by
    have := mul_lt_mul_of_pos_left h (sub_pos.2 hs); show s₁ + _ < s₁ + _; linarith
  have hℓc : Continuous ℓ := by fun_prop
  set f : ℝ → ℝ := fun x => ((E (T (ℓ x)) : ℝ) - u) / (t - u) with hf
  have f0 : f 0 = 0 := by
    show ((E (T (s₁ + (s₂ - s₁) * 0)) : ℝ) - u) / (t - u) = 0
    rw [mul_zero, add_zero, eu, sub_self, zero_div]
  have f1 : f 1 = 1 := by
    show ((E (T (s₁ + (s₂ - s₁) * 1)) : ℝ) - u) / (t - u) = 1
    rw [mul_one, add_sub_cancel, et, div_self htu.ne']
  have fm : StrictMono f := fun x x' h => by
    have h3 : ((E (T (ℓ x)) : unitInterval) : ℝ) < E (T (ℓ x')) := E.strictMono (P.mono (hℓm h))
    exact div_lt_div_of_pos_right (by linarith) htu
  have fc : Continuous f :=
    ((continuous_subtype_val.comp (E.continuous.comp (P.cont.comp hℓc))).sub continuous_const).div_const _
  have fI : ∀ x : unitInterval, f x ∈ unitInterval := fun x =>
    ⟨by rw [← f0]; exact fm.monotone x.2.1, by rw [← f1]; exact fm.monotone x.2.2⟩
  have hR : Continuous fun x : ℝ => logPoint ⟨-(2 * a) + 4 * a * x, θ⟩ := continuous_line _ (by fun_prop) θ
  have eR : N14_1FinTst.radial a θ = Curve.ofRaw ⟨fun x : unitInterval => logPoint ⟨-(2 * a) + 4 * a * x, θ⟩, hR.comp continuous_subtype_val⟩ :=
    N17_2Chart.ofFun_eq fun x => rfl
  rw [e, N4_5B.part_eq, eR, dist_comm, CurveBorel.dist_eq_fd]
  refine (fd_mono (ε := ρ / 2) (σ := fun x => ⟨f x, fI x⟩) ?_ ?_ (Subtype.ext f0) (Subtype.ext f1) fun x => ?_).trans_lt (by linarith)
  · exact (fc.comp continuous_subtype_val).subtype_mk _
  · exact fun x x' h => fm h
  · show sdist (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (y.run (u + (t - u) * f x)) ≤ ρ / 2
    have e3 : u + (t - u) * f x = E (T (ℓ x)) := by
      show u + (t - u) * (((E (T (ℓ x)) : ℝ) - u) / (t - u)) = _
      rw [mul_div_cancel₀ _ htu.ne']; ring
    have h3 := hE (T (ℓ x))
    have hx := x.2
    have d1 : |(-(2 * a) + 4 * a * (x : ℝ)) - ℓ x| ≤ κ := by
      have e4 : (-(2 * a) + 4 * a * (x : ℝ)) - ℓ x = (1 - (x : ℝ)) * (-(2 * a) - s₁) + x * (2 * a - s₂) := by
        show _ - (s₁ + (s₂ - s₁) * (x : ℝ)) = _; ring
      rw [e4]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [hx.1, hx.2]
    have d1' := abs_le.1 d1
    have d2 : -(2 * a) + 4 * a * (x : ℝ) ∈ Icc (-(3 * a)) (3 * a) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have d2' : -(2 * a) ≤ -(2 * a) + 4 * a * (x : ℝ) := by nlinarith [hx.1]
    have d2'' : -(2 * a) + 4 * a * (x : ℝ) ≤ 2 * a := by nlinarith [hx.2]
    have d3 : ℓ x ∈ Icc (-(3 * a)) (3 * a) := ⟨by linarith, by linarith⟩
    rw [P.pts, hq (ℓ x) (abs_le.2 ⟨by linarith, by linarith⟩)] at h3
    have h4 : dist (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (logPoint ⟨ℓ x, θ⟩) < ρ / 8 := h1 _ d2 _ d3 (by
      rw [Real.dist_eq]; exact d1.trans_lt κ1)
    rw [e3]
    have h5 := dist_triangle_right (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (y.run (E (T (ℓ x)))) (logPoint ⟨ℓ x, θ⟩)
    have h6 := h3.trans_le (min_le_left _ _)
    have h7 := CurveBorel.sdist_le_dist (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (y.run (E (T (ℓ x))))
    have h8 := Real.pi_le_four
    have h9 : dist (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (y.run (E (T (ℓ x)))) ≤ ρ / 4 := by linarith
    have h10 : (0 : ℝ) ≤ dist (logPoint ⟨-(2 * a) + 4 * a * x, θ⟩) (y.run (E (T (ℓ x)))) := dist_nonneg
    nlinarith [Real.pi_pos]

end IGBlueprint.Lib.N14_1FinOvl
