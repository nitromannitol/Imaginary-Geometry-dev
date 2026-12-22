import IGBlueprint.Lib.N29_12FinUniq

/-!
# Node 29.12: one step of the construction of the regular path

`extend`: a path which follows an ordinary ray at its last time is continued through a travel disc of
the size of the scale at its end. `first_step`: the ordinary ray in the first disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

theorem fol_aff {x : ℝ → ℂ} {a b s u : ℝ} (ha : 0 < a) :
    Fol (fun r => x (b + a * r)) x s u fun r => b + a * r :=
  ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun p _ q _ hpq => by show b + a * p < b + a * q; nlinarith, fun _ _ => rfl⟩

theorem Germ.congr {x x' y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (he : ∀ᶠ r in 𝓝 s, x' r = x r) :
    Germ x' y s t := (germ_of_eq (he.mono fun _ h => h.symm)).trans h

theorem Fl.congr {y y' : ℝ → ℂ} {t : ℝ} (H : Fl hk hG F φ w p h y t) (he : ∀ᶠ r in 𝓝 t, y' r = y r) :
    Fl hk hG F φ w p h y' t := by
  obtain ⟨L, g, j, s, s', h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have h0 : y' t = y t := he.self_of_nhds
  exact ⟨L, g, j, s, s', h1, h2, h3, by rwa [h0], by rwa [h0], h6, h7,
    Germ.congr h8 (he.mono fun r hr => by show Complex.exp _ = Complex.exp _; rw [hr])⟩

/-- A path in the closed inner disc stays a little longer in the collar. -/
theorem past_open {x : ℝ → ℂ} (hx : Continuous x) {V W : Window} (hVW : closure (points V) ⊆ points W)
    {T : ℝ} (h : ∀ q < T, x q ∈ points V) : ∃ T' > T, ∀ q ≤ T', x q ∈ points W := by
  have h1 : ∀ q ≤ T, x q ∈ points W := fun q hq => by
    refine hVW ?_
    have h2 : x '' closure (Iio T) ⊆ closure (points V) :=
      (image_closure_subset_closure_image hx).trans (closure_mono (image_subset_iff.2 h))
    exact h2 ⟨q, by rwa [closure_Iio], rfl⟩
  obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hx.continuousAt (W.isOpen.mem_nhds (h1 T le_rfl)))
  refine ⟨T + ε, by linarith, fun q hq => ?_⟩
  rcases le_or_gt q T with h4 | h4
  · exact h1 q h4
  · exact h3 (by rw [Real.closedBall_eq_Icc]; exact ⟨by linarith, hq⟩)

/-- **One more step.** -/
theorem extend (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {y : ℝ → ℂ} {n : ℝ}
    (hc : ∀ t ≤ n, ContinuousAt y t) (hU : Complex.exp (y n) ∈ points U)
    (H : Fl hk hG F φ w p h y n) :
    ∃ y' : ℝ → ℂ, (∀ t ≤ n, y' t = y t) ∧ (∀ t ≤ n + 1, ContinuousAt y' t) ∧
      (∀ t ∈ Icc n (n + 1), Fl hk hG F φ w p h y' t ∧ Complex.exp (y' t) ∈ points U) ∧
      scl U (Complex.exp (y n)) / 16 < dist (Complex.exp (y n)) (Complex.exp (y' (n + 1))) := by
  obtain ⟨d, l, hall, hxd, hl0, hover, hN, hfar⟩ := exists_travel hU (c := y n) rfl
  have hsub := inside_sub_collar d hall.1
  have hxc : Complex.exp (y n) ∈ points d.collar := hsub (subset_closure hxd)
  obtain ⟨L, g, hL, hg, hf, hw, hlog, hread⟩ := reading (hk := hk) (hG := hG) hv hh hall hl0 hover
  have hlogn : L.sh.log (Complex.exp (y n)) = y n := (hlog hxc).symm.trans hN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 d.inside.isOpen _ hxd
  obtain ⟨j, τ, τ', hτ, -, hgm, hpast⟩ := H.chart hL hg hf (by rw [hw]; exact hxc) hlogn (half_pos hε)
  have hR : Ridge (ln F φ (rs j) g) (rs j) := (hg.rd (j + 1)).ridge
  have hz : rs j ∈ points d.inside := hball (Metric.closedBall_subset_ball (half_lt_self hε)
    (Metric.closure_ball_subset_closedBall (seed_mem hR hpast)))
  obtain ⟨T, H'⟩ := hread (j + 1) hz
  change Rdg hk hG F φ w h d _ (rs j) (d.read p (rs j) v _ h) L g T at H'
  have hT : τ < T := by
    by_contra hcon
    exact H'.exit (hball (Metric.ball_subset_ball (half_lt_self hε).le
      (hpast T ((not_lt.1 hcon).trans hτ.le))))
  set x := ln F φ (rs j) g with hxdef
  obtain ⟨T₁, hT₁, hTin⟩ := past_open hR.cont hsub H'.before
  rw [← hw] at hTin
  have hov := hL.over
  have hpos : 0 < T - τ := by linarith
  -- the clock of the strand and its logarithm
  let A : ℝ → ℝ := fun r => (τ - (T - τ) * n) + (T - τ) * r
  have hA : ∀ r, A r = τ + (T - τ) * (r - n) := fun r => by simp only [A]; ring
  have hAn : A n = τ := by rw [hA]; ring
  have hA1 : A (n + 1) = T := by rw [hA]; ring
  have hAc : Continuous A := continuous_const.add (continuous_const.mul continuous_id)
  let R : ℝ → ℂ := fun r => L.sh.log (x (A r))
  have hRe : ∀ r, x (A r) ∈ points L.win → Complex.exp (R r) = x (A r) := fun r hr => by
    show Complex.exp (L.sh.log (x (A r))) = _
    rw [hov.2 _ hr]; exact sub_zero _
  have hRn : R n = y n := by
    show L.sh.log (x (A n)) = y n
    rw [hAn, hgm.pos, hlogn]
  have hAT : ∀ r ≤ n + 1, A r ≤ T := fun r hr => by rw [← hA1]; simp only [A]; nlinarith
  have hin : ∀ r ≤ n + 1, x (A r) ∈ points L.win := fun r hr => hTin _ ((hAT r hr).trans hT₁.le)
  have hRc : ∀ r ≤ n + 1, ContinuousAt R r := fun r hr => by
    refine ContinuousAt.comp (g := L.sh.log) ?_ (hR.cont.comp hAc).continuousAt
    exact (hov.1.differentiableAt (L.win.isOpen.mem_nhds (hin r hr))).continuousAt
  have hRe' : ∀ r ≤ n + 1, ∀ᶠ q in 𝓝 r, Complex.exp (R q) = x (A q) := fun r hr => by
    filter_upwards [(hR.cont.comp hAc).continuousAt (L.win.isOpen.mem_nhds (hin r hr))] with q hq
      using hRe q hq
  let y' : ℝ → ℂ := fun t => if t ≤ n then y t else R t
  have h1 : ∀ t ≤ n, y' t = y t := fun t ht => ite_eq_left ht
  have h2 : ∀ t, n ≤ t → y' t = R t := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact ite_eq_right (not_le.2 h)
    · rw [h1 t h.ge, ← h, hRn]
  have h2' : ∀ t, n < t → ∀ᶠ r in 𝓝 t, y' r = R r := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with r hr using h2 r (le_of_lt hr)
  have hstrand : ∀ t, n < t → t ≤ n + 1 → Germ (fun r => Complex.exp (y' r)) x t (A t) := by
    intro t ht ht'
    have e1 : Germ (fun r => x (A r)) x t (A t) :=
      germ_of_fol (r := t - 1) (t := t + 1) (fol_aff hpos) ⟨by linarith, by linarith⟩
    refine Germ.congr e1 ?_
    filter_upwards [h2' t ht, hRe' t ht'] with r a1 a2
    rw [a1, a2]
  have hgn : Germ (fun r => Complex.exp (y' r)) x n τ := by
    obtain ⟨η, hη, σ, hσn, hσ, hsm⟩ := germ_small hgm univ_mem univ_mem
    obtain ⟨η', hη', h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hRe' n (by linarith))
    rw [Real.closedBall_eq_Icc] at h4
    set κ := min η η'
    have hκ : 0 < κ := lt_min hη hη'
    have f1 : Fol (fun r => Complex.exp (y' r)) x (n - κ) n σ :=
      ⟨hσ.cont.mono (Icc_subset_Icc (by linarith [min_le_left η η']) (by linarith)),
        hσ.mono.mono (Icc_subset_Icc (by linarith [min_le_left η η']) (by linarith)), fun r hr => by
          rw [hσ.pos r ⟨by linarith [hr.1, min_le_left η η'], by linarith [hr.2]⟩, h1 r hr.2]⟩
    have f2 : Fol (fun r => Complex.exp (y' r)) x n (n + κ) A := by
      refine ⟨hAc.continuousOn, fun a _ b _ hab => by simp only [A]; nlinarith, fun r hr => ?_⟩
      show x (A r) = Complex.exp (y' r)
      rw [h2 r hr.1]
      exact (h4 ⟨by linarith [hr.1], by linarith [hr.2, min_le_right η η']⟩).symm
    have f3 := Fol.glue f1 f2 (by linarith) (by linarith) (hσn.trans hAn.symm)
    refine ⟨κ, hκ, _, ?_, f3⟩
    show (if n ≤ n then σ n else A n) = τ
    rw [ite_eq_left le_rfl, hσn]
  refine ⟨y', h1, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rcases lt_trichotomy t n with h | rfl | h
    · refine (hc t h.le).congr ?_
      filter_upwards [Iio_mem_nhds h] with r hr using (h1 r (le_of_lt hr)).symm
    · rw [continuousAt_iff_continuous_left_right]
      exact ⟨(hc t le_rfl).continuousWithinAt.congr (fun r hr => h1 r hr) (h1 t le_rfl),
        (hRc t ht).continuousWithinAt.congr (fun r hr => h2 r hr) (h2 t le_rfl)⟩
    · refine (hRc t ht).congr ?_
      filter_upwards [h2' t h] with r hr using hr.symm
  · have e1 : y' t = R t := h2 t ht.1
    have e2 : Complex.exp (R t) = x (A t) := hRe t (hin t ht.2)
    have hwin := hin t ht.2
    refine ⟨⟨L, g, j, A t, T₁, hL, hg, hf, ?_, ?_, (hAT t ht.2).trans_lt hT₁, hTin, ?_⟩, ?_⟩
    · rw [e1, e2]; exact hwin
    · rw [e1, e2]
    · rcases ht.1.lt_or_eq with h | h
      · exact hstrand t h ht.2
      · rw [← h, hAn]; exact hgn
    · rw [e1, e2]; exact hL.le hwin
  · rw [h2 _ (by linarith), hRe _ (hin _ le_rfl), hA1]
    exact hfar _ H'.exit

/-- **The first step.** -/
theorem first_step (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hU : w ∈ points U)
    (hw : Complex.exp u₀ = w) :
    ∃ y : ℝ → ℂ, (∀ t ≤ 0, y t = u₀) ∧ (∀ t ≤ 1, ContinuousAt y t) ∧
      (∀ t ∈ Ioc 0 1, Fl hk hG F φ w p h y t) ∧ (∀ t ≤ 1, Complex.exp (y t) ∈ points U) ∧
      ∀ y' : ℝ → ℂ, (∀ t ≤ 1, y' t = y t) → Beg hk hG F φ w h u₀ y' := by
  obtain ⟨d, l, hall, hxd, hl0, hover, hN, -⟩ := exists_travel hU hw
  have hsub := inside_sub_collar d hall.1
  have hxc : w ∈ points d.collar := hsub (subset_closure hxd)
  obtain ⟨L, g, hL, hg, hf, hwin, hlog, hread⟩ := reading (hk := hk) (hG := hG) hv hh hall hl0 hover
  obtain ⟨T, H⟩ := hread 0 hxd
  change Rdg hk hG F φ w h d l w (d.read p w v l h) L g T at H
  have hR : Ridge (ln F φ w g) w := (hg.rd 0).ridge
  set c : ℝ → ℂ := ini w (ln F φ w g) T with hcd
  have hcc : Continuous c := ini_continuous hR T
  have hc0 : ∀ s ≤ 0, c s = w := fun s hs => ini_nonpos hs
  obtain ⟨T', hT', hin⟩ := past_open hcc hsub (T := 1) fun s hs => by
    rcases le_or_gt s 0 with h0 | h0
    · rw [hc0 s h0]; exact hxd
    · rw [hcd, ini_pos h0]
      exact H.before _ (by have := Real.log_neg h0 hs; linarith)
  rw [← hwin] at hin
  have hov := hL.over
  let X : ℝ → ℂ := fun s => L.sh.log (c s)
  have hXe : ∀ s ≤ T', Complex.exp (X s) = c s := fun s hs => by
    show Complex.exp (L.sh.log (c s)) = _
    rw [hov.2 _ (hin s hs)]; exact sub_zero _
  have hX0 : ∀ s ≤ 0, X s = u₀ := fun s hs => by
    show L.sh.log (c s) = u₀
    rw [hc0 s hs, ← hlog hxc, hN]
  have h1T : ∀ {t : ℝ}, t ≤ 1 → t ≤ T' := fun h => h.trans (le_of_lt hT')
  refine ⟨X, hX0, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun y' hy' => ?_⟩
  · refine ContinuousAt.comp (g := L.sh.log) ?_ hcc.continuousAt
    exact (hov.1.differentiableAt (L.win.isOpen.mem_nhds (hin t (h1T ht)))).continuousAt
  · have h1 := hXe t (h1T ht.2)
    refine fl_first hg hL hf (s := T + Real.log t) ?_ ?_ (Germ.congr (x := c) (germ_ini ht.1) ?_)
    · rw [h1]; exact hin t (h1T ht.2)
    · rw [h1]
    · filter_upwards [Iio_mem_nhds (ht.2.trans_lt hT')] with r hr using hXe r (le_of_lt hr)
  · rw [hXe t (h1T ht)]; exact hL.le (hin t (h1T ht))
  · refine ⟨L, g, T, hL, hg, hf, ?_, ?_, 1, one_pos, id, rfl, continuousOn_id,
      strictMonoOn_id, fun r hr => ?_⟩
    · rw [hw, hwin]; exact hxc
    · rw [hw, ← hlog hxc, hN]
    · show Complex.exp (y' r) = c r
      rw [hy' r hr.2, hXe r (h1T hr.2)]

end IGBlueprint.Lib.N29_12Fin
