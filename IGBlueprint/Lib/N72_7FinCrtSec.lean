import IGBlueprint.Lib.N72_7FinCrtTrn
import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 72.7, `CriticalStep`: the secants after a corner

`cal_core`: a path `X` from a corner, and its image. If the secants from the real points are normalised, the difference of the secants of the image and of the path near one
later time is the turn of the chart. Either the path is in the half-plane at some time, or it runs along the flat line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same dd_mul up_sub conv_H conv_Hbar first_arg)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ}

/-- Near a flat point the chart is increasing along the line. -/
theorem flat_incr (h : Flat F θ 0) {y₀ : ℝ} (hy : y₀ < 0) : ∃ δ > 0, ∀ y ∈ Ioo (y₀ - δ) (y₀ + δ), ∀ y' ∈ Ioo y (y₀ + δ), 0 < (F y' - F y).re := by
  obtain ⟨δ, hδ, hN⟩ := Metric.mem_nhdsWithin_iff.1 ((h.flat y₀ hy).eventually (Ioo_mem_nhds (show -(1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)))
  set N : Set ℂ := ball (y₀ : ℂ) δ ∩ H with hNd
  have hNc : Convex ℝ N := (convex_ball _ _).inter conv_H
  have hNo : IsOpen N := isOpen_ball.inter N59_2Fin.isOpen_uh
  have hre : ∀ z ∈ N, 0 < (deriv F z).re := fun z hz => by
    have h1 := abs_lt.1 (abs_lt.2 (hN hz))
    obtain ⟨n1, n2⟩ := h.lift.2 z hz.2
    rw [n2, show (‖deriv F z‖ : ℂ) * cis (θ z) = ((‖deriv F z‖ : ℝ) : ℂ) * Complex.exp ((θ z : ℝ) * Complex.I) from rfl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (norm_pos_iff.2 n1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1, Real.pi_gt_three], by linarith [h1.2, Real.pi_gt_three]⟩)
  refine ⟨min δ (-y₀), lt_min hδ (by linarith), fun y hy1 y' hy' => ?_⟩
  have k1 := min_le_left δ (-y₀)
  have k2 := min_le_right δ (-y₀)
  have hy1' : y ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have hyy : 0 < y' - y := sub_pos.2 hy'.1
  have m1 : ∀ u ∈ Ioo (y₀ - δ) (y₀ + δ), ∀ᶠ s in 𝓝[>] (0 : ℝ), (u : ℂ) + (s : ℝ) * Complex.I ∈ N := fun u hu => by
    have c1 : ContinuousAt (fun s : ℝ => (u : ℂ) + (s : ℝ) * Complex.I) 0 := by fun_prop
    have c2 : ∀ᶠ s in 𝓝 (0 : ℝ), (u : ℂ) + (s : ℝ) * Complex.I ∈ ball (y₀ : ℂ) δ := c1.eventually_mem (isOpen_ball.mem_nhds (by
      rw [Complex.ofReal_zero, zero_mul, add_zero, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hu.1, hu.2]))
    filter_upwards [nhdsWithin_le_nhds c2, self_mem_nhdsWithin] with s h1 h2
    exact ⟨h1, by show 0 < ((u : ℂ) + (s : ℝ) * Complex.I).im; simpa using h2⟩
  have t1 : ∀ u : ℝ, Tendsto (fun s : ℝ => F ((u : ℂ) + (s : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 (F u)) := fun u => by
    have c1 : Tendsto (fun s : ℝ => (u : ℂ) + (s : ℝ) * Complex.I) (𝓝[>] 0) (𝓝[Hbar] (u : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun s : ℝ => (u : ℂ) + (s : ℝ) * Complex.I) 0 := by fun_prop
        have h2 := this.tendsto
        rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        show 0 ≤ ((u : ℂ) + (s : ℝ) * Complex.I).im
        have : (0 : ℝ) < s := hs
        simpa using this.le
    exact (h.cont _ (by show 0 ≤ (u : ℂ).im; simp)).tendsto.comp c1
  have h0 : 0 ≤ (F y' - F y).re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ((t1 y').sub (t1 y))) ?_
    filter_upwards [m1 y hy1', m1 y' ⟨hy1'.1.trans hy'.1, by linarith [hy'.2]⟩] with s h1 h2
    have h3 := dd_pos hNc hNo (h.hol.mono inter_subset_right) hre h1 h2
    have e : ((y' : ℂ) + (s : ℝ) * Complex.I) - ((y : ℂ) + (s : ℝ) * Complex.I) = ((y' - y : ℝ) : ℂ) := by push_cast; ring
    have hne : (y : ℂ) + (s : ℝ) * Complex.I ≠ (y' : ℂ) + (s : ℝ) * Complex.I := fun e' => by
      rw [e', sub_self] at e; exact hyy.ne' (by exact_mod_cast e.symm)
    rw [dd_ne hne, e, Complex.div_ofReal_re] at h3
    exact ((div_pos_iff_of_pos_right hyy).1 h3).le
  have r1 := h.real y (by linarith [hy1.2])
  have r2 := h.real y' (by linarith [hy'.2])
  refine lt_of_le_of_ne h0 fun e => hyy.ne' ?_
  have e1 : F y' = F y := by
    refine sub_eq_zero.1 (Complex.ext e.symm ?_)
    rw [Complex.sub_im, r1, r2, sub_self]; rfl
  have hm : ∀ u : ℝ, (u : ℂ) ∈ Hbar := fun u => by show 0 ≤ (u : ℂ).im; simp
  exact sub_eq_zero.2 (Complex.ofReal_injective (h.inj (hm _) (hm _) e1))

/-- **The secants after a corner.** -/
theorem cal_core (h : Flat F θ 0) {v₀ w : ℝ} (hvw : v₀ < w) {X : ℝ → ℂ} (hX : ContinuousOn X (Icc v₀ w)) (Xi : InjOn X (Icc v₀ w)) (X0 : X v₀ = 0)
    (Xu : ∀ v ∈ Icc v₀ w, X v ∈ Hbar) (neg : ∀ v ∈ Ioo v₀ w, (X v).im = 0 → (X v).re < 0) {A β : ℝ → ℝ → ℝ}
    (hβ : ContinuousOn (Function.uncurry β) {p | v₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ w}) (hA : ContinuousOn (Function.uncurry A) {p | v₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ w})
    (aβ : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w → ArgOf (β o o') (X o' - X o)) (aA : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w → ArgOf (A o o') (F (X o') - F (X o)))
    (nβ : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w → (X o).im = 0 → β o o' ∈ Icc 0 π) (nA : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w → (X o).im = 0 → A o o' ∈ Icc 0 π) :
    ∃ v ∈ Ioo v₀ w, ∀ ε > 0, ∃ δ > 0, Ioo (v - δ) (v + δ) ⊆ Ioo v₀ w ∧ ∀ o ∈ Ioo (v - δ) (v + δ), ∀ o' ∈ Ioo o (v + δ), ∀ z ∈ H, ‖z - X v‖ < δ →
      |A o o' - β o o' - θ z| < ε := by
  have m0 : v₀ ∈ Icc v₀ w := ⟨le_rfl, hvw.le⟩
  by_cases hc : ∃ v ∈ Ioo v₀ w, X v ∈ H
  · obtain ⟨v, hv, hH⟩ := hc
    obtain ⟨J, j1, j2, j3⟩ := flat_joint h
    -- the secants from the corner, and along the path
    have key : ∀ o o', v₀ ≤ o → o < o' → o' ≤ w → X o' ∈ H → A o o' = β o o' + J (X o) (X o') := fun o o' h1 h2 h3 h4 => by
      have hv' : v₀ < o' := h1.trans_lt h2
      have e0 : A v₀ o' = β v₀ o' + J (X v₀) (X o') := by
        have hF0 : (F ((0 : ℝ) : ℂ)).im = 0 := h.real 0 le_rfl
        have i0 : (X v₀).im = 0 := by rw [X0]; rfl
        have b1 := aA v₀ o' le_rfl hv' h3
        have b2 := aβ v₀ o' le_rfl hv' h3
        rw [X0] at b1 b2
        have hF0' : (F 0).im = 0 := by simpa using hF0
        have e1 := first_arg (sub_up (h.up h4) hF0') (nA v₀ o' le_rfl hv' h3 i0) b1
        have e2 := first_arg (sub_up h4 (by simp)) (nβ v₀ o' le_rfl hv' h3 i0) b2
        have e3 := corner_turn h j1 j2 j3 h4
        rw [Complex.ofReal_zero] at e3
        rw [e1, e2, X0, e3]; ring
      have hs : Icc v₀ o ⊆ Icc v₀ w := Icc_subset_Icc le_rfl (h2.le.trans h3)
      have dm : ∀ q ∈ Icc v₀ o, ((q, o') : ℝ × ℝ) ∈ {p : ℝ × ℝ | v₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ w} := fun q hq => ⟨hq.1, hq.2.trans_lt h2, h3⟩
      exact N5_3LiftBase.arg_lifts_eqOn (D := Icc v₀ o) isPreconnected_Icc (f := fun q => F (X o') - F (X q)) (a := fun q => A q o') (b := fun q => β q o' + J (X q) (X o'))
        (hA.comp (f := fun q : ℝ => (q, o')) (by fun_prop) dm)
        ((hβ.comp (f := fun q : ℝ => (q, o')) (by fun_prop) dm).add (j1.comp (f := fun q : ℝ => (X q, X o')) ((hX.mono hs).prodMk continuousOn_const)
          fun q hq => ⟨Xu q (hs hq), h4⟩))
        (fun q hq => aA q o' hq.1 (hq.2.trans_lt h2) h3)
        (fun q hq => by
          have hne : X q ≠ X o' := fun e => (hq.2.trans_lt h2).ne (Xi (hs hq) ⟨hv'.le, h3⟩ e)
          have h5 := N27_3Fin.argOf_mul (aβ q o' hq.1 (hq.2.trans_lt h2) h3) (j2 _ (Xu q (hs hq)) _ h4)
          rwa [dd_mul hne] at h5)
        (z₀ := v₀) ⟨le_rfl, h1⟩ e0 ⟨h1, le_rfl⟩
    refine ⟨v, hv, fun ε hε => ?_⟩
    have hXv : ContinuousAt X v := hX.continuousAt (Icc_mem_nhds hv.1 hv.2)
    have nH : ∀ᶠ s in 𝓝 v, X s ∈ H := hXv.eventually (N59_2Fin.isOpen_uh.mem_nhds hH)
    have cJ : ContinuousAt (Function.uncurry J) (X v, X v) :=
      (j1.mono (prod_mono (fun _ => up_sub) le_rfl)).continuousAt ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds ⟨hH, hH⟩)
    have cJ' : Tendsto (fun p : ℝ × ℝ => J (X p.1) (X p.2)) (𝓝 (v, v)) (𝓝 (θ (X v))) := by
      have c1 : Tendsto (fun p : ℝ × ℝ => (X p.1, X p.2)) (𝓝 (v, v)) (𝓝 (X v, X v)) :=
        (ContinuousAt.comp (f := Prod.fst) (x := (v, v)) hXv continuousAt_fst).prodMk (ContinuousAt.comp (f := Prod.snd) (x := (v, v)) hXv continuousAt_snd)
      have := cJ.tendsto.comp c1
      rwa [show Function.uncurry J (X v, X v) = θ (X v) from j3 _ hH] at this
    have cθ : ContinuousAt θ (X v) := h.lift.1.continuousAt (N59_2Fin.isOpen_uh.mem_nhds hH)
    obtain ⟨δ₁, p1, q1⟩ := Metric.eventually_nhds_iff.1 (cJ'.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    obtain ⟨δ₂, p2, q2⟩ := Metric.eventually_nhds_iff.1 (cθ.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    obtain ⟨δ₃, p3, q3⟩ := Metric.eventually_nhds_iff.1 (nH.and (Ioo_mem_nhds hv.1 hv.2))
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min p1 (lt_min p2 p3), ?_, ?_⟩
    · intro s hs
      refine (q3 (y := s) ?_).2
      have := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · intro o ho o' ho' z hz hzv
      have l1 := min_le_left δ₁ (min δ₂ δ₃)
      have l2 := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left _ _)
      have l3 := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right _ _)
      have d1 : |o - v| < min δ₁ (min δ₂ δ₃) := by rw [abs_lt]; constructor <;> linarith [ho.1, ho.2]
      have d2 : |o' - v| < min δ₁ (min δ₂ δ₃) := by rw [abs_lt]; constructor <;> linarith [ho.1, ho.2, ho'.1, ho'.2]
      have r1 := q3 (y := o) (by rw [Real.dist_eq]; linarith)
      have r2 := q3 (y := o') (by rw [Real.dist_eq]; linarith)
      have r3 := q1 (y := (o, o')) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; constructor <;> linarith)
      have r4 := q2 (y := z) (by rw [dist_eq_norm]; linarith)
      rw [Real.dist_eq] at r3 r4
      rw [key o o' r1.2.1.le ho'.1 r2.2.2.le r2.1, add_sub_cancel_left]
      have := abs_lt.1 r3; have := abs_lt.1 r4
      rw [abs_lt]; constructor <;> dsimp only at * <;> linarith
  · -- the path runs along the line
    push Not at hc
    have hre : ∀ v ∈ Ioo v₀ w, (X v).im = 0 := fun v hv => le_antisymm (not_lt.1 (hc v hv)) (Xu v (Ioo_subset_Icc_self hv))
    obtain ⟨v, hv⟩ := exists_between hvw
    have hv : v ∈ Ioo v₀ w := hv
    have hv0 := neg v hv (hre v hv)
    have eX : ∀ s ∈ Ioo v₀ w, X s = (((X s).re : ℝ) : ℂ) := fun s hs => Complex.ext (by simp) (by simp [hre s hs])
    obtain ⟨δ₀, p0, q0⟩ := flat_incr h hv0
    refine ⟨v, hv, fun ε hε => ?_⟩
    have hXv : ContinuousAt X v := hX.continuousAt (Icc_mem_nhds hv.1 hv.2)
    have hl := h.flat _ hv0
    rw [← eX v hv] at hl
    obtain ⟨δ₂, p2, q2⟩ := Metric.mem_nhdsWithin_iff.1 (hl.eventually (Metric.ball_mem_nhds _ hε))
    have hXr : ContinuousAt (fun s => (X s).re) v := Complex.continuous_re.continuousAt.comp hXv
    obtain ⟨δ₃, p3, q3⟩ := Metric.eventually_nhds_iff.1 ((hXr.eventually (Ioo_mem_nhds (show (X v).re - δ₀ < _ by linarith) (show _ < (X v).re + δ₀ by linarith))).and
      (Ioo_mem_nhds hv.1 hv.2))
    refine ⟨min δ₂ δ₃, lt_min p2 p3, ?_, ?_⟩
    · intro s hs
      refine (q3 (y := s) ?_).2
      have := min_le_right δ₂ δ₃
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · intro o ho o' ho' z hz hzv
      have l2 := min_le_left δ₂ δ₃
      have l3 := min_le_right δ₂ δ₃
      have r1 := q3 (y := o) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ho.1, ho.2])
      have r2 := q3 (y := o') (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ho.1, ho.2, ho'.1, ho'.2])
      have r4 : |θ z| < ε := by
        have := q2 ⟨show dist z (X v) < δ₂ by rw [dist_eq_norm]; linarith, hz⟩
        have this : dist (θ z) 0 < ε := this
        rwa [Real.dist_eq, sub_zero] at this
      have hio := hre o r1.2
      have g1 := nβ o o' r1.2.1.le ho'.1 r2.2.2.le hio
      have g2 := nA o o' r1.2.1.le ho'.1 r2.2.2.le hio
      have g3 := aβ o o' r1.2.1.le ho'.1 r2.2.2.le
      have g4 := aA o o' r1.2.1.le ho'.1 r2.2.2.le
      have hne : (X o).re ≠ (X o').re := fun e => ho'.1.ne (Xi (Ioo_subset_Icc_self r1.2) (Ioo_subset_Icc_self r2.2) (by rw [eX o r1.2, eX o' r2.2, e]))
      have hn1 := neg o r1.2 hio
      have hn2 := neg o' r2.2 (hre o' r2.2)
      have i1 : (F (X o') - F (X o)).im = 0 := by
        rw [eX o r1.2, eX o' r2.2, Complex.sub_im, h.real _ hn1.le, h.real _ hn2.le, sub_self]
      have same : ∃ c : ℝ, 0 < c ∧ F (X o') - F (X o) = (c : ℂ) * (X o' - X o) := by
        have eF : F (X o') - F (X o) = (((F (X o') - F (X o)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [i1]; simp)
        have eD : X o' - X o = (((X o').re - (X o).re : ℝ) : ℂ) := by rw [Complex.ofReal_sub, ← eX o r1.2, ← eX o' r2.2]
        have hs : 0 < (F (X o') - F (X o)).re / ((X o').re - (X o).re) := by
          rcases lt_or_gt_of_ne hne with hl | hl
          · have := q0 _ r1.1 _ ⟨hl, r2.1.2⟩
            rw [← eX o r1.2, ← eX o' r2.2] at this
            exact div_pos this (sub_pos.2 hl)
          · have := q0 _ r2.1 _ ⟨hl, r1.1.2⟩
            rw [← eX o r1.2, ← eX o' r2.2] at this
            refine div_pos_of_neg_of_neg ?_ (sub_neg.2 hl)
            rw [Complex.sub_re] at this ⊢; linarith
        refine ⟨_, hs, ?_⟩
        conv_lhs => rw [eF]
        rw [eD, ← Complex.ofReal_mul, div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)]
      obtain ⟨c, hc0, hce⟩ := same
      have g5 : ArgOf (β o o') (F (X o') - F (X o)) := by
        have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
        refine ⟨by rw [hce]; exact mul_ne_zero hcn g3.1, ?_⟩
        rw [hce, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
        conv_lhs => rw [g3.2]
        push_cast; ring
      have e := N62_8Fin.argOf_pi g4 g5 (by rw [abs_lt]; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, Real.pi_pos])
      rw [e, sub_self, zero_sub, abs_neg]; exact r4

/-- **The secants from a real point** of a chord are normalised. -/
theorem real_sec {C : Curve} {γ : ℝ → ℝ → ℝ} (hs : C.Simple) (hh : halfChord C) (hγ : N72_5Fin.SecantLift C γ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr : (value (C.run q)).im = 0) : ∀ q' ∈ Ioo q 1, γ q q' ∈ Icc 0 π := by
  have hp := Real.pi_pos
  have hf : ∀ u ∈ Ico (0 : ℝ) 1, C.run u ≠ pole := fun u hu e => hu.2.ne (hs ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hh.2.1.symm))
  have dom : ∀ u ∈ Ioo q 1, ((q, u) : ℝ × ℝ) ∈ secantDomain (Ico (0 : ℝ) 1) := fun u hu => ⟨⟨hq.1.le, hq.2⟩, ⟨(hq.1.trans hu.1).le, hu.2⟩, hu.1⟩
  have hc : ContinuousOn (fun u => γ q u) (Ioo q 1) := hγ.1.1.comp (f := fun u : ℝ => (q, u)) (by fun_prop) dom
  have hw : ∀ u ∈ Ioo q 1, ∃ j : ℤ, γ q u - j * fullTurn ∈ Icc 0 (0 + π) := fun u hu => by
    refine N27_3Fin.winP (hγ.1.2 _ (dom u hu)) ?_
    show 0 ≤ (value (C.run u) - value (C.run q)).im
    rw [Complex.sub_im, hr, sub_zero]
    have h1 : C.run u ∈ closure half := hh.2.2 ⟨u, ⟨(hq.1.trans hu.1).le, hu.2.le⟩, rfl⟩
    rw [← N17_2Chart.pt_value (hf u ⟨(hq.1.trans hu.1).le, hu.2⟩)] at h1
    exact N27_4Fin.closure_half_im' h1
  -- no value in the gaps
  have gap : ∀ u ∈ Ioo q 1, γ q u ≠ -(π / 2) ∧ γ q u ≠ 3 * π / 2 := fun u hu => by
    obtain ⟨j, h1, h2⟩ := hw u hu
    unfold fullTurn at h1 h2
    constructor <;> intro e <;> rw [e] at h1 h2
    · have a1 : (j : ℝ) < 0 := by by_contra hc; nlinarith [not_lt.1 hc]
      have a2 : (-1 : ℝ) < j := by by_contra hc; nlinarith [not_lt.1 hc]
      have a1' : j < 0 := by exact_mod_cast a1
      have a2' : -1 < j := by exact_mod_cast a2
      omega
    · have a1 : (j : ℝ) < 1 := by by_contra hc; nlinarith [not_lt.1 hc]
      have a2 : (0 : ℝ) < j := by by_contra hc; nlinarith [not_lt.1 hc]
      have a1' : j < 1 := by exact_mod_cast a1
      have a2' : 0 < j := by exact_mod_cast a2
      omega
  intro q' hq'
  obtain ⟨u, h1, h2⟩ := ((hγ.2.2 hh.2.1 q ⟨hq.1.le, hq.2⟩).and (Ioo_mem_nhdsLT hq.2)).exists
  have hsub : uIcc q' u ⊆ Ioo q 1 := (ordConnected_Ioo.uIcc_subset hq' h2)
  have hiv := intermediate_value_uIcc (hc.mono hsub)
  have hin : γ q q' ∈ Ioo (-(π / 2)) (3 * π / 2) := by
    constructor
    · by_contra hn
      obtain ⟨v, hv, e⟩ := hiv (mem_uIcc.2 (Or.inl ⟨not_lt.1 hn, h1.1.le⟩))
      exact (gap v (hsub hv)).1 e
    · by_contra hn
      obtain ⟨v, hv, e⟩ := hiv (mem_uIcc.2 (Or.inr ⟨h1.2.le, not_lt.1 hn⟩))
      exact (gap v (hsub hv)).2 e
  obtain ⟨j, h3, h4⟩ := hw q' hq'
  unfold fullTurn at h3 h4
  have a1 : (j : ℝ) < 1 := by by_contra hc; nlinarith [not_lt.1 hc, hin.2]
  have a2 : (-1 : ℝ) < j := by by_contra hc; nlinarith [not_lt.1 hc, hin.1]
  have a1' : j < 1 := by exact_mod_cast a1
  have a2' : -1 < j := by exact_mod_cast a2
  have h5 : j = 0 := by omega
  rw [h5] at h3 h4
  constructor
  · simpa using h3
  · simpa using h4

end IGBlueprint.Lib.N72_7Fin
