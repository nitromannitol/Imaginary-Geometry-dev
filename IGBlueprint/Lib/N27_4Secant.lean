import IGBlueprint.GateLines
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N4_2Core

/-!
# Node 27.4, part 2: `boundaryPassage` lifted secants and unified straightened branch law

* `continuousOn_arg_upperHalf`: `Complex.arg` is continuous on `{z : ℂ | 0 ≤ z.im ∧ z ≠ 0}`
  via `Complex.arg z = Real.arccos (z.re / ‖z‖)`.
* `existsUnique_boundarySecants`: for any continuous injective `v : ℝ → ℂ` on `Ico 0 1` with
  `(v 0).im = 0` and `0 ≤ (v t).im` on `Ioo 0 1`, there is a unique `a : ℝ → ℝ → ℝ` with
  `liftedSecants (Ico 0 1) v a` and `∀ t ∈ Ioo 0 1, a 0 t = (v t - v 0).arg`.
* `boundaryPassage_spec`, `boundaryPassage_localArc`: exact specification and `localArc` of
  `boundaryPassage k θ c` for any curve injective on `Ico 0 1` lying in `closure half` from `ℝ`.
* `straightened_signed`: given a global orientation-preserving homeomorphism `G : ℂ ≃ₜ ℂ`
  with `PairLift univ G G_L` straightening `a` onto `i ℝ₊` (fixing `0`) and keeping `b` in
  the closed `e`-quadrant with monotonic contact order, the rotated flattening
  `F = -I * (G - G (a.pos s))` gives BOTH `a.onSide b s t e` AND `a.signed b k s t e (b.offset - a.offset)`
  with `m = 0, n = 0` at every contact (isolated or accumulation) for both `e = .right` and `e = .left`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Continuity of `Complex.arg` on the closed upper half-plane minus `0` -/

theorem arg_eq_arccos_of_im_nonneg {z : ℂ} (him : 0 ≤ z.im) (hne : z ≠ 0) :
    Complex.arg z = Real.arccos (z.re / ‖z‖) := by
  have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him
  have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  rw [← Complex.cos_arg hne, Real.arccos_cos hnn hle]

theorem continuousOn_arg_upperHalf :
    ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  have hcont : ContinuousOn (fun z : ℂ => Real.arccos (z.re / ‖z‖)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
    Real.continuous_arccos.comp_continuousOn
      (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn
        fun z hz => norm_ne_zero_iff.2 hz.2)
  exact hcont.congr fun z hz => arg_eq_arccos_of_im_nonneg hz.1 hz.2

/-! ### Existence and uniqueness of principal-from-root lifted secants on `Ico 0 1` -/

theorem secantDomain_Ico_convex : Convex ℝ (secantDomain (Ico (0 : ℝ) 1)) := by
  intro p hp q hq a b ha hb hab
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change 0 ≤ a * p.1 + b * q.1; nlinarith [hp.1.1, hq.1.1]
  · change a * p.1 + b * q.1 < 1
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hq.1.2
    · have : a * 1 + b * 1 = 1 := by linarith
      nlinarith [mul_lt_mul_of_pos_left hp.1.2 ha', mul_le_mul_of_nonneg_left hq.1.2.le hb]
  · change 0 ≤ a * p.2 + b * q.2; nlinarith [hp.2.1.1, hq.2.1.1]
  · change a * p.2 + b * q.2 < 1
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hq.2.1.2
    · have : a * 1 + b * 1 = 1 := by linarith
      nlinarith [mul_lt_mul_of_pos_left hp.2.1.2 ha', mul_le_mul_of_nonneg_left hq.2.1.2.le hb]
  · change a * p.1 + b * q.1 < a * p.2 + b * q.2
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hq.2.2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2.2 ha')
        (mul_le_mul_of_nonneg_left hq.2.2.le hb)

private def liftHomotopyCircle {D : Type*} [TopologicalSpace D]
    (H : C(unitInterval × D, Circle)) (A : C(D, ℝ))
    (hH0 : ∀ p : D, H (0, p) = Circle.exp (A p)) :
    C(unitInterval × D, ℝ) :=
  Circle.isCoveringMap_exp.liftHomotopy H A hH0

private theorem liftHomotopyCircle_lifts {D : Type*} [TopologicalSpace D]
    (H : C(unitInterval × D, Circle)) (A : C(D, ℝ))
    (hH0 : ∀ p : D, H (0, p) = Circle.exp (A p)) (t : unitInterval) (p : D) :
    Circle.exp (liftHomotopyCircle H A hH0 (t, p)) = H (t, p) :=
  congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H A hH0) (t, p)

private theorem liftHomotopyCircle_zero {D : Type*} [TopologicalSpace D]
    (H : C(unitInterval × D, Circle)) (A : C(D, ℝ))
    (hH0 : ∀ p : D, H (0, p) = Circle.exp (A p)) (p : D) :
    liftHomotopyCircle H A hH0 (0, p) = A p :=
  Circle.isCoveringMap_exp.liftHomotopy_zero H A hH0 p

theorem exists_boundarySecants {v : ℝ → ℂ} (hcont : ContinuousOn v (Ico 0 1))
    (hinj : InjOn v (Ico 0 1)) (h0 : (v 0).im = 0) (him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (v t).im) :
    ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) v a ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t - v 0).arg := by
  let D := secantDomain (Ico (0 : ℝ) 1)
  have hmem_hom : ∀ (t : unitInterval) (p : D),
      (t.val * p.val.1) ∈ Ico (0 : ℝ) 1 ∧ t.val * p.val.1 < p.val.2 := fun t p => by
    have hp := p.property
    refine ⟨⟨mul_nonneg t.property.1 hp.1.1, ?_⟩, ?_⟩
    · calc t.val * p.val.1 ≤ 1 * p.val.1 := mul_le_mul_of_nonneg_right t.property.2 hp.1.1
        _ < 1 := by linarith [hp.1.2]
    · calc t.val * p.val.1 ≤ 1 * p.val.1 := mul_le_mul_of_nonneg_right t.property.2 hp.1.1
        _ < p.val.2 := by linarith [hp.2.2]
  let Q : unitInterval × D → ℂ := fun x => v x.2.val.2 - v (x.1.val * x.2.val.1)
  have hQne : ∀ x : unitInterval × D, Q x ≠ 0 := fun x => by
    have hm := hmem_hom x.1 x.2
    exact sub_ne_zero.2 (hinj.ne x.2.property.2.1 hm.1 hm.2.ne')
  have hQc : Continuous Q := by
    have h1 : Continuous (fun x : unitInterval × D => v x.2.val.2) :=
      hcont.comp_continuous (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
        fun x => x.2.property.2.1
    have h2 : Continuous (fun x : unitInterval × D => v (x.1.val * x.2.val.1)) :=
      hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
        fun x => (hmem_hom x.1 x.2).1
    exact h1.sub h2
  have huc : Continuous (fun x : unitInterval × D => N4_2.unit (Q x)) := by
    refine continuous_induced_rng.2 ?_
    exact (hQc.div (Complex.continuous_ofReal.comp hQc.norm) fun x => by
      change (‖Q x‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.2 (hQne x)).congr fun x => (N4_2.coe_unit (hQne x)).symm
  let H : C(unitInterval × D, Circle) := ⟨_, huc⟩
  have hAc : Continuous (fun p : D => (v p.val.2 - v 0).arg) := by
    have hsub : Continuous (fun p : D => v p.val.2 - v 0) :=
      (hcont.comp_continuous (continuous_snd.comp continuous_subtype_val)
        fun p => p.property.2.1).sub continuous_const
    refine continuousOn_arg_upperHalf.comp_continuous hsub fun p => ?_
    have hp2 : p.val.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt p.property.1.1 p.property.2.2, p.property.2.1.2⟩
    refine ⟨by simp [h0, him p.val.2 hp2], ?_⟩
    exact sub_ne_zero.2 (hinj.ne p.property.2.1 ⟨le_rfl, zero_lt_one⟩ hp2.1.ne')
  let A : C(D, ℝ) := ⟨_, hAc⟩
  have hH0 : ∀ p : D, H (0, p) = Circle.exp (A p) := fun p => by
    apply Subtype.ext
    change (N4_2.unit (v p.val.2 - v ((0 : ℝ) * p.val.1)) : ℂ) = (Circle.exp (v p.val.2 - v 0).arg : ℂ)
    have hne : v p.val.2 - v 0 ≠ 0 := by
      have hp2 : p.val.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt p.property.1.1 p.property.2.2, p.property.2.1.2⟩
      exact sub_ne_zero.2 (hinj.ne p.property.2.1 ⟨le_rfl, zero_lt_one⟩ hp2.1.ne')
    rw [zero_mul, Circle.coe_exp, N4_2.coe_unit hne]
    have hn : (‖v p.val.2 - v 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
    exact (div_eq_iff hn).2 (by simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I (v p.val.2 - v 0)).symm)
  let R := liftHomotopyCircle H A hH0
  have hRlifts : ∀ t p, Circle.exp (R (t, p)) = H (t, p) := liftHomotopyCircle_lifts H A hH0
  have hR0 : ∀ p, R (0, p) = A p := liftHomotopyCircle_zero H A hH0
  let a : ℝ → ℝ → ℝ := fun s t => if h : (s, t) ∈ D then R (1, ⟨(s, t), h⟩) else 0
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · change ContinuousOn (Function.uncurry a) D
    rw [continuousOn_iff_continuous_domRestrict]
    have hR1 : Continuous (fun p : D => R ((1 : unitInterval), p)) :=
      R.continuous.comp (continuous_const.prodMk continuous_id)
    exact hR1.congr fun p => by
      change R ((1 : unitInterval), p) = if h : (p.val.1, p.val.2) ∈ D then R ((1 : unitInterval), ⟨(p.val.1, p.val.2), h⟩) else 0
      rw [dif_pos p.property]
  · intro p hp
    have h1 := hRlifts 1 ⟨p, hp⟩
    have ha_eq : a p.1 p.2 = R (1, ⟨p, hp⟩) := dif_pos hp
    rw [ha_eq]
    have hQ1 : Q (1, ⟨p, hp⟩) = v p.2 - v p.1 := by simp [Q]
    exact N27_2.arg_of_exp_unit (hQ1 ▸ hQne (1, ⟨p, hp⟩)) (by simpa [H, hQ1] using h1)
  · intro t ht
    have h0t : (0, t) ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, ⟨ht.1.le, ht.2⟩, ht.1⟩
    have ha0 : a 0 t = R (1, ⟨(0, t), h0t⟩) := dif_pos h0t
    rw [ha0]
    have hconst : ∀ s : unitInterval, Circle.exp (R (s, ⟨(0, t), h0t⟩)) = Circle.exp (A ⟨(0, t), h0t⟩) := fun s => by
      rw [hRlifts s ⟨(0, t), h0t⟩]
      have hH_eq : H (s, ⟨(0, t), h0t⟩) = H (0, ⟨(0, t), h0t⟩) := by simp [H, Q]
      rw [hH_eq, hH0]
    let g_s : ℝ → ℝ := fun s =>
      if hs : s ∈ unitInterval then R (⟨s, hs⟩, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ else 0
    have hg_cont : ContinuousOn g_s (Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc1 : Continuous (fun s : unitInterval => R (s, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩) :=
        (R.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
      refine hc1.congr fun s => ?_
      change R (s, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ =
        if hs : s.val ∈ unitInterval then R (⟨s.val, hs⟩, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ else 0
      rw [dif_pos s.property]
    have hg_int : ∀ s ∈ Icc (0 : ℝ) 1, ∃ j : ℤ, g_s s = j * fullTurn := fun s hs => by
      have h := hconst ⟨s, hs⟩
      have hexp : Complex.exp (((R (⟨s, hs⟩, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ : ℝ) : ℂ) * Complex.I) = 1 := by
        have hcoe : (Circle.exp (R (⟨s, hs⟩, ⟨(0, t), h0t⟩)) : ℂ) = (Circle.exp (A ⟨(0, t), h0t⟩) : ℂ) :=
          congrArg Subtype.val h
        rw [Circle.coe_exp, Circle.coe_exp] at hcoe
        have hdiv : Complex.exp ((R (⟨s, hs⟩, ⟨(0, t), h0t⟩) : ℂ) * Complex.I) /
            Complex.exp ((A ⟨(0, t), h0t⟩ : ℂ) * Complex.I) = 1 :=
          (div_eq_one_iff_eq (Complex.exp_ne_zero _)).2 hcoe
        rw [← Complex.exp_sub] at hdiv
        simpa [sub_mul] using hdiv
      rw [Complex.exp_eq_one_iff] at hexp
      obtain ⟨j, hj⟩ := hexp
      refine ⟨j, ?_⟩
      simp only [g_s, dif_pos hs]
      have hreal := congrArg Complex.im hj
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add] at hreal
      have hr : R (⟨s, hs⟩, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ = (j : ℝ) * (2 * Real.pi) := by
        simpa [mul_assoc] using hreal
      exact hr
    have heq := N29_1.connected_turn_constant isPreconnected_Icc hg_cont hg_int
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have h1 : g_s 1 = R (1, ⟨(0, t), h0t⟩) - A ⟨(0, t), h0t⟩ := by simp [g_s, unitInterval.one_mem]
    have h0' : g_s 0 = 0 := by simp [g_s, unitInterval.zero_mem, hR0]
    rw [h1, h0'] at heq
    exact sub_eq_zero.1 heq

theorem boundarySecants_unique {v : ℝ → ℂ} {a₁ a₂ : ℝ → ℝ → ℝ}
    (h1 : liftedSecants (Ico 0 1) v a₁ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a₁ 0 t = (v t - v 0).arg)
    (h2 : liftedSecants (Ico 0 1) v a₂ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a₂ 0 t = (v t - v 0).arg) :
    ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a₁ p.1 p.2 = a₂ p.1 p.2 := by
  intro p hp
  let D := secantDomain (Ico (0 : ℝ) 1)
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ => a₁ q.1 q.2 - a₂ q.1 q.2) D :=
    h1.1.1.sub h2.1.1
  have hdiff_int : ∀ q ∈ D, ∃ j : ℤ, a₁ q.1 q.2 - a₂ q.1 q.2 = j * fullTurn := by
    intro q hq
    have ha1 := h1.1.2 q hq
    have ha2 := h2.1.2 q hq
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT ha1
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT ha2
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = a₁ q.1 q.2 - (v q.2 - v q.1).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = a₂ q.1 q.2 - (v q.2 - v q.1).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    linarith
  have h0p : (0, p.2) ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, hp.2.1, lt_of_le_of_lt hp.1.1 hp.2.2⟩
  have heq := N29_1.connected_turn_constant secantDomain_Ico_convex.isPreconnected
    hdiff_cont hdiff_int hp h0p
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  rw [h1.2 p.2 hp2, h2.2 p.2 hp2, sub_self] at heq
  exact sub_eq_zero.1 heq

/-- Specification of `boundaryPassage k θ c` whenever `c` is injective on `Ico 0 1`,
starts on `ℝ`, and stays in `closure half` (finite) on `Ico 0 1`. -/
theorem boundaryPassage_spec {k θ : ℝ} {c : Curve}
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (hinj : InjOn c.run (Ico 0 1))
    (h0 : (value (c.run 0)).im = 0)
    (him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im) :
    let a := boundaryPassage k θ c
    liftedSecants (Ico 0 1) a.pos a.arg ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, a.arg 0 t = (a.pos t - a.pos 0).arg) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, a.localArc s) := by
  let a := boundaryPassage k θ c
  have hcont : ContinuousOn a.pos (Ico 0 1) := by
    intro t ht
    have hcv : ContinuousAt value (c.run t) := by
      rw [← N74_1Full.pt_value (hfin t ht)]
      exact SphereRiemann.continuousAt_value _
    exact hcv.comp_continuousWithinAt ((N17_2Window.continuous_run c).continuousOn.continuousWithinAt ht)
  have hinj_v : InjOn a.pos (Ico 0 1) := by
    intro s hs t ht he
    have he' : c.run s = c.run t :=
      (N74_1Full.pt_value (hfin s hs)).symm.trans ((congrArg pt he).trans (N74_1Full.pt_value (hfin t ht)))
    exact hinj hs ht he'
  have hspec := Classical.epsilon_spec (exists_boundarySecants hcont hinj_v h0 him)
  refine ⟨hspec.1, hspec.2, fun s hs => ?_⟩
  let d := min (s / 2) ((1 - s) / 2)
  have hd : 0 < d := lt_min (half_pos hs.1) (half_pos (sub_pos.2 hs.2))
  have hsub_I : Icc (s - d) (s + d) ⊆ Ioo 0 1 := fun t ht =>
    ⟨by linarith [ht.1, min_le_left (s / 2) ((1 - s) / 2)],
     by linarith [ht.2, min_le_right (s / 2) ((1 - s) / 2)]⟩
  have hsub_Ico : Icc (s - d) (s + d) ⊆ Ico 0 1 := fun t ht => ⟨(hsub_I ht).1.le, (hsub_I ht).2⟩
  have hsec : secantDomain (Icc (s - d) (s + d)) ⊆ secantDomain (Ico 0 1) :=
    fun p hp => ⟨hsub_Ico hp.1, hsub_Ico hp.2.1, hp.2.2⟩
  exact ⟨d, hd, hsub_I, hcont.mono hsub_Ico, hinj_v.mono hsub_Ico,
    hspec.1.1.mono hsec, fun p hp => hspec.1.2 p (hsec hp)⟩

/-! ### Unified straightened branch calculation for both sides `e : Side` -/

/-- Given a positively oriented global homeomorphism `G : ℂ ≃ₜ ℂ` with divided-difference lift
`G_L` fixing `0` and mapping `a` onto the positive imaginary axis (`i * r(u)`) and `b` into the
closed `e`-quadrant with monotonic contact order, rotating by `-I` produces a `Flattening`
witnessing both `a.onSide b s t e` and `a.signed b k s t e (b.offset - a.offset)` with
branch integers `m = 0, n = 0` at EVERY contact `(s, t)` (isolated or accumulation). -/
theorem straightened_onSide_and_signed {k : ℝ} {e : Side} {a b : Passage} {s t : ℝ}
    (haI : a.I = Ioo 0 1) (hbI : b.I = Ioo 0 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpaired : a.pairedAt b s t)
    (ha_cont : ContinuousOn a.pos (Ico 0 1)) (hb_cont : ContinuousOn b.pos (Ico 0 1))
    (ha_inj : InjOn a.pos (Ico 0 1)) (hb_inj : InjOn b.pos (Ico 0 1))
    (ha_sec : liftedSecants (Ico 0 1) a.pos a.arg ∧ ∀ u ∈ Ioo (0 : ℝ) 1, a.arg 0 u = (a.pos u - a.pos 0).arg)
    (hb_sec : liftedSecants (Ico 0 1) b.pos b.arg ∧ ∀ u ∈ Ioo (0 : ℝ) 1, b.arg 0 u = (b.pos u - b.pos 0).arg)
    (ha0 : a.pos 0 = 0) (hb0 : b.pos 0 = 0)
    (G : ℂ ≃ₜ ℂ) (G_L : ℂ → ℂ → ℝ)
    (hGL : PairLift univ G G_L) (hG0 : G 0 = 0)
    (hG_norm : ∀ z : ℂ, 0 < z.im → G_L 0 z = (G z).arg - z.arg)
    (hGa_re : ∀ u ∈ Ico (0 : ℝ) 1, (G (a.pos u)).re = 0)
    (hGa_im_mono : StrictMonoOn (fun u => (G (a.pos u)).im) (Ico 0 1))
    (hGb_quad : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ e.sign * (G (b.pos u)).re ∧ 0 ≤ (G (b.pos u)).im)
    (hGb_axis_lt : ∀ u ∈ Ico (0 : ℝ) 1, u < t → (G (b.pos u)).re = 0 →
      (G (b.pos u)).im < (G (b.pos t)).im)
    (hfrom : ∃ᶠ u in 𝓝[<] t, 0 < e.sign * (G (b.pos u)).re)
    (ha_H : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (a.pos u).im)
    (hb_H : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (b.pos u).im) :
    a.onSide b s t e ∧ a.signed b k s t e (b.offset - a.offset) := by
  -- Define `F : Flattening` by `F.F z = -I * (G z - G (a.pos s))` and `F.L z w = G_L z w - π / 2`.
  let rot : ℂ ≃ₜ ℂ :=
    { toFun := fun w => -Complex.I * (w - G (a.pos s))
      invFun := fun w => Complex.I * w + G (a.pos s)
      left_inv := fun w => by ring_nf; simp [Complex.I_sq]
      right_inv := fun w => by ring_nf; simp [Complex.I_sq]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let F : Flattening := ⟨G.trans rot, fun z w => G_L z w - Real.pi / 2⟩
  have hF_apply : ∀ z, F.F z = -Complex.I * (G z - G (a.pos s)) := fun _ => rfl
  have hF_re : ∀ z, (F.F z).re = (G z).im - (G (a.pos s)).im := fun z => by
    simp [hF_apply]
  have hF_im : ∀ z, (F.F z).im = -((G z).re - (G (a.pos s)).re) := fun z => by
    simp [hF_apply]
  have hFL : PairLift univ F.F F.L := by
    refine ⟨hGL.1.sub continuousOn_const, fun z _ w _ hzw => ?_⟩
    have h1 := hGL.2 z (mem_univ _) w (mem_univ _) hzw
    refine ⟨?_, by simp [F, h1.2]⟩
    have hq : (F.F w - F.F z) / (w - z) = (-Complex.I) * ((G w - G z) / (w - z)) := by
      simp only [hF_apply]; ring
    rw [hq]
    have hnegI : ArgOf (-(Real.pi / 2)) (-Complex.I) := by
      refine ⟨neg_ne_zero.2 Complex.I_ne_zero, ?_⟩
      rw [cis, norm_neg, Complex.norm_I, Complex.ofReal_one, one_mul,
        show (-(Real.pi / 2) : ℝ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hprod := N29_1.argOf_product h1.1 hnegI
    simpa [F, sub_eq_add_neg, mul_comm] using hprod
  have hF_straight : F.straight a s := by
    refine ⟨hFL, by simp [hF_apply], Ioo 0 1, isOpen_Ioo.mem_nhds hs, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [hF_re]
      exact sub_lt_sub_right (hGa_im_mono ⟨hu.1.le, hu.2⟩ ⟨hv.1.le, hv.2⟩ huv) _
    · intro u hu
      simp only [hF_im, hGa_re u ⟨hu.1.le, hu.2⟩, hGa_re s ⟨hs.1.le, hs.2⟩, sub_self, neg_zero]
  have hF_height : ∀ u, F.height e b u = e.sign * (G (b.pos u)).re := fun u => by
    unfold Flattening.height
    rw [hF_im, hGa_re s ⟨hs.1.le, hs.2⟩, sub_zero, neg_mul_neg]
  have h_onSide : a.onSide b s t e := by
    refine ⟨hpaired, F, hF_straight, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [hF_height]
    exact (hGb_quad u ⟨hu.1.le, hu.2⟩).1
  have h_fromSide : F.fromSide e b t := by
    refine ⟨?_, ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with u hu
      rw [hF_height]
      exact (hGb_quad u ⟨hu.1.le, hu.2⟩).1
    · exact hfrom.mono fun u hu => by rwa [hF_height]
  -- Branch 1 (`a`, `m = 0`): for all `u ∈ Ioo s 1`, `F.angle a s u = 0`.
  have ha_branch : ∀ᶠ u in 𝓝[>] s, F.angle a s u = fullTurn * (0 : ℤ) := by
    filter_upwards [Ioo_mem_nhdsGT hs.2] with u hu
    simp only [Int.cast_zero, mul_zero]
    -- Along `r ∈ Icc 0 s`, `F.angle a r u` is continuous, takes values in `2π ℤ` (since `F.F (a.pos u) - F.F (a.pos r) > 0`),
    -- and equals `0` at `r = 0`.
    let g_a : ℝ → ℝ := fun r => F.angle a r u
    have hcont_ga : ContinuousOn g_a (Icc 0 s) := by
      have hc1 : ContinuousOn (fun r => a.arg r u) (Icc 0 s) :=
        ha_sec.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun r hr =>
          ⟨⟨hr.1, hr.2.trans_lt hs.2⟩, ⟨hu.1.le.trans_lt' hs.1 |>.le, hu.2⟩, hr.2.trans_lt hu.1⟩
      have hc2 : ContinuousOn (fun r => F.L (a.pos r) (a.pos u)) (Icc 0 s) :=
        hFL.1.comp ((ha_cont.mono fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩).prodMk continuousOn_const)
          fun r hr => ⟨mem_univ _, mem_univ _,
            ha_inj.ne ⟨hr.1, hr.2.trans_lt hs.2⟩ ⟨(hs.1.trans hu.1).le, hu.2⟩ (hr.2.trans_lt hu.1).ne⟩
      exact hc1.add hc2
    have hint_ga : ∀ r ∈ Icc 0 s, ∃ j : ℤ, g_a r = j * fullTurn := by
      intro r hr
      have hru : r < u := hr.2.trans_lt hu.1
      have hrm : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hs.2⟩
      have hum : u ∈ Ico (0 : ℝ) 1 := ⟨(hs.1.trans hu.1).le, hu.2⟩
      have harg1 := ha_sec.1.2 (r, u) ⟨hrm, hum, hru⟩
      have harg2 := (hFL.2 (a.pos r) (mem_univ _) (a.pos u) (mem_univ _)
        (ha_inj.ne hrm hum hru.ne)).1
      have hprod := N29_1.argOf_product harg1 harg2
      have hdiff_eq : (a.pos u - a.pos r) * ((F.F (a.pos u) - F.F (a.pos r)) / (a.pos u - a.pos r)) =
          F.F (a.pos u) - F.F (a.pos r) :=
        mul_div_cancel₀ _ (sub_ne_zero.2 (ha_inj.ne hum hrm hru.ne'))
      rw [hdiff_eq] at hprod
      have hpos_re : 0 < (F.F (a.pos u) - F.F (a.pos r)).re := by
        simp only [Complex.sub_re, hF_re]
        linarith [hGa_im_mono hrm hum hru]
      have hzero_im : (F.F (a.pos u) - F.F (a.pos r)).im = 0 := by
        simp only [Complex.sub_im, hF_im, hGa_re u hum, hGa_re r hrm, sub_self]
      have harg0 : (F.F (a.pos u) - F.F (a.pos r)).arg = 0 := by
        have heq : F.F (a.pos u) - F.F (a.pos r) = ((F.F (a.pos u) - F.F (a.pos r)).re : ℂ) :=
          Complex.ext rfl (by simp [hzero_im])
        rw [heq]
        exact Complex.arg_ofReal_of_nonneg hpos_re.le
      obtain ⟨j, hj⟩ := N4_5X.argOf_sub_mem_TT hprod
      refine ⟨j, ?_⟩
      rw [harg0, sub_zero] at hj
      simpa [g_a, Flattening.angle, fullTurn, zsmul_eq_mul] using hj.symm
    have h0_val : g_a 0 = 0 := by
      have hum : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
      have hGpos : 0 < (G (a.pos u)).im := by
        have h0im : (G (a.pos 0)).im = 0 := by rw [ha0, hG0]; simp
        rw [← h0im]
        exact hGa_im_mono ⟨le_rfl, zero_lt_one⟩ ⟨hum.1.le, hum.2⟩ hum.1
      have hGarg : (G (a.pos u)).arg = Real.pi / 2 := by
        have heq : G (a.pos u) = ((G (a.pos u)).im : ℂ) * Complex.I :=
          Complex.ext (by simp [hGa_re u ⟨hum.1.le, hum.2⟩]) (by simp)
        rw [heq, Complex.arg_real_mul _ hGpos, Complex.arg_I]
      change a.arg 0 u + (G_L (a.pos 0) (a.pos u) - Real.pi / 2) = 0
      rw [ha_sec.2 u hum, ha0, sub_zero, hG_norm (a.pos u) (ha_H u hum), hGarg]
      ring
    have heq := N29_1.connected_turn_constant isPreconnected_Icc hcont_ga hint_ga
      ⟨hs.1.le, le_rfl⟩ ⟨le_rfl, hs.1.le⟩
    exact heq.trans h0_val
  -- Branch 2 (`b`, `n = 0`): for all `u ∈ Ico 0 t`, `F.angle b u t = Flattening.halfArg e (-F.F (b.pos u))`.
  have hb_branch : ∀ᶠ u in 𝓝[<] t, F.angle b u t = Flattening.halfArg e (-F.F (b.pos u)) + fullTurn * (0 : ℤ) := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    simp only [Int.cast_zero, mul_zero, add_zero]
    -- For every `r ∈ Icc 0 u`, `-F.F (b.pos r) ∈ Complex.slitPlane`, so `halfArg e (-F.F (b.pos r)) = (-F.F (b.pos r)).arg`.
    have hslit : ∀ r ∈ Icc 0 u, -F.F (b.pos r) ∈ Complex.slitPlane := fun r hr => by
      have hrm : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩
      have hrt : r < t := hr.2.trans_lt hu.2
      rw [Complex.mem_slitPlane_iff]
      by_cases hre0 : (G (b.pos r)).re = 0
      · left
        rw [Complex.neg_re, hF_re, show a.pos s = b.pos t from hpaired.2.2]
        have hlt := hGb_axis_lt r hrm hrt hre0
        linarith
      · right
        rw [Complex.neg_im, hF_im, hGa_re s ⟨hs.1.le, hs.2⟩, sub_zero, neg_neg]
        exact hre0
    have hhalf_eq : ∀ r ∈ Icc 0 u, Flattening.halfArg e (-F.F (b.pos r)) = (-F.F (b.pos r)).arg := fun r hr => by
      cases e with
      | right => rfl
      | left =>
        change -((star (-F.F (b.pos r))).arg) = (-F.F (b.pos r)).arg
        have hnot_neg : ¬(((-F.F (b.pos r)).re < 0) ∧ ((-F.F (b.pos r)).im = 0)) := by
          rintro ⟨h1, h2⟩
          rcases Complex.mem_slitPlane_iff.1 (hslit r hr) with h | h
          · linarith
          · exact h h2
        have hpi : (-F.F (b.pos r)).arg ≠ Real.pi := fun hp =>
          hnot_neg (Complex.arg_eq_pi_iff.1 hp)
        have hconj : ((starRingEnd ℂ) (-F.F (b.pos r))).arg = -(-F.F (b.pos r)).arg := by
          rw [Complex.arg_conj, if_neg hpi]
        change -((starRingEnd ℂ) (-F.F (b.pos r))).arg = (-F.F (b.pos r)).arg
        rw [hconj, neg_neg]
    let g_b : ℝ → ℝ := fun r => F.angle b r t - (-F.F (b.pos r)).arg
    have hcont_gb : ContinuousOn g_b (Icc 0 u) := by
      have hc1 : ContinuousOn (fun r => b.arg r t) (Icc 0 u) :=
        hb_sec.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun r hr =>
          ⟨⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hr.2.trans_lt hu.2⟩
      have hc2 : ContinuousOn (fun r => F.L (b.pos r) (b.pos t)) (Icc 0 u) :=
        hFL.1.comp ((hb_cont.mono fun r hr => ⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩).prodMk continuousOn_const)
          fun r hr => ⟨mem_univ _, mem_univ _,
            hb_inj.ne ⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩ ⟨ht.1.le, ht.2⟩ (hr.2.trans_lt hu.2).ne⟩
      have hc3 : ContinuousOn (fun r => (-F.F (b.pos r)).arg) (Icc 0 u) :=
        Complex.continuousOn_arg.comp
          (F.F.continuous.neg.comp_continuousOn (hb_cont.mono fun r hr => ⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩))
          hslit
      exact (hc1.add hc2).sub hc3
    have hint_gb : ∀ r ∈ Icc 0 u, ∃ j : ℤ, g_b r = j * fullTurn := by
      intro r hr
      have hrm : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, (hr.2.trans_lt hu.2).trans ht.2⟩
      have htm : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hrt : r < t := hr.2.trans_lt hu.2
      have harg1 := hb_sec.1.2 (r, t) ⟨hrm, htm, hrt⟩
      have harg2 := (hFL.2 (b.pos r) (mem_univ _) (b.pos t) (mem_univ _)
        (hb_inj.ne hrm htm hrt.ne)).1
      have hprod := N29_1.argOf_product harg1 harg2
      have hdiff_eq : (b.pos t - b.pos r) * ((F.F (b.pos t) - F.F (b.pos r)) / (b.pos t - b.pos r)) =
          -F.F (b.pos r) := by
        rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hb_inj.ne htm hrm hrt.ne')),
          show b.pos t = a.pos s from hpaired.2.2.symm, hF_straight.2.1, zero_sub]
      rw [hdiff_eq] at hprod
      obtain ⟨j, hj⟩ := N4_5X.argOf_sub_mem_TT hprod
      exact ⟨j, by simpa [g_b, Flattening.angle, fullTurn, zsmul_eq_mul] using hj.symm⟩
    have h0_val : g_b 0 = 0 := by
      have hGpos : 0 < (G (b.pos t)).im := by
        rw [← hpaired.2.2]
        have h0im : (G (a.pos 0)).im = 0 := by rw [ha0, hG0]; simp
        rw [← h0im]
        exact hGa_im_mono ⟨le_rfl, zero_lt_one⟩ ⟨hs.1.le, hs.2⟩ hs.1
      have hGre0 : (G (b.pos t)).re = 0 := by
        rw [← hpaired.2.2]; exact hGa_re s ⟨hs.1.le, hs.2⟩
      have hGarg : (G (b.pos t)).arg = Real.pi / 2 := by
        have heq : G (b.pos t) = ((G (b.pos t)).im : ℂ) * Complex.I :=
          Complex.ext (by simp [hGre0]) (by simp)
        rw [heq, Complex.arg_real_mul _ hGpos, Complex.arg_I]
      have hF0_arg : (-F.F (b.pos 0)).arg = 0 := by
        have heq : -F.F (b.pos 0) = ((G (b.pos t)).im : ℂ) := by
          apply Complex.ext
          · rw [Complex.neg_re, hF_re, hb0, hG0, Complex.zero_im, zero_sub, neg_neg,
              show a.pos s = b.pos t from hpaired.2.2, Complex.ofReal_re]
          · rw [Complex.neg_im, hF_im, hb0, hG0, Complex.zero_re, zero_sub, neg_neg,
              hGa_re s ⟨hs.1.le, hs.2⟩, Complex.ofReal_im]
            ring
        rw [heq]
        exact Complex.arg_ofReal_of_nonneg hGpos.le
      change b.arg 0 t + (G_L (b.pos 0) (b.pos t) - Real.pi / 2) - (-F.F (b.pos 0)).arg = 0
      rw [hb_sec.2 t ht, hb0, sub_zero, hG_norm (b.pos t) (hb_H t ht), hGarg]
      rw [show (-F.F 0).arg = 0 by simpa [hb0] using hF0_arg]
      ring
    have heq := N29_1.connected_turn_constant isPreconnected_Icc hcont_gb hint_gb
      ⟨hu.1.le, le_rfl⟩ ⟨le_rfl, hu.1.le⟩
    rw [hhalf_eq u ⟨hu.1.le, le_rfl⟩]
    exact sub_eq_zero.1 (heq.trans h0_val)
  refine ⟨h_onSide, hpaired, F, hF_straight, h_fromSide, 0, 0, ⟨ha_branch, hb_branch⟩, ?_⟩
  simp

end IGBlueprint.Lib.N27_4
