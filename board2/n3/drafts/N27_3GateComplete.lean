import IGBlueprint.Lib.N27_3CrossSide
import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Sec7.InteractionMerge

/-!
# Node 27.3 — Unified All-Regime `GatePair` First-Contact Rule (`N27_3GateComplete`)

Strict standard-only helper module (zero `sorry`s, takes the frozen `n27_4` proposition
explicitly as `N27_4Hyp`) assembling ALL active `GatePair` angle regimes (`Δ > -πχ`)
for BOTH untruncated flow lines and arbitrarily truncated `Curve.part 0 τ` passages
(so `ζ < ⊤` never breaks `boundaryPassage`'s `Classical.epsilon` secant lift!):

1. `exists_liftedSecants_Ico_of_injOn_Hbar`: via `Circle.isCoveringMap_exp.liftHomotopy`
   on the convex triangle `secantDomain (Ico 0 1)` and `Real.arccos` continuity of `Complex.arg`
   on `Hbar \ {0}`, every continuous injective `v` on `Ico 0 1` starting on `ℝ` and staying
   in `Hbar` admits `a` with `liftedSecants (Ico 0 1) v a ∧ ∀ t ∈ Ioo 0 1, a 0 t = (v t - v 0).arg`.
2. `strongCross_to_no_subarc_general`: general-`ζ₁` version of `strongCross_to_no_subarc`
   using the exact canonical clock `capClock` / `capOfRun` (no `ζ₁ = ⊤` needed).
3. `ae_gatePair_merge_part_rule` (Regime 2, `Δ = 0`), `ae_gatePair_cross_part_rule`
   (Regime 3, `-πχ < Δ < 0`), `ae_gatePair_no_firstAt_part_of_large_gap` (Regime 0,
   `Δ ≥ 2λ - πχ`), `ae_gatePair_ordered_part_rule` (Regime 1, `0 < Δ < 2λ - πχ` via `h27_4`).
4. `ae_gatePair_active_part_rule`: unified theorem covering ALL active regimes `-πχ < Δ`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
open InteractingSLE

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Existence of `boundaryPassage` secant lift on `Ico 0 1` -/

/-- On `{z : ℂ | 0 ≤ z.im ∧ z ≠ 0}`, `Complex.arg z = Real.arccos (z.re / ‖z‖)`, hence
`Complex.arg` is continuous on `{z : ℂ | 0 ≤ z.im ∧ z ≠ 0}` (including the negative real axis!). -/
theorem continuousOn_arg_Hbar_ne_zero :
    ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  have heq : EqOn Complex.arg (fun z : ℂ => Real.arccos (z.re / ‖z‖)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => by
    have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz.2
    have hge : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz.1
    have hle : z.arg ≤ π := Complex.arg_le_pi z
    rw [← hcos, Real.arccos_cos hge hle]
  refine (Real.continuous_arccos.comp_continuousOn
    (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn fun z hz =>
      norm_ne_zero_iff.2 hz.2)).congr heq

/-- Any continuous injective `v : ℝ → ℂ` on `Ico 0 1` starting on `ℝ` (`(v 0).im = 0`) and
staying in `Hbar` (`∀ t ∈ Ioo 0 1, 0 ≤ (v t).im`) admits a secant argument lift `a` satisfying
both `liftedSecants (Ico 0 1) v a` and `∀ t ∈ Ioo 0 1, a 0 t = (v t - v 0).arg`. -/
theorem exists_liftedSecants_Ico_of_injOn_Hbar {v : ℝ → ℂ}
    (hv_cont : ContinuousOn v (Ico 0 1))
    (hv_inj : InjOn v (Ico 0 1))
    (hv0_im : (v 0).im = 0)
    (hv_Hbar : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (v t).im) :
    ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) v a ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, a 0 t = (v t - v 0).arg := by
  let D : Set (ℝ × ℝ) := secantDomain (Ico 0 1)
  have hD_conv : Convex ℝ D := fun p hp q hq a b ha hb hab =>
    ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
     ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
     by
       rcases ha.eq_or_lt with rfl | ha'
       · have hb1 : b = 1 := by linarith
         subst hb1; simpa using hq.2.2
       · rcases hb.eq_or_lt with rfl | hb'
         · have ha1 : a = 1 := by linarith
           subst ha1; simpa using hp.2.2
         · nlinarith [hp.2.2, hq.2.2]⟩
  let p₀ : ℝ × ℝ := (0, 1 / 2)
  have hp₀ : p₀ ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  let P : unitInterval × D → ℝ × ℝ := fun x =>
    ((1 - (x.1 : ℝ)) * p₀.1 + (x.1 : ℝ) * x.2.1.1, (1 - (x.1 : ℝ)) * p₀.2 + (x.1 : ℝ) * x.2.1.2)
  have hP_mem : ∀ x : unitInterval × D, P x ∈ D := fun x =>
    hD_conv hp₀ x.2.2 (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel 1 (x.1 : ℝ))
  have hP_cont : Continuous P := by
    unfold P; fun_prop
  let q : unitInterval × D → ℂ := fun x => v (P x).2 - v (P x).1
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun x : unitInterval × D => v (P x).2) :=
      hv_cont.comp_continuous (continuous_snd.comp hP_cont) fun x => (hP_mem x).2.1
    have h2 : Continuous (fun x : unitInterval × D => v (P x).1) :=
      hv_cont.comp_continuous (continuous_fst.comp hP_cont) fun x => (hP_mem x).1
    exact h1.sub h2
  have hq_ne : ∀ x : unitInterval × D, q x ≠ 0 := fun x =>
    sub_ne_zero.2 (hv_inj.ne (hP_mem x).2.1 (hP_mem x).1 (hP_mem x).2.2.ne')
  have hu_cont : Continuous (fun x : unitInterval × D => N4_2.unit (q x)) := by
    refine continuous_induced_rng.2 ?_
    exact (hq_cont.div (Complex.continuous_ofReal.comp hq_cont.norm) fun x => by
      change (‖q x‖ : ℂ) ≠ 0; exact_mod_cast norm_ne_zero_iff.2 (hq_ne x)).congr
      fun x => (N4_2.coe_unit (hq_ne x)).symm
  let H : C(unitInterval × D, Circle) := ⟨_, hu_cont⟩
  let θ₀ : ℝ := (v (1 / 2) - v 0).arg
  let A : C(D, ℝ) := ContinuousMap.const D θ₀
  have hH0 : ∀ p : D, H (0, p) = Circle.exp (A p) := fun p => by
    have hq0 : q (0, p) = v (1 / 2) - v 0 := by simp [q, P, p₀]
    change N4_2.unit (q (0, p)) = Circle.exp θ₀
    rw [hq0]
    have hnz : v (1 / 2) - v 0 ≠ 0 := by simpa [hq0] using hq_ne (0, p)
    apply Subtype.ext
    rw [N4_2.coe_unit hnz, Circle.coe_exp]
    have harg := N4_2.argOf_arg hnz
    have hnorm : (‖v (1 / 2) - v 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hnz
    have hmul := harg.2
    rw [eq_div_iff hnorm]
    simpa [θ₀, cis, mul_comm] using hmul.symm
  let R := Circle.isCoveringMap_exp.liftHomotopy H A hH0
  have hR_lifts : ∀ t p, Circle.exp (R (t, p)) = N4_2.unit (q (t, p)) := fun t p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H A hH0) (t, p)
  have hR_zero : ∀ p, R (0, p) = θ₀ := Circle.isCoveringMap_exp.liftHomotopy_zero H A hH0
  let a : ℝ → ℝ → ℝ := fun s t => if h : (s, t) ∈ D then R (1, ⟨(s, t), h⟩) else 0
  have ha_eval : ∀ (p : D), a p.1.1 p.1.2 = R (1, p) := fun p => dif_pos p.2
  have ha_lifted : liftedSecants (Ico 0 1) v a := by
    refine ⟨?_, fun p hp => ?_⟩
    · change ContinuousOn (Function.uncurry a) D
      rw [continuousOn_iff_continuous_domRestrict]
      exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr fun p => (ha_eval p).symm
    · have hq1 : q (1, ⟨p, hp⟩) = v p.2 - v p.1 := by simp [q, P]
      have hnz : v p.2 - v p.1 ≠ 0 := hq1 ▸ hq_ne (1, ⟨p, hp⟩)
      rw [show a p.1 p.2 = R (1, ⟨p, hp⟩) from dif_pos hp]
      exact N27_2.arg_of_exp_unit hnz ((hR_lifts 1 ⟨p, hp⟩).trans (congrArg N4_2.unit hq1))
  refine ⟨a, ha_lifted, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun u => (a 0 u - (v u - v 0).arg) / fullTurn
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have h1 : ContinuousOn (fun u => a 0 u) (Ioo 0 1) :=
      ha_lifted.1.comp (continuousOn_const.prodMk continuousOn_id) fun u hu =>
        ⟨⟨le_rfl, zero_lt_one⟩, ⟨hu.1.le, hu.2⟩, hu.1⟩
    have h2 : ContinuousOn (fun u => (v u - v 0).arg) (Ioo 0 1) :=
      continuousOn_arg_Hbar_ne_zero.comp ((hv_cont.mono Ioo_subset_Ico_self).sub continuousOn_const)
        fun u hu => ⟨by simp [hv0_im, hv_Hbar u hu],
          sub_ne_zero.2 (hv_inj.ne (Ioo_subset_Ico_self hu) ⟨le_rfl, zero_lt_one⟩ hu.1.ne')⟩
    exact (h1.sub h2).div_const fullTurn
  have hg_int : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ k : ℤ, g u = (k : ℝ) := fun u hu => by
    have h1 := ha_lifted.2 (0, u) ⟨⟨le_rfl, zero_lt_one⟩, ⟨hu.1.le, hu.2⟩, hu.1⟩
    have hnz : v u - v 0 ≠ 0 := sub_ne_zero.2 (hv_inj.ne (Ioo_subset_Ico_self hu) ⟨le_rfl, zero_lt_one⟩ hu.1.ne')
    obtain ⟨k, hk⟩ := argOf_sub_argOf h1 (N4_2.argOf_arg hnz)
    exact ⟨k, by dsimp only [g]; rw [hk, mul_div_cancel_right₀ _ fullTurn_pos.ne']⟩
  have hg_half : g (1 / 2) = 0 := by
    have hconst_q : ∀ r : unitInterval, q (r, ⟨p₀, hp₀⟩) = v (1 / 2) - v 0 := fun r => by
      have hP_eq : P (r, ⟨p₀, hp₀⟩) = p₀ := by dsimp only [P, p₀]; ext <;> ring
      simp [q, hP_eq]
    have hlift_eq := N4_2.increment_eq
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := (⟨p₀, hp₀⟩ : D)))))
      continuous_const (fun r => (hR_lifts r ⟨p₀, hp₀⟩).trans (by rw [hconst_q r, ← hconst_q 0]; exact (hH0 ⟨p₀, hp₀⟩)))
    have hR1 : R (1, ⟨p₀, hp₀⟩) = θ₀ := by
      have h0 := hR_zero ⟨p₀, hp₀⟩
      change R (1, ⟨p₀, hp₀⟩) - R (0, ⟨p₀, hp₀⟩) = θ₀ - θ₀ at hlift_eq
      linarith
    have ha_half : a 0 (1 / 2) = θ₀ := (ha_eval ⟨p₀, hp₀⟩).trans hR1
    dsimp only [g, θ₀]; rw [ha_half, sub_self, zero_div]
  have h0 := eq_zero_of_connected_int_valued (isConnected_Ioo zero_lt_one) hg_cont hg_int
    ⟨by norm_num, by norm_num⟩ hg_half ht
  dsimp only [g] at h0
  linarith [(div_eq_zero_iff.1 h0).resolve_right fullTurn_pos.ne']

/-- Corollary: `boundaryPassage k θ c` satisfies the exact `liftedSecants` + `arg 0 t` spec
whenever `v = value ∘ c.run` is continuous & injective on `Ico 0 1`, starts on `ℝ`, and stays in `Hbar`. -/
theorem boundaryPassage_arg_spec {k θ : ℝ} {c : Curve}
    (hv_cont : ContinuousOn (value ∘ c.run) (Ico 0 1))
    (hv_inj : InjOn (value ∘ c.run) (Ico 0 1))
    (hv0_im : (value (c.run 0)).im = 0)
    (hv_Hbar : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im) :
    liftedSecants (Ico 0 1) (boundaryPassage k θ c).pos (boundaryPassage k θ c).arg ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).arg 0 t =
        ((boundaryPassage k θ c).pos t - (boundaryPassage k θ c).pos 0).arg :=
  Classical.epsilon_spec (exists_liftedSecants_Ico_of_injOn_Hbar hv_cont hv_inj hv0_im hv_Hbar)

/-! ## Section 2: General-`ζ₁` `strongCross_to_no_subarc_general` & shared truncated helpers -/

/-- Helper: for any `IsFlowLine`, almost surely `∀ u < ζ, 0 ≤ (η u).im`. -/
theorem ae_flowLine_im_nonneg {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k)
    {b : Steps} {x θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ ω → 0 ≤ (η ω u).im := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  filter_upwards [hgen, hC.1.2.2.2.2] with ω hη _ u hu
  have hmem := hη.2.2.1 u hu
  have : 0 ≤ (η ω u - (x : ℂ)).im := hmem
  simpa using this

/-- General-`ζ₁` version of `strongCross_to_no_subarc` (NO `ζ₁ = ⊤` hypothesis required!):
handles both `ζ₁ = ⊤` and `ζ₁ < ⊤` by using `capOfRun_lt_life` (every `r ∈ Ico 0 1` has
`capOfRun (τ₁ * r) < ζ₁`!) and `hb_inj` (from `localArc t`) to skip the single terminal value
`a.pos 1` (for `r ≥ 1`). -/
theorem strongCross_to_no_subarc_general {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hη₂_H : η₂ (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) (τ₂ * t)) ∈ QuantumZipper.H)
    (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂
      (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) (τ₁ * s))
      (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) (τ₂ * t)))
    (hno_out : ∀ c c' : ℝ≥0,
      capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) (τ₂ * t) ≤ c →
      c < c' → (c' : ℝ≥0∞) ≤ ζ₂ →
      ¬ η₂ '' Ioo c c' ⊆ η₁ '' {u : ℝ≥0 |
        capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) (τ₁ * s) ≤ u ∧ (u : ℝ≥0∞) < ζ₁})
    (hb_loc : (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)).localArc t) :
    ∀ ε > 0, ∀ δ > 0, ∃ q ∈ Ioo t (t + ε),
      (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)).pos q ∉
        (boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)).pos '' Icc (s - δ) (s + δ) := by
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  let a := boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)
  let b := boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)
  let u_s := capOfRun η₁ ζ₁ hL₁ (τ₁ * s)
  let v_t := capOfRun η₂ ζ₂ hL₂ (τ₂ * t)
  intro ε hε δ _
  obtain ⟨db, hdb, _, _, hib, _⟩ := hb_loc
  have hτ₁_pos : 0 < τ₁ := hτ₁.1
  have hτ₂_pos : 0 < τ₂ := hτ₂.1
  have hτs_lt1 : τ₁ * s < 1 := by nlinarith [hs.2, hτ₁.2]
  have hτt_lt1 : τ₂ * t < 1 := by nlinarith [ht.2, hτ₂.2]
  have hτs_pos : 0 < τ₁ * s := mul_pos hτ₁_pos hs.1
  have hτt_pos : 0 < τ₂ * t := mul_pos hτ₂_pos ht.1
  have hsζ : (u_s : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨hτs_pos.le, hτs_lt1⟩
  have htζ : (v_t : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨hτt_pos.le, hτt_lt1⟩
  -- Pick `t' ∈ (t, min (min (t + ε/2) (t + db/2)) ((t + 1)/2))`:
  let t' : ℝ := min (min (t + ε / 2) (t + db / 2)) ((t + 1) / 2)
  have htt' : t < t' := lt_min (lt_min (by linarith) (by linarith)) (by linarith [ht.2])
  have ht'1 : t' < 1 := (min_le_right _ _).trans_lt (by linarith [ht.2])
  have hτt'_lt1 : τ₂ * t' < 1 := by nlinarith [hτ₂.2]
  have hv_lt : v_t < capOfRun η₂ ζ₂ hL₂ (τ₂ * t') :=
    capOfRun_strictMonoOn hL₂ ⟨hτt_pos.le, hτt_lt1⟩ ⟨by positivity, hτt'_lt1⟩ (mul_lt_mul_of_pos_left htt' hτ₂_pos)
  have hv'_lt_ζ₂ : (capOfRun η₂ ζ₂ hL₂ (τ₂ * t') : ℝ≥0∞) < ζ₂ :=
    capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨by positivity, hτt'_lt1⟩
  -- Split `Ioo v_t (capOfRun₂ (τ₂ * t'))` into 2 disjoint open halves so at least one misses the
  -- single forbidden terminal point `a.pos 1` (using `hi₂`)!
  let lo := v_t
  let hi_v := capOfRun η₂ ζ₂ hL₂ (τ₂ * t')
  let mid : ℝ≥0 := (lo + hi_v) / 2
  have hlo_mid : lo < mid := by
    change lo < (lo + hi_v) / 2
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [show (lo : ℝ) < (hi_v : ℝ) from hv_lt]
  have hmid_hi : mid < hi_v := by
    change (lo + hi_v) / 2 < hi_v
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [show (lo : ℝ) < (hi_v : ℝ) from hv_lt]
  obtain ⟨c, c', hlo_c, hcc', hc'_hi, hclean⟩ :
      ∃ c c' : ℝ≥0, lo ≤ c ∧ c < c' ∧ c' ≤ hi_v ∧ ∀ v ∈ Ioo c c', η₂ v ≠ a.pos 1 := by
    by_cases h1 : ∀ v ∈ Ioo lo mid, η₂ v ≠ a.pos 1
    · exact ⟨lo, mid, le_rfl, hlo_mid, hmid_hi.le, h1⟩
    · push_neg at h1
      obtain ⟨v₁, hv₁, hv₁_eq⟩ := h1
      refine ⟨mid, hi_v, hlo_mid.le, hmid_hi, le_rfl, fun v hv he => ?_⟩
      have hv₁_lt : (v₁ : ℝ≥0∞) < ζ₂ :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (hv₁.2.trans hmid_hi)) hv'_lt_ζ₂.le
      have hv_lt' : (v : ℝ≥0∞) < ζ₂ :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv.2) hv'_lt_ζ₂.le
      have heq := hi₂ hv₁_lt.le hv_lt'.le (hv₁_eq.trans he.symm)
      exact (hv₁.2.trans hv.1).ne heq
  have hc'_lt_ζ₂ : (c' : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hc'_hi) hv'_lt_ζ₂
  have hnot_sub := hno_out c c' hlo_c hcc' hc'_lt_ζ₂.le
  rw [Set.not_subset] at hnot_sub
  obtain ⟨w, ⟨v, hv_Ioo, rfl⟩, hw_not⟩ := hnot_sub
  have hv_gt_vt : v_t < v := lt_of_le_of_lt hlo_c hv_Ioo.1
  have hv_lt_hi : v < hi_v := lt_of_lt_of_le hv_Ioo.2 hc'_hi
  have hv_lt_ζ₂ : (v : ℝ≥0∞) < ζ₂ := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv_lt_hi) hv'_lt_ζ₂.le
  let q : ℝ := capClock η₂ ζ₂ v / τ₂
  have hq_Ioo_t : q ∈ Ioo t t' :=
    ⟨(lt_div_iff₀ hτ₂_pos).2 (by
        rw [mul_comm, ← capClock_capOfRun hL₂ ⟨hτt_pos.le, hτt_lt1⟩]
        exact capClock_strictMonoOn hreg₂ hi₂ hL₂ htζ.le hv_lt_ζ₂.le hv_gt_vt),
     (div_lt_iff₀ hτ₂_pos).2 (by
        rw [mul_comm, ← capClock_capOfRun hL₂ ⟨by positivity, hτt'_lt1⟩]
        exact capClock_strictMonoOn hreg₂ hi₂ hL₂ hv_lt_ζ₂.le hv'_lt_ζ₂.le hv_lt_hi)⟩
  have hq_Ioo : q ∈ Ioo t (t + ε) :=
    ⟨hq_Ioo_t.1, hq_Ioo_t.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))⟩
  have hq_lt1 : q < 1 := hq_Ioo_t.2.trans ht'1
  have hbq : b.pos q = η₂ v := by
    change value (((completedTrace η₂ ζ₂).part 0 τ₂).run q) = η₂ v
    rw [part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ (ht.1.le.trans hq_Ioo_t.1.le) hq_lt1,
      mul_div_cancel₀ _ hτ₂_pos.ne', capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hv_lt_ζ₂]
  refine ⟨q, hq_Ioo, ?_⟩
  rintro ⟨r, _, hr_eq⟩
  rw [hbq] at hr_eq
  by_cases hr0 : r < 0
  · have har : a.pos r = η₁ 0 := by
      change value (((completedTrace η₁ ζ₁).part 0 τ₁).run r) = η₁ 0
      have hrun : ((completedTrace η₁ ζ₁).part 0 τ₁).run r = ((completedTrace η₁ ζ₁).part 0 τ₁).run 0 := by
        unfold Curve.run; simp [hr0, not_le.2 hr0]
      rw [hrun, part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ le_rfl zero_lt_one, mul_zero,
        capOfRun_zero hreg₁ hi₁ hpos₁ hL₁]
    rw [har] at hr_eq
    have hs_le0 := (hfc.2.2.2 0 v (zero_le _) hv_lt_ζ₂.le hr_eq).1
    exact not_lt.2 hs_le0 (capOfRun_pos_of_pos hreg₁ hi₁ hpos₁ hL₁ ⟨hτs_pos, hτs_lt1⟩)
  · push_neg at hr0
    by_cases hr1 : r < 1
    · have har : a.pos r = η₁ (capOfRun η₁ ζ₁ hL₁ (τ₁ * r)) :=
        part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hr0 hr1
      have hr_lt_ζ₁ : (capOfRun η₁ ζ₁ hL₁ (τ₁ * r) : ℝ≥0∞) < ζ₁ :=
        capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨mul_nonneg hτ₁_pos.le hr0, by nlinarith [hτ₁.2]⟩
      rw [har] at hr_eq
      have hle := (hfc.2.2.2 (capOfRun η₁ ζ₁ hL₁ (τ₁ * r)) v hr_lt_ζ₁.le hv_lt_ζ₂.le hr_eq).1
      exact hw_not ⟨capOfRun η₁ ζ₁ hL₁ (τ₁ * r), ⟨hle, hr_lt_ζ₁⟩, hr_eq⟩
    · have hrun1 : ((completedTrace η₁ ζ₁).part 0 τ₁).run r = ((completedTrace η₁ ζ₁).part 0 τ₁).run 1 := by
        unfold Curve.run
        rcases eq_or_lt_of_le (not_lt.1 hr1) with rfl | hgt
        · rfl
        · simp [not_le.2 hgt, not_lt.2 (zero_le_one.trans hgt.le)]
      have har1 : a.pos r = a.pos 1 := congrArg value hrun1
      rw [har1] at hr_eq
      exact hclean v hv_Ioo hr_eq.symm

/-- Truncated `part 0 τ` version of `merge_agree_to_passage_phi` via `capClock` / `capOfRun`. -/
theorem part_completedTrace_merge_phi {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    {τ₁ τ₂ s t : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hag : AgreeAsCurvesAfter η₁ ζ₁
      (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) (τ₁ * s)) η₂ ζ₂
      (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) (τ₂ * t))) :
    let a := boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)
    let b := boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)
    ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ t < v ∧
      ∃ φ : ℝ → ℝ, φ s = t ∧ φ u = v ∧
        StrictMonoOn φ (Icc s u) ∧ ContinuousOn φ (Icc s u) ∧
        ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x := by
  intro a b
  have hτ₁s : τ₁ * s ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ₁.1 hs.1, by nlinarith [hτ₁.2, hs.2]⟩
  have hτ₂t : τ₂ * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ₂.1 ht.1, by nlinarith [hτ₂.2, ht.2]⟩
  obtain ⟨u₀, hu₀, v₀, hv₀, hsu₀, htv₀, φ₀, hφ₀s, hφ₀u, hφ₀m, hφ₀c, hφ₀p⟩ :=
    merge_agree_to_passage_phi (k := k) (α := α) (β := β) hreg₁ hreg₂ hi₁ hi₂ hpos₁ hpos₂ hτ₁s hτ₂t hag
  have hlt_τ₂ : τ₂ * t < τ₂ := by nlinarith [hτ₂.1, ht.2]
  have hφ₀_near := (hφ₀c (τ₁ * s) ⟨le_rfl, hsu₀.le⟩).tendsto.eventually (hφ₀s ▸ Iio_mem_nhds hlt_τ₂)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhdsWithin_iff.1 hφ₀_near
  let u₁ := min (min u₀ (τ₁ * ((s + 1) / 2))) (τ₁ * s + δ / 2)
  have hsu₁ : τ₁ * s < u₁ := lt_min (lt_min hsu₀ (by nlinarith [hτ₁.1, hs.2])) (by linarith)
  have hu₁_le : u₁ ≤ u₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hu₁_lt_τ₁ : u₁ < τ₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by nlinarith [hτ₁.1, hs.2]))
  have hφ₀_u₁_lt : φ₀ u₁ < τ₂ :=
    hδ_spec (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hsu₁)]
                linarith [min_le_right (min u₀ (τ₁ * ((s + 1) / 2))) (τ₁ * s + δ / 2)]) ⟨hsu₁.le, hu₁_le⟩
  let u : ℝ := u₁ / τ₁
  let v : ℝ := φ₀ u₁ / τ₂
  have hsu : s < u := (lt_div_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact hsu₁)
  have hu1 : u < 1 := (div_lt_one hτ₁.1).2 hu₁_lt_τ₁
  have htv : t < v := (lt_div_iff₀ hτ₂.1).2 (by
    rw [mul_comm, ← hφ₀s]; exact hφ₀m ⟨le_rfl, hsu₀.le⟩ ⟨hsu₁.le, hu₁_le⟩ hsu₁)
  have hv1 : v < 1 := (div_lt_one hτ₂.1).2 hφ₀_u₁_lt
  let φ : ℝ → ℝ := fun x => φ₀ (τ₁ * x) / τ₂
  have hmaps : MapsTo (fun x : ℝ => τ₁ * x) (Icc s u) (Icc (τ₁ * s) u₀) := fun x hx =>
    ⟨mul_le_mul_of_nonneg_left hx.1 hτ₁.1.le,
     (mul_le_mul_of_nonneg_left hx.2 hτ₁.1.le).trans (by rw [show τ₁ * u = u₁ from mul_div_cancel₀ _ hτ₁.1.ne']; exact hu₁_le)⟩
  refine ⟨u, ⟨hs.1.trans hsu, hu1⟩, v, ⟨ht.1.trans htv, hv1⟩, hsu, htv, φ,
    by dsimp only [φ]; rw [hφ₀s, mul_div_cancel_left₀ _ hτ₂.1.ne'],
    by dsimp only [φ]; rw [show τ₁ * u = u₁ from mul_div_cancel₀ _ hτ₁.1.ne'],
    fun x₁ hx₁ x₂ hx₂ hlt => div_lt_div_of_pos_right (hφ₀m (hmaps hx₁) (hmaps hx₂) (mul_lt_mul_of_pos_left hlt hτ₁.1)) hτ₂.1,
    (hφ₀c.comp (continuous_const.mul continuous_id).continuousOn hmaps).div_const τ₂,
    fun x hx => ?_⟩
  have hx0 : 0 ≤ x := hs.1.le.trans hx.1
  have hx1 : x < 1 := hx.2.trans_lt hu1
  have hφx_mem : φ x ∈ Icc t v :=
    ⟨by dsimp only [φ]; rw [le_div_iff₀ hτ₂.1, mul_comm, ← hφ₀s]
        exact hφ₀m.monotoneOn ⟨le_rfl, hsu₀.le⟩ (hmaps hx) (mul_le_mul_of_nonneg_left hx.1 hτ₁.1.le),
     by dsimp only [φ]; exact div_le_div_of_nonneg_right
        (hφ₀m.monotoneOn (hmaps hx) ⟨hsu₁.le, hu₁_le⟩
          (by rw [← show τ₁ * u = u₁ from mul_div_cancel₀ _ hτ₁.1.ne']; exact mul_le_mul_of_nonneg_left hx.2 hτ₁.1.le)) hτ₂.1.le⟩
  have hrun_a : ((completedTrace η₁ ζ₁).part 0 τ₁).run x = (completedTrace η₁ ζ₁).run (τ₁ * x) :=
    N1_1.part_run (completedTrace η₁ ζ₁) ⟨hτ₁.1.le, hτ₁.2⟩ ⟨hx0, hx1.le⟩
  have hrun_b : ((completedTrace η₂ ζ₂).part 0 τ₂).run (φ x) = (completedTrace η₂ ζ₂).run (φ₀ (τ₁ * x)) := by
    have h1 := N1_1.part_run (completedTrace η₂ ζ₂) ⟨hτ₂.1.le, hτ₂.2⟩ ⟨ht.1.le.trans hφx_mem.1, (hφx_mem.2.trans_lt hv1).le⟩
    have h2 : τ₂ * φ x = φ₀ (τ₁ * x) := mul_div_cancel₀ _ hτ₂.1.ne'
    rwa [h2] at h1
  change value (((completedTrace η₂ ζ₂).part 0 τ₂).run (φ x)) =
    value (((completedTrace η₁ ζ₁).part 0 τ₁).run x)
  rw [hrun_a, hrun_b]
  exact hφ₀p (τ₁ * x) (hmaps hx)

/-- Truncated `part 0 τ` version of `cross_firstAt_eq_isFirstContact`. -/
theorem part_completedTrace_firstAt_eq_isFirstContact {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    (hη₁0 : η₁ 0 ∉ QuantumZipper.H) (hη₂0 : η₂ 0 ∉ QuantumZipper.H)
    (hstart_ne : η₁ 0 ≠ η₂ 0)
    {τ₁ τ₂ T s t : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1)
    (ha_gate : (boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)).gateArc T)
    (hb_gate : (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)).gateArc t)
    (hfa : (boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)).firstAt
      (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)) T s t)
    {s₀ t₀ : ℝ≥0} (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) :
    s₀ = capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) (τ₁ * s) ∧
    t₀ = capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) (τ₂ * t) := by
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  let u_s := capOfRun η₁ ζ₁ hL₁ (τ₁ * s)
  let v_t := capOfRun η₂ ζ₂ hL₂ (τ₂ * t)
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hsT : s < T := hfa.2.1
  have hs1 : s < 1 := hsT.trans ha_gate.2.1
  have ht0 : 0 < t := hb_gate.1
  have ht1 : t < 1 := hb_gate.2.1
  have hτs_lt1 : τ₁ * s < 1 := by nlinarith [hτ₁.2]
  have hτt_lt1 : τ₂ * t < 1 := by nlinarith [hτ₂.2]
  have hsζ : (u_s : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨by positivity, hτs_lt1⟩
  have htζ : (v_t : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨by positivity, hτt_lt1⟩
  have hst_eq : η₁ u_s = η₂ v_t := by
    have h1 := part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hs0.le hs1
    have h2 := part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ ht0.le ht1
    exact h1.symm.trans (hfa.2.2.2.2.1.trans h2)
  obtain ⟨hs₀_le, ht₀_le⟩ := hfc.2.2.2 u_s v_t hsζ.le htζ.le hst_eq
  have hs₀_lt : (s₀ : ℝ≥0∞) < ζ₁ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs₀_le) hsζ
  have ht₀_lt : (t₀ : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₀_le) htζ
  have hfs₀_le : capClock η₁ ζ₁ s₀ / τ₁ ≤ s :=
    (div_le_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact capClock_capOfRun hL₁ ⟨by positivity, hτs_lt1⟩ ▸ capClock_mono η₁ ζ₁ hs₀_le)
  have hft₀_le : capClock η₂ ζ₂ t₀ / τ₂ ≤ t :=
    (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact capClock_capOfRun hL₂ ⟨by positivity, hτt_lt1⟩ ▸ capClock_mono η₂ ζ₂ ht₀_le)
  have ht₀_eq : t₀ = v_t := by
    by_contra hne
    have ht₀_lt' : t₀ < v_t := lt_of_le_of_ne ht₀_le hne
    by_cases ht₀_zero : t₀ = 0
    · subst ht₀_zero
      by_cases hs₀_zero : s₀ = 0
      · subst hs₀_zero; exact hstart_ne hfc.2.2.1
      · have hs₀_pos : 0 < s₀ := pos_iff_ne_zero.2 hs₀_zero
        have hr0 : 0 < capClock η₁ ζ₁ s₀ / τ₁ := div_pos (capClock_mem_Ioo hreg₁ hi₁ hpos₁ hs₀_pos hs₀_lt).1 hτ₁.1
        have hmem := ha_gate.2.2.2 ⟨hr0, hfs₀_le.trans hsT.le⟩
        have hval := part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hr0.le (hfs₀_le.trans_lt hs1)
        rw [mul_div_cancel₀ _ hτ₁.1.ne', capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hs₀_lt] at hval
        change value (((completedTrace η₁ ζ₁).part 0 τ₁).run (capClock η₁ ζ₁ s₀ / τ₁)) ∈ H at hmem
        rw [hval, hfc.2.2.1] at hmem; exact hη₂0 hmem
    · have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.2 ht₀_zero
      have hq0 : 0 < capClock η₂ ζ₂ t₀ / τ₂ := div_pos (capClock_mem_Ioo hreg₂ hi₂ hpos₂ ht₀_pos ht₀_lt).1 hτ₂.1
      have hq_lt : capClock η₂ ζ₂ t₀ / τ₂ < t :=
        (div_lt_iff₀ hτ₂.1).2 (by
          rw [mul_comm, ← capClock_capOfRun hL₂ ⟨by positivity, hτt_lt1⟩]
          exact capClock_strictMonoOn hreg₂ hi₂ hL₂ ht₀_lt.le htζ.le ht₀_lt')
      have hη₂_H : η₂ t₀ ∈ QuantumZipper.H := by
        have hmem := hb_gate.2.2.2 ⟨hq0, hq_lt.le⟩
        have hval := part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ hq0.le (hq_lt.trans ht1)
        rw [mul_div_cancel₀ _ hτ₂.1.ne', capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ ht₀_lt] at hval
        change value (((completedTrace η₂ ζ₂).part 0 τ₂).run (capClock η₂ ζ₂ t₀ / τ₂)) ∈ H at hmem
        rwa [hval] at hmem
      have hs₀_pos : 0 < s₀ := by
        by_contra hle; have h0 : s₀ = 0 := le_antisymm (not_lt.1 hle) (zero_le _)
        subst h0; exact hη₁0 (hfc.2.2.1.symm ▸ hη₂_H)
      have hr0 : 0 < capClock η₁ ζ₁ s₀ / τ₁ := div_pos (capClock_mem_Ioo hreg₁ hi₁ hpos₁ hs₀_pos hs₀_lt).1 hτ₁.1
      have hpos_eq : (boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)).pos (capClock η₁ ζ₁ s₀ / τ₁) =
          (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)).pos (capClock η₂ ζ₂ t₀ / τ₂) := by
        change value (((completedTrace η₁ ζ₁).part 0 τ₁).run (capClock η₁ ζ₁ s₀ / τ₁)) =
          value (((completedTrace η₂ ζ₂).part 0 τ₂).run (capClock η₂ ζ₂ t₀ / τ₂))
        rw [part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hr0.le (hfs₀_le.trans_lt hs1),
          part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ hq0.le (hq_lt.trans ht1),
          mul_div_cancel₀ _ hτ₁.1.ne', mul_div_cancel₀ _ hτ₂.1.ne',
          capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hs₀_lt, capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ ht₀_lt]
        exact hfc.2.2.1
      exact Set.disjoint_left.1 hfa.2.2.2.2.2
        ⟨capClock η₂ ζ₂ t₀ / τ₂, ⟨⟨hq0, hq_lt.trans ht1⟩, hq_lt⟩, rfl⟩
        ⟨capClock η₁ ζ₁ s₀ / τ₁, ⟨⟨hr0, hfs₀_le.trans_lt hs1⟩, hfs₀_le.trans hsT.le⟩, hpos_eq⟩
  refine ⟨?_, ht₀_eq⟩
  exact hi₁ hs₀_lt.le hsζ.le (hfc.2.2.1.trans (by rw [ht₀_eq, hst_eq]))

/-- Helper: if `z ∈ closure (activeDomain η₁ s₀ η₂ t₀)` and `z ∈ H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)`
with `η₁, η₂` continuous on `[0, s₀], [0, t₀]`, then `z ∈ activeDomain η₁ s₀ η₂ t₀`! -/
theorem mem_activeDomain_of_mem_closure {η₁ η₂ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0}
    (hc₁ : ContinuousOn η₁ (Icc 0 s₀)) (hc₂ : ContinuousOn η₂ (Icc 0 t₀))
    {z : ℂ} (hcl : z ∈ closure (activeDomain η₁ s₀ η₂ t₀))
    (hzH : z ∈ H) (hzK : z ∉ η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) :
    z ∈ activeDomain η₁ s₀ η₂ t₀ := by
  have hK_cl : IsClosed (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀) :=
    (isCompact_Icc.image_of_continuousOn hc₁).isClosed.union (isCompact_Icc.image_of_continuousOn hc₂).isClosed
  have hopen : IsOpen (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) :=
    (isOpen_lt continuous_const Complex.continuous_im).sdiff hK_cl
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen z ⟨hzH, hzK⟩
  obtain ⟨w, hwD, hwball⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  have hconn : z ∈ connectedComponentIn (H \ (η₁ '' Icc 0 s₀ ∪ η₂ '' Icc 0 t₀)) w :=
    (convex_ball z δ).isPreconnected.subset_connectedComponentIn (by simpa [Metric.mem_ball, dist_comm] using hwball)
      hδ_sub (Metric.mem_ball_self hδ)
  refine ⟨⟨hzH, hzK⟩, ?_⟩
  rw [connectedComponentIn_eq hconn]; exact hwD.2

/-! ## Section 3: Factored shared setup for truncated `part 0 τ` passages -/

/-- Factored shared setup for truncated `part 0 τ` passages from regular simple flow lines:
continuity on `Ico 0 1`, start values, `Hbar` membership, `boundaryPassage_arg_spec`, and
exact image equalities `η₁ '' [0, u_s] = a.pos '' [0, s]` and `η₂ '' [0, v_t] = b.pos '' [0, t]`. -/
private theorem part_ct_setup_of_flowLines {k α β x y : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    (h0₁ : η₁ 0 = (x : ℂ)) (h0₂ : η₂ 0 = (y : ℂ))
    (hHbar₁ : ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ₁ → 0 ≤ (η₁ u).im)
    (hHbar₂ : ∀ v : ℝ≥0, (v : ℝ≥0∞) < ζ₂ → 0 ≤ (η₂ v).im)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hinj_a : InjOn (boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)).pos (Ico 0 1))
    (hinj_b : InjOn (boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)).pos (Ico 0 1)) :
    let a := boundaryPassage k α ((completedTrace η₁ ζ₁).part 0 τ₁)
    let b := boundaryPassage k β ((completedTrace η₂ ζ₂).part 0 τ₂)
    let hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
    let hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
    ContinuousOn a.pos (Ico 0 1) ∧ ContinuousOn b.pos (Ico 0 1) ∧
    a.pos 0 = (x : ℂ) ∧ b.pos 0 = (y : ℂ) ∧
    (liftedSecants (Ico 0 1) a.pos a.arg ∧ ∀ r ∈ Ioo (0 : ℝ) 1, a.arg 0 r = (a.pos r - a.pos 0).arg) ∧
    (liftedSecants (Ico 0 1) b.pos b.arg ∧ ∀ r ∈ Ioo (0 : ℝ) 1, b.arg 0 r = (b.pos r - b.pos 0).arg) ∧
    η₁ '' Icc 0 (capOfRun η₁ ζ₁ hL₁ (τ₁ * s)) = a.pos '' Icc 0 s ∧
    η₂ '' Icc 0 (capOfRun η₂ ζ₂ hL₂ (τ₂ * t)) = b.pos '' Icc 0 t := by
  intro a b hL₁ hL₂
  have ha_cont : ContinuousOn a.pos (Ico 0 1) := fun r hr => by
    have hne : ((completedTrace η₁ ζ₁).part 0 τ₁).run r ≠ pole := by
      rw [N1_1.part_run _ ⟨hτ₁.1.le, hτ₁.2⟩ ⟨hr.1, hr.2.le⟩]
      exact completedTrace_run_ne_pole hreg₁ hi₁ hpos₁ hL₁ ⟨mul_nonneg hτ₁.1.le hr.1, by nlinarith [hτ₁.2, hr.2]⟩
    exact (N4_5.continuousAt_value hne).comp_continuousWithinAt (Curve.continuous_run _).continuousWithinAt
  have hb_cont : ContinuousOn b.pos (Ico 0 1) := fun r hr => by
    have hne : ((completedTrace η₂ ζ₂).part 0 τ₂).run r ≠ pole := by
      rw [N1_1.part_run _ ⟨hτ₂.1.le, hτ₂.2⟩ ⟨hr.1, hr.2.le⟩]
      exact completedTrace_run_ne_pole hreg₂ hi₂ hpos₂ hL₂ ⟨mul_nonneg hτ₂.1.le hr.1, by nlinarith [hτ₂.2, hr.2]⟩
    exact (N4_5.continuousAt_value hne).comp_continuousWithinAt (Curve.continuous_run _).continuousWithinAt
  have ha0 : a.pos 0 = (x : ℂ) := by
    change value (((completedTrace η₁ ζ₁).part 0 τ₁).run 0) = (x : ℂ)
    rw [part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ le_rfl zero_lt_one, mul_zero,
      capOfRun_zero hreg₁ hi₁ hpos₁ hL₁, h0₁]
  have hb0 : b.pos 0 = (y : ℂ) := by
    change value (((completedTrace η₂ ζ₂).part 0 τ₂).run 0) = (y : ℂ)
    rw [part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ le_rfl zero_lt_one, mul_zero,
      capOfRun_zero hreg₂ hi₂ hpos₂ hL₂, h0₂]
  have ha_Hbar : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ (a.pos r).im := fun r hr => by
    change 0 ≤ (value (((completedTrace η₁ ζ₁).part 0 τ₁).run r)).im
    rw [part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hr.1.le hr.2]
    exact hHbar₁ _ (capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨mul_nonneg hτ₁.1.le hr.1.le, by nlinarith [hτ₁.2, hr.2]⟩)
  have hb_Hbar : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ (b.pos r).im := fun r hr => by
    change 0 ≤ (value (((completedTrace η₂ ζ₂).part 0 τ₂).run r)).im
    rw [part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ hr.1.le hr.2]
    exact hHbar₂ _ (capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨mul_nonneg hτ₂.1.le hr.1.le, by nlinarith [hτ₂.2, hr.2]⟩)
  have hsζ : (capOfRun η₁ ζ₁ hL₁ (τ₁ * s) : ℝ≥0∞) < ζ₁ :=
    capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨mul_nonneg hτ₁.1.le hs.1.le, by nlinarith [hτ₁.2, hs.2]⟩
  have htζ : (capOfRun η₂ ζ₂ hL₂ (τ₂ * t) : ℝ≥0∞) < ζ₂ :=
    capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨mul_nonneg hτ₂.1.le ht.1.le, by nlinarith [hτ₂.2, ht.2]⟩
  have hη₁_Icc : η₁ '' Icc 0 (capOfRun η₁ ζ₁ hL₁ (τ₁ * s)) = a.pos '' Icc 0 s := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      have huζ : (u : ℝ≥0∞) < ζ₁ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu.2) hsζ
      have hfu : capClock η₁ ζ₁ u / τ₁ ∈ Icc 0 s :=
        ⟨div_nonneg (capClock_mem η₁ ζ₁ u).1 hτ₁.1.le,
         (div_le_iff₀ hτ₁.1).2 (by
           rw [mul_comm]; exact capClock_capOfRun hL₁ ⟨by positivity, by nlinarith [hτ₁.2, hs.2]⟩ ▸ capClock_mono η₁ ζ₁ hu.2)⟩
      refine ⟨capClock η₁ ζ₁ u / τ₁, hfu, ?_⟩
      change value (((completedTrace η₁ ζ₁).part 0 τ₁).run (capClock η₁ ζ₁ u / τ₁)) = η₁ u
      rw [part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hfu.1 (hfu.2.trans_lt hs.2),
        mul_div_cancel₀ _ hτ₁.1.ne', capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ huζ]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨capOfRun η₁ ζ₁ hL₁ (τ₁ * u), ⟨zero_le _, (capOfRun_strictMonoOn hL₁).monotoneOn
        ⟨by positivity, by nlinarith [hτ₁.2, hu.2, hs.2]⟩ ⟨by positivity, by nlinarith [hτ₁.2, hs.2]⟩
        (mul_le_mul_of_nonneg_left hu.2 hτ₁.1.le)⟩,
        (part_ct_pos_eq hreg₁ hi₁ hpos₁ hL₁ hτ₁ hu.1 (hu.2.trans_lt hs.2)).symm⟩
  have hη₂_Icc : η₂ '' Icc 0 (capOfRun η₂ ζ₂ hL₂ (τ₂ * t)) = b.pos '' Icc 0 t := by
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩
      have hvζ : (v : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv.2) htζ
      have hfv : capClock η₂ ζ₂ v / τ₂ ∈ Icc 0 t :=
        ⟨div_nonneg (capClock_mem η₂ ζ₂ v).1 hτ₂.1.le,
         (div_le_iff₀ hτ₂.1).2 (by
           rw [mul_comm]; exact capClock_capOfRun hL₂ ⟨by positivity, by nlinarith [hτ₂.2, ht.2]⟩ ▸ capClock_mono η₂ ζ₂ hv.2)⟩
      refine ⟨capClock η₂ ζ₂ v / τ₂, hfv, ?_⟩
      change value (((completedTrace η₂ ζ₂).part 0 τ₂).run (capClock η₂ ζ₂ v / τ₂)) = η₂ v
      rw [part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ hfv.1 (hfv.2.trans_lt ht.2),
        mul_div_cancel₀ _ hτ₂.1.ne', capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hvζ]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨capOfRun η₂ ζ₂ hL₂ (τ₂ * v), ⟨zero_le _, (capOfRun_strictMonoOn hL₂).monotoneOn
        ⟨by positivity, by nlinarith [hτ₂.2, hv.2, ht.2]⟩ ⟨by positivity, by nlinarith [hτ₂.2, ht.2]⟩
        (mul_le_mul_of_nonneg_left hv.2 hτ₂.1.le)⟩,
        (part_ct_pos_eq hreg₂ hi₂ hpos₂ hL₂ hτ₂ hv.1 (hv.2.trans_lt ht.2)).symm⟩
  exact ⟨ha_cont, hb_cont, ha0, hb0,
    boundaryPassage_arg_spec ha_cont hinj_a (by simp [ha0]) ha_Hbar,
    boundaryPassage_arg_spec hb_cont hinj_b (by simp [hb0]) hb_Hbar,
    hη₁_Icc, hη₂_Icc⟩

/-! ## Section 4: Complete Regimes 2 (`Δ = 0`) and 3 (`-πχ < Δ < 0`) for arbitrary `g.valid k` & `τ₁, τ₂` -/

/-- **Regime 2 (merging `Δ = 0`, i.e., `g.α = g.β`)** for ANY `g.valid k` and ANY truncations
`τ₁, τ₂ ∈ Ioc 0 1` (ZERO `ζ = ⊤` or `legal` assumption required!). -/
theorem ae_gatePair_merge_part_rule {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x)) (heq_ang : g.α = g.β)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
      let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
      InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
      ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  have hst₁ := N5_2.ae_start hF₁
  have hst₂ := N5_2.ae_start hF₂
  have him₁ := ae_flowLine_im_nonneg hk hF₁
  have him₂ := ae_flowLine_im_nonneg hk hF₂
  have hinj₁ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.1) hF₁
  have hinj₂ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.2) hF₂
  have hmerge : ∀ᵐ h ∂g.steps.law, ∀ u v : ℝ≥0,
      IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) u v →
      AgreeAsCurvesAfter (η₁ h) (ζ₁ h) u (η₂ h) (ζ₂ h) v := by
    subst heq_ang
    cases e with
    | right =>
      simp only [Side.sign, one_mul] at he_xy
      have hm := Seal.Final.IsFlowLine_merges (hκ := hk.1) (hκ4 := hk.2) (hb := hg.1)
        (hx := (sub_pos.1 he_xy).le) (hh := hh) (hη₁ := hF₂) (hη₂ := hF₁)
      filter_upwards [hm] with h hω u v huv
      exact Sec7.AgreeAsCurvesAfter.symm (hω v u ⟨huv.2.1, huv.1, huv.2.2.1.symm, huv.2.2.1 ▸ huv.2.2.2⟩)
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub] at he_xy
      exact Seal.Final.IsFlowLine_merges (hκ := hk.1) (hκ4 := hk.2) (hb := hg.1)
        (hx := (sub_pos.1 he_xy).le) (hh := hh) (hη₁ := hF₁) (hη₂ := hF₂)
  have hL77 : ∀ᵐ h ∂g.steps.law,
      (∃ u v : ℝ≥0, (u : ℝ≥0∞) ≤ ζ₁ h ∧ (v : ℝ≥0∞) ≤ ζ₂ h ∧ η₁ h u = η₂ h v) →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ ∧
        (∀ u : ℝ≥0, s₀ ≤ u → (u : ℝ≥0∞) ≤ ζ₁ h →
          η₁ h u ∈ closure (activeDomain (η₁ h) s₀ (η₂ h) t₀)) := by
    subst heq_ang
    cases e with
    | right =>
      simp only [Side.sign, one_mul] at he_xy
      have h7 := AuditFix.Cross.lemma77_restartLim_closed.1 k hk.1 hk.2 g.steps.value g.steps.changes hg.1
        g.y g.x g.α g.α (sub_pos.1 he_xy) (by linarith [Real.pi_pos]) g.steps.law id hh η₂ η₁ ζ₂ ζ₁ hF₂ hF₁
      filter_upwards [h7] with h hω ⟨u, v, hu, hv, he⟩
      obtain ⟨t₀, s₀, hfc, _, hconf₁⟩ := hω ⟨v, u, hv, hu, he.symm⟩
      have hfc_symm : IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ :=
        ⟨hfc.2.1, hfc.1, hfc.2.2.1.symm, fun a b ha hb hab => (hfc.2.2.2 b a hb ha hab.symm).symm⟩
      have hD_eq : activeDomain (η₂ h) t₀ (η₁ h) s₀ = activeDomain (η₁ h) s₀ (η₂ h) t₀ := by
        unfold activeDomain; rw [union_comm]
      exact ⟨s₀, t₀, hfc_symm, fun u hu1 hu2 => hD_eq ▸ hconf₁ u hu1 hu2⟩
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub] at he_xy
      have h7 := AuditFix.Cross.lemma77_restartLim_closed.1 k hk.1 hk.2 g.steps.value g.steps.changes hg.1
        g.x g.y g.α g.α (sub_pos.1 he_xy) (by linarith [Real.pi_pos]) g.steps.law id hh η₁ η₂ ζ₁ ζ₂ hF₁ hF₂
      filter_upwards [h7] with h hω hex
      obtain ⟨s₀, t₀, hfc, hconf₁, _⟩ := hω hex
      exact ⟨s₀, t₀, hfc, hconf₁⟩
  filter_upwards [hline₁, hline₂, hco₁, hco₂, htr₁, htr₂, hst₁, hst₂, him₁, him₂, hinj₁, hinj₂, hmerge, hL77] with
    h hl₁ hl₂ hc₁ hc₂ ht₁ ht₂ h0₁ h0₂ hi₁ hi₂ ⟨hin1, hpos1⟩ ⟨hin2, hpos2⟩ hmg h77
  intro hinj_a hinj_b T s t ha_gate hb_gate hfa
  rw [hl₁, hl₂] at hinj_a hinj_b ha_gate hb_gate hfa ⊢
  set a := boundaryPassage k g.α ((completedTrace (η₁ h) (ζ₁ h)).part 0 τ₁)
  set b := boundaryPassage k g.β ((completedTrace (η₂ h) (ζ₂ h)).part 0 τ₂)
  have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
  have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hin1 hpos1
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hin2 hpos2
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha_gate.2.1
  have hsζ : (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s) : ℝ≥0∞) < ζ₁ h :=
    capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
  have htζ : (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t) : ℝ≥0∞) < ζ₂ h :=
    capOfRun_lt_life hreg₂ hin2 hpos2 hL₂ ⟨by positivity, by nlinarith [hτ₂.2, hb_gate.2.1]⟩
  obtain ⟨ha_cont_Ico, hb_cont_Ico, ha0_eq, hb0_eq, ha_arg, hb_arg, hη₁_Icc, hη₂_Icc⟩ :=
    part_ct_setup_of_flowLines (k := k) (α := g.α) (β := g.β) hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
      h0₁ h0₂ hi₁ hi₂ hτ₁ hτ₂ ⟨hs0, hs1⟩ ⟨hb_gate.1, hb_gate.2.1⟩ hinj_a hinj_b
  have hst_eq : η₁ h (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) = η₂ h (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) :=
    (part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1).symm.trans
      (hfa.2.2.2.2.1.trans (part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hτ₂ hb_gate.1.le hb_gate.2.1))
  obtain ⟨s₀, t₀, hfc, hconf₁⟩ := h77 ⟨_, _, hsζ.le, htζ.le, hst_eq⟩
  obtain ⟨rfl, rfl⟩ := part_completedTrace_firstAt_eq_isFirstContact hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
    (by rw [h0₁]; simp [H]) (by rw [h0₂]; simp [H])
    (by rw [h0₁, h0₂]; exact Complex.ofReal_injective.ne hg.2.1)
    hτ₁ hτ₂ ha_gate hb_gate hfa hfc
  have houter : ∀ u ∈ Ioc s T, a.pos u ∈ unboundedPart (H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t)) := fun u hu => by
    rw [← hη₁_Icc, ← hη₂_Icc]
    have hu1 : u < 1 := hu.2.trans_lt ha_gate.2.1
    have huζ : (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u) : ℝ≥0∞) < ζ₁ h :=
      capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
    have hu_eq : a.pos u = η₁ h (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u)) :=
      part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ (hs0.le.trans hu.1.le) hu1
    have hcl : a.pos u ∈ closure (activeDomain (η₁ h) (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s))
        (η₂ h) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t))) := by
      rw [hu_eq]
      exact hconf₁ _ ((capOfRun_strictMonoOn hL₁).monotoneOn
        ⟨by positivity, by nlinarith [hτ₁.2]⟩ ⟨by positivity, by nlinarith [hτ₁.2]⟩
        (mul_le_mul_of_nonneg_left hu.1.le hτ₁.1.le)) huζ.le
    have hnotK : a.pos u ∉ η₁ h '' Icc 0 (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) ∪
        η₂ h '' Icc 0 (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) := by
      rw [hη₁_Icc, hη₂_Icc]
      rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
      · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hr.1, hr.2.trans hfa.2.1.le⟩ he.symm)
      · rcases eq_or_lt_of_le hv.2 with rfl | hvt
        · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hs0.le, hfa.2.1.le⟩ (hfa.2.2.2.2.1.trans he).symm)
        · rcases eq_or_lt_of_le hv.1 with rfl | hv0
          · have hH := ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩
            rw [← he, hb0_eq] at hH; simp [H] at hH
          · exact Set.disjoint_left.1 hfa.2.2.2.2.2
              ⟨v, ⟨⟨hv0, hvt.trans hb_gate.2.1⟩, hvt⟩, rfl⟩
              ⟨u, ⟨⟨hs0.trans hu.1, hu1⟩, hu.2⟩, he.symm⟩
    exact mem_activeDomain_of_mem_closure (hc₁.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hsζ.le)
      (hc₂.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans htζ.le) hcl (ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩) hnotK
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsig⟩ :=
    exists_halfplane_straight_and_signed hfa ha_gate hb_gate ha_arg hb_arg
      (ha_cont_Ico.mono (Icc_subset_Ico_right ha_gate.2.1)) (hb_cont_Ico.mono (Icc_subset_Ico_right hb_gate.2.1))
      (by simp [ha0_eq]) (by simp [hb0_eq]) (by simpa [ha0_eq, hb0_eq] using he_xy) houter
  have hsig0 : a.signed b k s t e 0 := by
    have hboff : b.offset - a.offset = 0 := by simp [a, b, boundaryPassage, heq_ang]
    rwa [hboff] at hsig
  have hic : IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h)
      (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) :=
    ⟨hsζ, htζ, hst_eq, (part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1) ▸ ha_gate.2.2.2 ⟨hs0, hfa.2.1.le⟩⟩
  obtain ⟨u, hu, v, hv, hsu, htv, φ, hφs, hφu, hφm, hφc, hφp⟩ :=
    part_completedTrace_merge_phi (k := k) (α := g.α) (β := g.β) hreg₁ hreg₂ hin1 hin2 hpos1 hpos2 hτ₁ hτ₂
      ⟨hs0, hs1⟩ ⟨hb_gate.1, hb_gate.2.1⟩ (hmg _ _ hic)
  exact rule_of_merge_signed hk hfa hsig0 hsu htv hu hv hφs hφu hφm hφc hφp

/-- **Regime 3 (crossing `-πχ < Δ < 0`)** for ANY `g.valid k` and ANY truncations
`τ₁, τ₂ ∈ Ioc 0 1` (ZERO `ζ = ⊤` or `legal` assumption required!). -/
theorem ae_gatePair_cross_part_rule {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x))
    (hΔ : e.sign * g.height k ∈ Ioo (-π * chi k) 0)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
      let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
      InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
      ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  have hst₁ := N5_2.ae_start hF₁
  have hst₂ := N5_2.ae_start hF₂
  have him₁ := ae_flowLine_im_nonneg hk hF₁
  have him₂ := ae_flowLine_im_nonneg hk hF₂
  have hinj₁ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.1) hF₁
  have hinj₂ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.2) hF₂
  have hchi : 0 < chi k := chi_pos hk
  have hSC : ∀ᵐ h ∂g.steps.law, ∀ u v : ℝ≥0,
      IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) u v →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ ∧
        (match e with
          | .right => CrossesFromRightAt (η₂ h) (ζ₂ h) t₀ (η₁ h) (ζ₁ h) s₀
          | .left => CrossesFromRightAt (η₁ h) (ζ₁ h) s₀ (η₂ h) (ζ₂ h) t₀) ∧
        (∀ c c' : ℝ≥0, t₀ ≤ c → c < c' → (c' : ℝ≥0∞) ≤ ζ₂ h →
          ¬ η₂ h '' Ioo c c' ⊆ η₁ h '' {r : ℝ≥0 | s₀ ≤ r ∧ (r : ℝ≥0∞) < ζ₁ h}) := by
    cases e with
    | right =>
      simp only [Side.sign, one_mul, GatePair.height] at he_xy hΔ
      have hθ : g.α < g.β := by nlinarith [hΔ.2, hchi]
      have hθπ : g.β < g.α + π := by nlinarith [hΔ.1, hchi]
      have h1 := (AuditFix.strongCrossStatement_holds hk.1 hk.2 g.steps.value g.steps.changes hg.1
        (sub_pos.1 he_xy) hθ hθπ hh hF₂ hF₁).1
      filter_upwards [h1] with h hω u v huv
      obtain ⟨t₀, s₀, hfc, hcr, hno₂, _⟩ := hω v u ⟨huv.2.1, huv.1, huv.2.2.1.symm, huv.2.2.1 ▸ huv.2.2.2⟩
      exact ⟨s₀, t₀, ⟨hfc.2.1, hfc.1, hfc.2.2.1.symm, fun a b ha hb hab => (hfc.2.2.2 b a hb ha hab.symm).symm⟩,
        hcr, hno₂⟩
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub, GatePair.height] at he_xy hΔ
      have hθ : g.β < g.α := by nlinarith [hΔ.2, hchi]
      have hθπ : g.α < g.β + π := by nlinarith [hΔ.1, hchi]
      have h1 := (AuditFix.strongCrossStatement_holds hk.1 hk.2 g.steps.value g.steps.changes hg.1
        (sub_pos.1 he_xy) hθ hθπ hh hF₁ hF₂).1
      filter_upwards [h1] with h hω u v huv
      obtain ⟨s₀, t₀, hfc, hcr, _, hno₂⟩ := hω u v huv
      exact ⟨s₀, t₀, hfc, hcr, hno₂⟩
  filter_upwards [hline₁, hline₂, hco₁, hco₂, htr₁, htr₂, hst₁, hst₂, him₁, him₂, hinj₁, hinj₂, hSC] with
    h hl₁ hl₂ hc₁ hc₂ ht₁ ht₂ h0₁ h0₂ hi₁ hi₂ ⟨hin1, hpos1⟩ ⟨hin2, hpos2⟩ hsc
  intro hinj_a hinj_b T s t ha_gate hb_gate hfa
  rw [hl₁, hl₂] at hinj_a hinj_b ha_gate hb_gate hfa ⊢
  set a := boundaryPassage k g.α ((completedTrace (η₁ h) (ζ₁ h)).part 0 τ₁)
  set b := boundaryPassage k g.β ((completedTrace (η₂ h) (ζ₂ h)).part 0 τ₂)
  have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
  have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hin1 hpos1
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hin2 hpos2
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha_gate.2.1
  have hsζ : (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s) : ℝ≥0∞) < ζ₁ h :=
    capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
  have htζ : (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t) : ℝ≥0∞) < ζ₂ h :=
    capOfRun_lt_life hreg₂ hin2 hpos2 hL₂ ⟨by positivity, by nlinarith [hτ₂.2, hb_gate.2.1]⟩
  obtain ⟨ha_cont_Ico, hb_cont_Ico, ha0_eq, hb0_eq, ha_arg, hb_arg, hη₁_Icc, hη₂_Icc⟩ :=
    part_ct_setup_of_flowLines (k := k) (α := g.α) (β := g.β) hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
      h0₁ h0₂ hi₁ hi₂ hτ₁ hτ₂ ⟨hs0, hs1⟩ ⟨hb_gate.1, hb_gate.2.1⟩ hinj_a hinj_b
  have hst_eq : η₁ h (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) = η₂ h (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) :=
    (part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1).symm.trans
      (hfa.2.2.2.2.1.trans (part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hτ₂ hb_gate.1.le hb_gate.2.1))
  have hic : IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h)
      (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) :=
    ⟨hsζ, htζ, hst_eq, (part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1) ▸ ha_gate.2.2.2 ⟨hs0, hfa.2.1.le⟩⟩
  obtain ⟨s₀, t₀, hfc, hcr, hno_out⟩ := hsc _ _ hic
  obtain ⟨rfl, rfl⟩ := part_completedTrace_firstAt_eq_isFirstContact hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
    (by rw [h0₁]; simp [H]) (by rw [h0₂]; simp [H])
    (by rw [h0₁, h0₂]; exact Complex.ofReal_injective.ne hg.2.1)
    hτ₁ hτ₂ ha_gate hb_gate hfa hfc
  have houter : ∀ u ∈ Ioc s T, a.pos u ∈ unboundedPart (H \ (a.pos '' Icc 0 s ∪ b.pos '' Icc 0 t)) := fun u hu => by
    rw [← hη₁_Icc, ← hη₂_Icc]
    have hu1 : u < 1 := hu.2.trans_lt ha_gate.2.1
    have huζ : (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u) : ℝ≥0∞) < ζ₁ h :=
      capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
    have hu_eq : a.pos u = η₁ h (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u)) :=
      part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ (hs0.le.trans hu.1.le) hu1
    have hsu_le : capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s) ≤ capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u) :=
      (capOfRun_strictMonoOn hL₁).monotoneOn ⟨by positivity, by nlinarith [hτ₁.2]⟩
        ⟨by positivity, by nlinarith [hτ₁.2]⟩ (mul_le_mul_of_nonneg_left hu.1.le hτ₁.1.le)
    let du : ℝ≥0 := capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u) - capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)
    have hadd : capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s) + du = capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * u) :=
      add_tsub_cancel_of_le hsu_le
    have hcl : a.pos u ∈ closure (activeDomain (η₁ h) (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s))
        (η₂ h) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t))) := by
      rw [hu_eq, ← hadd]
      cases e with
      | right =>
        obtain ⟨_, _, _, γ₁, _, hγ₁, _⟩ := hcr
        have h1 := (hγ₁ du (by rwa [hadd])).1
        have hD_symm : activeDomain (η₂ h) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t))
            (η₁ h) (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) =
            activeDomain (η₁ h) (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s))
            (η₂ h) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) := by unfold activeDomain; rw [union_comm]
        rwa [hD_symm] at h1
      | left =>
        obtain ⟨_, _, γ₁, _, hγ₁, _, _⟩ := hcr
        exact (hγ₁ du (by rwa [hadd])).1
    have hnotK : a.pos u ∉ η₁ h '' Icc 0 (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) ∪
        η₂ h '' Icc 0 (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) := by
      rw [hη₁_Icc, hη₂_Icc]
      rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
      · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hr.1, hr.2.trans hfa.2.1.le⟩ he.symm)
      · rcases eq_or_lt_of_le hv.2 with rfl | hvt
        · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hs0.le, hfa.2.1.le⟩ (hfa.2.2.2.2.1.trans he).symm)
        · rcases eq_or_lt_of_le hv.1 with rfl | hv0
          · have hH := ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩
            rw [← he, hb0_eq] at hH; simp [H] at hH
          · exact Set.disjoint_left.1 hfa.2.2.2.2.2
              ⟨v, ⟨⟨hv0, hvt.trans hb_gate.2.1⟩, hvt⟩, rfl⟩
              ⟨u, ⟨⟨hs0.trans hu.1, hu1⟩, hu.2⟩, he.symm⟩
    exact mem_activeDomain_of_mem_closure (hc₁.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hsζ.le)
      (hc₂.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans htζ.le) hcl (ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩) hnotK
  obtain ⟨R, F, L, hR, hPL, hF_R, hF_Rmono, hF_H, _, hF_id_out, hFa_eq, hFb_quad, hsig⟩ :=
    exists_halfplane_straight_and_signed hfa ha_gate hb_gate ha_arg hb_arg
      (ha_cont_Ico.mono (Icc_subset_Ico_right ha_gate.2.1)) (hb_cont_Ico.mono (Icc_subset_Ico_right hb_gate.2.1))
      (by simp [ha0_eq]) (by simp [hb0_eq]) (by simpa [ha0_eq, hb0_eq] using he_xy) houter
  have hclosed_opp : ∃ F₀ : Flattening, F₀.straight a s ∧ ∀ᶠ q in 𝓝[>] t, 0 ≤ F₀.height e.opp b q := by
    let a_full := boundaryPassage k g.α (completedTrace (η₁ h) (ζ₁ h))
    let b_full := boundaryPassage k g.β (completedTrace (η₂ h) (ζ₂ h))
    have hpos_a : ∀ u ∈ Icc (0 : ℝ) 1, a_full.pos (τ₁ * u) = a.pos u := fun u hu =>
      (congrArg value (N1_1.part_run (completedTrace (η₁ h) (ζ₁ h)) ⟨hτ₁.1.le, hτ₁.2⟩ hu)).symm
    have hpos_b : ∀ v ∈ Icc (0 : ℝ) 1, b_full.pos (τ₂ * v) = b.pos v := fun v hv =>
      (congrArg value (N1_1.part_run (completedTrace (η₂ h) (ζ₂ h)) ⟨hτ₂.1.le, hτ₂.2⟩ hv)).symm
    have ha_gate_full : a_full.gateArc (τ₁ * T) :=
      ⟨mul_pos hτ₁.1 ha_gate.1, by nlinarith [hτ₁.2, ha_gate.2.1],
       fun u₁ hu₁ u₂ hu₂ he => by
         have h1 : u₁ / τ₁ ∈ Icc 0 T := ⟨div_nonneg hu₁.1 hτ₁.1.le, (div_le_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact hu₁.2)⟩
         have h2 : u₂ / τ₁ ∈ Icc 0 T := ⟨div_nonneg hu₂.1 hτ₁.1.le, (div_le_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact hu₂.2)⟩
         rw [← mul_div_cancel₀ u₁ hτ₁.1.ne', ← mul_div_cancel₀ u₂ hτ₁.1.ne',
           hpos_a _ ⟨h1.1, h1.2.trans ha_gate.2.1.le⟩, hpos_a _ ⟨h2.1, h2.2.trans ha_gate.2.1.le⟩] at he
         exact (div_left_inj' hτ₁.1.ne').1 (ha_gate.2.2.1 h1 h2 he),
       fun u hu => by
         have h1 : u / τ₁ ∈ Ioc 0 T := ⟨div_pos hu.1 hτ₁.1, (div_le_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact hu.2)⟩
         rw [← mul_div_cancel₀ u hτ₁.1.ne', hpos_a _ ⟨h1.1.le, h1.2.trans ha_gate.2.1.le⟩]
         exact ha_gate.2.2.2 h1⟩
    have hb_gate_full : b_full.gateArc (τ₂ * t) :=
      ⟨mul_pos hτ₂.1 hb_gate.1, by nlinarith [hτ₂.2, hb_gate.2.1],
       fun v₁ hv₁ v₂ hv₂ he => by
         have h1 : v₁ / τ₂ ∈ Icc 0 t := ⟨div_nonneg hv₁.1 hτ₂.1.le, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv₁.2)⟩
         have h2 : v₂ / τ₂ ∈ Icc 0 t := ⟨div_nonneg hv₂.1 hτ₂.1.le, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv₂.2)⟩
         rw [← mul_div_cancel₀ v₁ hτ₂.1.ne', ← mul_div_cancel₀ v₂ hτ₂.1.ne',
           hpos_b _ ⟨h1.1, h1.2.trans hb_gate.2.1.le⟩, hpos_b _ ⟨h2.1, h2.2.trans hb_gate.2.1.le⟩] at he
         exact (div_left_inj' hτ₂.1.ne').1 (hb_gate.2.2.1 h1 h2 he),
       fun v hv => by
         have h1 : v / τ₂ ∈ Ioc 0 t := ⟨div_pos hv.1 hτ₂.1, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv.2)⟩
         rw [← mul_div_cancel₀ v hτ₂.1.ne', hpos_b _ ⟨h1.1.le, h1.2.trans hb_gate.2.1.le⟩]
         exact hb_gate.2.2.2 h1⟩
    obtain ⟨db, hdb, _, hb_cb, hb_inj, _⟩ := hfa.2.2.2.1.1
    let db' := min db (min (t / 2) ((1 - t) / 2))
    have hdb' : 0 < db' := lt_min hdb (lt_min (half_pos hb_gate.1) (half_pos (sub_pos.2 hb_gate.2.1)))
    have hdb'_sub : Icc (t - db') (t + db') ⊆ Icc (t - db) (t + db) :=
      Icc_subset_Icc (by linarith [min_le_left db (min (t / 2) ((1 - t) / 2))])
        (by linarith [min_le_left db (min (t / 2) ((1 - t) / 2))])
    have hdb'_01 : Icc (t - db') (t + db') ⊆ Icc 0 1 := fun q hq =>
      ⟨by linarith [hq.1, (min_le_right db _).trans (min_le_left (t / 2) ((1 - t) / 2))],
       by linarith [hq.2, (min_le_right db _).trans (min_le_right (t / 2) ((1 - t) / 2))]⟩
    have hdiv_maps : MapsTo (fun r : ℝ => r / τ₂) (Icc (τ₂ * t - τ₂ * db') (τ₂ * t + τ₂ * db'))
        (Icc (t - db') (t + db')) := fun r hr =>
      ⟨(le_div_iff₀ hτ₂.1).2 (by linarith [hr.1]), (div_le_iff₀ hτ₂.1).2 (by linarith [hr.2])⟩
    have hb_cb_full : ContinuousOn b_full.pos (Icc (τ₂ * t - τ₂ * db') (τ₂ * t + τ₂ * db')) :=
      ((hb_cb.mono hdb'_sub).comp (continuousOn_id.div_const τ₂) hdiv_maps).congr fun r hr => by
        rw [← hpos_b (r / τ₂) (hdb'_01 (hdiv_maps hr)), mul_div_cancel₀ _ hτ₂.1.ne']
    have hb_inj_full : InjOn b_full.pos (Icc (τ₂ * t - τ₂ * db') (τ₂ * t + τ₂ * db')) := fun r₁ hr₁ r₂ hr₂ he => by
      rw [← mul_div_cancel₀ r₁ hτ₂.1.ne', ← mul_div_cancel₀ r₂ hτ₂.1.ne',
        hpos_b _ (hdb'_01 (hdiv_maps hr₁)), hpos_b _ (hdb'_01 (hdiv_maps hr₂))] at he
      exact (div_left_inj' hτ₂.1.ne').1 (hb_inj (hdb'_sub (hdiv_maps hr₁)) (hdb'_sub (hdiv_maps hr₂)) he)
    have hpos_0a : a_full.pos 0 = a.pos 0 := by simpa using hpos_a 0 ⟨le_rfl, zero_le_one⟩
    have hpos_0b : b_full.pos 0 = b.pos 0 := by simpa using hpos_b 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨F₀, hF₀_st, hF₀_ge⟩ := closed_opp_of_crossesFromRightAt_core hreg₁ hreg₂ hin1 hin2 hpos1 hpos2 hi₁ hi₂
      ha_gate_full hb_gate_full (mul_pos hτ₁.1 hs0) (mul_lt_mul_of_pos_left hfa.2.1 hτ₁.1)
      (by rw [hpos_a s ⟨hs0.le, hs1.le⟩, hpos_b t ⟨hb_gate.1.le, hb_gate.2.1.le⟩]; exact hfa.2.2.2.2.1)
      (mul_pos hτ₂.1 hdb') hb_cb_full hb_inj_full
      (by rw [hpos_0a, ha0_eq]; simp) (by rw [hpos_0b, hb0_eq]; simp)
      (by rw [hpos_0a, hpos_0b, ha0_eq, hb0_eq]; simpa using he_xy)
      hcr hR hPL hF_R hF_Rmono hF_H (by simpa [hpos_0a] using hF_id_out)
      (fun u hu => by
        have h1 : u / τ₁ ∈ Icc 0 T := ⟨div_nonneg hu.1 hτ₁.1.le, (div_le_iff₀ hτ₁.1).2 (by rw [mul_comm]; exact hu.2)⟩
        rw [← mul_div_cancel₀ u hτ₁.1.ne', hpos_a _ ⟨h1.1, h1.2.trans ha_gate.2.1.le⟩, hFa_eq _ h1]
        congr 2; field_simp [hτ₁.1.ne'])
      (fun v hv => by
        have h1 : v / τ₂ ∈ Ico 0 t := ⟨div_nonneg hv.1 hτ₂.1.le, (div_lt_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv.2)⟩
        rw [← mul_div_cancel₀ v hτ₂.1.ne', hpos_b _ ⟨h1.1, h1.2.le.trans hb_gate.2.1.le⟩]
        exact hFb_quad _ h1)
    obtain ⟨hPL₀, hF₀0, N₀, hN₀, hmono₀, him₀⟩ := hF₀_st
    refine ⟨F₀, ⟨hPL₀, by rwa [← hpos_a s ⟨hs0.le, hs1.le⟩],
      (fun u => τ₁ * u) ⁻¹' N₀ ∩ Ioo 0 1,
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hN₀).inter (Ioo_mem_nhds hs0 hs1),
      fun u₁ hu₁ u₂ hu₂ hlt => by
        rw [← hpos_a u₁ ⟨hu₁.2.1.le, hu₁.2.2.le⟩, ← hpos_a u₂ ⟨hu₂.2.1.le, hu₂.2.2.le⟩]
        exact hmono₀ hu₁.1 hu₂.1 (mul_lt_mul_of_pos_left hlt hτ₁.1),
      fun u hu => by rw [← hpos_a u ⟨hu.2.1.le, hu.2.2.le⟩]; exact him₀ _ hu.1⟩, ?_⟩
    have hmul_lim : Tendsto (fun q : ℝ => τ₂ * q) (𝓝[>] t) (𝓝[>] (τ₂ * t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun q hq => mul_lt_mul_of_pos_left hq hτ₂.1)
    filter_upwards [hmul_lim.eventually hF₀_ge, Ioo_mem_nhdsGT hb_gate.2.1] with q hq1 hq2
    change 0 ≤ -e.opp.sign * (F₀.F (b.pos q)).im
    rw [← hpos_b q ⟨hb_gate.1.le.trans hq2.1.le, hq2.2.le⟩]
    exact hq1
  have hno_sub := strongCross_to_no_subarc_general (k := k) (α := g.α) (β := g.β)
    hreg₁ hreg₂ hin1 hin2 hpos1 hpos2 hτ₁ hτ₂ ⟨hs0, hs1⟩ ⟨hb_gate.1, hb_gate.2.1⟩
    ((part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hτ₂ hb_gate.1.le hb_gate.2.1) ▸ hb_gate.2.2.2 ⟨hb_gate.1, le_rfl⟩)
    hfc hno_out hfa.2.2.2.1.1
  have hΔ' : e.sign * (b.offset - a.offset) ∈ Ioo (-π * chi k) 0 := by
    have : b.offset - a.offset = g.height k := by simp [a, b, boundaryPassage, GatePair.height]; ring
    rwa [this]
  exact rule_of_strongCross_signed hk hfa hsig hΔ' ordConnected_Ioo ordConnected_Ioo
    (ha_cont_Ico.mono Ioo_subset_Ico_self) (hb_cont_Ico.mono Ioo_subset_Ico_self) hclosed_opp hno_sub

/-! ## Section 5: Unified All-Active-Regime Theorem (`Δ > -πχ`) -/

/-- Truncated `part 0 τ` version of Regime 0 (`Δ ≥ 2λ - πχ`): no `firstAt` contact occurs a.s.! -/
theorem ae_gatePair_no_firstAt_part_of_large_gap {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x))
    (hgap : 2 * lam k - π * chi k ≤ e.sign * g.height k)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
      let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
      ∀ T s t, a.gateArc T → b.gateArc t → ¬ a.firstAt b T s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg
  have hθ_ge : Real.pi * k / (4 - k) ≤ e.sign * (g.α - g.β) := by
    have hchi : 0 < chi k := chi_pos hk
    have h1 := div_le_div_of_nonneg_right hgap hchi.le
    rw [two_lam_sub_pi_chi_div_chi hk] at h1
    have h2 : (e.sign * g.height k) / chi k = e.sign * (g.α - g.β) := by
      unfold GatePair.height; field_simp [hchi.ne']
    linarith
  have hno_contact : ∀ᵐ h ∂g.steps.law, ∀ s t : ℝ≥0,
      ¬ IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s t := by
    have h4k : 0 < 4 - k := sub_pos.2 hk.2
    have hθ_pos : 0 < e.sign * (g.α - g.β) := lt_of_lt_of_le (by positivity [Real.pi_pos, hk.1]) hθ_ge
    cases e with
    | right =>
      simp only [Side.sign, one_mul] at he_xy hθ_ge hθ_pos
      have hsr := (Seal.Final.IsFlowLine_stays_right_of_lt (hκ := hk.1) (hκ4 := hk.2)
        (hb := hg.1) (hx := (sub_pos.1 he_xy).le) (hθ := sub_pos.1 hθ_pos)
        (hh := hh) (hη₁ := hF₂) (hη₂ := hF₁)).2 hθ_ge
      filter_upwards [hsr] with h hω s t hst
      exact hω t s ⟨hst.2.1, hst.1, hst.2.2.1.symm, hst.2.2.1 ▸ hst.2.2.2⟩
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub] at he_xy hθ_ge hθ_pos
      exact (Seal.Final.IsFlowLine_stays_right_of_lt (hκ := hk.1) (hκ4 := hk.2)
        (hb := hg.1) (hx := (sub_pos.1 he_xy).le) (hθ := sub_pos.1 hθ_pos)
        (hh := hh) (hη₁ := hF₁) (hη₂ := hF₂)).2 hθ_ge
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  have hinj₁ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.1) hF₁
  have hinj₂ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.2) hF₂
  filter_upwards [hno_contact, hline₁, hline₂, hco₁, hco₂, htr₁, htr₂, hinj₁, hinj₂] with
    h hnc hl₁ hl₂ hc₁ hc₂ ht₁ ht₂ ⟨hin1, hpos1⟩ ⟨hin2, hpos2⟩
  intro T s t ha hb hfa
  rw [hl₁, hl₂] at ha hb hfa
  have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
  have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hin1 hpos1
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hin2 hpos2
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha.2.1
  have hsζ := capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
  have htζ := capOfRun_lt_life hreg₂ hin2 hpos2 hL₂ ⟨by positivity, by nlinarith [hτ₂.2, hb.2.1]⟩
  have hη₁s := part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1
  have hη₂t := part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hτ₂ hb.1.le hb.2.1
  exact hnc (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t))
    ⟨hsζ, htζ, hη₁s.symm.trans (hfa.2.2.2.2.1.trans hη₂t), hη₁s ▸ ha.2.2.2 ⟨hs0, hfa.2.1.le⟩⟩

/-- **Regime 1 (bouncing `0 < Δ < 2λ - πχ`)** for truncated `part 0 τ₁, part 0 τ₂` passages:
combines `n27_4` (`hon`, `hnc`) with `Lemma77Statement` + `exists_halfplane_straight_and_signed`
(`hsig`) and `rule_of_positive_gateOrder_at_pairedAt`! -/
theorem ae_gatePair_ordered_part_rule {k : ℝ} (hk : flowing k) {g : GatePair} {e : Side}
    (hg : g.ordered k e) (hΔ_lt : e.sign * g.height k < 2 * lam k - π * chi k) (h27_4 : N27_4Hyp k)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
      let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
      InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
      ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg.1
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  have hst₁ := N5_2.ae_start hF₁
  have hst₂ := N5_2.ae_start hF₂
  have him₁ := ae_flowLine_im_nonneg hk hF₁
  have him₂ := ae_flowLine_im_nonneg hk hF₂
  have hinj₁ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1.1 hg.1.2.2.1) hF₁
  have hinj₂ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1.1 hg.1.2.2.2) hF₂
  have hgo := (h27_4 e g hg).2 (fun _ => ∅) (fun _ => isClosed_empty)
  have hchi : 0 < chi k := chi_pos hk
  have hL77 : ∀ᵐ h ∂g.steps.law,
      (∃ u v : ℝ≥0, (u : ℝ≥0∞) ≤ ζ₁ h ∧ (v : ℝ≥0∞) ≤ ζ₂ h ∧ η₁ h u = η₂ h v) →
      ∃ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ ∧
        (∀ u : ℝ≥0, s₀ ≤ u → (u : ℝ≥0∞) ≤ ζ₁ h →
          η₁ h u ∈ closure (activeDomain (η₁ h) s₀ (η₂ h) t₀)) := by
    have he_xy := hg.2.1
    have he_h := hg.2.2
    cases e with
    | right =>
      simp only [Side.sign, one_mul, GatePair.height] at he_xy he_h
      have hθ : g.β < g.α := by nlinarith [he_h, hchi]
      have h7 := AuditFix.Cross.lemma77_restartLim_closed.1 k hk.1 hk.2 g.steps.value g.steps.changes hg.1.1
        g.y g.x g.β g.α (sub_pos.1 he_xy) (by linarith [Real.pi_pos]) g.steps.law id hh η₂ η₁ ζ₂ ζ₁ hF₂ hF₁
      filter_upwards [h7] with h hω ⟨u, v, hu, hv, he⟩
      obtain ⟨t₀, s₀, hfc, _, hconf₁⟩ := hω ⟨v, u, hv, hu, he.symm⟩
      have hfc_symm : IsFirstContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s₀ t₀ :=
        ⟨hfc.2.1, hfc.1, hfc.2.2.1.symm, fun a b ha hb hab => (hfc.2.2.2 b a hb ha hab.symm).symm⟩
      have hD_eq : activeDomain (η₂ h) t₀ (η₁ h) s₀ = activeDomain (η₁ h) s₀ (η₂ h) t₀ := by
        unfold activeDomain; rw [union_comm]
      exact ⟨s₀, t₀, hfc_symm, fun u hu1 hu2 => hD_eq ▸ hconf₁ u hu1 hu2⟩
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub, GatePair.height] at he_xy he_h
      have hθ : g.α < g.β := by nlinarith [he_h, hchi]
      have h7 := AuditFix.Cross.lemma77_restartLim_closed.1 k hk.1 hk.2 g.steps.value g.steps.changes hg.1.1
        g.x g.y g.α g.β (sub_pos.1 he_xy) (by linarith [Real.pi_pos]) g.steps.law id hh η₁ η₂ ζ₁ ζ₂ hF₁ hF₂
      filter_upwards [h7] with h hω hex
      obtain ⟨s₀, t₀, hfc, hconf₁, _⟩ := hω hex
      exact ⟨s₀, t₀, hfc, hconf₁⟩
  filter_upwards [hgo, hline₁, hline₂, hco₁, hco₂, htr₁, htr₂, hst₁, hst₂, him₁, him₂, hinj₁, hinj₂, hL77] with
    h horder hl₁ hl₂ hc₁ hc₂ ht₁ ht₂ h0₁ h0₂ hi₁ hi₂ ⟨hin1, hpos1⟩ ⟨hin2, hpos2⟩ h77
  intro hinj_a hinj_b T s t ha_gate hb_gate hfa
  set a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
  set b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
  set a_full := g.first k h
  set b_full := g.second k h
  have hpos_a : ∀ u ∈ Icc (0 : ℝ) 1, a_full.pos (τ₁ * u) = a.pos u := fun u hu =>
    (congrArg value (N1_1.part_run (g.steps.line k g.x g.α h) ⟨hτ₁.1.le, hτ₁.2⟩ hu)).symm
  have hpos_b : ∀ v ∈ Icc (0 : ℝ) 1, b_full.pos (τ₂ * v) = b.pos v := fun v hv =>
    (congrArg value (N1_1.part_run (g.steps.line k g.y g.β h) ⟨hτ₂.1.le, hτ₂.2⟩ hv)).symm
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha_gate.2.1
  have ha_gate_full : a_full.gateArc (τ₁ * s) :=
    ⟨mul_pos hτ₁.1 hs0, by nlinarith [hτ₁.2],
     fun u₁ hu₁ u₂ hu₂ he => by
       have h1 : u₁ / τ₁ ∈ Icc 0 T := ⟨div_nonneg hu₁.1 hτ₁.1.le, (div_le_iff₀ hτ₁.1).2 (by nlinarith [hu₁.2, hfa.2.1, hτ₁.1])⟩
       have h2 : u₂ / τ₁ ∈ Icc 0 T := ⟨div_nonneg hu₂.1 hτ₁.1.le, (div_le_iff₀ hτ₁.1).2 (by nlinarith [hu₂.2, hfa.2.1, hτ₁.1])⟩
       rw [← mul_div_cancel₀ u₁ hτ₁.1.ne', ← mul_div_cancel₀ u₂ hτ₁.1.ne',
         hpos_a _ ⟨h1.1, h1.2.trans ha_gate.2.1.le⟩, hpos_a _ ⟨h2.1, h2.2.trans ha_gate.2.1.le⟩] at he
       exact (div_left_inj' hτ₁.1.ne').1 (ha_gate.2.2.1 h1 h2 he),
     fun u hu => by
       have h1 : u / τ₁ ∈ Ioc 0 T := ⟨div_pos hu.1 hτ₁.1, (div_le_iff₀ hτ₁.1).2 (by nlinarith [hu.2, hfa.2.1, hτ₁.1])⟩
       rw [← mul_div_cancel₀ u hτ₁.1.ne', hpos_a _ ⟨h1.1.le, h1.2.trans ha_gate.2.1.le⟩]
       exact ha_gate.2.2.2 h1⟩
  have hb_gate_full : b_full.gateArc (τ₂ * t) :=
    ⟨mul_pos hτ₂.1 hb_gate.1, by nlinarith [hτ₂.2, hb_gate.2.1],
     fun v₁ hv₁ v₂ hv₂ he => by
       have h1 : v₁ / τ₂ ∈ Icc 0 t := ⟨div_nonneg hv₁.1 hτ₂.1.le, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv₁.2)⟩
       have h2 : v₂ / τ₂ ∈ Icc 0 t := ⟨div_nonneg hv₂.1 hτ₂.1.le, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv₂.2)⟩
       rw [← mul_div_cancel₀ v₁ hτ₂.1.ne', ← mul_div_cancel₀ v₂ hτ₂.1.ne',
         hpos_b _ ⟨h1.1, h1.2.trans hb_gate.2.1.le⟩, hpos_b _ ⟨h2.1, h2.2.trans hb_gate.2.1.le⟩] at he
       exact (div_left_inj' hτ₂.1.ne').1 (hb_gate.2.2.1 h1 h2 he),
     fun v hv => by
       have h1 : v / τ₂ ∈ Ioc 0 t := ⟨div_pos hv.1 hτ₂.1, (div_le_iff₀ hτ₂.1).2 (by rw [mul_comm]; exact hv.2)⟩
       rw [← mul_div_cancel₀ v hτ₂.1.ne', hpos_b _ ⟨h1.1.le, h1.2.trans hb_gate.2.1.le⟩]
       exact hb_gate.2.2.2 h1⟩
  have hgc : (τ₁ * s, τ₂ * t) ∈ a_full.gateContacts b_full :=
    ⟨ha_gate_full, hb_gate_full, by
      rw [hpos_a s ⟨hs0.le, hs1.le⟩, hpos_b t ⟨hb_gate.1.le, hb_gate.2.1.le⟩]; exact hfa.2.2.2.2.1⟩
  obtain ⟨hon_f, _, hnc_f, _, _⟩ := horder (τ₁ * s, τ₂ * t) hgc
  have hpa : a.pairedAt b s t := ⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩
  have hon : a.onSide b s t e := by
    obtain ⟨_, F, ⟨hPL, hF0, N, hN, hmono, him⟩, hge⟩ := hon_f
    refine ⟨hpa, F, ⟨hPL, by rwa [← hpos_a s ⟨hs0.le, hs1.le⟩],
      (fun u => τ₁ * u) ⁻¹' N ∩ Ioo 0 1,
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hN).inter (Ioo_mem_nhds hs0 hs1),
      fun u₁ hu₁ u₂ hu₂ hlt => by
        rw [← hpos_a u₁ ⟨hu₁.2.1.le, hu₁.2.2.le⟩, ← hpos_a u₂ ⟨hu₂.2.1.le, hu₂.2.2.le⟩]
        exact hmono hu₁.1 hu₂.1 (mul_lt_mul_of_pos_left hlt hτ₁.1),
      fun u hu => by rw [← hpos_a u ⟨hu.2.1.le, hu.2.2.le⟩]; exact him _ hu.1⟩, ?_⟩
    filter_upwards [((continuous_const.mul continuous_id).tendsto t).eventually hge, Ioo_mem_nhds hb_gate.1 hb_gate.2.1] with q hq1 hq2
    change 0 ≤ -e.sign * (F.F (b.pos q)).im
    rw [← hpos_b q ⟨hq2.1.le, hq2.2.le⟩]; exact hq1
  have hnc : a.noCommonNear b s t := by
    obtain ⟨N, hN, V, hV, hno⟩ := hnc_f
    refine ⟨(fun u => τ₁ * u) ⁻¹' N ∩ Ioo 0 1,
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hN).inter (Ioo_mem_nhds hs0 hs1),
      (fun v => τ₂ * v) ⁻¹' V ∩ Ioo 0 1,
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hV).inter (Ioo_mem_nhds hb_gate.1 hb_gate.2.1),
      fun p hp q hq ⟨u, hu, v, hv, hpu, hqv, hpiece⟩ => ?_⟩
    refine hno (τ₁ * p) hp.1 (τ₂ * q) hq.1 ⟨τ₁ * u, ⟨mul_pos hτ₁.1 hu.1, by nlinarith [hτ₁.2, hu.2]⟩,
      τ₂ * v, ⟨mul_pos hτ₂.1 hv.1, by nlinarith [hτ₂.2, hv.2]⟩,
      mul_lt_mul_of_pos_left hpu hτ₁.1, mul_lt_mul_of_pos_left hqv hτ₂.1, ?_⟩
    have h1 : a_full.piece (τ₁ * p) (τ₁ * u) = a.piece p u := by
      unfold Passage.piece; congr 1; funext r
      have hr : p + (u - p) * (r : ℝ) ∈ Icc 0 1 := ⟨by nlinarith [hp.2.1, r.2.1, sub_pos.2 hpu], by nlinarith [hu.2, r.2.2, sub_pos.2 hpu]⟩
      have harg : τ₁ * p + (τ₁ * u - τ₁ * p) * (r : ℝ) = τ₁ * (p + (u - p) * (r : ℝ)) := by ring
      rw [harg, hpos_a _ hr]
    have h2 : b_full.piece (τ₂ * q) (τ₂ * v) = b.piece q v := by
      unfold Passage.piece; congr 1; funext r
      have hr : q + (v - q) * (r : ℝ) ∈ Icc 0 1 := ⟨by nlinarith [hq.2.1, r.2.1, sub_pos.2 hqv], by nlinarith [hv.2, r.2.2, sub_pos.2 hqv]⟩
      have harg : τ₂ * q + (τ₂ * v - τ₂ * q) * (r : ℝ) = τ₂ * (q + (v - q) * (r : ℝ)) := by ring
      rw [harg, hpos_b _ hr]
    rw [h1, h2]; exact hpiece
  have hsig : a.signed b k s t e (g.height k) := by
    change (boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)).signed
      (boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)) k s t e (g.height k)
    rw [hl₁, hl₂] at hinj_a hinj_b ha_gate hb_gate hfa ⊢
    set a' := boundaryPassage k g.α ((completedTrace (η₁ h) (ζ₁ h)).part 0 τ₁)
    set b' := boundaryPassage k g.β ((completedTrace (η₂ h) (ζ₂ h)).part 0 τ₂)
    have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
    have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
    have hL₁ := N5_2.ct_capacity_positive hreg₁ hin1 hpos1
    have hL₂ := N5_2.ct_capacity_positive hreg₂ hin2 hpos2
    have hsζ := capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
    have htζ := capOfRun_lt_life hreg₂ hin2 hpos2 hL₂ ⟨by positivity, by nlinarith [hτ₂.2, hb_gate.2.1]⟩
    obtain ⟨ha_cont_Ico, hb_cont_Ico, ha0_eq, hb0_eq, ha_arg, hb_arg, hη₁_Icc, hη₂_Icc⟩ :=
      part_ct_setup_of_flowLines (k := k) (α := g.α) (β := g.β) hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
        h0₁ h0₂ hi₁ hi₂ hτ₁ hτ₂ ⟨hs0, hs1⟩ ⟨hb_gate.1, hb_gate.2.1⟩ hinj_a hinj_b
    have hst_eq : η₁ h (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) = η₂ h (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) :=
      (part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ hs0.le hs1).symm.trans
        (hfa.2.2.2.2.1.trans (part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hτ₂ hb_gate.1.le hb_gate.2.1))
    obtain ⟨s₀, t₀, hfc, hconf₁⟩ := h77 ⟨_, _, hsζ.le, htζ.le, hst_eq⟩
    obtain ⟨rfl, rfl⟩ := part_completedTrace_firstAt_eq_isFirstContact hreg₁ hreg₂ hin1 hin2 hpos1 hpos2
      (by rw [h0₁]; simp [H]) (by rw [h0₂]; simp [H])
      (by rw [h0₁, h0₂]; exact Complex.ofReal_injective.ne hg.1.2.1)
      hτ₁ hτ₂ ha_gate hb_gate hfa hfc
    have houter : ∀ u ∈ Ioc s T, a'.pos u ∈ unboundedPart (H \ (a'.pos '' Icc 0 s ∪ b'.pos '' Icc 0 t)) := fun u hu => by
      rw [← hη₁_Icc, ← hη₂_Icc]
      have hu1 : u < 1 := hu.2.trans_lt ha_gate.2.1
      have huζ := capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨by positivity, by nlinarith [hτ₁.2]⟩
      have hu_eq := part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hτ₁ (hs0.le.trans hu.1.le) hu1
      have hcl : a'.pos u ∈ closure (activeDomain (η₁ h) (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s))
          (η₂ h) (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t))) := by
        rw [hu_eq]
        exact hconf₁ _ ((capOfRun_strictMonoOn hL₁).monotoneOn ⟨by positivity, by nlinarith [hτ₁.2]⟩
          ⟨by positivity, by nlinarith [hτ₁.2]⟩ (mul_le_mul_of_nonneg_left hu.1.le hτ₁.1.le)) huζ.le
      have hnotK : a'.pos u ∉ η₁ h '' Icc 0 (capOfRun (η₁ h) (ζ₁ h) hL₁ (τ₁ * s)) ∪
          η₂ h '' Icc 0 (capOfRun (η₂ h) (ζ₂ h) hL₂ (τ₂ * t)) := by
        rw [hη₁_Icc, hη₂_Icc]
        rintro (⟨r, hr, he⟩ | ⟨v, hv, he⟩)
        · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hr.1, hr.2.trans hfa.2.1.le⟩ he.symm)
        · rcases eq_or_lt_of_le hv.2 with rfl | hvt
          · exact hu.1.ne' (ha_gate.2.2.1 ⟨hs0.le.trans hu.1.le, hu.2⟩ ⟨hs0.le, hfa.2.1.le⟩ (hfa.2.2.2.2.1.trans he).symm)
          · rcases eq_or_lt_of_le hv.1 with rfl | hv0
            · have hH := ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩
              rw [← he, hb0_eq] at hH; simp [H] at hH
            · exact Set.disjoint_left.1 hfa.2.2.2.2.2
                ⟨v, ⟨⟨hv0, hvt.trans hb_gate.2.1⟩, hvt⟩, rfl⟩
                ⟨u, ⟨⟨hs0.trans hu.1, hu1⟩, hu.2⟩, he.symm⟩
      exact mem_activeDomain_of_mem_closure (hc₁.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans hsζ.le)
        (hc₂.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans htζ.le) hcl (ha_gate.2.2.2 ⟨hs0.trans hu.1, hu.2⟩) hnotK
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsig'⟩ :=
      exists_halfplane_straight_and_signed hfa ha_gate hb_gate ha_arg hb_arg
        (ha_cont_Ico.mono (Icc_subset_Ico_right ha_gate.2.1)) (hb_cont_Ico.mono (Icc_subset_Ico_right hb_gate.2.1))
        (by simp [ha0_eq]) (by simp [hb0_eq]) (by simpa [ha0_eq, hb0_eq] using hg.2.1) houter
    have hboff : b'.offset - a'.offset = g.height k := by simp [a', b', boundaryPassage, GatePair.height]; ring
    rwa [hboff] at hsig'
  exact rule_of_positive_gateOrder_at_pairedAt hk hon hsig hnc hg.2.2 hΔ_lt

/-- **Unified All-Active-Regime `GatePair` First-Contact Rule (`Δ > -πχ`)**:
Covers EVERY valid `GatePair` `g` with `0 < e.sign * (g.y - g.x)` and `-π * chi k < e.sign * g.height k`
(Regime 0 `Δ ≥ 2λ - πχ`, Regime 1 `0 < Δ < 2λ - πχ`, Regime 2 `Δ = 0`, Regime 3 `-πχ < Δ < 0`),
for arbitrary truncations `τ₁, τ₂ ∈ Ioc 0 1` and ZERO `ζ = ⊤` or `legal` assumption! -/
theorem ae_gatePair_active_part_rule {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x))
    (hΔ_gt : -π * chi k < e.sign * g.height k)
    (h27_4 : N27_4Hyp k)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 τ₁)
      let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 τ₂)
      InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
      ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
  rcases lt_trichotomy (e.sign * g.height k) 0 with hneg | hzero | hpos
  · exact ae_gatePair_cross_part_rule hk hg he_xy ⟨hΔ_gt, hneg⟩ hτ₁ hτ₂
  · have hαβ : g.α = g.β := by
      have hchi : 0 < chi k := chi_pos hk
      unfold GatePair.height at hzero
      have h1 : g.α - g.β = 0 := by
        cases e <;> simp [Side.sign] at hzero <;>
          [exact (mul_eq_zero.1 hzero).resolve_right hchi.ne';
           exact (mul_eq_zero.1 (neg_eq_zero.1 hzero)).resolve_right hchi.ne']
      linarith
    exact ae_gatePair_merge_part_rule hk hg he_xy hαβ hτ₁ hτ₂
  · by_cases hgap : 2 * lam k - π * chi k ≤ e.sign * g.height k
    · filter_upwards [ae_gatePair_no_firstAt_part_of_large_gap hk hg he_xy hgap hτ₁ hτ₂] with h hno
      intro _ _ T s t ha hb hfa
      exact absurd hfa (hno T s t ha hb)
    · push_neg at hgap
      exact ae_gatePair_ordered_part_rule hk ⟨hg, he_xy, hpos⟩ hgap h27_4 hτ₁ hτ₂

end IGBlueprint.Lib.N27_3
