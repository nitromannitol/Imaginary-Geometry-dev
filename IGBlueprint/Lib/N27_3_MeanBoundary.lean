import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3ArmInverse
import IGBlueprint.Lib.N42_1WordField

/-!
Boundary values used for the saved mean of node 27.3: the gate step mean and the bare mean agree up
to a constant near each start, including at the start itself, and the phase of the inverse of a
collar map vanishes on the flat segment.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem arg_sub_harmonic (s : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (z - (s : ℂ)).arg) QuantumZipper.H := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hmem : z - (s : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2
    (Or.inr (by simpa using hz'.ne'))
  have h := (AnalyticAt.comp (g := Complex.log) (f := fun w : ℂ => w - (s : ℂ))
    (analyticAt_clog hmem) (analyticAt_id.sub analyticAt_const)).harmonicAt_im
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (Eventually.of_forall fun w => by simp [Complex.log_im])).1 h

theorem arg_sub_tendsto (s x : ℝ) (hx : x ≠ s) :
    Tendsto (fun w : ℂ => (w - (s : ℂ)).arg) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (if x < s then π else 0)) := by
  have hsub : Continuous (fun w : ℂ => w - (s : ℂ)) := continuous_id.sub continuous_const
  have hxs : (x : ℂ) - (s : ℂ) = ((x - s : ℝ) : ℂ) := by push_cast; ring
  split_ifs with h
  · have hre : ((x : ℂ) - (s : ℂ)).re < 0 := by rw [hxs, Complex.ofReal_re]; linarith
    have him : ((x : ℂ) - (s : ℂ)).im = 0 := by rw [hxs, Complex.ofReal_im]
    refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨(hsub.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w.im := hw
    simpa using hw'.le
  · have hpos : 0 < x - s := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · exact absurd h1 h
      · linarith
    have hmem : (x : ℂ) - (s : ℂ) ∈ Complex.slitPlane := by
      rw [hxs]
      exact Complex.ofReal_mem_slitPlane.2 hpos
    have h1 := ((Complex.continuousAt_arg hmem).tendsto.comp (hsub.tendsto (x : ℂ)))
    rw [hxs, Complex.arg_ofReal_of_nonneg hpos.le] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- The explicit mean of the gate step data. -/
def gateFormula (k a b : ℝ) (w : ℂ) : ℝ :=
  (lam k - b * chi k) - 2 * lam k * (w - ((1 : ℝ) : ℂ)).arg / π
    + (2 * lam k + (b - a) * chi k) * (w - ((1 / 2 : ℝ) : ℂ)).arg / π
    - 2 * lam k * (w - ((0 : ℝ) : ℂ)).arg / π

theorem gateSteps_mean (k a b : ℝ) :
    EqOn (gateSteps k a b).mean (gateFormula k a b) QuantumZipper.H := by
  have hspec := N42_1WordField.steps_mean_spec (gateSteps_valid k a b)
  refine PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (gateSteps k a b).changes.finite_toSet ?_ hspec
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h1 := arg_sub_harmonic 1 z hz
    have h2 := arg_sub_harmonic (1 / 2) z hz
    have h0 := arg_sub_harmonic 0 z hz
    have e := ((((InnerProductSpace.harmonicAt_const (x := z) (lam k - b * chi k)).sub
        (h1.const_smul (c := 2 * lam k / π))).add
        (h2.const_smul (c := (2 * lam k + (b - a) * chi k) / π))).sub
        (h0.const_smul (c := 2 * lam k / π)))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 e
    simp only [gateFormula, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ⟨|lam k - b * chi k| + |2 * lam k| + |2 * lam k + (b - a) * chi k| + |2 * lam k|,
      fun z _ => ?_⟩
    have harg : ∀ c v : ℂ, ∀ e : ℝ, |e * (v - c).arg / π| ≤ |e| := fun c v e => by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    unfold gateFormula
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl (harg _ _ _))) (harg _ _ _))) (harg _ _ _))
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [gateSteps, h])
    have hx2 : x ≠ 1 / 2 := fun h => hx (by simp [gateSteps, h])
    have hx1 : x ≠ 1 := fun h => hx (by simp [gateSteps, h])
    have T := ((((tendsto_const_nhds (x := lam k - b * chi k)).sub
      (((arg_sub_tendsto 1 x hx1).const_mul (2 * lam k)).div_const π)).add
      (((arg_sub_tendsto (1 / 2) x hx2).const_mul (2 * lam k + (b - a) * chi k)).div_const π)).sub
      (((arg_sub_tendsto 0 x hx0).const_mul (2 * lam k)).div_const π))
    have hv : lam k - b * chi k - 2 * lam k * (if x < 1 then π else 0) / π
        + (2 * lam k + (b - a) * chi k) * (if x < 1 / 2 then π else 0) / π
        - 2 * lam k * (if x < 0 then π else 0) / π = (gateSteps k a b).value x := by
      have hpi := Real.pi_ne_zero
      simp only [gateSteps]
      rcases lt_or_gt_of_ne hx0 with h0 | h0
      · have h2 : x < 1 / 2 := by linarith
        have h1 : x < 1 := by linarith
        simp only [h0, h1, h2, if_true]
        field_simp
        ring
      rcases lt_or_gt_of_ne hx2 with h2 | h2
      · have h1 : x < 1 := by linarith
        simp only [not_lt.2 h0.le, h1, h2, if_true, if_false]
        field_simp
        ring
      rcases lt_or_gt_of_ne hx1 with h1 | h1
      · simp only [not_lt.2 h0.le, not_lt.2 h2.le, h1, if_true, if_false]
        field_simp
        ring
      · simp only [not_lt.2 h0.le, not_lt.2 h2.le, not_lt.2 h1.le, if_false]
        field_simp
        ring
    rw [hv] at T
    exact T

/-- The explicit mean of the bare boundary data. -/
theorem bare_mean_formula (k : ℝ) :
    EqOn (Word.bare.mean k) (fun w => lam k - 2 * lam k * (w - ((0 : ℝ) : ℂ)).arg / π)
      QuantumZipper.H := by
  have hL : IsEmpty (Fin Word.bare.left.length) := (inferInstance : IsEmpty (Fin 0))
  have hR : IsEmpty (Fin Word.bare.right.length) := (inferInstance : IsEmpty (Fin 0))
  have hmarks : Word.bare.marks = {0} := by
    unfold Word.marks InteractingSLE.forceJumpSet
    rw [Set.range_eq_empty, Set.range_eq_empty]
    simp
  have hheights : ∀ t : ℝ, Word.bare.heights k t = if t < 0 then -lam k else lam k := fun t => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [Finset.univ_eq_empty, Finset.univ_eq_empty]
    simp [lam, InteractingSLE.sleLambda]
  have hfin : Word.bare.marks.Finite := by rw [hmarks]; exact finite_singleton 0
  have hF : IsBoundedHarmonicExtension (Word.bare.heights k) Word.bare.marks
      (fun w => lam k - 2 * lam k * (w - ((0 : ℝ) : ℂ)).arg / π) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have h0 := arg_sub_harmonic 0 z hz
      have e := (InnerProductSpace.harmonicAt_const (x := z) (lam k)).sub
        (h0.const_smul (c := 2 * lam k / π))
      refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 e
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · refine ⟨|lam k| + |2 * lam k|, fun z _ => ?_⟩
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    · intro x hx
      have hx0 : x ≠ 0 := fun h => hx (by rw [hmarks]; exact h)
      have T := (tendsto_const_nhds (x := lam k)).sub
        (((arg_sub_tendsto 0 x hx0).const_mul (2 * lam k)).div_const π)
      have hv : lam k - 2 * lam k * (if x < 0 then π else 0) / π = Word.bare.heights k x := by
        have hpi := Real.pi_ne_zero
        rw [hheights]
        split_ifs
        · field_simp
          ring
        · simp
      rw [hv] at T
      exact T
  have hspec : IsBoundedHarmonicExtension (Word.bare.heights k) Word.bare.marks
      (Word.bare.mean k) := Classical.epsilon_spec ⟨_, hF⟩
  exact PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hfin hF hspec

/-- Near either start the gate mean differs from the bare mean by a constant, including at the
start itself. -/
theorem gate_sub_bare (k : ℝ) (sw : Bool) (θ : Fin 2 → ℝ) (j : Fin 2 → ℤ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    Tendsto (fun u => (armGate k sw θ j).steps.mean ((spot sw i : ℂ) + u) - Word.bare.mean k u)
      (𝓝[H] (t : ℂ)) (𝓝 (-((θ i - fullTurn * j i) * chi k))) := by
  have hH : H = QuantumZipper.H := rfl
  rw [hH]
  have hpi := Real.pi_ne_zero
  have key : ∀ a b : ℝ,
      Tendsto (fun u => (gateSteps k a b).mean ((0 : ℂ) + u) - Word.bare.mean k u)
        (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (-(a * chi k))) ∧
      Tendsto (fun u => (gateSteps k a b).mean ((1 : ℂ) + u) - Word.bare.mean k u)
        (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (-(b * chi k))) := by
    intro a b
    constructor
    · have T := ((((tendsto_const_nhds (x := -(b * chi k))).sub
        (((arg_sub_tendsto 1 t (by linarith [ht.2])).const_mul (2 * lam k)).div_const π)).add
        (((arg_sub_tendsto (1 / 2) t (by linarith [ht.2])).const_mul
          (2 * lam k + (b - a) * chi k)).div_const π)))
      have h1 : t < 1 := by linarith [ht.2]
      have h2 : t < 1 / 2 := by linarith [ht.2]
      have hv : -(b * chi k) - 2 * lam k * (if t < 1 then π else 0) / π
          + (2 * lam k + (b - a) * chi k) * (if t < 1 / 2 then π else 0) / π
          = -(a * chi k) := by
        simp only [h1, h2, if_true]
        field_simp
        ring
      rw [hv] at T
      refine T.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [zero_add, gateSteps_mean k a b hu, bare_mean_formula k hu]
      unfold gateFormula
      ring
    · have T := ((((tendsto_const_nhds (x := -(b * chi k))).add
        (((arg_sub_tendsto (-(1 / 2)) t (by linarith [ht.1])).const_mul
          (2 * lam k + (b - a) * chi k)).div_const π)).sub
        (((arg_sub_tendsto (-1) t (by linarith [ht.1])).const_mul (2 * lam k)).div_const π)))
      have h1 : ¬ t < -1 := by linarith [ht.1]
      have h2 : ¬ t < -(1 / 2) := by linarith [ht.1]
      have hv : -(b * chi k) + (2 * lam k + (b - a) * chi k) * (if t < -(1 / 2) then π else 0) / π
          - 2 * lam k * (if t < -1 then π else 0) / π = -(b * chi k) := by
        simp only [h1, h2, if_false]
        ring
      rw [hv] at T
      refine T.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (1 : ℂ) + u ∈ QuantumZipper.H := by
        have h : 0 < u.im := hu
        show 0 < ((1 : ℂ) + u).im
        simpa using h
      rw [gateSteps_mean k a b hu', bare_mean_formula k hu]
      have e1 : (1 : ℂ) + u - ((1 : ℝ) : ℂ) = u - ((0 : ℝ) : ℂ) := by push_cast; ring
      have e2 : (1 : ℂ) + u - ((1 / 2 : ℝ) : ℂ) = u - ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
      have e3 : (1 : ℂ) + u - ((0 : ℝ) : ℂ) = u - ((-1 : ℝ) : ℂ) := by push_cast; ring
      unfold gateFormula
      rw [e1, e2, e3]
      ring
  fin_cases i <;> cases sw
  · have h := (key (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)).1
    simpa [armGate, gateOf, spot] using h
  · have h := (key (θ 1 - fullTurn * j 1) (θ 0 - fullTurn * j 0)).2
    simpa [armGate, gateOf, spot] using h
  · have h := (key (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)).2
    simpa [armGate, gateOf, spot] using h
  · have h := (key (θ 1 - fullTurn * j 1) (θ 0 - fullTurn * j 0)).1
    simpa [armGate, gateOf, spot] using h

/-- A collar map does not turn the upper half plane near its flat segment. -/
theorem collar_arg_sub {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hq : CollarMap q r) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) :
    Tendsto (fun u => (q u).arg - u.arg) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hdiff : ∀ s ∈ Ioo (-r) r, DifferentiableAt ℂ q (s : ℂ) := fun s hs =>
    (hq.diff.mono subset_union_right).differentiableAt (isOpen_ball.mem_nhds (ofReal_mem_ball hs))
  have hratio : ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun u => q u / u) (𝓝[H] (t : ℂ)) (𝓝 (ρ : ℂ)) := by
    by_cases ht0 : t = 0
    · obtain ⟨d, hd, hdq⟩ := (hq.real 0 h0).2
      refine ⟨d, hd, ?_⟩
      have h1 : HasDerivAt q (d : ℂ) 0 := by
        have h2 := (hdiff 0 h0).hasDerivAt
        rw [hdq] at h2
        simpa using h2
      have h3 := hasDerivAt_iff_tendsto_slope.1 h1
      subst ht0
      rw [Complex.ofReal_zero]
      refine (h3.mono_left (nhdsWithin_mono _ fun u hu => ?_)).congr fun u => ?_
      · have hu' : 0 < u.im := hu
        exact fun h => by
          rw [mem_singleton_iff.1 h] at hu'
          exact lt_irrefl _ hu'
      · simp [slope_def_field, hq.zero]
    · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      have him := (hq.real t ht).1
      have hmono := hq.mono
      have hq0 : (q ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hq.zero, Complex.zero_re]
      refine ⟨(q t).re / t, ?_, ?_⟩
      · rcases lt_or_gt_of_ne ht0 with h | h
        · have h1 := hmono ht h0 h
          dsimp only at h1
          rw [hq0] at h1
          exact div_pos_of_neg_of_neg h1 h
        · have h1 := hmono h0 ht h
          dsimp only at h1
          rw [hq0] at h1
          exact div_pos h1 h
      · have hval : (((q t).re / t : ℝ) : ℂ) = q t / t := by
          rw [Complex.ofReal_div]
          congr 1
          exact Complex.ext rfl (by simpa using him.symm)
        rw [hval]
        exact (((hdiff t ht).continuousAt.div continuousAt_id htc).tendsto).mono_left
          nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hlim⟩ := hratio
  have harg : Tendsto (fun u => (q u / u).arg) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hρ)).tendsto.comp hlim
    rwa [Complex.arg_ofReal_of_nonneg hρ.le] at h
  refine harg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u.im := hu
  have hqu : 0 < (q u).im := hq.mapsH hu
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu'; exact lt_irrefl _ hu'
  have hq0 : q u ≠ 0 := fun h => by rw [h] at hqu; exact lt_irrefl _ hqu
  have hbu : 0 ≤ u.arg ∧ u.arg < π := ⟨Complex.arg_nonneg_iff.2 hu'.le,
    Complex.arg_lt_pi_iff.2 (Or.inr hu'.ne')⟩
  have hbq : 0 ≤ (q u).arg ∧ (q u).arg < π := ⟨Complex.arg_nonneg_iff.2 hqu.le,
    Complex.arg_lt_pi_iff.2 (Or.inr hqu.ne')⟩
  have hang : (((q u / u).arg : ℝ) : Real.Angle) = (((q u).arg - u.arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub]
    exact Complex.arg_div_coe_angle hq0 hu0
  have h1 := congrArg Real.Angle.toReal hang
  rwa [Real.Angle.toReal_coe_eq_self_iff.2 ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [hbq.1, hbu.2], by linarith [hbq.2, hbu.1]⟩]
    at h1

/-- The bare mean is unchanged by a collar map near its flat segment. -/
theorem bare_mean_collar (k : ℝ) {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hq : CollarMap q r) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) :
    Tendsto (fun u => Word.bare.mean k (q u) - Word.bare.mean k u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have h := (collar_arg_sub hr hq ht).const_mul (-(2 * lam k / π))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hqu : q u ∈ QuantumZipper.H := hq.mapsH hu
  have hu' : u ∈ QuantumZipper.H := hu
  rw [bare_mean_formula k hqu, bare_mean_formula k hu']
  simp only [Complex.ofReal_zero, sub_zero]
  ring

/-- The phase of the inverse of a collar map vanishes on the whole flat segment. -/
theorem lift_inverse_tendsto {q F : ℂ → ℂ} {A : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hq : CollarMap q r)
    (hF : ∀ u ∈ H, F (q u) = u) (hA : Lift (q '' H) F A)
    (hA0 : Tendsto A (𝓝[q '' H] 0) (𝓝 0)) {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto (fun u => A (q u)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hHo : IsOpen H := isOpen_halfPlane
  have hqd : DifferentiableOn ℂ q H := hq.diff.mono subset_union_left
  have hqi : InjOn q H := hq.inj.mono subset_union_left
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  obtain ⟨L, hL, hL0⟩ := exists_collarLift hr hq
  have hcis : ∀ u ∈ H, ∃ n : ℤ, (A (q u) + L u) / (2 * π) = n := by
    intro u hu
    have hd := hL.2 u hu
    have hFq : HasDerivAt F (deriv q u)⁻¹ (q u) := by
      have hcont : ContinuousAt F (q u) := by
        rw [ContinuousAt, hF u hu]
        intro s hs
        have hs' : s ∩ H ∈ 𝓝 u := inter_mem hs (hHo.mem_nhds hu)
        refine mem_map.2 (mem_of_superset (image_mem_nhds_of_injOn hHo hqd hqi hu hs') ?_)
        rintro _ ⟨v, hv, rfl⟩
        rw [mem_preimage, hF v hv.2]
        exact hv.1
      have hdq : HasDerivAt q (deriv q u) (F (q u)) := by
        rw [hF u hu]
        exact (hqd.differentiableAt (hHo.mem_nhds hu)).hasDerivAt
      refine HasDerivAt.of_local_left_inverse hcont hdq hd.1 ?_
      have hmem : q '' H ∈ 𝓝 (q u) :=
        image_mem_nhds_of_injOn hHo hqd hqi hu (hHo.mem_nhds hu)
      filter_upwards [hmem] with y hy
      obtain ⟨v, hv, rfl⟩ := hy
      rw [hF v hv]
    have ha := hA.2 (q u) (mem_image_of_mem q hu)
    rw [hFq.deriv] at ha
    have h1 : cis (A (q u)) * cis (L u) = 1 := by
      have e1 := ha.2
      have e2 := hd.2
      have hn : (‖deriv q u‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.2 hd.1)
      have e3 : (deriv q u)⁻¹ * deriv q u = 1 := inv_mul_cancel₀ hd.1
      rw [norm_inv, Complex.ofReal_inv] at e1
      have e4 : ((‖deriv q u‖ : ℂ)⁻¹ * cis (A (q u))) * ((‖deriv q u‖ : ℂ) * cis (L u)) = 1 := by
        rw [← e1, ← e2]
        exact e3
      have e5 : ((‖deriv q u‖ : ℂ)⁻¹ * cis (A (q u))) * ((‖deriv q u‖ : ℂ) * cis (L u))
          = cis (A (q u)) * cis (L u) := by
        field_simp
      rw [← e5]
      exact e4
    have h2 : Complex.exp (((A (q u) + L u : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      exact h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    refine ⟨n, ?_⟩
    have h3 : A (q u) + L u = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    rw [h3, mul_div_assoc, div_self (by positivity), mul_one]
  have hcont : ContinuousOn (fun u => (A (q u) + L u) / (2 * π)) H :=
    ((hA.1.comp hqd.continuousOn (mapsTo_image q H)).add hL.1).div_const _
  have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hne : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : H = {z : ℂ | 0 < z.im} := rfl
    rw [this, Complex.closure_setOf_lt_im]
    simp
  have hqt : Tendsto q (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[q '' H] 0) := by
    rw [Complex.ofReal_zero]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hq.diff.mono subset_union_right).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))
      have h' := h.continuousAt.tendsto
      rw [hq.zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mem_image_of_mem q hu
  have hlim0 : Tendsto (fun u => (A (q u) + L u) / (2 * π)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h := ((hA0.comp hqt).add (hL0 0 h0)).div_const (2 * π)
    simpa using h
  have hzero : ∀ u ∈ H, A (q u) = -L u := by
    intro u hu
    have hconst : ∀ v ∈ H, (A (q v) + L v) / (2 * π) = (A (q u) + L u) / (2 * π) := fun v hv =>
      eq_of_isPreconnected_of_int hpre hcont hcis hv hu
    have h1 : Tendsto (fun v => (A (q v) + L v) / (2 * π)) (𝓝[H] ((0 : ℝ) : ℂ))
        (𝓝 ((A (q u) + L u) / (2 * π))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hconst v hv).symm
    have h2 := tendsto_nhds_unique h1 hlim0
    have h3 : A (q u) + L u = 0 := by
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (by positivity)
    linarith
  have h := (hL0 t ht).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (hzero u hu).symm

end IGBlueprint.Lib.N27_3
