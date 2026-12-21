import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N62_4GraphUniform
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N21_2PullRestrict

/-! # Node 24.1: Reference chordal graph on the 2R half-disk cap

For any `0 < q` and valid `o : Opening`, `n4_1` (via `N4_1.n4_1_of` +
`N4_1.experiment_equiv_actual_record`, acyclic over `S24Window`) applied to the
concentric half-disk nest `openingDiskNest o.R (3 * o.R / 2) (7 * o.R / 4)` and the
identity launch for `o.word` produces a measurable graph `G : Fld (hCap (2 * o.R)) → Curve`
recovering `c.through (outerCircle o.R)` from `restrictField (hCap (2 * o.R)) h` almost
surely under `o.reference q`. Hence any measure equivalent to `o.reference q` satisfies
`o.Law q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_1

local notation "I" => unitInterval

/-! ### Acyclic half-disk cap and concentric nest -/

private theorem mem_halfDisk_local {ρ : ℝ} {z : ℂ} :
    z ∈ halfDisk ρ ↔ 0 < z.im ∧ z ∈ Metric.ball (0 : ℂ) ρ := Iff.rfl

private theorem isOpen_halfDisk_local (ρ : ℝ) : IsOpen (halfDisk ρ) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

private theorem isOpen_pt_image_local {U : Set ℂ} (hU : IsOpen U) : IsOpen (pt '' U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap U hU

/-- The upper semicircle of radius `ρ`, from `-ρ` (at `0`) to `ρ` (at `1`). -/
def openingArcF (ρ s : ℝ) : ℂ :=
  (ρ : ℂ) * Complex.exp (((π * (1 - s) : ℝ) : ℂ) * Complex.I)

private theorem openingArcF_re (ρ s : ℝ) : (openingArcF ρ s).re = ρ * Real.cos (π * (1 - s)) := by
  rw [openingArcF, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem openingArcF_im (ρ s : ℝ) : (openingArcF ρ s).im = ρ * Real.sin (π * (1 - s)) := by
  rw [openingArcF, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem norm_openingArcF {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) : ‖openingArcF ρ s‖ = ρ := by
  rw [openingArcF, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

private theorem openingArcF_zero (ρ : ℝ) : openingArcF ρ 0 = -(ρ : ℂ) := by
  simp [openingArcF, Complex.exp_pi_mul_I]

private theorem openingArcF_one (ρ : ℝ) : openingArcF ρ 1 = (ρ : ℂ) := by
  simp [openingArcF]

private theorem continuous_openingArcF (ρ : ℝ) : Continuous (openingArcF ρ) :=
  continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const))

private theorem hasDerivAt_openingArcF (ρ s : ℝ) :
    HasDerivAt (openingArcF ρ) (openingArcF ρ s * (-(π : ℂ) * Complex.I)) s := by
  have h1 : HasDerivAt (fun x : ℝ => π * (1 - x)) (-π) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).const_mul π
  have h4 := ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (ρ : ℂ)
  refine h4.congr_deriv ?_
  rw [openingArcF, Complex.ofReal_neg]
  ring

private theorem contDiff_openingArcF (ρ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (openingArcF ρ) := by
  have h1 : ContDiff ℝ n (fun x : ℝ => (((π * (1 - x) : ℝ) : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul contDiff_const
  exact contDiff_const.mul (Complex.contDiff_exp.comp h1)

private theorem derivWithin_openingArcF (ρ : ℝ) {s : ℝ} (hs : s ∈ I) :
    derivWithin (openingArcF ρ) I s = openingArcF ρ s * (-(π : ℂ) * Complex.I) :=
  (hasDerivAt_openingArcF ρ s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

private theorem mem_Icc_pi_local {s : ℝ} (hs : s ∈ I) : π * (1 - s) ∈ Icc 0 π :=
  ⟨mul_nonneg Real.pi_pos.le (by linarith [hs.2]), by nlinarith [Real.pi_pos, hs.1]⟩

private theorem injOn_openingArcF {ρ : ℝ} (hρ : 0 < ρ) : InjOn (openingArcF ρ) I := by
  intro a ha b hb h
  have hre := congrArg Complex.re h
  rw [openingArcF_re, openingArcF_re] at hre
  have hc : Real.cos (π * (1 - a)) = Real.cos (π * (1 - b)) := mul_left_cancel₀ hρ.ne' hre
  have := Real.injOn_cos (mem_Icc_pi_local ha) (mem_Icc_pi_local hb) hc
  nlinarith [Real.pi_pos]

private theorem openingArcF_im_pos {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < (openingArcF ρ s).im := by
  rw [openingArcF_im]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hs.2]))
    (by nlinarith [Real.pi_pos, hs.1]))

private theorem openingArcF_im_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {s : ℝ} (hs : s ∈ I) :
    0 ≤ (openingArcF ρ s).im := by
  rw [openingArcF_im]
  have h := mem_Icc_pi_local hs
  exact mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)

private theorem exists_openingArcF {ρ : ℝ} {z : ℂ} (hz : ‖z‖ = ρ) (hz' : 0 ≤ z.im) :
    ∃ s ∈ I, openingArcF ρ s = z := by
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz'
  have haπ : Complex.arg z ≤ π := Complex.arg_le_pi z
  refine ⟨1 - Complex.arg z / π, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_nonneg, div_le_one hπ]; exact haπ
  · have : 0 ≤ Complex.arg z / π := div_nonneg ha0 hπ.le
    linarith
  · have e : π * (1 - (1 - Complex.arg z / π)) = Complex.arg z := by field_simp; ring
    rw [openingArcF, e, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z

def openingArcRaw (ρ : ℝ) : RawCurve :=
  ⟨fun u => pt (openingArcF ρ u), OnePoint.continuous_coe.comp ((continuous_openingArcF ρ).comp
    continuous_subtype_val)⟩

/-- Semicircular crosscut of radius `ρ`. -/
def openingArc (ρ : ℝ) : Curve := Curve.ofFun (pt ∘ openingArcF ρ)

private theorem openingArc_eq (ρ : ℝ) : openingArc ρ = Curve.ofRaw (openingArcRaw ρ) :=
  N17_2Chart.ofFun_eq fun _ => rfl

private theorem injective_openingArcRaw {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (openingArcRaw ρ) :=
  fun a b h => Subtype.ext (injOn_openingArcF hρ a.2 b.2 (OnePoint.coe_injective h))

private theorem clock_openingArc_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < Curve.clock (openingArcRaw ρ) 1 :=
  N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (injective_openingArcRaw hρ h)

private theorem openingArc_rep {ρ : ℝ} (hρ : 0 < ρ) (s : I) :
    ∃ t : I, (openingArc ρ).rep s = openingArcRaw ρ t ∧ (s = 0 → t = 0) ∧ (s = 1 → t = 1) ∧
      (t = 0 → s = 0) ∧ (t = 1 → s = 1) := by
  set p := openingArcRaw ρ
  have hL := clock_openingArc_pos hρ
  obtain ⟨t, rfl⟩ := N4_3Rep.Phi_surj p hL s
  have hrep : (openingArc ρ).rep = N4_3Rep.q p hL := by rw [openingArc_eq]; exact N6_3.rep_ofRaw p hL
  refine ⟨t, by rw [hrep, N4_3Rep.q_Phi], fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← N4_3Rep.Phi_zero p hL] at h
    exact injective_openingArcRaw hρ (N4_3Rep.eq_of_Phi_eq p hL h)
  · rw [← N4_3Rep.Phi_one p hL] at h
    exact injective_openingArcRaw hρ (N4_3Rep.eq_of_Phi_eq p hL h)
  · rw [h]; exact N4_3Rep.Phi_zero p hL
  · rw [h]; exact N4_3Rep.Phi_one p hL

private theorem openingArc_simple {ρ : ℝ} (hρ : 0 < ρ) : (openingArc ρ).Simple := by
  intro a ha b hb h
  have hL := clock_openingArc_pos hρ
  have hrep : (openingArc ρ).rep = N4_3Rep.q (openingArcRaw ρ) hL := by
    rw [openingArc_eq]; exact N6_3.rep_ofRaw _ hL
  have h' : (openingArc ρ).rep ⟨a, ha⟩ = (openingArc ρ).rep ⟨b, hb⟩ := by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact h
  obtain ⟨ua, hua⟩ := N4_3Rep.Phi_surj (openingArcRaw ρ) hL ⟨a, ha⟩
  obtain ⟨ub, hub⟩ := N4_3Rep.Phi_surj (openingArcRaw ρ) hL ⟨b, hb⟩
  rw [← hua, ← hub, hrep, N4_3Rep.q_Phi, N4_3Rep.q_Phi] at h'
  have e := injective_openingArcRaw hρ h'
  have e2 : (⟨a, ha⟩ : I) = ⟨b, hb⟩ := by rw [← hua, ← hub, e]
  exact congrArg Subtype.val e2

private theorem openingArc_start (ρ : ℝ) : (openingArc ρ).start = realPt (-ρ) := by
  rw [openingArc_eq, N4_3Rep.start_ofRaw]
  show pt (openingArcF ρ 0) = pt ((-ρ : ℝ) : ℂ)
  rw [openingArcF_zero, Complex.ofReal_neg]

private theorem openingArc_finish (ρ : ℝ) : (openingArc ρ).finish = realPt ρ := by
  rw [openingArc_eq, N4_3Rep.finish_ofRaw]
  show pt (openingArcF ρ 1) = pt (ρ : ℂ)
  rw [openingArcF_one]

private theorem openingArc_trace (ρ : ℝ) : (openingArc ρ).trace = range (openingArcRaw ρ) := by
  rw [openingArc_eq]; exact N15_3G1Cut.trace_ofRaw _

theorem mem_openingArc_trace {ρ : ℝ} {x : Sph} (hx : x ∈ (openingArc ρ).trace) :
    ∃ s ∈ I, x = pt (openingArcF ρ s) := by
  rw [openingArc_trace] at hx
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u, u.2, rfl⟩

theorem pt_mem_openingArc_trace {ρ : ℝ} {z : ℂ} (hz : ‖z‖ = ρ) (hz' : 0 ≤ z.im) :
    pt z ∈ (openingArc ρ).trace := by
  obtain ⟨s, hs, rfl⟩ := exists_openingArcF hz hz'
  rw [openingArc_trace]
  exact ⟨⟨s, hs⟩, rfl⟩

private theorem openingArc_openTrace {ρ : ℝ} (hρ : 0 < ρ) : (openingArc ρ).openTrace ⊆ half := by
  rintro _ ⟨s, hs, rfl⟩
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  rw [show s = ((⟨s, hsI⟩ : I) : ℝ) from rfl, N17_2Chart.run_coe]
  obtain ⟨t, ht, -, -, h0, h1⟩ := openingArc_rep hρ ⟨s, hsI⟩
  rw [ht]
  have ht0 : (t : ℝ) ≠ 0 := fun e => by
    have := congrArg Subtype.val (h0 (Subtype.ext e)); simp at this; linarith [hs.1]
  have ht1 : (t : ℝ) ≠ 1 := fun e => by
    have := congrArg Subtype.val (h1 (Subtype.ext e)); simp at this; linarith [hs.2]
  exact ⟨openingArcF ρ t, openingArcF_im_pos hρ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
    lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩

private theorem openingArc_psc {ρ : ℝ} (hρ : 0 < ρ) : PieceSmoothCrosscut (openingArc ρ) := by
  refine ⟨⟨openingArc_simple hρ, openingArc_openTrace hρ, ?_, ?_⟩, openingArcF ρ,
    (continuous_openingArcF ρ).continuousOn, injOn_openingArcF hρ, rfl,
    ⟨1, fun i => (i : ℝ), Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one,
      fun _ _ => (contDiff_openingArcF ρ).contDiffOn⟩, ?_, ?_⟩
  · rw [openingArc_start]; exact N17_2Far.pt_real_mem _
  · rw [openingArc_finish]; exact N17_2Far.pt_real_mem _
  · rw [derivWithin_openingArcF ρ ⟨le_rfl, zero_le_one⟩, openingArcF_zero]
    simp [hρ.ne', Real.pi_ne_zero]
  · rw [derivWithin_openingArcF ρ ⟨zero_le_one, le_rfl⟩, openingArcF_one]
    simp [hρ.ne', Real.pi_ne_zero]

private def cdiskLocal (ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ}

private theorem isCompact_cdiskLocal (ρ : ℝ) : IsCompact (cdiskLocal ρ) := by
  refine (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2

private theorem halfDisk_sub_cdiskLocal (ρ : ℝ) : halfDisk ρ ⊆ cdiskLocal ρ := fun z hz => by
  obtain ⟨h1, h2⟩ := mem_halfDisk_local.1 hz
  rw [Metric.mem_ball, dist_zero_right] at h2
  exact ⟨h1.le, h2.le⟩

private theorem cdiskLocal_sub_closure {ρ : ℝ} (hρ : 0 < ρ) : cdiskLocal ρ ⊆ closure (halfDisk ρ) := by
  intro z hz
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  set w : ℕ → ℂ := fun n => z + (ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I - z) with hw
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]; simp only; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hmem : ∀ n, w n ∈ halfDisk ρ := fun n => by
    have e : w n = ((1 - ε n : ℝ) : ℂ) * z + (ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I) := by
      rw [hw]; push_cast; ring
    refine mem_halfDisk_local.2 ⟨?_, ?_⟩
    · rw [e]
      simp only [Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_I_im,
        Complex.ofReal_re]
      nlinarith [hz.1, hεpos n, hεle n]
    · rw [Metric.mem_ball, dist_zero_right, e]
      calc ‖((1 - ε n : ℝ) : ℂ) * z + (ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I)‖
          ≤ ‖((1 - ε n : ℝ) : ℂ) * z‖ + ‖(ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I)‖ := norm_add_le _ _
        _ = (1 - ε n) * ‖z‖ + ε n * (ρ / 2) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith [hεle n]),
            Real.norm_of_nonneg (hεpos n).le, Real.norm_of_nonneg (by linarith)]
        _ < ρ := by nlinarith [hz.2, hεpos n, hεle n]
  have hlim : Tendsto w atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ => (ε n : ℂ)) atTop (𝓝 0) := by
      have h1 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    have h3 := (tendsto_const_nhds (x := z)).add (h0.mul (tendsto_const_nhds
      (x := ((ρ / 2 : ℝ) : ℂ) * Complex.I - z)))
    rw [zero_mul, add_zero] at h3
    exact h3
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

private theorem onSphere_hCap_local (ρ : ℝ) : onSphere (hCap ρ) = pt '' halfDisk ρ := by
  show pt '' interior (halfDisk ρ) = _
  rw [(isOpen_halfDisk_local ρ).interior_eq]

private theorem closure_semi_local {ρ : ℝ} (hρ : 0 < ρ) :
    closure (pt '' halfDisk ρ) = pt '' cdiskLocal ρ := by
  refine Subset.antisymm (closure_minimal (image_mono (halfDisk_sub_cdiskLocal ρ))
    ((isCompact_cdiskLocal ρ).image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono (cdiskLocal_sub_closure hρ)).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)

private theorem pt_mem_halfDisk_iff_local {ρ : ℝ} {z : ℂ} :
    pt z ∈ pt '' halfDisk ρ ↔ z ∈ halfDisk ρ :=
  ⟨fun ⟨w, hw, he⟩ => (OnePoint.coe_injective he) ▸ hw, fun h => ⟨z, h, rfl⟩⟩

private theorem frontier_semi_local {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (pt '' halfDisk ρ) = (openingArc ρ).trace ∪ realPt '' Icc (-ρ) ρ := by
  rw [frontier, closure_semi_local hρ, (isOpen_pt_image_local (isOpen_halfDisk_local ρ)).interior_eq]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
    rw [pt_mem_halfDisk_iff_local, mem_halfDisk_local, Metric.mem_ball, dist_zero_right] at hzS
    by_cases hn : ‖z‖ = ρ
    · exact Or.inl (pt_mem_openingArc_trace hn hz.1)
    · have hlt : ‖z‖ < ρ := lt_of_le_of_ne hz.2 hn
      have him : z.im = 0 := le_antisymm (not_lt.1 fun h => hzS ⟨h, hlt⟩) hz.1
      refine Or.inr ⟨z.re, ⟨?_, ?_⟩, ?_⟩
      · have := Complex.abs_re_le_norm z; linarith [neg_abs_le z.re]
      · exact (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.2)
      · show pt (z.re : ℂ) = pt z
        congr 1; exact Complex.ext rfl (by simp [him])
  · rintro (hx | ⟨y, hy, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := mem_openingArc_trace hx
      refine ⟨⟨openingArcF ρ s, ⟨openingArcF_im_nonneg hρ.le hs, (norm_openingArcF hρ.le s).le⟩, rfl⟩,
        fun h => ?_⟩
      rw [pt_mem_halfDisk_iff_local, mem_halfDisk_local, Metric.mem_ball, dist_zero_right,
        norm_openingArcF hρ.le] at h
      exact lt_irrefl ρ h.2
    · refine ⟨⟨(y : ℂ), ⟨by simp, ?_⟩, rfl⟩, fun h => ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hy
      · rw [show realPt y = pt (y : ℂ) from rfl, pt_mem_halfDisk_iff_local, mem_halfDisk_local] at h
        simp at h

private theorem pole_not_mem_closure_local {ρ : ℝ} (hρ : 0 < ρ) :
    pole ∉ closure (onSphere (hCap ρ)) := by
  rw [onSphere_hCap_local, closure_semi_local hρ]
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

private theorem isComp_semi_local {ρ : ℝ} (hρ : 0 < ρ) :
    IsComp (half \ (openingArc ρ).trace) (onSphere (hCap ρ)) := by
  rw [onSphere_hCap_local]
  set S := pt '' halfDisk ρ
  set T := pt '' (QuantumZipper.H ∩ {z : ℂ | ρ < ‖z‖})
  set A := half \ (openingArc ρ).trace
  have hz0 : ((ρ / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk ρ := by
    refine mem_halfDisk_local.2 ⟨by simp; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  set x0 := pt (((ρ / 2 : ℝ) : ℂ) * Complex.I)
  have hx0S : x0 ∈ S := ⟨_, hz0, rfl⟩
  have hSA : S ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_halfDisk_local.1 hz
    refine ⟨⟨z, h1, rfl⟩, fun h => ?_⟩
    obtain ⟨s, -, hs⟩ := mem_openingArc_trace h
    have e := OnePoint.coe_injective hs
    rw [Metric.mem_ball, dist_zero_right, e, norm_openingArcF hρ.le] at h2
    exact lt_irrefl ρ h2
  have hAST : A ⊆ S ∪ T := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
    have hzim : 0 < z.im := hz
    rcases lt_trichotomy ‖z‖ ρ with h | h | h
    · exact Or.inl ⟨z, mem_halfDisk_local.2 ⟨hzim, by rw [Metric.mem_ball, dist_zero_right]; exact h⟩, rfl⟩
    · exact absurd (pt_mem_openingArc_trace h hzim.le) hzt
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
  have hSo : IsOpen S := isOpen_pt_image_local (isOpen_halfDisk_local ρ)
  have hTo : IsOpen T := isOpen_pt_image_local
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm))
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have e := OnePoint.coe_injective he
    obtain ⟨-, h2⟩ := mem_halfDisk_local.1 hz
    rw [Metric.mem_ball, dist_zero_right, ← e] at h2
    exact lt_asymm h2 hw.2
  have hSc : IsPreconnected S := by
    have hconv : Convex ℝ (halfDisk ρ) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 ρ)
    exact hconv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hx0A := hSA hx0S
  refine ⟨x0, hx0A, Subset.antisymm (hSc.subset_connectedComponentIn hx0S hSA) ?_⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hTo hST
    ((connectedComponentIn_subset A x0).trans hAST)
    ⟨x0, mem_connectedComponentIn hx0A, hx0S⟩

/-- Half-disk cap of radius `ρ`. -/
def openingSemiCap (ρ : ℝ) : Cap := ⟨-ρ, ρ, openingArc ρ, hCap ρ⟩

theorem openingSemiCap_valid {ρ : ℝ} (hρ : 0 < ρ) : (openingSemiCap ρ).valid := by
  refine ⟨neg_lt_zero.2 hρ, hρ, openingArc_psc hρ, openingArc_start ρ, openingArc_finish ρ,
    isComp_semi_local hρ, ?_, pole_not_mem_closure_local hρ⟩
  show frontier (onSphere (hCap ρ)) = (openingArc ρ).trace ∪ realPt '' Icc (-ρ) ρ
  rw [onSphere_hCap_local]
  exact frontier_semi_local hρ

theorem openingSemiCap_within {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h : ρ₁ < ρ₂) :
    (openingSemiCap ρ₁).within (openingSemiCap ρ₂) := by
  refine ⟨neg_lt_neg h, h, ?_, ?_⟩
  · show onSphere (hCap ρ₁) ⊆ onSphere (hCap ρ₂)
    rw [onSphere_hCap_local, onSphere_hCap_local]
    exact image_mono fun z hz => ⟨hz.1, Metric.ball_subset_ball h.le hz.2⟩
  · show Disjoint (closure (onSphere (hCap ρ₁))) (openingArc ρ₂).trace
    rw [onSphere_hCap_local, closure_semi_local h₁, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz2
    obtain ⟨s, -, hs⟩ := mem_openingArc_trace hz2
    have e := OnePoint.coe_injective hs
    have := hz.2
    rw [e, norm_openingArcF (h₁.trans h).le] at this
    linarith

/-- Concentric nested half-disks with three radii `a < b < c`. -/
def openingDiskNest (a b c : ℝ) : Nest :=
  ⟨openingSemiCap a, openingSemiCap b, openingSemiCap c⟩

theorem openingDiskNest_valid {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (openingDiskNest a b c).valid :=
  ⟨openingSemiCap_valid ha, openingSemiCap_valid (ha.trans hab),
    openingSemiCap_valid (ha.trans (hab.trans hbc)),
    openingSemiCap_within ha hab, openingSemiCap_within (ha.trans hab) hbc⟩

/-! ### Outer-circle stopping time and reference graph -/

/-- On any curve in `closure half` starting at `pt 0`, first entry into `outerCircle R`
coincides with first hit of the semicircular arc of radius `R`. -/
theorem firstTime_outerCircle_eq_arc {R : ℝ} (hR : 0 < R) {c : Curve}
    (hstart : c.start = pt 0) (htrace : c.trace ⊆ closure half) :
    c.firstTime (outerCircle R) = c.firstTime (openingArc R).trace := by
  have hrep_cont : Continuous c.run := N17_2Window.continuous_run c
  have harc_sub : (openingArc R).trace ⊆ outerCircle R := by
    rintro p hp
    obtain ⟨s, -, hs⟩ := mem_openingArc_trace hp
    rw [← hs]
    intro hmem
    obtain ⟨z, hz, he⟩ := hmem
    have hze := OnePoint.coe_injective he
    rw [← hze, Metric.mem_ball, dist_zero_right, norm_openingArcF hR.le] at hz
    exact lt_irrefl _ hz
  have hle : c.firstTime (outerCircle R) ≤ c.firstTime (openingArc R).trace := by
    unfold Curve.firstTime
    apply csInf_le_csInf
    · exact ⟨0, fun t ht => by rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩
    · exact ⟨1, mem_insert _ _⟩
    · intro t ht
      rcases ht with rfl | ⟨htu, htm⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨htu, harc_sub htm⟩
  by_cases hne : ({t ∈ unitInterval | c.run t ∈ outerCircle R}).Nonempty
  · set S := {t ∈ unitInterval | c.run t ∈ outerCircle R}
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hS_le1 : ∀ t ∈ S, t ≤ 1 := fun t ht => ht.1.2
    have ht0_eq : c.firstTime (outerCircle R) = sInf S := by
      unfold Curve.firstTime
      apply le_antisymm
      · exact csInf_le_csInf ⟨0, fun t ht => by rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩
          hne (subset_insert _ _)
      · apply le_csInf ⟨1, mem_insert _ _⟩
        intro t ht
        rcases ht with rfl | ht
        · obtain ⟨s, hs⟩ := hne
          exact (csInf_le hS_bdd hs).trans (hS_le1 s hs)
        · exact csInf_le hS_bdd ht
    set t₀ := c.firstTime (outerCircle R)
    have ht0_mem : t₀ ∈ unitInterval := by
      have hlb : (0 : ℝ) ≤ t₀ := le_csInf ⟨1, mem_insert _ _⟩ fun t ht => by
        rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1
      have hub : t₀ ≤ 1 := csInf_le ⟨0, fun t ht => by
        rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩ (mem_insert _ _)
      exact ⟨hlb, hub⟩
    have hcl_out : IsClosed (outerCircle R) := by
      unfold outerCircle
      exact (isOpen_pt_image_local isOpen_ball).isClosed_compl
    have ht0_in : c.run t₀ ∈ outerCircle R := by
      have hcl : t₀ ∈ closure S := ht0_eq ▸ csInf_mem_closure hne hS_bdd
      exact (hcl_out.preimage hrep_cont).closure_subset_iff.2 (fun t ht => ht.2) hcl
    have ht0_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht0_mem.1 with h0 | hpos
      · exfalso
        rw [← h0] at ht0_in
        exact ht0_in ⟨0, mem_ball_self hR, hstart.symm⟩
      · exact hpos
    have ht0_cl_ball : c.run t₀ ∈ closure (pt '' Metric.ball (0 : ℂ) R) := by
      have hseq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * t₀) atTop (𝓝 t₀) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        simpa only [one_mul] using h1.mul_const t₀
      refine mem_closure_of_tendsto (hrep_cont.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
      have hfac_lt : (1 - 1 / ((n : ℝ) + 2)) * t₀ < t₀ := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      have hfac_mem : (1 - 1 / ((n : ℝ) + 2)) * t₀ ∈ unitInterval := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact ⟨mul_nonneg (by linarith) ht0_mem.1, hfac_lt.le.trans ht0_mem.2⟩
      by_contra hnot
      have hout : c.run ((1 - 1 / ((n : ℝ) + 2)) * t₀) ∈ outerCircle R := hnot
      have hge : t₀ ≤ (1 - 1 / ((n : ℝ) + 2)) * t₀ :=
        csInf_le ⟨0, fun t ht => by rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩
          (mem_insert_of_mem _ ⟨hfac_mem, hout⟩)
      linarith
    have hcl_eq : closure (pt '' Metric.ball (0 : ℂ) R) = pt '' Metric.closedBall (0 : ℂ) R := by
      have hcomp : IsCompact (pt '' Metric.closedBall (0 : ℂ) R) :=
        (isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe
      refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed) ?_
      rw [← closure_ball (0 : ℂ) hR.ne']
      exact image_closure_subset_closure_image OnePoint.continuous_coe
    rw [hcl_eq] at ht0_cl_ball
    obtain ⟨z, hz_cb, hzt0⟩ := ht0_cl_ball
    have hznorm_ge : R ≤ ‖z‖ := by
      by_contra! hlt
      exact ht0_in ⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hzt0⟩
    have hznorm_eq : ‖z‖ = R :=
      le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb) hznorm_ge
    have hzim : 0 ≤ z.im := by
      have htr := htrace ⟨t₀, ht0_mem, rfl⟩
      rw [← hzt0] at htr
      have hcl_H : closure (pt '' QuantumZipper.H) ⊆ insert pole (pt '' {u : ℂ | 0 ≤ u.im}) := by
        refine closure_minimal ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact mem_insert_of_mem _ ⟨u, (show 0 < u.im from hu).le, rfl⟩
        · rw [← isOpen_compl_iff]
          have heq : (insert pole (pt '' {u : ℂ | 0 ≤ u.im}))ᶜ = pt '' {u : ℂ | u.im < 0} := by
            ext p
            induction p using OnePoint.rec with
            | infty => simp [pole, pt]
            | coe u =>
              simp only [mem_compl_iff, mem_insert_iff, OnePoint.coe_ne_infty, false_or,
                mem_image, pt, OnePoint.coe_inj, exists_eq_right, mem_setOf_eq, not_le]
          rw [heq]
          exact isOpen_pt_image_local (isOpen_lt Complex.continuous_im continuous_const)
      rcases mem_insert_iff.1 (hcl_H htr) with h1 | ⟨u, hu, he⟩
      · exact (OnePoint.coe_ne_infty z h1).elim
      · exact OnePoint.coe_injective he ▸ hu
    have hz_arc : c.run t₀ ∈ (openingArc R).trace := by
      rw [← hzt0]
      exact pt_mem_openingArc_trace hznorm_eq hzim
    have hge : c.firstTime (openingArc R).trace ≤ t₀ :=
      csInf_le ⟨0, fun t ht => by rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩
        (mem_insert_of_mem _ ⟨ht0_mem, hz_arc⟩)
    exact le_antisymm hle hge
  · rw [not_nonempty_iff_eq_empty] at hne
    have hne' : {t ∈ unitInterval | c.run t ∈ (openingArc R).trace} = ∅ :=
      eq_empty_of_subset_empty (hne ▸ fun t ht => ⟨ht.1, harc_sub ht.2⟩)
    unfold Curve.firstTime
    rw [hne, hne']

/-- Every valid opening has a measurable graph recovering the stopped reference curve
from the 2R half-disk field restriction under `o.reference q`. -/
theorem exists_reference_graph {q : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid) :
    ∃ G : Fld (hCap (2 * o.R)) → Curve, Measurable G ∧
      ∀ᵐ x ∂o.reference q, G x.2 = x.1 := by
  have hR : 0 < o.R := hv.2.1
  have hleg : o.word.legal := opening_word_legal hv
  have hready : o.word.ready := N5_2.ready_of_legal hleg
  let N : Nest := openingDiskNest o.R (3 * o.R / 2) (7 * o.R / 4)
  have hN : N.valid := openingDiskNest_valid hR (by linarith) (by linarith)
  let A : Launch := N4_6.idLaunch o.word
  have hA : A.valid N := N4_6.idLaunch_valid hN hready
  have hmatch : A.matchesOn N q A := N4_6.idLaunch_matches N q o.word
  have h41 := (N4_1.n4_1_of hq (fun N' A' B' hN' hA' hB' hAB' =>
    N4_1.experiment_equiv_actual_record hq hN' hA' hB' hAB') (N4_1.corridor_clause q)).1
  obtain ⟨G₀, hG₀m, hAgree, -⟩ := (h41 N A A hN hA hA hmatch).2
  have hsub_mid : N.middle.inside ≤ hCap (2 * o.R) := by
    change interior (halfDisk (3 * o.R / 2)) ⊆ interior (halfDisk (2 * o.R))
    exact interior_mono fun z hz => ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
  have hsub_h : hCap (2 * o.R) ≤ hWin := fun z hz => (mem_of_points_hCap hz).1
  let G : Fld (hCap (2 * o.R)) → Curve := fun h => G₀ (restrictField N.middle.inside h)
  have hGm : Measurable G := hG₀m.comp (N25_2.measurable_restrictField hsub_mid)
  refine ⟨G, hGm, ?_⟩
  have hFmeas : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2)) (paired q o.word) := by
    have h1 : AEMeasurable (fun x : Curve × HField => x.1.through (outerCircle o.R)) (paired q o.word) := by
      have hseg := (N4_1.aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
      refine hseg.congr ?_
      filter_upwards [N4_1.ae_paired_geom hq hleg.1] with x hg
      change A.segment N x.1 = x.1.through (outerCircle o.R)
      rw [N4_6.segment_id hN hready hg.1 hg.2]
      unfold Curve.through
      rw [firstTime_outerCircle_eq_arc hR hg.1 hg.2]
      rfl
    have h2 : Measurable (fun x : Curve × HField => restrictField (hCap (2 * o.R)) x.2) :=
      (N25_2.measurable_restrictField hsub_h).comp measurable_snd
    exact h1.prodMk h2.aemeasurable
  have hEqMeas : MeasurableSet {y : Curve × Fld (hCap (2 * o.R)) | G y.2 = y.1} :=
    measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst
  rw [Opening.reference, ae_map_iff hFmeas hEqMeas]
  filter_upwards [hAgree.1, N4_1.ae_paired_geom hq hleg.1] with x hAx hg
  change G (restrictField (hCap (2 * o.R)) x.2) = x.1.through (outerCircle o.R)
  have hres : restrictField N.middle.inside (restrictField (hCap (2 * o.R)) x.2) = A.localField N q x.2 := by
    rw [N4_6.localField_id hN q o.word x.2]
    exact N21_2.restrictField_trans hsub_mid hsub_h x.2
  have hseg : A.segment N x.1 = x.1.through (outerCircle o.R) := by
    rw [N4_6.segment_id hN hready hg.1 hg.2]
    unfold Curve.through
    rw [firstTime_outerCircle_eq_arc hR hg.1 hg.2]
    rfl
  dsimp only [G]
  rw [hres, hAx, hseg]

/-- Any measure equivalent to `o.reference q` automatically satisfies `o.Law q`. -/
theorem law_of_equivalent {q : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J' : Measure (Curve × Fld (hCap (2 * o.R)))} (hEq : Equivalent J' (o.reference q)) :
    o.Law q J' := by
  obtain ⟨G, hGm, hGref⟩ := exists_reference_graph hq hv
  exact ⟨hEq, G, hGm, hEq.1.ae_le hGref, hGref⟩

end IGBlueprint.Lib.N24_1
