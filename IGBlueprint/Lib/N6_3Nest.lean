import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N26_2

/-!
# Node 6.3: a valid nest of half-disk caps

For `ρ > 0` the cap `semiCap ρ` has the upper semicircle of radius `ρ` as its edge
(`arc ρ`, run from `-ρ` to `ρ`) and the half disk `hCap ρ` as its inside. It is a valid cap
(`semiCap_valid`), caps of smaller radius lie within caps of larger radius (`semiCap_within`),
and `semiNest ρ` (radii `ρ`, `2ρ`, `3ρ`) is a valid nest (`semiNest_valid`).

This is the nest of the open launch `SegLaunch` (N6_3Open).
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N6_3Nest

open IGBlueprint

local notation "I" => unitInterval

/-! ### The upper semicircle -/

/-- The upper semicircle of radius `ρ`, from `-ρ` (at `0`) to `ρ` (at `1`). -/
def arcF (ρ s : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (((π * (1 - s) : ℝ) : ℂ) * Complex.I)

theorem arcF_re (ρ s : ℝ) : (arcF ρ s).re = ρ * Real.cos (π * (1 - s)) := by
  rw [arcF, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem arcF_im (ρ s : ℝ) : (arcF ρ s).im = ρ * Real.sin (π * (1 - s)) := by
  rw [arcF, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem norm_arcF {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) : ‖arcF ρ s‖ = ρ := by
  rw [arcF, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

theorem arcF_zero (ρ : ℝ) : arcF ρ 0 = -(ρ : ℂ) := by
  simp [arcF, Complex.exp_pi_mul_I]

theorem arcF_one (ρ : ℝ) : arcF ρ 1 = (ρ : ℂ) := by
  simp [arcF]

theorem continuous_arcF (ρ : ℝ) : Continuous (arcF ρ) :=
  continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const))

theorem hasDerivAt_arcF (ρ s : ℝ) :
    HasDerivAt (arcF ρ) (arcF ρ s * (-(π : ℂ) * Complex.I)) s := by
  have h1 : HasDerivAt (fun x : ℝ => π * (1 - x)) (-π) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).const_mul π
  have h4 := ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (ρ : ℂ)
  refine h4.congr_deriv ?_
  rw [arcF, Complex.ofReal_neg]
  ring

theorem contDiff_arcF (ρ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (arcF ρ) := by
  have h1 : ContDiff ℝ n (fun x : ℝ => (((π * (1 - x) : ℝ) : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul contDiff_const
  exact contDiff_const.mul (Complex.contDiff_exp.comp h1)

theorem derivWithin_arcF (ρ : ℝ) {s : ℝ} (hs : s ∈ I) :
    derivWithin (arcF ρ) I s = arcF ρ s * (-(π : ℂ) * Complex.I) :=
  (hasDerivAt_arcF ρ s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

theorem mem_Icc_pi {s : ℝ} (hs : s ∈ I) : π * (1 - s) ∈ Icc 0 π := by
  obtain ⟨h0, h1⟩ := hs
  constructor
  · exact mul_nonneg Real.pi_pos.le (by linarith)
  · nlinarith [Real.pi_pos]

theorem injOn_arcF {ρ : ℝ} (hρ : 0 < ρ) : InjOn (arcF ρ) I := by
  intro a ha b hb h
  have hre := congrArg Complex.re h
  rw [arcF_re, arcF_re] at hre
  have hc : Real.cos (π * (1 - a)) = Real.cos (π * (1 - b)) :=
    mul_left_cancel₀ hρ.ne' hre
  have := Real.injOn_cos (mem_Icc_pi ha) (mem_Icc_pi hb) hc
  have hπ := Real.pi_pos
  nlinarith [this]

theorem arcF_im_pos {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < (arcF ρ s).im := by
  rw [arcF_im]
  refine mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos Real.pi_pos (by linarith [hs.2])
  · nlinarith [Real.pi_pos, hs.1]

theorem arcF_im_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {s : ℝ} (hs : s ∈ I) : 0 ≤ (arcF ρ s).im := by
  rw [arcF_im]
  have h := mem_Icc_pi hs
  exact mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)

theorem exists_arcF {ρ : ℝ} {z : ℂ} (hz : ‖z‖ = ρ) (hz' : 0 ≤ z.im) :
    ∃ s ∈ I, arcF ρ s = z := by
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz'
  have haπ : Complex.arg z ≤ π := Complex.arg_le_pi z
  refine ⟨1 - Complex.arg z / π, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_nonneg, div_le_one hπ]; exact haπ
  · have : 0 ≤ Complex.arg z / π := div_nonneg ha0 hπ.le
    linarith
  · have e : π * (1 - (1 - Complex.arg z / π)) = Complex.arg z := by field_simp; ring
    rw [arcF, e, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z

/-! ### The semicircle as a curve -/

def arcRaw (ρ : ℝ) : RawCurve :=
  ⟨fun u => pt (arcF ρ u), OnePoint.continuous_coe.comp ((continuous_arcF ρ).comp
    continuous_subtype_val)⟩

theorem arcRaw_apply (ρ : ℝ) (u : I) : arcRaw ρ u = pt (arcF ρ u) := rfl

/-- The edge of the cap. -/
def arc (ρ : ℝ) : Curve := Curve.ofFun (pt ∘ arcF ρ)

theorem arc_eq (ρ : ℝ) : arc ρ = Curve.ofRaw (arcRaw ρ) := N17_2Chart.ofFun_eq fun _ => rfl

theorem injective_arcRaw {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (arcRaw ρ) :=
  fun a b h => Subtype.ext (injOn_arcF hρ a.2 b.2 (OnePoint.coe_injective h))

theorem clock_arc_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < Curve.clock (arcRaw ρ) 1 :=
  N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (injective_arcRaw hρ h)

/-- Every time of the representative is a time of the raw semicircle, with the same ends. -/
theorem arc_rep {ρ : ℝ} (hρ : 0 < ρ) (s : I) :
    ∃ t : I, (arc ρ).rep s = arcRaw ρ t ∧ (s = 0 → t = 0) ∧ (s = 1 → t = 1) ∧
      (t = 0 → s = 0) ∧ (t = 1 → s = 1) := by
  set p := arcRaw ρ
  have hL := clock_arc_pos hρ
  obtain ⟨t, rfl⟩ := N4_3Rep.Phi_surj p hL s
  have hrep : (arc ρ).rep = N4_3Rep.q p hL := by rw [arc_eq]; exact N6_3.rep_ofRaw p hL
  refine ⟨t, by rw [hrep, N4_3Rep.q_Phi], fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← N4_3Rep.Phi_zero p hL] at h
    exact injective_arcRaw hρ (N4_3Rep.eq_of_Phi_eq p hL h)
  · rw [← N4_3Rep.Phi_one p hL] at h
    exact injective_arcRaw hρ (N4_3Rep.eq_of_Phi_eq p hL h)
  · rw [h]; exact N4_3Rep.Phi_zero p hL
  · rw [h]; exact N4_3Rep.Phi_one p hL

theorem arc_simple {ρ : ℝ} (hρ : 0 < ρ) : (arc ρ).Simple := by
  intro a ha b hb h
  have hL := clock_arc_pos hρ
  have hrep : (arc ρ).rep = N4_3Rep.q (arcRaw ρ) hL := by rw [arc_eq]; exact N6_3.rep_ofRaw _ hL
  have h' : (arc ρ).rep ⟨a, ha⟩ = (arc ρ).rep ⟨b, hb⟩ := by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact h
  obtain ⟨ua, hua⟩ := N4_3Rep.Phi_surj (arcRaw ρ) hL ⟨a, ha⟩
  obtain ⟨ub, hub⟩ := N4_3Rep.Phi_surj (arcRaw ρ) hL ⟨b, hb⟩
  rw [← hua, ← hub, hrep, N4_3Rep.q_Phi, N4_3Rep.q_Phi] at h'
  have e := injective_arcRaw hρ h'
  have e2 : (⟨a, ha⟩ : I) = ⟨b, hb⟩ := by rw [← hua, ← hub, e]
  exact congrArg Subtype.val e2

theorem arc_start (ρ : ℝ) : (arc ρ).start = realPt (-ρ) := by
  rw [arc_eq, N4_3Rep.start_ofRaw, arcRaw_apply]
  show pt (arcF ρ 0) = pt ((-ρ : ℝ) : ℂ)
  rw [arcF_zero, Complex.ofReal_neg]

theorem arc_finish (ρ : ℝ) : (arc ρ).finish = realPt ρ := by
  rw [arc_eq, N4_3Rep.finish_ofRaw, arcRaw_apply]
  show pt (arcF ρ 1) = pt (ρ : ℂ)
  rw [arcF_one]

theorem arc_trace (ρ : ℝ) : (arc ρ).trace = range (arcRaw ρ) := by
  rw [arc_eq]; exact N15_3G1Cut.trace_ofRaw _

theorem mem_arc_trace {ρ : ℝ} {x : Sph} (hx : x ∈ (arc ρ).trace) :
    ∃ s ∈ I, x = pt (arcF ρ s) := by
  rw [arc_trace] at hx
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u, u.2, rfl⟩

theorem pt_mem_arc_trace {ρ : ℝ} {z : ℂ} (hz : ‖z‖ = ρ) (hz' : 0 ≤ z.im) :
    pt z ∈ (arc ρ).trace := by
  obtain ⟨s, hs, rfl⟩ := exists_arcF hz hz'
  rw [arc_trace]
  exact ⟨⟨s, hs⟩, rfl⟩

theorem arc_openTrace {ρ : ℝ} (hρ : 0 < ρ) : (arc ρ).openTrace ⊆ half := by
  rintro _ ⟨s, hs, rfl⟩
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  rw [show s = ((⟨s, hsI⟩ : I) : ℝ) from rfl, N17_2Chart.run_coe]
  obtain ⟨t, ht, -, -, h0, h1⟩ := arc_rep hρ ⟨s, hsI⟩
  rw [ht]
  have ht0 : (t : ℝ) ≠ 0 := fun e => by
    have := congrArg Subtype.val (h0 (Subtype.ext e)); simp at this; linarith [hs.1]
  have ht1 : (t : ℝ) ≠ 1 := fun e => by
    have := congrArg Subtype.val (h1 (Subtype.ext e)); simp at this; linarith [hs.2]
  exact ⟨arcF ρ t, arcF_im_pos hρ ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
    lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩

theorem arc_psc {ρ : ℝ} (hρ : 0 < ρ) : PieceSmoothCrosscut (arc ρ) := by
  refine ⟨⟨arc_simple hρ, arc_openTrace hρ, ?_, ?_⟩, arcF ρ, (continuous_arcF ρ).continuousOn,
    injOn_arcF hρ, rfl, ⟨1, fun i => (i : ℝ), Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one,
      fun _ _ => (contDiff_arcF ρ).contDiffOn⟩, ?_, ?_⟩
  · rw [arc_start]; exact N17_2Far.pt_real_mem _
  · rw [arc_finish]; exact N17_2Far.pt_real_mem _
  · rw [derivWithin_arcF ρ ⟨le_rfl, zero_le_one⟩, arcF_zero]
    simp [hρ.ne', Real.pi_ne_zero]
  · rw [derivWithin_arcF ρ ⟨zero_le_one, le_rfl⟩, arcF_one]
    simp [hρ.ne', Real.pi_ne_zero]

/-! ### The half disk on the sphere -/

/-- The closed half disk. -/
def cdisk (ρ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ ρ}

theorem isCompact_cdisk (ρ : ℝ) : IsCompact (cdisk ρ) := by
  refine (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2

theorem halfDisk_sub_cdisk (ρ : ℝ) : halfDisk ρ ⊆ cdisk ρ := fun z hz => by
  obtain ⟨h1, h2⟩ := N26_2.mem_halfDisk.1 hz
  rw [Metric.mem_ball, dist_zero_right] at h2
  exact ⟨h1.le, h2.le⟩

theorem cdisk_sub_closure {ρ : ℝ} (hρ : 0 < ρ) : cdisk ρ ⊆ closure (halfDisk ρ) := by
  intro z hz
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  set w : ℕ → ℂ := fun n => z + (ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I - z) with hw
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]; simp only
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hmem : ∀ n, w n ∈ halfDisk ρ := fun n => by
    have e : w n = ((1 - ε n : ℝ) : ℂ) * z + (ε n : ℂ) * ((ρ / 2 : ℝ) * Complex.I) := by
      rw [hw]; push_cast; ring
    refine N26_2.mem_halfDisk.2 ⟨?_, ?_⟩
    · rw [e]
      simp only [Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_I_im,
        Complex.ofReal_re]
      have := hεpos n
      nlinarith [hz.1, hεle n]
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

theorem onSphere_hCap (ρ : ℝ) : onSphere (hCap ρ) = pt '' halfDisk ρ := by
  show pt '' interior (halfDisk ρ) = _
  rw [(N26_2.isOpen_halfDisk ρ).interior_eq]

theorem isOpen_pt_image {U : Set ℂ} (hU : IsOpen U) : IsOpen (pt '' U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap U hU

theorem closure_semi {ρ : ℝ} (hρ : 0 < ρ) : closure (pt '' halfDisk ρ) = pt '' cdisk ρ := by
  refine Subset.antisymm (closure_minimal (image_mono (halfDisk_sub_cdisk ρ))
    ((isCompact_cdisk ρ).image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono (cdisk_sub_closure hρ)).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem pt_mem_halfDisk_iff {ρ : ℝ} {z : ℂ} : pt z ∈ pt '' halfDisk ρ ↔ z ∈ halfDisk ρ :=
  ⟨fun ⟨w, hw, he⟩ => (OnePoint.coe_injective he) ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem frontier_semi {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (pt '' halfDisk ρ) = (arc ρ).trace ∪ realPt '' Icc (-ρ) ρ := by
  rw [frontier, closure_semi hρ, (isOpen_pt_image (N26_2.isOpen_halfDisk ρ)).interior_eq]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
    rw [pt_mem_halfDisk_iff, N26_2.mem_halfDisk, Metric.mem_ball, dist_zero_right] at hzS
    by_cases hn : ‖z‖ = ρ
    · exact Or.inl (pt_mem_arc_trace hn hz.1)
    · have hlt : ‖z‖ < ρ := lt_of_le_of_ne hz.2 hn
      have him : z.im = 0 := le_antisymm (not_lt.1 fun h => hzS ⟨h, hlt⟩) hz.1
      refine Or.inr ⟨z.re, ⟨?_, ?_⟩, ?_⟩
      · have := Complex.abs_re_le_norm z
        linarith [neg_abs_le z.re]
      · exact (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.2)
      · show pt (z.re : ℂ) = pt z
        congr 1
        exact Complex.ext rfl (by simp [him])
  · rintro (hx | ⟨y, hy, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := mem_arc_trace hx
      refine ⟨⟨arcF ρ s, ⟨arcF_im_nonneg hρ.le hs, (norm_arcF hρ.le s).le⟩, rfl⟩, fun h => ?_⟩
      rw [pt_mem_halfDisk_iff, N26_2.mem_halfDisk, Metric.mem_ball, dist_zero_right,
        norm_arcF hρ.le] at h
      exact lt_irrefl ρ h.2
    · refine ⟨⟨(y : ℂ), ⟨by simp, ?_⟩, rfl⟩, fun h => ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hy
      · rw [show realPt y = pt (y : ℂ) from rfl, pt_mem_halfDisk_iff, N26_2.mem_halfDisk] at h
        simp at h

theorem pole_not_mem_closure {ρ : ℝ} (hρ : 0 < ρ) : pole ∉ closure (onSphere (hCap ρ)) := by
  rw [onSphere_hCap, closure_semi hρ]
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem isComp_semi {ρ : ℝ} (hρ : 0 < ρ) :
    IsComp (half \ (arc ρ).trace) (onSphere (hCap ρ)) := by
  rw [onSphere_hCap]
  set S := pt '' halfDisk ρ with hS
  set T := pt '' (QuantumZipper.H ∩ {z : ℂ | ρ < ‖z‖}) with hT
  set A := half \ (arc ρ).trace with hA
  have hz0 : ((ρ / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk ρ := by
    refine N26_2.mem_halfDisk.2 ⟨by simp; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  set x0 := pt (((ρ / 2 : ℝ) : ℂ) * Complex.I)
  have hx0S : x0 ∈ S := ⟨_, hz0, rfl⟩
  have hSA : S ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := N26_2.mem_halfDisk.1 hz
    refine ⟨⟨z, h1, rfl⟩, fun h => ?_⟩
    obtain ⟨s, -, hs⟩ := mem_arc_trace h
    have e := OnePoint.coe_injective hs
    rw [Metric.mem_ball, dist_zero_right, e, norm_arcF hρ.le] at h2
    exact lt_irrefl ρ h2
  have hAST : A ⊆ S ∪ T := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
    have hzim : 0 < z.im := hz
    rcases lt_trichotomy ‖z‖ ρ with h | h | h
    · exact Or.inl ⟨z, N26_2.mem_halfDisk.2 ⟨hzim, by rw [Metric.mem_ball, dist_zero_right]; exact h⟩,
        rfl⟩
    · exact absurd (pt_mem_arc_trace h hzim.le) hzt
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
  have hSo : IsOpen S := isOpen_pt_image (N26_2.isOpen_halfDisk ρ)
  have hTo : IsOpen T := isOpen_pt_image
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm))
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have e := OnePoint.coe_injective he
    obtain ⟨-, h2⟩ := N26_2.mem_halfDisk.1 hz
    rw [Metric.mem_ball, dist_zero_right, ← e] at h2
    exact lt_asymm h2 hw.2
  have hSc : IsPreconnected S := by
    have hconv : Convex ℝ (halfDisk ρ) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 ρ)
    exact hconv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hx0A := hSA hx0S
  refine ⟨x0, hx0A, Subset.antisymm (hSc.subset_connectedComponentIn hx0S hSA) ?_⟩
  exact (isPreconnected_connectedComponentIn).subset_left_of_subset_union hSo hTo hST
    ((connectedComponentIn_subset A x0).trans hAST)
    ⟨x0, mem_connectedComponentIn hx0A, hx0S⟩

/-! ### The cap and the nest -/

/-- The half-disk cap of radius `ρ`. -/
def semiCap (ρ : ℝ) : Cap := ⟨-ρ, ρ, arc ρ, hCap ρ⟩

theorem semiCap_valid {ρ : ℝ} (hρ : 0 < ρ) : (semiCap ρ).valid := by
  refine ⟨neg_lt_zero.2 hρ, hρ, arc_psc hρ, arc_start ρ, arc_finish ρ, isComp_semi hρ, ?_,
    pole_not_mem_closure hρ⟩
  show frontier (onSphere (hCap ρ)) = (arc ρ).trace ∪ realPt '' Icc (-ρ) ρ
  rw [onSphere_hCap]
  exact frontier_semi hρ

theorem semiCap_within {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h : ρ₁ < ρ₂) :
    (semiCap ρ₁).within (semiCap ρ₂) := by
  refine ⟨neg_lt_neg h, h, ?_, ?_⟩
  · show onSphere (hCap ρ₁) ⊆ onSphere (hCap ρ₂)
    rw [onSphere_hCap, onSphere_hCap]
    exact image_mono fun z hz => ⟨hz.1, Metric.ball_subset_ball h.le hz.2⟩
  · show Disjoint (closure (onSphere (hCap ρ₁))) (arc ρ₂).trace
    rw [onSphere_hCap, closure_semi h₁, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz2
    obtain ⟨s, -, hs⟩ := mem_arc_trace hz2
    have e := OnePoint.coe_injective hs
    have := hz.2
    rw [e, norm_arcF (h₁.trans h).le] at this
    linarith

/-- The nest of half-disk caps of radii `ρ`, `2ρ`, `3ρ`. -/
def semiNest (ρ : ℝ) : Nest := ⟨semiCap ρ, semiCap (2 * ρ), semiCap (3 * ρ)⟩

theorem semiNest_valid {ρ : ℝ} (hρ : 0 < ρ) : (semiNest ρ).valid :=
  ⟨semiCap_valid hρ, semiCap_valid (by linarith), semiCap_valid (by linarith),
    semiCap_within hρ (by linarith), semiCap_within (by linarith) (by linarith)⟩

end IGBlueprint.Lib.N6_3Nest
