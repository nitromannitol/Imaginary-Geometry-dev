import IGBlueprint.Derivatives
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N7_3Pocket

/-!
# Node 9.3, Module 2: Deterministic `sideD` Bound from Ball Avoidance (`N9_3SideDBound`)

Proves that for any simple half-plane chord `c` avoiding the physical ray containing `x ≠ 0`,
if `c.finiteTrace` misses `Metric.ball (x : ℂ) (h * |x|)` (`0 < h < 1`), then
`sideD c x ≤ 4 / h` (`sideD_le_of_not_approaches`).

Proof:
1. Unpack the incident pocket `p := incident c x` via `N7_3Pocket.exists_ispec`.
2. Show the upper half-disk `Metric.ball (x : ℂ) (h * |x|) ∩ H` lies inside `points p.dom`, and
   `F := localCoord (InverseOn p.chart (closure half))` satisfies `IsRealBoundaryConformal F x (h * |x|)`.
3. By Schwarz reflection (`schwarzReflect F`), `G` is holomorphic on `Metric.ball (x : ℂ) (h * |x|)`
   and `s.sign * G` takes values in `Complex.slitPlane` with `s.sign * G x = 1`.
4. Composing with the square-root Cayley map `u ↦ (exp(log u / 2) - 1) / (exp(log u / 2) + 1)`
   maps `Metric.ball (0 : ℂ) 1` holomorphically into itself fixing `0`, so Schwarz's lemma
   (`Complex.norm_deriv_le_one_of_mapsTo_ball`) gives `h * |x| * ‖deriv G x‖ / 4 ≤ 1`,
   hence `sideD c x = |x| * |deriv p.realInv x| ≤ 4 / h`.

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N9_3SideDBound

open IGBlueprint QuantumZipper
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16

/-- For any `u ∈ Complex.slitPlane`, `s := Complex.exp (Complex.log u / 2)` satisfies `0 < s.re`,
`s + 1 ≠ 0`, and `‖(s - 1) / (s + 1)‖ < 1`. -/
theorem norm_sqrt_cayley_lt_one {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    let s := Complex.exp (Complex.log u / 2)
    0 < s.re ∧ s + 1 ≠ 0 ∧ ‖(s - 1) / (s + 1)‖ < 1 := by
  intro s
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have harg : |u.arg| < π := by
    rw [abs_lt]
    refine ⟨Complex.neg_pi_lt_arg u, ?_⟩
    rcases (Complex.arg_le_pi u).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hre : u.re < 0 ∧ u.im = 0 := Complex.arg_eq_pi_iff.1 heq
      rcases hu with h1 | h2
      · linarith [hre.1]
      · exact h2 hre.2
  have hs_re : 0 < s.re := by
    have hre : s.re = Real.exp (Real.log ‖u‖ / 2) * Real.cos (u.arg / 2) := by
      simp only [s, Complex.exp_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.log_re, Complex.log_im]
    rw [hre]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 := abs_lt.1 harg
    exact ⟨by linarith, by linarith⟩
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hnorm : ‖(s - 1) / (s + 1)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs1)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, sub_zero, add_zero]
    nlinarith
  exact ⟨hs_re, hs1, hnorm⟩

/-- **Deterministic `sideD` bound from ball avoidance**:
if `c` is a simple half-plane chord avoiding the ray containing `x ≠ 0`, and `c.finiteTrace`
misses `Metric.ball (x : ℂ) (h * |x|)` (`0 < h < 1`), then `sideD c x ≤ 4 / h`. -/
theorem sideD_le_of_not_approaches {c : Curve} {x h : ℝ}
    (hc : halfChord c) (hsimp : c.Simple) (hx : x ≠ 0)
    (hdisj : Disjoint c.trace (if x < 0 then Side.left else Side.right).physicalRay)
    (hh0 : 0 < h) (hh1 : h < 1)
    (hnot : ¬ (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty) :
    sideD c x ≤ 4 / h := by
  let s : Side := if x < 0 then Side.left else Side.right
  have hx_ray : x ∈ s.ray := by
    dsimp only [s]; split_ifs with hlt
    · show 0 < (-1 : ℝ) * x; linarith
    · push_neg at hlt; show 0 < (1 : ℝ) * x; linarith [lt_of_le_of_ne hlt hx.symm]
  have hsx_eq : s.sign * x = |x| := by
    dsimp only [s]; split_ifs with hlt
    · rw [abs_of_neg hlt]; simp [Side.sign]
    · push_neg at hlt; rw [abs_of_nonneg hlt]; simp [Side.sign]
  have hx_nt : realPt x ∉ c.trace := fun hm =>
    Set.disjoint_left.1 hdisj hm ⟨x, hx_ray, rfl⟩
  -- Unpack `p := incident c x` via `N7_3Pocket.exists_ispec`
  let p : Pocket := incident c x
  have hp_spec : N9_8.ispec c x p :=
    Classical.epsilon_spec (N7_3Pocket.exists_ispec hsimp hc.1 hc.2.1 hc.2.2 hx_nt)
  have hp_of : p.ofChord c := hp_spec.1
  have hp_side : p.side = s := by
    have hmem : realPt x ∈ p.side.physicalRay := hp_of.2.2.2.2.2.1 hp_spec.2.1
    obtain ⟨y, hy, hxy⟩ := hmem
    have hyx : y = x := N4_5D.realPt_inj hxy
    subst hyx
    cases hs : p.side <;> cases hs' : s <;> simp_all [Side.ray, Side.sign] <;> linarith
  have hchart := hp_of.2.2.2.2.1
  have hU_np : pole ∉ onSphere p.dom := fun hm => by
    obtain ⟨w, -, hw⟩ := hm; exact OnePoint.coe_ne_infty w hw
  have hconf := N17_2Chart.conformal hU_np hchart
  -- `p.realInv x = p.side.sign = s.sign`
  have hp_realInv_x : p.realInv x = s.sign := by
    unfold Pocket.realInv
    have hinv : InverseOn p.chart (closure half) (realPt x) = realPt p.side.sign := by
      have hspec := Classical.epsilon_spec
        (p := fun y => y ∈ closure half ∧ p.chart y = realPt x)
        ⟨realPt p.side.sign, N4_5J.realPt_mem_closure _, hp_spec.2.2.1⟩
      exact hchart.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans hp_spec.2.2.1.symm)
    rw [hinv, hp_side]; rfl
  -- Radius `R := h * |x|`, `0 < R < |x|`
  let R : ℝ := h * |x|
  have hR_pos : 0 < R := mul_pos hh0 (abs_pos.2 hx)
  have hR_lt : R < |x| := by nlinarith [abs_pos.2 hx]
  have hIoo_ray : ∀ t : ℝ, |t - x| < R → t ∈ s.ray := fun t ht => by
    have h1 := abs_lt.1 ht
    dsimp only [s]; split_ifs with hlt
    · have habs : |x| = -x := abs_of_neg hlt
      show 0 < (-1 : ℝ) * t; linarith
    · push_neg at hlt
      have habs : |x| = x := abs_of_nonneg hlt
      show 0 < (1 : ℝ) * t; linarith
  -- Upper half-disk `B_half := H ∩ ball x R ⊆ points p.dom`
  have hB_sub : QuantumZipper.H ∩ Metric.ball (x : ℂ) R ⊆ points p.dom := by
    let B_half : Set ℂ := QuantumZipper.H ∩ Metric.ball (x : ℂ) R
    have hB_pc : IsPreconnected B_half :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have hB_disj : B_half ⊆ IGBlueprint.H \ c.finiteTrace := fun z hz =>
      ⟨hz.1, fun hmem => hnot ⟨z, hmem, hz.2⟩⟩
    -- Find a point `z₀ ∈ B_half ∩ points p.dom` by continuity of `p.chart` at `realPt s.sign`
    have hopen_ball : IsOpen (pt '' Metric.ball (x : ℂ) R) :=
      OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hpre := (hchart.1.1.2 (realPt p.side.sign) (N4_5J.realPt_mem_closure _)).preimage_mem_nhdsWithin
      (hopen_ball.mem_nhds (by rw [hp_spec.2.2.1]; exact ⟨(x : ℂ), Metric.mem_ball_self hR_pos, rfl⟩))
    obtain ⟨V, hV_open, hmemV, hVsub⟩ := mem_nhdsWithin.1 hpre
    have hpre_c : pt ⁻¹' V ∈ 𝓝 ((p.side.sign : ℝ) : ℂ) :=
      (OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (hV_open.mem_nhds hmemV)
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 hpre_c
    let u₀ : ℂ := ((p.side.sign : ℝ) : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I
    have hu₀_H : 0 < u₀.im := by simp [u₀]; linarith
    have hu₀_V : pt u₀ ∈ V := hδball (by
      rw [Metric.mem_ball, dist_eq_norm, show u₀ - ((p.side.sign : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) * Complex.I by simp [u₀],
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith)
    have hfu₀_ball : p.chart (pt u₀) ∈ pt '' Metric.ball (x : ℂ) R :=
      hVsub ⟨hu₀_V, subset_closure (N17_2Chart.mem_half.2 hu₀_H)⟩
    have hfu₀_dom : p.chart (pt u₀) ∈ onSphere p.dom :=
      hchart.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hu₀_H)
    obtain ⟨z₀, hz₀_dom, hz₀_eq⟩ := hfu₀_dom
    obtain ⟨z₀', hz₀'_ball, hz₀'_eq⟩ := hfu₀_ball
    have hz₀_ball : z₀ ∈ Metric.ball (x : ℂ) R := by
      have : z₀ = z₀' := OnePoint.coe_injective (hz₀_eq.trans hz₀'_eq.symm)
      rwa [this]
    have hz₀_H : z₀ ∈ QuantumZipper.H := by
      obtain ⟨w₀, hw₀, hcomp_eq⟩ := hp_of.2.2.2.1
      have h1 : z₀ ∈ connectedComponentIn (IGBlueprint.H \ c.finiteTrace) w₀ := hcomp_eq ▸ hz₀_dom
      exact (connectedComponentIn_subset _ _ h1).1
    obtain ⟨w₀, hw₀, hcomp_eq⟩ := hp_of.2.2.2.1
    have hcomp_z₀ : points p.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₀ := by
      rw [hcomp_eq]; exact (connectedComponentIn_eq (hcomp_eq ▸ hz₀_dom)).symm
    rw [hcomp_z₀]
    exact hB_pc.subset_connectedComponentIn ⟨hz₀_H, hz₀_ball⟩ hB_disj
  -- Define `F : ℂ → ℂ := fun z => value (InverseOn p.chart (closure half) (pt z))`
  let finv : Sph → Sph := InverseOn p.chart (closure half)
  let F : ℂ → ℂ := fun z => value (finv (pt z))
  -- Closure image `p.chart '' closure half = closure (onSphere p.dom)` and continuity of `finv`
  have hcl_img : p.chart '' closure half = closure (onSphere p.dom) := by
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    have h1 : p.chart '' closure half ⊆ closure (onSphere p.dom) := by
      rintro _ ⟨q, hq, rfl⟩; exact hchart.1.1.1.2.2.1.mapsTo.closure hchart.1.1.2 hq
    have h2 : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
      refine closure_minimal (fun q hq => ?_) (hcomp.image_of_continuousOn hchart.1.1.2).isClosed
      obtain ⟨u, hu, rfl⟩ := hchart.1.1.1.2.2.1.surjOn hq
      exact ⟨u, subset_closure hu, rfl⟩
    exact subset_antisymm h1 h2
  have hfinv_cont : ContinuousOn finv (closure (onSphere p.dom)) := by
    have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
    exact (hcomp.continuousOn_invFunOn_of_continuousOn_injOn hchart.1.1.2 hchart.1.2.1).congr
      (fun q hq => by
        obtain ⟨u, hu, rfl⟩ := hcl_img.symm ▸ hq
        have h1 : finv (p.chart u) = u := by
          have hspec := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = p.chart u) ⟨u, hu, rfl⟩
          exact hchart.1.2.1 hspec.1 hu hspec.2
        have h2 : Function.invFunOn p.chart (closure half) (p.chart u) = u := by
          have hspec := Function.invFunOn_eq (f := p.chart) (s := closure half) (b := p.chart u) ⟨u, hu, rfl⟩
          exact hchart.1.2.1 (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu hspec
        exact h1.trans h2.symm) |>.mono (by rw [hcl_img])
  -- Every `z ∈ Hbar ∩ ball x R` lies in `closure (onSphere p.dom)` and has `finv (pt z) ≠ pole`
  have hHbar_cl : ∀ z ∈ Hbar ∩ Metric.ball (x : ℂ) R, pt z ∈ closure (onSphere p.dom) := fun z ⟨hzH, hzB⟩ => by
    rcases eq_or_lt_of_le hzH with him0 | himp
    · refine mem_closure_iff_seq_limit.2 ⟨fun n => pt (z + ((1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 : ℝ) : ℂ) * Complex.I), fun n => ?_, ?_⟩
      · have hdist : ‖z - x‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hzB
        have hε : 0 < 1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 := by positivity
        have hε_lt : 1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 < R - ‖z - x‖ := by
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith
        have hmem_B : z + ((1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 : ℝ) : ℂ) * Complex.I ∈
            QuantumZipper.H ∩ Metric.ball (x : ℂ) R := by
          refine ⟨by show 0 < _; simp [← him0, hε], ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, show z + _ - (x : ℂ) = (z - x) + _ by ring]
          calc ‖(z - x) + ((1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 : ℝ) : ℂ) * Complex.I‖
              ≤ ‖z - x‖ + ‖((1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = ‖z - x‖ + 1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
            _ < R := by linarith
        exact subset_closure ⟨_, hB_sub hmem_B, rfl⟩
      · have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds).div_const 2
        have hlimC : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) * (R - ‖z - x‖) / 2 : ℝ) : ℂ) * Complex.I)
            atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp hlim).mul tendsto_const_nhds)
        exact (OnePoint.continuous_coe.tendsto z).comp hlimC
    · exact subset_closure ⟨z, hB_sub ⟨himp, hzB⟩, rfl⟩
  have hfinv_spec : ∀ z ∈ Hbar ∩ Metric.ball (x : ℂ) R,
      finv (pt z) ∈ closure half ∧ p.chart (finv (pt z)) = pt z := fun z hz => by
    obtain ⟨u, hu, hueq⟩ := hcl_img.symm ▸ hHbar_cl z hz
    exact Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = pt z) ⟨u, hu, hueq⟩
  have hfinv_np : ∀ z ∈ Hbar ∩ Metric.ball (x : ℂ) R, finv (pt z) ≠ pole := fun z hz hp => by
    have h1 := (hfinv_spec z hz).2
    rw [hp, hchart.1.2.2] at h1
    have htr : c.run p.last ∈ c.trace := N9_8.run_mem_trace c p.last
    rw [h1] at htr
    exact hnot ⟨z, htr, hz.2⟩
  -- For `z ∈ ball x R` with `z.im = 0`, `finv (pt z) ∈ s.physicalRay`!
  have hfinv_real : ∀ z ∈ Metric.ball (x : ℂ) R, z.im = 0 →
      finv (pt z) ∈ s.physicalRay := fun z hzB hzim => by
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    have hdist : |z.re - x| < R := by
      have h1 : ‖z - (x : ℂ)‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hzB
      rwa [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have hz_ray : z.re ∈ s.ray := hIoo_ray z.re hdist
    have hz_nt : realPt z.re ∉ c.trace := fun hm => Set.disjoint_left.1 hdisj hm ⟨z.re, hz_ray, rfl⟩
    have hz_cl : realPt z.re ∈ closure (onSphere p.dom) := by
      have := hHbar_cl z ⟨hzim.ge, hzB⟩; rwa [hz_eq] at this
    obtain ⟨t, ht, hpt⟩ := N7_3Pocket.exists_base hp_of hz_nt hz_cl
    have hinv_eq : finv (pt z) = realPt t := by
      have hspec := hfinv_spec z ⟨hzim.ge, hzB⟩
      have hpt' : p.chart (realPt t) = pt z := by rw [hz_eq]; exact hpt
      exact hchart.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans hpt'.symm)
    rw [hinv_eq, ← hp_side]; exact ⟨t, ht, rfl⟩
  -- Verify `IsRealBoundaryConformal F x R`
  have hF_inv_dom : ∀ z ∈ points p.dom, F z ∈ QuantumZipper.H ∧ localCoord p.chart (F z) = z := fun z hz => by
    obtain ⟨u, huH, hfu⟩ := hconf.2.2.2 (show pt z ∈ onSphere p.dom from ⟨z, hz, rfl⟩)
    have hcpu : p.chart (pt u) = pt z := by rw [N17_2Chart.chart_pt hU_np hchart huH, hfu]
    have hfinv_eq : finv (pt z) = pt u := by
      have hspec := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = pt z)
        ⟨pt u, subset_closure (N17_2Chart.mem_half.2 huH), hcpu⟩
      exact hchart.1.2.1 hspec.1 (subset_closure (N17_2Chart.mem_half.2 huH)) (hspec.2.trans hcpu.symm)
    have hFu : F z = u := by simp [F, hfinv_eq]; rfl
    rw [hFu]; exact ⟨huH, hfu⟩
  have hF_cont_Hbar : ContinuousOn F (Hbar ∩ Metric.ball (x : ℂ) R) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => finv (pt w)) (Hbar ∩ Metric.ball (x : ℂ) R) z :=
      (hfinv_cont (pt z) (hHbar_cl z hz)).comp (OnePoint.continuous_coe.continuousWithinAt)
        (fun w hw => hHbar_cl w hw)
    rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
    refine h1.congr_of_eventuallyEq ?_ (N17_2Chart.pt_value (hfinv_np z hz))
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact N17_2Chart.pt_value (hfinv_np w hw)
  have hF_diff_B : DifferentiableOn ℂ F (QuantumZipper.H ∩ Metric.ball (x : ℂ) R) := by
    intro z hz
    have h1 := hF_inv_dom z (hB_sub hz)
    have hda : DifferentiableAt ℂ (localCoord p.chart) (F z) :=
      hconf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h1.1)
    have hderiv_ne : deriv (localCoord p.chart) (F z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hconf.1 hconf.2.2.1 h1.1
    have hstrict : HasStrictDerivAt (localCoord p.chart) (deriv (localCoord p.chart) (F z)) (F z) :=
      (hconf.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds h1.1)).hasStrictDerivAt
    have hopen_B : IsOpen (QuantumZipper.H ∩ Metric.ball (x : ℂ) R) :=
      QuantumZipper.isOpen_H.inter Metric.isOpen_ball
    have hcont_at : ContinuousAt F z := by
      have hsub_Hbar : QuantumZipper.H ∩ Metric.ball (x : ℂ) R ⊆ Hbar ∩ Metric.ball (x : ℂ) R :=
        fun w hw => ⟨hw.1.le, hw.2⟩
      exact (hF_cont_Hbar.mono hsub_Hbar).continuousAt (hopen_B.mem_nhds hz)
    have hleft_inv : ∀ᶠ w in 𝓝 z, localCoord p.chart (F w) = w := by
      filter_upwards [hopen_B.mem_nhds hz] with w hw
      exact (hF_inv_dom w (hB_sub hw)).2
    have hF_sd := hstrict.of_local_left_inverse hcont_at hderiv_ne hleft_inv
    exact hF_sd.hasDerivAt.differentiableAt.differentiableWithinAt
  have hRBC : IsRealBoundaryConformal F x R := by
    refine ⟨hF_diff_B, hF_cont_Hbar, ?_, ?_, ?_⟩
    · intro z hzB hzim
      obtain ⟨t, -, hteq⟩ := hfinv_real z hzB hzim
      simp [F, hteq]
    · intro z hz; exact (hF_inv_dom z (hB_sub hz)).1
    · intro z₁ h₁ z₂ h₂ heq
      have a₁ := (hF_inv_dom z₁ (hB_sub h₁)).2
      have a₂ := (hF_inv_dom z₂ (hB_sub h₂)).2
      rw [← a₁, ← a₂, heq]
  -- Schwarz reflection `G := schwarzReflect F` is holomorphic on `ball (x : ℂ) R`!
  let G : ℂ → ℂ := schwarzReflect F
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (x : ℂ) R) := hRBC.differentiableOn_schwarzReflect
  have hG_eq_Hbar : EqOn G F Hbar := fun z hz => if_pos hz
  have hG_x : G (x : ℂ) = (s.sign : ℂ) := by
    rw [hG_eq_Hbar (show (0 : ℝ) ≤ (x : ℂ).im by simp)]
    have hinv_x : finv (realPt x) = realPt s.sign := by
      have hspec := hfinv_spec (x : ℂ) ⟨by simp, Metric.mem_ball_self hR_pos⟩
      have hpt : p.chart (realPt s.sign) = realPt x := by rw [← hp_side]; exact hp_spec.2.2.1
      exact hchart.1.2.1 hspec.1 (N4_5J.realPt_mem_closure _) (hspec.2.trans hpt.symm)
    change value (finv (realPt x)) = (s.sign : ℂ)
    rw [hinv_x]; rfl
  -- For EVERY `z ∈ ball (x : ℂ) R`, `s.sign * G z ∈ Complex.slitPlane`!
  have hG_slit : ∀ z ∈ Metric.ball (x : ℂ) R, (s.sign : ℂ) * G z ∈ Complex.slitPlane := fun z hz => by
    have hsne : (s.sign : ℝ) ≠ 0 := by cases s <;> norm_num [Side.sign]
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · -- `z.im < 0`: `G z = star (F (star z))`, where `(star z).im > 0`, so `(G z).im = -(F (star z)).im < 0`!
      have hstar_mem : star z ∈ QuantumZipper.H ∩ Metric.ball (x : ℂ) R := by
        refine ⟨by show 0 < (star z).im; simp [hneg], ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hst : star z - (x : ℂ) = star (z - (x : ℂ)) := by simp
        rw [hst, norm_star]; exact hz
      have hF_im : 0 < (F (star z)).im := (hF_inv_dom (star z) (hB_sub hstar_mem)).1
      have hG_im : (G z).im < 0 := by
        have hdef : G z = star (F (star z)) := if_neg (not_le.2 hneg)
        rw [hdef]; simp [hF_im]
      right
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hsne hG_im.ne
    · -- `z.im = 0`: `G z = F z = (t : ℂ)` with `t ∈ s.ray`, so `s.sign * t > 0`!
      obtain ⟨t, ht_ray, hteq⟩ := hfinv_real z hz hzero
      have hG_eq : G z = (t : ℂ) := by
        rw [hG_eq_Hbar (le_of_eq hzero.symm)]; simp [F, hteq]; rfl
      left
      rw [hG_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact ht_ray
    · -- `z.im > 0`: `G z = F z ∈ H`, so `(G z).im > 0`!
      have hG_im : 0 < (G z).im := by
        rw [hG_eq_Hbar hpos.le]; exact (hF_inv_dom z (hB_sub ⟨hpos, hz⟩)).1
      right
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hsne hG_im.ne'
  -- Rescaled square-root Cayley map `φ : ball 0 1 → ball 0 1` fixing `0`!
  let u_map : ℂ → ℂ := fun w => (s.sign : ℂ) * G ((x : ℂ) + (R : ℂ) * w)
  let sq_map : ℂ → ℂ := fun w => Complex.exp (Complex.log (u_map w) / 2)
  let φ : ℂ → ℂ := fun w => (sq_map w - 1) / (sq_map w + 1)
  have hu_maps : ∀ w ∈ Metric.ball (0 : ℂ) 1, (x : ℂ) + (R : ℂ) * w ∈ Metric.ball (x : ℂ) R := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR_pos]
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    nlinarith
  have hu_slit : ∀ w ∈ Metric.ball (0 : ℂ) 1, u_map w ∈ Complex.slitPlane := fun w hw =>
    hG_slit _ (hu_maps w hw)
  have hu_diff : DifferentiableOn ℂ u_map (Metric.ball (0 : ℂ) 1) := fun w hw =>
    (DifferentiableAt.const_mul
      ((hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hu_maps w hw))).comp w
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))) _).differentiableWithinAt
  have hsq_diff : DifferentiableOn ℂ sq_map (Metric.ball (0 : ℂ) 1) := fun w hw =>
    ((((Complex.differentiableAt_clog (hu_slit w hw)).comp w
      (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw))).div_const 2).cexp).differentiableWithinAt
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := fun w hw =>
    (((hsq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).sub (differentiableAt_const _)).div
      ((hsq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).add (differentiableAt_const _))
      (norm_sqrt_cayley_lt_one (hu_slit w hw)).2.1).differentiableWithinAt
  have hu0 : u_map 0 = 1 := by
    simp only [u_map, mul_zero, add_zero, hG_x, ← Complex.ofReal_mul, Side.sign_sq, Complex.ofReal_one]
  have hsq0 : sq_map 0 = 1 := by simp [sq_map, hu0]
  have hφ0 : φ 0 = 0 := by simp [φ, hsq0]
  -- Schwarz lemma: `‖deriv φ 0‖ ≤ 1`!
  have hschwarz : ‖deriv φ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hφ_diff (fun w hw => ?_) one_pos
    rw [hφ0, Metric.mem_closedBall, dist_zero_right]
    exact (norm_sqrt_cayley_lt_one (hu_slit w hw)).2.2.le
  -- Compute `deriv φ 0 = (R : ℂ) * ((s.sign : ℂ) * deriv G x) / 4`!
  have hG_da : DifferentiableAt ℂ G (x : ℂ) :=
    hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))
  have hu_hd : HasDerivAt u_map ((s.sign : ℂ) * (deriv G (x : ℂ) * (R : ℂ))) 0 := by
    have haff : HasDerivAt (fun w : ℂ => (x : ℂ) + (R : ℂ) * w) (R : ℂ) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (x : ℂ)).add ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ))
    have hcomp := (hG_da.hasDerivAt).comp (0 : ℂ) (by simpa using haff)
    exact hcomp.const_mul (s.sign : ℂ)
  have hsq_hd : HasDerivAt sq_map ((s.sign : ℂ) * (deriv G (x : ℂ) * (R : ℂ)) / 2) 0 := by
    have hlog1 : HasDerivAt Complex.log (1 : ℂ)⁻¹ 1 :=
      Complex.hasDerivAt_clog (by simp [Complex.slitPlane])
    have h1 : HasDerivAt (fun w => Complex.log (u_map w) / 2)
        ((1 : ℂ)⁻¹ * ((s.sign : ℂ) * (deriv G (x : ℂ) * (R : ℂ))) / 2) 0 := by
      have hc := (hu0 ▸ hlog1).comp (0 : ℂ) hu_hd
      exact hc.div_const 2
    have h2 := (Complex.hasDerivAt_exp (Complex.log (u_map 0) / 2)).comp (0 : ℂ) h1
    simpa [hu0] using h2
  have hφ_hd : HasDerivAt φ (((s.sign : ℂ) * (deriv G (x : ℂ) * (R : ℂ))) / 4) 0 := by
    have hnum := hsq_hd.sub_const 1
    have hden := hsq_hd.add_const 1
    have hdiv := hnum.div hden (by rw [hsq0]; norm_num)
    convert hdiv using 1
    rw [hsq0]; ring
  have hnorm_G : R * ‖deriv G (x : ℂ)‖ ≤ 4 := by
    rw [hφ_hd.deriv, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Side.abs_sign, one_mul, abs_of_pos hR_pos,
      show ‖(4 : ℂ)‖ = 4 by norm_num] at hschwarz
    rw [div_le_one (by norm_num)] at hschwarz
    linarith
  -- Identify `p.realInv` near `x` with `fun t : ℝ => (G t).re`!
  have hrealInv_ev : p.realInv =ᶠ[𝓝 x] fun t : ℝ => (G (t : ℂ)).re := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos)] with t ht
    have ht_c : (t : ℂ) ∈ Metric.ball (x : ℂ) R := by
      rwa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hGt : G (t : ℂ) = F (t : ℂ) := hG_eq_Hbar (by simp)
    rw [hGt]; rfl
  have hreal_hd : HasDerivAt (fun t : ℝ => (G (t : ℂ)).re) (deriv G (x : ℂ)).re x :=
    hG_da.hasDerivAt.real_of_complex
  have hp_deriv : deriv p.realInv x = (deriv G (x : ℂ)).re := by
    rw [hrealInv_ev.deriv_eq, hreal_hd.deriv]
  -- Conclude `sideD c x = |x| * |(deriv G x).re| ≤ |x| * ‖deriv G x‖ ≤ 4 / h`!
  unfold sideD
  rw [show incident c x = p from rfl, hp_realInv_x, hp_deriv, abs_div, abs_mul, Side.abs_sign, div_one]
  have hre_le : |(deriv G (x : ℂ)).re| ≤ ‖deriv G (x : ℂ)‖ := Complex.abs_re_le_norm _
  calc |x| * |(deriv G (x : ℂ)).re|
      ≤ |x| * ‖deriv G (x : ℂ)‖ := mul_le_mul_of_nonneg_left hre_le (abs_nonneg x)
    _ ≤ 4 / h := by
        rw [le_div_iff₀ hh0]
        have heq : |x| * ‖deriv G (x : ℂ)‖ * h = R * ‖deriv G (x : ℂ)‖ := by dsimp only [R]; ring
        rw [heq]; exact hnorm_G

end IGBlueprint.Lib.N9_3SideDBound