import IGBlueprint.Lib.N79_1FchCgr
import IGBlueprint.Lib.N79_1ForTop

/-!
# Node 79.1, second line: from the rays of the plane to the rays of the disc, for one sample

`ae_clause_of_moves`: for almost every sample, IF the rays of the field `φ k` move with the chart `chart p v k`, then the path follows the rays of `φ k` from the
preimages of the fixed family `w`. This is the proof of `N79_1For.foreRunStep_of`; the statement on the chart is now a hypothesis on the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N79_1ChartClause
open IGBlueprint.Lib.N79_1For
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N79_1ForP (rLine FollowsR partFollowR_all)

theorem ae_clause_of_moves (h1 : ForeHeightStep) (h2 : ForeCoverStep) {p : PairParameters} (hp : p.good) {v : ℝ} {Y : Smp p → Radial} {φ : Smp p → DiskField}
    (hYm : Measurable Y) (hφm : Measurable φ) (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) (hM : ∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k))
    (hJ : ∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) {w : ℕ → ℂ} (hwd : DenseRange w) :
    ∀ᵐ k ∂wpField (ps p).r, Moves p.q (ps p).a (chart p v k) (seedPts (chart p v k) w) (φ k) → ∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ D \ {0} →
      Clause p.q (ps p).a (D \ {0}) (seedPts (chart p v k) w) (Y k).W (φ k) t := by
  have hG := (IGBlueprint.n28_3 p.q 0 0 hp.1 (N79_1.flow_zero hp.1)).2.2.1
  filter_upwards [hY, h1 p hp v Y φ hYm hφm hY hM hJ, h2 p hp v Y hYm hY, ae_allGen hp hYm hφm hY hJ,
    ae_one hp (N28_4Fin.ae_nice (ps_good hp) hp.1.2), ae_two hp (N28_4Fin.ae_nice (ps_good hp) hp.1.2),
    ae_one hp (N28_4Fin.ae_entrance_aligned (ps_good hp)), ae_two hp (N28_4Fin.ae_entrance_aligned (ps_good hp)), ae_two hp (partFollowR_all p w hp hG hwd)]
    with k c1 c2 c3 hA n1 n2 ⟨i, hi⟩ ⟨j₁, hj₁⟩ hF c4 t ht hu
  obtain ⟨T, hTc, hTm, hTl⟩ := c1.line
  have hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) := (tip_of_nice n1 1).1
  have hf0 : reciprocalDisk ((two p k).trace 0) 0 ((two p k).inv 0) := (tip_of_nice n2 0).1
  obtain ⟨n, hrep⟩ : ∃ n : ℤ, (k.raise p.d).rep = shift k.rep (p.d + n * (ps p).r) := by
    obtain ⟨n, hn⟩ := N28_4Fin.rep_reduce_ex (N21_2.seed_r_pos (ps_good hp)) (shift k.rep p.d)
    exact ⟨n, hn.trans (N25_2Pin.shift_shift _ _ _)⟩
  -- the index of the second line for the raised field
  have hj : ((two p k).addIndex (j₁ + -n)).aligned (ps p) (shift k.rep p.d) := by
    have h := N29_1.aligned_add_int hf0 hj₁ (-n)
    change ((two p k).addIndex (j₁ + -n)).aligned (ps p) (shift (k.raise p.d).rep _) at h
    rwa [hrep, N25_2Pin.shift_shift, show p.d + (n : ℝ) * (ps p).r + ((-n : ℤ) : ℝ) * (ps p).r = p.d by push_cast; ring] at h
  obtain ⟨N, hN⟩ := whole_int k i
  have hH := c2 i hi
  rw [hN] at hH
  set u₀ : ℂ := radialTip (Y k).W t with hu₀
  have hcov := c3 i (j₁ + -n) hi hj T hTc hTm hTl t ht hu
  rw [hN] at hcov
  -- the piece
  obtain ⟨R, c0, r0, hR, hc0, hcl, hbd, huB⟩ := exists_piece (chart_diff hf (v := v)).continuousOn hu
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hr0 : (0 : ℝ) < r0 := pos_of_mem_ball huB
  set U : Set ℂ := ball c0 (r0 : ℝ) with hUd
  have hU : U ⊆ D \ {0} := ball_subset_closedBall.trans hcl
  have hUo : IsOpen U := isOpen_ball
  set G : ℂ → ℂ := fun x => chart p v k x / (R : ℂ) with hG'
  have hGd : DifferentiableOn ℂ G U := ((chart_diff hf (v := v)).mono hU).div_const _
  have hGi : InjOn G U := fun x hx y hy e => chart_inj hf (v := v) (hU hx) (hU hy) ((div_left_inj' hRc).1 e)
  have hGne : ∀ u ∈ U, G u ≠ 0 := fun u hu => div_ne_zero (chart_ne hf (hU hu)) hRc
  have hG1 : MapsTo G U D := fun u hu => by
    show G u ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hG']
    simp only [norm_div, Complex.norm_natCast]
    rw [div_lt_one hR']; exact hbd u (ball_subset_closedBall hu)
  have hd0 : ∀ u ∈ U, deriv G u ≠ 0 := fun u hu => QuantumZipper.CA.deriv_ne_zero_of_injOn hUo hGd hGi hu
  obtain ⟨ℓ1, hd1, e1⟩ := N79_1DiskCharts.exists_log_of_ball hr0 (h := fun u => u / G u) (differentiableOn_id.div hGd hGne)
    fun u hu => div_ne_zero (hU hu).2 (hGne u hu)
  obtain ⟨ℓ2, hd2, e2'⟩ := N79_1DiskCharts.exists_log_of_ball hr0 (h := fun u => (deriv G u)⁻¹) ((hGd.deriv hUo).inv hd0) fun u hu => inv_ne_zero (hd0 u hu)
  have e2 : ∀ u ∈ U, deriv G u = Complex.exp (-(ℓ2 u)) := fun u hu => by rw [Complex.exp_neg, e2' u hu, inv_inv]
  obtain ⟨φ', hφ'⟩ := N79_1DiskCharts.exists_rel_piece (chart_diff hf (v := v)) (chart_inj hf) (fun u hu => chart_ne hf hu) (chi p.q) (ps p).a hR hcl hbd hd1 hd2 e1 e2 (φ k)
  have hch := c4 R c0 r0 ℓ1 ℓ2 hR hc0 hcl hbd hd1 hd2 e1 e2 φ' hφ'
  -- the argument of the tip, the logarithm of its image
  have e0 : RadSew.shiftW (Y k).W 0 = (Y k).W := N23_1Fin.shiftW_zero _
  have htip : Continuous (radialTip (Y k).W) := e0 ▸ hA.tip 0
  have hcv : ∀ r, Complex.exp (Complex.I * radialCoverTip (Y k).W r) = radialTip (Y k).W r := fun r => N23_1.radialCoverTip_exp hA.cont (e0 ▸ hA.gen 0 r)
  have hθ : u₀ = (‖u₀‖ : ℂ) * Complex.exp (((radialCoverTip (Y k).W t).re : ℂ) * Complex.I) := by
    have := polar_of (hcv t) (l := 0) (x := u₀) (by rw [Complex.exp_zero, div_self hu.2])
    simpa using this
  have hηt : chart p v k u₀ = (two p k).η (T t) := hTl t ht hu
  have hw0 : Complex.exp (Ray.logPath ⊤ ((two p k).addIndex (j₁ + -n)).sequence (T t)) = chart p v k u₀ := by
    rw [N29_1.logPath_sequence (props_of_nice n2), hηt]
    have h := N29_1.exp_tipLog (tip_of_nice n2 (T t)) (by rw [← hηt]; exact chart_ne hf hu)
    change Complex.exp (_ + fullTurn * _ * Complex.I) = _
    rw [Complex.exp_add, h, show (fullTurn : ℂ) * ((j₁ + -n : ℤ) : ℂ) * Complex.I = ((j₁ + -n : ℤ) : ℂ) * (2 * π * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨ρ0, lg, j₂, ψ, hρ0, hB, hBD, hlg, hlge, hlg0, hψ⟩ := exists_local hf hH hp.1.1 hR hU (fun u hu => hbd u (ball_subset_closedBall hu)) hd1 hd2 e1 e2
    (hφ' c0 r0 Subset.rfl) huB hθ hw0 hcov
  have hfol := follow_of hp n2 hrep hj (w := w) hR hρ0 hBD hlg hlge (s := T t) (by rw [hηt]) (by rw [← hηt]; exact hlg0) (fun c ρ hc => (hψ c ρ hc).1)
    (hF R hR)
  have hnew := clauseAlong_of hA (chart_inj hf (v := v)) n2.cont hTc hTm hTl hR hUo hU hd1.continuousOn e1 w ht huB rfl hρ0 hB hBD (fun c ρ hc => (hψ c ρ hc).2) hfol
  -- back through the chart
  have hGo : IsOpen (G '' U) := SmallGammaGeodesics.CC.isOpen_image_conf hUo hGd hGi
  have hFG : ∀ u ∈ U, Function.invFunOn G U (G u) = u := fun u hu => hGi.leftInvOn_invFunOn hu
  have hFc : ContinuousOn (Function.invFunOn G U) (G '' U) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hx
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv hUo hGd hGi hFG ⟨u, hu, rfl⟩).continuousAt.continuousWithinAt
  refine clause_of_chart hA (τ := 0) (s' := t) (zero_add t) ht open_D Subset.rfl hu (seedPts (chart p v k) w) hUo (hU.trans sdiff_subset) hGo
    (by rintro _ ⟨u, hu, rfl⟩; exact hG1 hu) (by rintro ⟨u, hu, h⟩; exact hGne u hu h) (fun u hu => ⟨u, hu, rfl⟩) hFG (fun x hx => Function.invFunOn_eq hx) hGd hFc
    hd1.continuousOn hd2.continuousOn e1 e2 (γ := fun r => G (radialTip (Y k).W r)) (θ' := fun r => (radialCoverTip (Y k).W r).re - (ℓ1 (radialTip (Y k).W r)).im)
    huB rfl ?_ (φ k) φ' hφ' hch hnew
  filter_upwards [htip.continuousAt.preimage_mem_nhds (hUo.mem_nhds huB)] with r hr
  have hr' : radialTip (Y k).W r ∈ U := hr
  refine ⟨ContinuousAt.comp (g := G) (hGd.continuousOn.continuousAt (hUo.mem_nhds hr')) htip.continuousAt, polar_of (hcv r) (e1 _ hr'), ?_, ?_⟩
  · rw [zero_add]; exact (hFG _ hr').symm
  · rw [zero_add]; ring

end IGBlueprint.Lib.N79_1Fch
