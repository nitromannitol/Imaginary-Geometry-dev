import IGBlueprint.Lib.N79_1ForFld
import IGBlueprint.Lib.N79_1ForRun
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.S28Graph
import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.N27_1TurnShift

/-!
# Node 79.1, second line: `ForeRunStep` from its four parts

For one good sample and one time `t`: take a rational disc of the punctured disc about the tip, divide the chart by a large `R`, read the field there (`exists_rel_piece`),
compare with the plane (`exists_local`), follow the rays of the raised plane field (`partFollowR_all`), join (`clauseAlong_of`), and go back through the chart
(`clause_of_chart`). At the end change the seeds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N79_1ChartClause
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N79_1ForP (rLine FollowsR PartFollowR partFollowR_all exists_ratC)

/-- A rational disc about a point of the punctured disc, and a bound of the chart on it. -/
theorem exists_piece {f : ℂ → ℂ} (hf : ContinuousOn f (D \ {0})) {u : ℂ} (hu : u ∈ D \ {0}) :
    ∃ (R : ℕ) (c0 : ℂ) (r0 : ℚ), 0 < R ∧ ratPoint c0 ∧ closedBall c0 r0 ⊆ D \ {0} ∧ (∀ x ∈ closedBall c0 (r0 : ℝ), ‖f x‖ < R) ∧ u ∈ ball c0 r0 := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 open_D u hu
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  obtain ⟨c, hc⟩ := exists_ratC u (show (0 : ℝ) < δ / 4 by linarith)
  have hsub : closedBall (ratC c) (r : ℝ) ⊆ D \ {0} := fun x hx => hb (by
    have := dist_triangle x (ratC c) u
    have := mem_closedBall.1 hx
    rw [mem_ball]; linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (ratC c) (r : ℝ)).exists_bound_of_continuousOn (hf.mono hsub)
  obtain ⟨R, hR⟩ := exists_nat_gt (max M 0)
  refine ⟨R, ratC c, r, ?_, ⟨c.1, c.2, ?_⟩, hsub, fun x hx => (hM x hx).trans_lt ((le_max_left _ _).trans_lt hR), ?_⟩
  · exact_mod_cast (le_max_right M 0).trans_lt hR
  · apply Complex.ext <;> simp [ratC]
  · rw [mem_ball, dist_comm]; linarith

variable {p : PairParameters} {v : ℝ} {k : Smp p}

/-- **The marking and the field of the second line**, from those of `exists_local`. -/
theorem follow_of (hp : p.good) (n1 : Nice (two p k)) {j j₂ : ℤ} {n : ℤ} (hrep : (k.raise p.d).rep = shift k.rep (p.d + n * (ps p).r))
    (hj : ((two p k).addIndex j).aligned (ps p) (shift k.rep p.d)) {w : ℕ → ℂ} {R : ℕ} (hR : 0 < R) {x₀ : ℂ} {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hBD : ball x₀ ρ0 ⊆ D \ {0}) {lg : ℂ → ℂ} (hlg : DifferentiableOn ℂ lg (ball ((R : ℂ) * x₀) (R * ρ0)))
    (hlge : ∀ z ∈ ball ((R : ℂ) * x₀) (R * ρ0), Complex.exp (lg z) = z) {s : ℝ} (hs : x₀ = (two p k).η s / (R : ℂ))
    (hlg0 : lg ((two p k).η s) = Ray.logPath ⊤ ((two p k).addIndex j).sequence s) {ψ : DiskField}
    (hψ : ∀ (c : ℂ) (ρ : ℝ), ball c ρ ⊆ ball x₀ ρ0 → restrictField (win (ball c ρ)) ψ = pullAdd (win (ball c ρ)) (fun ζ => (R : ℂ) * ζ)
      (fun ζ => -(ps p).A * (lg ((R : ℂ) * ζ)).im + j₂ * (Seed.flow p.q 0 0).r + p.d) k.rep)
    (hF : ∀ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), ball a0 ρ0 ⊆ D \ {0} →
      DifferentiableOn ℂ lg (ball ((R : ℂ) * a0) (R * ρ0)) → (∀ z ∈ ball ((R : ℂ) * a0) (R * ρ0), Complex.exp (lg z) = z) →
      ∀ s : ℝ, rLine (two p k).η R s ∈ ball a0 ρ0 →
        (∀ i : ℤ, ((two p k).addIndex i).aligned (ps p) (k.raise p.d).rep → (⟨0, lg⟩ : Sheet).marked ⊤ ((two p k).addIndex i).sequence s m) →
        (∀ (c : ℂ) (ρ : ℝ), ball c ρ ⊆ ball a0 ρ0 → restrictField (win (ball c ρ)) ψ = pullAdd (win (ball c ρ)) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(ps p).A * (lg ((R : ℂ) * ζ)).im + m * (ps p).r + j * (Seed.flow p.q 0 0).r) (k.raise p.d).rep) →
        FollowsR p.q (ball a0 ρ0) (fun n => w n / (R : ℂ)) (rLine (two p k).η R) ψ s) :
    FollowsR p.q (ball x₀ ρ0) (fun n => w n / (R : ℂ)) (rLine (two p k).η R) ψ s := by
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hr := N21_2.seed_r_pos (ps_good hp)
  have hf0 : reciprocalDisk ((two p k).trace 0) 0 ((two p k).inv 0) := (tip_of_nice n1 0).1
  have hpr := props_of_nice n1
  refine hF x₀ ρ0 lg (-n) j₂ ψ hBD hlg hlge s (by change (two p k).η s / (R : ℂ) ∈ _; rw [← hs]; exact mem_ball_self hρ0) (fun i hi => ?_) fun c ρ hc => ?_
  · -- the index
    have h1 := N29_1.aligned_add_int hf0 hi (-n)
    rw [hrep, N25_2Pin.shift_shift, show p.d + (n : ℝ) * (ps p).r + ((-n : ℤ) : ℝ) * (ps p).r = p.d by push_cast; ring] at h1
    have h2 : i + -n = j + 0 := N29_1.aligned_index_add hf0 hr hj (k := 0) (by
      rw [show ((0 : ℤ) : ℝ) * (ps p).r = 0 by simp, N25_2Pin.shift_zero]; exact h1)
    have h3 : j = i - n := by omega
    unfold Sheet.marked
    have hat : Ray.atPoint ⊤ 0 ((two p k).addIndex i).sequence s = (two p k).η s := by
      change N25_6Fin.posAt (around ⊤ 0) ((two p k).addIndex i).sequence s + 0 = _
      rw [n1.posAt, add_zero]
    change lg (Ray.atPoint ⊤ 0 ((two p k).addIndex i).sequence s) = deck (-n) (Ray.logPath (around ⊤ 0) ((two p k).addIndex i).sequence s)
    rw [hat, hlg0, N29_1.around_top_zero, N29_1.logPath_sequence hpr, N29_1.logPath_sequence hpr, h3]
    unfold deck; push_cast; ring
  · -- the field
    have hYp : points (win (ball c ρ)) = ball c ρ := points_ball c ρ
    have hb : ContinuousOn (fun ζ => -(ps p).A * (lg ((R : ℂ) * ζ)).im + ((-n : ℤ) : ℝ) * (ps p).r + j₂ * (Seed.flow p.q 0 0).r) (points (win (ball c ρ))) := by
      rw [hYp]
      refine ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hlg.continuousOn.comp (by fun_prop) fun x hx => ?_))).add
        continuousOn_const).add continuousOn_const
      have := hc hx
      rw [mem_ball, dist_eq_norm] at this ⊢
      rw [← mul_sub, norm_mul, Complex.norm_natCast]; exact mul_lt_mul_of_pos_left this hR'
    rw [hψ c ρ hc, hrep, ← N79_1ForP.pull_const_shift (U := ⊤), N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (f := fun z => z) differentiableOn_id (injOn_id _) (fun _ _ => mem_univ _)
      continuousOn_const (g := fun ζ => (R : ℂ) * ζ) (by fun_prop) (fun x _ y _ h => mul_left_cancel₀ hRc h) (fun _ _ => mem_univ _) hb]
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun x _ => by push_cast; ring) k.rep

/-- **`ForeRunStep` from the four parts.** -/
theorem foreRunStep_of (h1 : ForeHeightStep) (h2 : ForeCoverStep) (h3 : ForeChartStep) (h4 : ForeSeedStep) : ForeRunStep := by
  intro p hp v Y φ hYm hφm hY hM hJ Ω hΩ hΩD Z hZ
  have hG := (IGBlueprint.n28_3 p.q 0 0 hp.1 (N79_1.flow_zero hp.1)).2.2.1
  set w : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hw
  have hwd : DenseRange w := TopologicalSpace.denseRange_denseSeq ℂ
  filter_upwards [hY, h1 p hp v Y φ hYm hφm hY hM hJ, h2 p hp v Y hYm hY, h3 p hp v Y φ hYm hφm hY hM hJ w, h4 p hp v Y φ hYm hφm hY hM hJ w hwd Ω hΩ hΩD Z hZ,
    ae_allGen hp hYm hφm hY hJ, ae_one hp (N28_4Fin.ae_nice (ps_good hp) hp.1.2), ae_two hp (N28_4Fin.ae_nice (ps_good hp) hp.1.2),
    ae_one hp (N28_4Fin.ae_entrance_aligned (ps_good hp)), ae_two hp (N28_4Fin.ae_entrance_aligned (ps_good hp)), ae_two hp (partFollowR_all p w hp hG hwd)]
    with k c1 c2 c3 c4 c5 hA n1 n2 ⟨i, hi⟩ ⟨j₁, hj₁⟩ hF t ht htΩ
  refine c5 t ht htΩ ?_
  rw [fore_strength hp] at c4 ⊢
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
  have hu : u₀ ∈ D \ {0} := hΩD htΩ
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
  refine clause_of_chart hA (τ := 0) (s' := t) (zero_add t) ht open_D Subset.rfl hu (seedPts (chart p v k) w) hUo (hU.trans diff_subset) hGo
    (by rintro _ ⟨u, hu, rfl⟩; exact hG1 hu) (by rintro ⟨u, hu, h⟩; exact hGne u hu h) (fun u hu => ⟨u, hu, rfl⟩) hFG (fun x hx => Function.invFunOn_eq hx) hGd hFc
    hd1.continuousOn hd2.continuousOn e1 e2 (γ := fun r => G (radialTip (Y k).W r)) (θ' := fun r => (radialCoverTip (Y k).W r).re - (ℓ1 (radialTip (Y k).W r)).im)
    huB rfl ?_ (φ k) φ' hφ' hch hnew
  filter_upwards [htip.continuousAt.preimage_mem_nhds (hUo.mem_nhds huB)] with r hr
  have hr' : radialTip (Y k).W r ∈ U := hr
  refine ⟨ContinuousAt.comp (g := G) (hGd.continuousOn.continuousAt (hUo.mem_nhds hr')) htip.continuousAt, polar_of (hcv r) (e1 _ hr'), ?_, ?_⟩
  · rw [zero_add]; exact (hFG _ hr').symm
  · rw [zero_add]; ring

end IGBlueprint.Lib.N79_1For
