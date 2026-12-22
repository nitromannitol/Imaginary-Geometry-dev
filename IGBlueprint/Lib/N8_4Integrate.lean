import IGBlueprint.Lib.N8_4Defs
import IGBlueprint.Lib.N61_1
import IGBlueprint.Lib.N8_2Root
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2ArcLaw

/-!
# Node 8.4: integrate the upward matching and the downward limit

`integrateAndMap` gives the conclusion of the frozen 8.4 from `UpMatch` and `DownLimit`. The new
left shield has a cut position that tends to zero in pocket coordinates, the joint walk law is the
mixture of the downward kernels over the upward law, and bounded convergence finishes the proof.
-/

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open IGBlueprint.Lib.N8_2Arc
open IGBlueprint.Lib.N42_1ChartRead (K)

namespace IGBlueprint.Lib.N8_4

/-- A new first step below all the old positions keeps a wall valid. -/
theorem changeBottom_valid {u : Wall} (hu : u.valid) {a : ℝ} (ha0 : 0 < a)
    (ha : ∀ i, a < u.pos i) : (u.changeBottom a).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change Fin (u.steps.length + 1) at i j
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero => exact ha j
      | succ i => exact hu.1 (Fin.succ_lt_succ_iff.1 hij)
  · change Fin (u.steps.length + 1) at i
    induction i using Fin.cases with
    | zero => exact ha0
    | succ i => exact hu.2 i

/-- The pocket coordinate of a point near the tip of a middle arc is near zero. -/
theorem tendsto_cut {M : Curve} (hm : Middle M) {a : ℕ → ℝ} (ha0 : ∀ n, 0 < a n)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => |(incident M Side.left.sign).realInv (-a n)|) atTop (𝓝 0) := by
  have hq := N8_2Pocket.incident_ispec hm
  obtain ⟨φ, hφ, hmono, hsurj⟩ := N8_2PocketTop.boundary_of_middle hm hq
  refine Metric.tendsto_atTop.2 fun δ hδ => ?_
  have hδ' : -δ < 0 := neg_neg_of_pos hδ
  have hφδ : φ (-δ) < 0 := by
    have h1 : -δ / 2 < 0 := by linarith
    have h2 : φ (-δ) < φ (-δ / 2) := hmono hδ' h1 (by linarith)
    obtain ⟨x, hx, hxe⟩ : ∃ x < 0, φ (-δ / 2) = x := by
      have hr : realPt (-δ / 2) ∈ (incident M Side.left.sign).side.physicalRay := by
        rw [N8_2Pocket.incident_side_left hm]
        exact ⟨-δ / 2, show (0 : ℝ) < -1 * (-δ / 2) by linarith, rfl⟩
      obtain ⟨⟨-, -, -, -, -, hbase, -⟩, -⟩ := hq
      obtain ⟨x, hx, hxe⟩ := hbase (show (incident M Side.left.sign).chart (realPt (-δ / 2)) ∈
          (incident M Side.left.sign).chart '' (incident M Side.left.sign).side.physicalRay from
        ⟨_, hr, rfl⟩)
      rw [N8_2Pocket.incident_side_left hm] at hx
      have hx' : (0 : ℝ) < -1 * x := hx
      refine ⟨x, by linarith, ?_⟩
      have e : realPt (φ (-δ / 2)) = realPt x := by rw [← hφ _ h1, hxe]
      exact N61_1.realPt_injective e
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (-φ (-δ)) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have han : a n < -φ (-δ) := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha0 n)] at this
    exact this
  obtain ⟨v, hv, hφv⟩ := hsurj (show -a n ∈ Iio (0 : ℝ) from neg_neg_of_pos (ha0 n))
  have hinv : (incident M Side.left.sign).realInv (-a n) = v := by
    refine N6_6.realInv_of_chart (N8_2Pocket.incident_ispec hm).1 ?_
    rw [hφ v hv, hφv]
  have hlt : -δ < v := by
    by_contra hle
    have := hmono.monotoneOn hv hδ' (not_lt.1 hle)
    linarith
  have hv0 : v < 0 := hv
  rw [Real.dist_eq, sub_zero, abs_abs, hinv, abs_of_neg hv0]
  linarith

/-- The downward marginal of a directed walk law, tested against a bounded measurable function. -/
theorem integral_down {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) {f : Curve → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂((directWalkLaw k .left u).map Prod.snd) =
      ∫ c, ∫ x, f x ∂(downKer k (obs u c)) ∂(passLaw k .left u) := by
  have hκm : Measurable fun c => downKer k (obs u c) :=
    Measure.measurable_of_measurable_coe _ fun B hB =>
      (measurable_downKer_all hk B hB).comp (measurable_obs u)
  let κ : Kernel Curve Curve := ⟨fun c => downKer k (obs u c), hκm⟩
  haveI : IsMarkovKernel κ := ⟨fun c => isProbabilityMeasure_downKer hk (obs u c)⟩
  haveI := isProbabilityMeasure_passLaw hk .left u
  have e : (directWalkLaw k .left u).map Prod.snd =
      (κ ∘ₖ Kernel.const Unit (passLaw k .left u)) () := by
    refine Measure.ext fun B hB => ?_
    rw [directWalkLaw_snd_eq hk hu B hB, Kernel.comp_apply' _ _ _ hB]
    rfl
  rw [e, Kernel.integral_comp]
  · rfl
  · exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hC x)

theorem integrateAndMap {k : ℝ} (hk : ordinary k)
    (hupp : UpMatch k) (hdown : DownLimit k)
    (M : Curve) (hm : Middle M) (u : Wall) (hu : u.valid) (h : u.bottom < 0)
    (a : ℕ → ℝ) (hc : ∀ n, 0 < a n ∧ ∀ i, a n < u.pos i)
    (ha : Tendsto a atTop (𝓝 0)) :
    u.shieldLimit (fun n => u.changeBottom (a n)) k .left M := by
  have hP := N8_2Root.pocketTop hm
  have hsg : (incident M Side.left.sign).side.sign = -1 := by
    rw [N8_2Pocket.incident_side_left hm]
    rfl
  have hch := N8_2Pocket.continuousOn_incident hm .left
  have hvn : ∀ n, (u.changeBottom (a n)).valid := fun n =>
    changeBottom_valid hu (hc n).1 (hc n).2
  have hin : ∀ w : Wall, w.valid → ∀ᵐ ab ∂directWalkLaw k .left w, N8_2Shield.InHalf ab :=
    fun w hw => N8_2Half.walksInHalf_of_n73 N8_2From73.n73 hk .left hw
      (N8_2From73.passesMeasurable hk w hw)
  refine N8_2Shield.shieldLimit_of_walks hch (hin _ (N8_2Root.inSide_valid hm hP hu))
    (fun n => hin _ (N8_2Root.inSide_valid hm hP (hvn n))) ?_
  set w : Wall := u.inSide (incident M Side.left.sign) with hwdef
  set c : ℕ → ℝ := fun n => |(incident M Side.left.sign).realInv (-a n)| with hcdef
  have hcn : ∀ n, (u.changeBottom (a n)).inSide (incident M Side.left.sign) =
      w.changeBottom (c n) := by
    intro n
    have e : |(incident M Side.left.sign).realInv
        ((incident M Side.left.sign).side.sign * a n)| = c n := by
      rw [hsg, neg_one_mul]
    show (⟨-u.bottom, ((a n, 2 * u.bottom) :: u.steps).map fun m =>
        (|(incident M Side.left.sign).realInv
          ((incident M Side.left.sign).side.sign * m.1)|, m.2)⟩ : Wall) =
      ⟨-u.bottom, (c n, 2 * u.bottom) :: w.steps⟩
    rw [List.map_cons, e]
    rfl
  simp only [hcn]
  have hw : w.valid := N8_2Root.inSide_valid hm hP hu
  have hwb : w.bottom < 0 := h
  have hcpos : ∀ n, 0 < c n ∧ ∀ i, c n < w.pos i := by
    intro n
    refine ⟨hP.2.1 _ (hc n).1, fun i => ?_⟩
    have hj : i.1 < u.steps.length := by simpa [hwdef, Wall.inSide] using i.2
    have e : w.pos i = |(incident M Side.left.sign).realInv (-u.pos ⟨i.1, hj⟩)| := by
      have := N8_2Root.pos_inSide (incident M Side.left.sign) u i hj
      rw [hsg, neg_one_mul] at this
      exact this
    rw [e]
    exact hP.1 (hc n).1 (hu.2 _) ((hc n).2 _)
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_cut hm (fun n => (hc n).1) ha
  have hwn : ∀ n, (w.changeBottom (c n)).valid := fun n =>
    changeBottom_valid hw (hcpos n).1 (hcpos n).2
  intro f hf ⟨C, hC⟩
  have hfm : Measurable f := (N8_2Couple.continuous_of_pointwise hf).measurable
  have hmean : ∀ v : Wall, StronglyMeasurable fun c => ∫ x, f x ∂(downKer k (obs v c)) := by
    intro v
    have hκm : Measurable fun c => downKer k (obs v c) :=
      Measure.measurable_of_measurable_coe _ fun B hB =>
        (measurable_downKer_all hk B hB).comp (measurable_obs v)
    let κ : Kernel Curve Curve := ⟨fun c => downKer k (obs v c), hκm⟩
    haveI : IsMarkovKernel κ := ⟨fun c => isProbabilityMeasure_downKer hk (obs v c)⟩
    exact hfm.stronglyMeasurable.integral_kernel (κ := κ)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, P, hψ, hPp, h1, h2, h3⟩ := hupp w c hw hwb hcpos hc0 (ns ∘ φ) hnsφ
  refine ⟨fun n => φ (ψ n), ?_⟩
  have hlim : ∫ x, f x ∂((directWalkLaw k .left w).map Prod.snd) =
      ∫ z : Samples, ∫ x, f x ∂(downKer k (obs w z.1)) ∂P := by
    rw [integral_down hk hw hfm hC, ← h1,
      integral_map measurable_fst.aemeasurable (hmean w).aestronglyMeasurable]
  have hseq : ∀ n, ∫ x, f x ∂((directWalkLaw k .left (w.changeBottom (c (ns (φ (ψ n)))))).map
        Prod.snd) =
      ∫ z : Samples, ∫ x, f x ∂(downKer k
        (obs (w.changeBottom (c (ns (φ (ψ n))))) (z.2 n))) ∂P := by
    intro n
    have hm2 : Measurable fun z : Samples => z.2 n := (measurable_pi_apply n).comp measurable_snd
    have e2 : P.map (fun z => z.2 n) = passLaw k .left (w.changeBottom (c (ns (φ (ψ n))))) := h2 n
    rw [integral_down hk (hwn _) hfm hC, ← e2,
      integral_map hm2.aemeasurable (hmean _).aestronglyMeasurable]
  rw [hlim]
  simp only [hseq]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((hmean _).comp_measurable
      ((measurable_pi_apply n).comp measurable_snd)).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ fun z => ?_) ?_
  · haveI := isProbabilityMeasure_downKer hk
      (obs (w.changeBottom (c (ns (φ (ψ n))))) (z.2 n))
    have := norm_integral_le_of_norm_le_const (μ := downKer k
      (obs (w.changeBottom (c (ns (φ (ψ n))))) (z.2 n))) (f := f) (C := C)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
    simpa using this
  · filter_upwards [h3] with z hz
    exact hdown _ _ hz f hf ⟨C, hC⟩

end IGBlueprint.Lib.N8_4
