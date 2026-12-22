import IGBlueprint.Lib.N27_3_HistChart
import IGBlueprint.Lib.N27_3_HistCut
import IGBlueprint.Lib.N27_3_SlitNest
import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3_StopTests
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_3LaunchRead
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N27_3_DiskStop
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N27_4_ArcClock
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N27_1ChartCond

/-! Node 27.3, `slitTransfer`: a universal local decoder of the nest `N`, read in the chart of the
slit disk, gives the slit segment of an actual ray. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N22_1
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N27_1.Q025.Items.Versions
open QuantumZipper (Hbar)

local instance : BorelSpace Sph := ⟨rfl⟩

/-- Every stage ray is the exit from its window of a generated plane ray. -/
theorem stage_source {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (d : Background)
    (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i m, ∃ e : PlaneRay, e.generated ∧ e ∈ N20_0.planeCont ∧
      γ x i m = e.exitRay (exhauster (around d.U (z i)) m) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hk', hfits, _, _, hSam, _⟩ := hF
  set p : Seed := .flow k 0 0 with hpd
  have hp : p.good := ⟨hk'.1, by simp [p, Seed.flow]; linarith [hk'.2]⟩
  by_cases htop : d.U = ⊤
  · have hS := hSam i
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hfst : HasLawOn P e p.rayLaw := by
      refine ⟨heLaw.1.fst, ?_⟩
      have h := congrArg (fun m => m.map Prod.fst) heLaw.2
      rw [N24_5.map_fst_entrance hp,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable heLaw.1] at h
      exact h
    have har : around d.U (z i) = ⊤ := by simp [around, htop]
    rw [har]
    have h3 : ∀ᵐ x ∂P, (e x).generated ∧ e x ∈ N20_0.planeCont :=
      ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ a ∈ N20_0.planeCont) hfst.1
        (hfst.2.symm ▸ (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => by
          have hl : Continuous a.U := by
            refine continuous_iff_continuousAt.2 fun t => ?_
            exact (ha.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
          exact ⟨ha.1, ⟨hl, by
            exact continuous_iff_continuousAt.2 fun t =>
              (ha.1 (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))⟩, ha.2.1⟩)
    filter_upwards [h3, hseq] with x hx hs m
    obtain ⟨j, _, hγx⟩ := hs
    change γ x i = _ at hγx
    have hc := hx.2
    have hb : turnedRay j (e x) m = ((e x).addIndex j).exitRay (exhauster ⊤ m) := by
      show (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m) = _
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    have he : γ x i = turnedRay j (e x) := by
      rw [hγx]
      funext m
      show ((e x).addIndex j).exitRay (exhauster ⊤ m)
        = (N20_0.planeContinuous ((e x).addIndex j)).exitRay (exhauster ⊤ m)
      rw [N25_1.planeContinuous_eq_of_cont (turned_cont hc j)]
    exact ⟨(e x).addIndex j, fun T => N26_1.geometricTo_addIndex (hx.1 T) j, turned_cont hc j,
      by rw [he, hb]⟩
  · have hsample := hSam i
    obtain ⟨hzU, -, hs⟩ := hsample
    dsimp only at hs
    rw [if_neg htop] at hs
    set V := around d.U (z i) with hVdef
    set mV : ℂ → ℝ := fun w => d.m (w + z i) + θ i * p.σ with hmV
    have hlaw : HasLawOn P (fun x => (γ x i, moveField V (z i) (θ i * p.σ) (h x)))
        (maximal p V mV) := hs
    have hU : properData V mV := N25_1.properData_around hfits.1 hfits.2.1 htop hzU _
    have h22 := N25_1.n22_1_hyp
    have hEx : Exhausts V (exhauster V) := N27_1.exhausts_exhauster h22 hp hU
    have hl : ∀ m, HasLawOn (maximal p V mV) (fun y => (y.1 m, y.2))
        (exitJoint p mV (exhauster V m) V) := N27_1.hasLawOn_maximal h22 hp hU
    have hgen : ∀ᵐ y ∂maximal p V mV, ∀ m, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
        y.1 m = e.exitRay (exhauster V m) := by
      rw [ae_all_iff]
      intro m
      have hrep := candidateRep_exit hp hU (hEx.1 m).1
      have h2 := N27_1.RayMarginal.ae_marginal_generated hp hrep
      rw [← (hl m).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hl m).1]
        at h2
      exact ae_of_ae_map (measurable_fst.comp_aemeasurable (hl m).1) h2
    rw [← hlaw.2] at hgen
    filter_upwards [ae_of_ae_map hlaw.1 hgen] with x hx m
    obtain ⟨e, hg, hX, he⟩ := hx m
    refine ⟨e, hg, ⟨⟨?_, ?_⟩, hX⟩, he⟩
    · exact continuous_iff_continuousAt.2 fun t =>
        (hg (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
    · exact continuous_iff_continuousAt.2 fun t =>
        (hg (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))

/-- A paired sample segment of a ready word meets the inner edge of a valid launch, also after it
has been cut by the listed nest. -/
theorem meets_edge {k : ℝ} (hk : 0 < k) {N M : Nest} (hN : N.valid) (hM : M.valid) {B : Launch}
    (hB : B.valid N)
    (hmap : MapsTo (localCoord B.embed) (closure (points N.outer.inside))
      (closure (points M.inner.inside)))
    {w : Word} (hw : w.ready)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ p ∂paired k w,
      ((N4_6.idLaunch w).segment M p.1).start = pt 0 ∧
      ((N4_6.idLaunch w).segment M p.1).trace ⊆ closure half ∧
      (((N4_6.idLaunch w).segment M p.1).trace ∩ B.embed '' N.inner.edge.trace).Nonempty ∧
      ((N4_6.idLaunch w).segment M p.1).finish ∈ M.inner.edge.trace := by
  have hfin : ∀ᵐ p ∂paired k w, p.1.finish = pole := by
    have h := N15_2.ae_finish_pole hk hw.1 hL hR
    rw [← N15_6.paired_fst hk hw.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [N4_1.ae_paired_geom hk hw.1, hfin] with p hp hpole
  obtain ⟨h0, hc⟩ := hp
  have hY : (N4_6.idLaunch w).valid M := N4_6.idLaunch_valid hM hw
  set c := p.1 with hcd
  set E := B.embed '' N.inner.edge.trace with hE
  set F := M.inner.edge.trace with hF
  have hEc : IsClosed E := N4_1.isClosed_E hN hB
  have hmeet : ¬Disjoint c.trace E := by
    intro hd
    have h1 : c.through E = c := IGBlueprint.Lib.N6_3Box.through_eq_self hd
    have h2 := N4_1.segment_trace_subset (N := N) hN hB h0 hc
    rw [← hE, h1] at h2
    have h3 : pole ∈ B.embed '' closure (onSphere N.inner.inside) := by
      rw [← hpole]
      exact h2 (N8_2Arc.finish_mem_trace c)
    exact hB.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN) h3)
  have hseg : (N4_6.idLaunch w).segment M c = c.through F := by
    have h1 := N4_1.launchRecordMap_segment hM hY h0 hc
    have h2 : ∀ z : Curve, N4_1.launchRecordMap M (N4_6.idLaunch w) z = z := by
      intro z
      unfold N4_1.launchRecordMap
      split
      · exact N1_1.map_id z
      · rfl
    rw [h2] at h1
    rw [h1, show (N4_6.idLaunch w).embed = id from rfl, image_id]
  have hsub := N4_1.segment_trace_subset (N := M) hM hY h0 hc
  have hstart : (c.through F).start = pt 0 ∧ (c.through F).trace ⊆ closure half := by
    have hsub' : (c.through F).trace ⊆ c.trace :=
      (N4_1.trace_through_subset c F).trans
        (image_mono (Icc_subset_Icc_right (N4_1.firstTime_mem c F).2))
    refine ⟨?_, hsub'.trans hc⟩
    rw [N27_4.start_through_eq, h0]
  have hcF : ¬Disjoint c.trace F := by
    intro hd
    have h1 : c.through F = c := IGBlueprint.Lib.N6_3Box.through_eq_self hd
    rw [show (N4_6.idLaunch w).embed = id from rfl, image_id, image_id, h1] at hsub
    have h3 : pole ∈ closure (onSphere M.inner.inside) := by
      rw [← hpole]
      exact hsub (N8_2Arc.finish_mem_trace c)
    exact hY.2.2.2.2.2.1 ⟨pole, N4_1.closure_inner_subset hM h3, rfl⟩
  have hfinF : (c.through F).finish ∈ F := by
    obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := not_disjoint_iff.1 hcF
    have hFc : IsClosed F := N9_8.isClosed_trace _
    rw [Curve.through, N1_1J.part_finish]
    by_cases h1 : c.firstTime F < 1
    · exact N27_4.run_firstTime_mem hFc h1
    · have h2 : c.firstTime F = 1 := le_antisymm (N4_1.firstTime_mem c F).2 (not_lt.1 h1)
      have h3 : t = 1 := le_antisymm ht.2 (h2 ▸ N4_1.firstTime_le ht hy)
      rw [h2, ← h3]
      exact hy
  rw [hseg]
  refine ⟨hstart.1, hstart.2, ?_, hfinF⟩
  rw [← not_disjoint_iff_nonempty_inter]
  intro hd
  have h1 : (c.through F).through E = c.through F := IGBlueprint.Lib.N6_3Box.through_eq_self hd
  have hd' : Disjoint (c.through E).trace F :=
    (inner_misses_edge hN hM hB hmap).mono_left (N4_1.segment_trace_subset (N := N) hN hB h0 hc)
  have h2 : (c.through F).through E = c.through E := N27_4.through_earlier hEc hd'
  exact hmeet (IGBlueprint.Lib.N6_3Box.disjoint_of_through hEc (by rw [← h2, h1]; exact hd))

/-- The inverse chart of a generated ray on the closed disk: continuous away from the centre, and
only the preimage in the disk reaches a finite value taken in the disk. -/
theorem inv_chart {e : PlaneRay} (hg : e.generated) (τ : ℝ) :
    ContinuousOn (fun v => localCoord (e.inv τ) v) (closure D \ {0}) ∧
    ∀ v ∈ closure D, v ≠ 0 → ∀ v₀ ∈ D, ∀ q : ℂ, e.inv τ (pt v₀) = pt q →
      localCoord (e.inv τ) v = q → v = v₀ := by
  obtain ⟨hext, h0, -⟩ := (N24_5Ray.atTip_of_generated hg τ).1
  set f := e.inv τ with hfd
  set U := unboundedComp (e.trace τ) with hU
  have hUo : IsOpen (U : Set Sph) := hext.1.2.1.1
  have hbij : BijOn f disc U := hext.1.2.2.1
  have hD0 : (0 : ℂ) ∈ D := by simp [D]
  have h0d : pt 0 ∈ disc := mem_image_of_mem _ hD0
  have hpoleU : pole ∈ (U : Set Sph) := h0 ▸ hbij.mapsTo h0d
  have hcl : ∀ v ∈ closure D, pt v ∈ closure (disc : Set Sph) := fun v hv => by
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem _ hv
  have hcirc : ∀ v ∈ closure D, v ∉ D → f (pt v) ∈ frontier (U : Set Sph) := by
    intro v hv hvD
    refine ArcNonconstancy.mapsTo_frontier hext (mem_image_of_mem _ ?_)
    have h1 : ‖v‖ ≤ 1 := by
      have : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
      rw [this] at hv
      simpa using hv
    have h2 : ¬‖v‖ < 1 := by
      intro h
      exact hvD (by simpa [D] using h)
    have : ‖v‖ = 1 := le_antisymm h1 (not_lt.1 h2)
    simpa [circle] using this
  have hfr : ∀ x ∈ frontier (U : Set Sph), x ∉ (U : Set Sph) := by
    intro x hx hxU
    rw [hUo.frontier_eq] at hx
    exact hx.2 hxU
  have hne : ∀ v ∈ closure D, v ≠ 0 → f (pt v) ≠ pole := by
    intro v hv hv0 hp
    by_cases hvD : v ∈ D
    · have := hbij.injOn (mem_image_of_mem _ hvD) h0d (hp.trans h0.symm)
      exact hv0 (OnePoint.coe_injective this)
    · exact hfr _ (hcirc v hv hvD) (hp ▸ hpoleU)
  constructor
  · intro v hv
    have h1 : ContinuousWithinAt (fun u : ℂ => f (pt u)) (closure D \ {0}) v := by
      have h2 : ContinuousOn (fun u : ℂ => f (pt u)) (closure D) :=
        hext.2.comp OnePoint.continuous_coe.continuousOn hcl
      exact (h2 v hv.1).mono diff_subset
    exact ContinuousAt.comp_continuousWithinAt (f := fun u : ℂ => f (pt u))
      (N4_5.continuousAt_value (hne v hv.1 hv.2)) h1
  · intro v hv hv0 v₀ hv₀ q hq hval
    have hfv : f (pt v) = pt q := by
      have h1 := hne v hv hv0
      revert hval h1
      change value (f (pt v)) = q → f (pt v) ≠ pole → f (pt v) = pt q
      induction f (pt v) using OnePoint.rec with
      | infty => exact fun _ h => absurd rfl h
      | coe a => exact fun h _ => congrArg pt h
    have hvD : v ∈ D := by
      by_contra hvD
      refine hfr _ (hcirc v hv hvD) ?_
      rw [hfv, ← hq]
      exact hbij.mapsTo (mem_image_of_mem _ hv₀)
    have := hbij.injOn (mem_image_of_mem _ hvD) (mem_image_of_mem _ hv₀) (hfv.trans hq.symm)
    exact OnePoint.coe_injective this

/-- The opening map on a set in the closed half-plane that avoids its centre. -/
theorem open_data (o : Opening) (hz : 0 < o.z.im) {K : Set ℂ} (hK : ∀ w ∈ K, 0 ≤ w.im)
    (hzK : o.z ∉ K) :
    ContinuousOn o.f K ∧ MapsTo o.f K (closure D) ∧ ∀ w ∈ K, o.f w ≠ 0 := by
  have hden : ∀ w ∈ K, w - star o.z ≠ 0 := by
    intro w hw h
    have h' := congrArg Complex.im h
    simp at h'
    linarith [hK w hw]
  have hP : ‖o.poleImage‖ = 1 := by
    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
    unfold Opening.poleImage cis
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  refine ⟨?_, ?_, ?_⟩
  · unfold Opening.f
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.sub continuousOn_const) hden
  · intro w hw
    have : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
    rw [this, mem_closedBall_zero_iff]
    unfold Opening.f
    rw [norm_div, norm_mul, hP, one_mul, div_le_one (norm_pos_iff.2 (hden w hw))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      sub_neg_eq_add]
    nlinarith [mul_nonneg (hK w hw) hz.le]
  · intro w hw
    unfold Opening.f
    refine div_ne_zero (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hP]; norm_num)) ?_) (hden w hw)
    exact sub_ne_zero.2 fun h => hzK (h ▸ hw)

/-- A dyadic point near `w`, with a different denominator at every level. -/
def dyad (m : ℕ) (w : ℂ) : ℂ :=
  ⟨((⌊w.re * 2 ^ m⌋ : ℝ) * 2 + 1) / 2 ^ (m + 1), (⌊w.im * 2 ^ m⌋ : ℝ) / 2 ^ m⟩

theorem measurable_dyad (m : ℕ) : Measurable (dyad m) := by
  have h : Measurable fun w : ℂ =>
      (((⌊w.re * 2 ^ m⌋ : ℝ) * 2 + 1) / 2 ^ (m + 1), (⌊w.im * 2 ^ m⌋ : ℝ) / 2 ^ m) := by
    have h1 : Measurable fun w : ℂ => (⌊w.re * 2 ^ m⌋ : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
        (Complex.measurable_re.mul_const _).floor
    have h2 : Measurable fun w : ℂ => (⌊w.im * 2 ^ m⌋ : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
        (Complex.measurable_im.mul_const _).floor
    exact (((h1.mul_const 2).add_const 1).div_const _).prodMk (h2.div_const _)
  exact Complex.measurableEquivRealProd.symm.measurable.comp h

theorem dyad_injective (w : ℂ) : Function.Injective fun m => dyad m w := by
  intro m n hmn
  have hre : ((⌊w.re * 2 ^ m⌋ : ℝ) * 2 + 1) / 2 ^ (m + 1)
      = ((⌊w.re * 2 ^ n⌋ : ℝ) * 2 + 1) / 2 ^ (n + 1) := congrArg Complex.re hmn
  have key : ∀ (a b : ℤ) (m n : ℕ), m < n →
      ((a : ℝ) * 2 + 1) / 2 ^ (m + 1) ≠ ((b : ℝ) * 2 + 1) / 2 ^ (n + 1) := by
    intro a b m n hlt h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h' : (a * 2 + 1) * 2 ^ (m + d + 1 + 1) = (b * 2 + 1) * 2 ^ (m + 1) := by exact_mod_cast h
    have h'' : (a * 2 + 1) * 2 ^ (d + 1) = b * 2 + 1 := by
      refine mul_right_cancel₀ (pow_ne_zero (m + 1) (two_ne_zero (α := ℤ))) ?_
      rw [← h']
      ring
    have heven : (2 : ℤ) ∣ b * 2 + 1 := h'' ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    omega
  rcases lt_trichotomy m n with h | h | h
  · exact absurd hre (key _ _ _ _ h)
  · exact h
  · exact absurd hre.symm (key _ _ _ _ h)

theorem tendsto_dyad (w : ℂ) : Tendsto (fun m => dyad m w) atTop (𝓝 w) := by
  have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun m => ?_) (by have h1 := h0.add h0; rwa [add_zero] at h1))
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hre : |(dyad m w - w).re| ≤ (1 / 2 : ℝ) ^ m := by
    have h1 := Int.floor_le (w.re * 2 ^ m)
    have h3 := Int.lt_floor_add_one (w.re * 2 ^ m)
    have e : (dyad m w - w).re
        = ((⌊w.re * 2 ^ m⌋ : ℝ) + 1 / 2 - w.re * 2 ^ m) / 2 ^ m := by
      show ((⌊w.re * 2 ^ m⌋ : ℝ) * 2 + 1) / 2 ^ (m + 1) - w.re = _
      rw [pow_succ]
      field_simp
    rw [e, abs_div, abs_of_pos h2, div_pow, one_pow]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have him : |(dyad m w - w).im| ≤ (1 / 2 : ℝ) ^ m := by
    have h1 := Int.floor_le (w.im * 2 ^ m)
    have h3 := Int.lt_floor_add_one (w.im * 2 ^ m)
    have e : (dyad m w - w).im = ((⌊w.im * 2 ^ m⌋ : ℝ) - w.im * 2 ^ m) / 2 ^ m := by
      show (⌊w.im * 2 ^ m⌋ : ℝ) / 2 ^ m - w.im = _
      field_simp
    rw [e, abs_div, abs_of_pos h2, div_pow, one_pow]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)

/-- A measurable function that is right at all dyadic points with at most one exception gives a
measurable function that is right at every point of continuity in an open set. -/
theorem exists_fill {Ω : Type*} [MeasurableSpace Ω] (ψ : Ω × ℂ → ℂ) (hψ : Measurable ψ) :
    ∃ φ : Ω × ℂ → ℂ, Measurable φ ∧ ∀ (h : Ω) (g : ℂ → ℂ) (U : Set ℂ), IsOpen U →
      ContinuousOn g U → {w ∈ U | ψ (h, w) ≠ g w}.Subsingleton →
      ∀ w ∈ U, φ (h, w) = g w := by
  have hm (m : ℕ) : Measurable fun p : Ω × ℂ => ψ (p.1, dyad m p.2) :=
    hψ.comp (measurable_fst.prodMk ((measurable_dyad m).comp measurable_snd))
  refine ⟨fun p => limUnder atTop fun m => ψ (p.1, dyad m p.2),
    (StronglyMeasurable.limUnder fun m => (hm m).stronglyMeasurable).measurable,
    fun h g U hU hg hbad w hw => ?_⟩
  refine Tendsto.limUnder_eq ?_
  have hmem : ∀ᶠ m in atTop, dyad m w ∈ U := (tendsto_dyad w).eventually (hU.mem_nhds hw)
  have hgood : ∀ᶠ m in atTop, dyad m w ∉ {w ∈ U | ψ (h, w) ≠ g w} := by
    have hfin : {m | dyad m w ∈ {w ∈ U | ψ (h, w) ≠ g w}}.Finite :=
      (hbad.finite.preimage (dyad_injective w).injOn)
    rw [← Nat.cofinite_eq_atTop]
    exact hfin.eventually_cofinite_notMem
  have hlim : Tendsto (fun m => g (dyad m w)) atTop (𝓝 (g w)) :=
    ((hg.continuousAt (hU.mem_nhds hw)).tendsto).comp (tendsto_dyad w)
  refine hlim.congr' ?_
  filter_upwards [hmem, hgood] with m h1 h2
  by_contra h3
  exact h2 ⟨h1, fun e => h3 e.symm⟩

/-- A curve from the tip which ends on the inner edge of the listed nest meets the image of the
inner edge of the launch. -/
theorem meets_of_finish {N M : Nest} (hN : N.valid) (hM : M.valid) {B : Launch} (hB : B.valid N)
    (hmap : MapsTo (localCoord B.embed) (closure (points N.outer.inside))
      (closure (points M.inner.inside)))
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hf : c.finish ∈ M.inner.edge.trace) :
    (c.trace ∩ B.embed '' N.inner.edge.trace).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  intro hd
  have h1 : c.through (B.embed '' N.inner.edge.trace) = c :=
    IGBlueprint.Lib.N6_3Box.through_eq_self hd
  have h2 := N4_1.segment_trace_subset (N := N) hN hB h0 hc
  rw [h1] at h2
  exact disjoint_left.1 (inner_misses_edge hN hM hB hmap) (h2 (N8_2Arc.finish_mem_trace c)) hf

/-- The tests of the stopped openings along the rays of an ordinary family. -/
theorem hist_tests {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (MarkedHistory × (Curve × Fld N.middle.inside))} (hT' : MeasurableSet T')
    {Qh : MarkedHistory → Prop} (w : ℂ) (r x : ℝ)
    (hown : ∀ (c : MarkedHistory) (J : Measure (Curve × Fld N.middle.inside)),
      c.2 ∈ N20_0.planeCont → Qh c →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).usable N →
      baseLaunch.matchesOn N k (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).model →
      (N27_1.CapOpening.opening (Seed.flow k 0 0).ρ ⟨w, r, x⟩ c).tested N k J →
      ∀ᵐ v ∂J, (c, v) ∈ T')
    {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hfam : OrdinaryFamily d k P z θ h γ) (i : Fin 2) {Kc : Set ℂ} (hKc : IsClosed Kc)
    (r₀ s₀ : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂P, ∀ (σ : ℝ), σ = diskStop Kc r₀ s₀ (exhauster (around d.U (z i)) j) (γ ω i j) →
      σ < Ray.endTime (around d.U (z i)) (γ ω i) j →
      ∀ o : Opening, o = ⟨(γ ω i j).lifted (Seed.flow k 0 0).ρ σ, w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      MapsTo (localCoord ((γ ω i j).inv σ) ∘ o.f) (closure (points N.outer.inside))
        (points (exhauster (around d.U (z i)) j)) →
      Qh (σ, (γ ω i j).absolute σ) →
      ((σ, (γ ω i j).absolute σ),
        o.fromExit N (Seed.flow k 0 0) σ
          ((γ ω i j, moveField (around d.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) (h ω)) :
            ExitPair (around d.U (z i)))) ∈ T' := by
  obtain ⟨-, hfit, hP, hlaw, hray, -⟩ := hfam
  have hS := hray i
  by_cases htop : d.U = ⊤
  · simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hU : around d.U (z i) = ⊤ := by simp [around, htop]
    have hpl := hist_sample hk hN hT' w r x hown (γ := fun ω => γ ω i) heLaw hseq hKc r₀ s₀ j
    rw [hU]
    filter_upwards [hpl] with ω hω σ hσ hs o ho hu hun hm hmaps hq
    subst hσ
    exact hω hs o ho hu hun hm hmaps hq
  · obtain ⟨hzU, -, hcase⟩ := hS
    dsimp only at hcase
    rw [if_neg htop] at hcase
    have hU : properData (around d.U (z i))
        (fun v => d.m (v + z i) + θ i * (Seed.flow k 0 0).σ) :=
      N25_1.properData_around hfit.1 hfit.2.1 htop hzU _
    have hprop := hist_proper hk hN hU hT' w r x hown hKc r₀ s₀ j
    rw [← hcase.2] at hprop
    filter_upwards [ae_of_ae_map hcase.1 hprop] with ω hω σ hσ hs o ho hu hun hm hmaps hq
    subst hσ
    exact hω hs o ho hu hun hm hmaps hq

/-- The listed openings carry a measurable chart of the slit disk. -/
def slitHist (k : ℝ) (T : N27_1.CapOpening.Template) (N M : Nest)
    (φ : MarkedHistory × ℂ → ℂ) (hist : MarkedHistory) : Prop :=
  ∃ (φ' : SphereMap) (β' : ℂ → ℝ),
    let B : Launch := ⟨(N27_1.CapOpening.opening (Seed.flow k 0 0).ρ T hist).word, φ', β'⟩
    B.valid N ∧ baseLaunch.matchesOn N k B ∧
    MapsTo (localCoord φ') (closure (points N.outer.inside))
      (closure (points M.inner.inside)) ∧
    ∀ w' ∈ points N.outer.inside, localCoord φ' w' = φ (hist, w')

/-- The measurable event of a decoded tested read. -/
def slitSet (N M : Nest) (G : Fld N.middle.inside → Curve)
    (R : MarkedHistory × (Curve × Fld M.middle.inside) → Fld N.middle.inside × Curve) :
    Set (MarkedHistory × (Curve × Fld M.middle.inside)) :=
  {q | q.2.1.start = pt 0 ∧ q.2.1.trace ⊆ closure half ∧ q.2.1.finish ∈ M.inner.edge.trace ∧
    G (R q).1 = (R q).2}

theorem measurableSet_slitSet (N M : Nest) {G : Fld N.middle.inside → Curve} (hG : Measurable G)
    {R : MarkedHistory × (Curve × Fld M.middle.inside) → Fld N.middle.inside × Curve}
    (hR : Measurable R) : MeasurableSet (slitSet N M G R) := by
  have hc : Measurable fun q : MarkedHistory × (Curve × Fld M.middle.inside) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have h1 : MeasurableSet {c : Curve | c.start = pt 0} :=
    N1_1.measurable_start (measurableSet_singleton _)
  have h2 : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have e : {c : Curve | c.trace ⊆ closure half}
        = ⋂ q : ℚ, {c : Curve | c.run q ∈ closure half} := by
      ext c
      rw [mem_iInter]
      constructor
      · exact fun h q => h (N9_8.run_mem_trace c q)
      · intro h y hy
        refine closure_minimal ?_ isClosed_closure ((N15_3.trace_iff c y).1 hy)
        rintro _ ⟨q, rfl⟩
        exact h q
    rw [e]
    exact MeasurableSet.iInter fun q => N1_1.measurable_run _ isClosed_closure.measurableSet
  have h3 : MeasurableSet {c : Curve | c.finish ∈ M.inner.edge.trace} :=
    N1_1.measurable_finish (N9_8.isClosed_trace _).measurableSet
  have h4 : MeasurableSet {q | G (R q).1 = (R q).2} :=
    measurableSet_eq_fun (hG.comp (measurable_fst.comp hR)) (measurable_snd.comp hR)
  exact (hc h1).inter ((hc h2).inter ((hc h3).inter h4))

/-- **`slitTransfer`.** -/
theorem slitTransfer (k : ℝ) (hk : flowing k) : SlitTransfer k := by
  intro L Φ hΦ Ω _ d P z θ h γ hfam N hN G hG huniv c hc
  set p : Seed := Seed.flow k 0 0 with hpd
  have hρ : -2 < p.ρ := by
    have h4 := hk.2
    simp only [hpd, Seed.flow, mul_zero, zero_div, add_zero]
    linarith
  -- the statement for one ray, one stop and one listed opening
  have key : ∀ (i : Fin 2) (r s₀ : ℚ) (n idx : ℕ), ∀ᵐ x ∂P, ∀ (u τ σ : ℝ) (α : ℂ → ℝ),
      let a := Passage.ray d.U (z i) (γ x i) k (θ i)
      Cut a c r u τ σ → τ < s₀ → τ < Ray.endTime (around d.U (z i)) (γ x i) n →
      ∀ (e : PlaneRay), e.generated → e ∈ N20_0.planeCont →
        γ x i n = e.exitRay (exhauster (around d.U (z i)) n) →
        Transfer.regular d.U (z i) (γ x i) →
      ∀ (φ' : SphereMap) (β' : ℂ → ℝ),
        let o : Opening := ⟨(γ x i n).lifted p.ρ τ, (L idx).1.1, (L idx).1.2.1, (L idx).1.2.2⟩
        let M := (L idx).2
        let B : Launch := ⟨o.word, φ', β'⟩
        o.usable M → o.unforced → baseLaunch.matchesOn M k o.model →
        MapsTo (localCoord ((γ x i n).inv τ) ∘ o.f) (closure (points M.outer.inside))
          (points (exhauster (around d.U (z i)) n)) →
        B.valid N → baseLaunch.matchesOn N k B →
        MapsTo (localCoord φ') (closure (points N.outer.inside))
          (closure (points M.inner.inside)) →
        (∀ w ∈ onSphere N.outer.inside,
          φ' w = pt (o.inv ((γ x i n).jCoord τ (value (Φ c (a.piece u τ) w) - z i)))) →
        ∀ f : Fld d.U,
          let y := o.fromExit M p τ
            (γ x i n, moveField (around d.U (z i)) (z i) (θ i * p.σ) f)
          coordField N.middle.inside (localCoord φ') β' (chi k) y.2
              = coordField N.middle.inside (localCoord (Φ c (a.piece u τ))) α (chi k) f →
          B.segment N y.1 = slitSegment ⟨Word.bare, Φ c (a.piece u τ), α⟩ N (a.piece τ σ) →
          f = h x →
          G (coordField N.middle.inside (localCoord (Φ c (a.piece u τ))) α (chi k) (h x))
            = slitSegment ⟨Word.bare, Φ c (a.piece u τ), α⟩ N (a.piece τ σ) := by
    intro i r s₀ n idx
    set M := (L idx).2 with hMd
    by_cases hM : M.valid
    swap
    · refine Eventually.of_forall fun x => ?_
      intro u τ σ α a _ _ _ e _ _ _ _ φ' β' o M' B husable
      exact absurd husable.2.1 hM
    set T : N27_1.CapOpening.Template := ⟨(L idx).1.1, (L idx).1.2.1, (L idx).1.2.2⟩ with hTd
    set U := around d.U (z i) with hUd
    set W := exhauster U n with hWd
    set Kc : Set ℂ := {w | w + z i ∉ c.inn.disk} with hKcd
    have hKc : IsClosed Kc :=
      (isOpen_ball.preimage (continuous_add_const (z i))).isClosed_compl
    set F := closure c.out.disk with hFd
    have hzF : z i ∉ F := hc.2 i
    set K := closure (points M.inner.inside) ∩ {w : ℂ | 0 ≤ w.im} with hKd
    have hKcompact : IsCompact K :=
      (N4_1.isCompact_closure_cap hM.1).inter_right
        (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨ψ, hψ, hψspec⟩ := exists_histChart T p.ρ (Φ c) (hΦ c) (z i) isClosed_closure hzF
      hKcompact
    obtain ⟨φ, hφ, hφspec⟩ := exists_fill (Ω := MarkedHistory) ψ hψ
    obtain ⟨R, hR, hRspec⟩ := launch_read_measurable (k := k) hN hM (fun h w => φ (h, w)) hφ
    have hown : ∀ (c' : MarkedHistory) (J : Measure (Curve × Fld M.middle.inside)),
        c'.2 ∈ N20_0.planeCont → slitHist k T N M φ c' →
        (N27_1.CapOpening.opening p.ρ T c').usable M →
        baseLaunch.matchesOn M k (N27_1.CapOpening.opening p.ρ T c').model →
        (N27_1.CapOpening.opening p.ρ T c').tested M k J →
        ∀ᵐ v ∂J, (c', v) ∈ slitSet N M G R := by
      intro c' J hc' hQ hu _ ht
      obtain ⟨o, ho⟩ : ∃ o : Opening, o = N27_1.CapOpening.opening p.ρ T c' := ⟨_, rfl⟩
      rw [← ho] at hu ht
      obtain ⟨φ', β', hBv, hBm, hBmap, hBφ⟩ := hQ
      rw [← ho] at hBv hBm
      obtain ⟨B, hBd⟩ : ∃ B : Launch, B = ⟨o.word, φ', β'⟩ := ⟨_, rfl⟩
      rw [← hBd] at hBv hBm
      have hBw : B.word = o.word := by rw [hBd]
      have hBe : B.embed = φ' := by rw [hBd]
      rw [← hBe] at hBmap hBφ
      have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
      have ha : o.a = c'.2.lifted p.ρ c'.1 := by
        rw [ho]
        exact N27_1.CapOpening.opening_a hc'
      have hw : o.word.ready := N27_1.OpeningWord.word_ready_lifted o hu.1 hz hρ ha
      have hsub : ∀ (l : List (ℝ × ℝ)), l.length ≤ o.a.data.length →
          ∀ a b : Fin l.length, a = b := by
        intro l hl a b
        have h1 : o.a.data.length = 1 := N27_1.OpeningWord.lifted_length_eq o ha
        have := a.isLt
        have := b.isLt
        exact Fin.ext (by omega)
      have hmin : ∀ y : ℝ × ℝ, y.2 = p.ρ → -2 < min y.2 0 := fun y hy =>
        lt_min (hy ▸ hρ) (by norm_num)
      have hL : -2 < ∑ i, min (o.word.ρL i) 0 := by
        refine N27_1.OpeningWord.sum_gt_of_subsingleton
          (hsub _ (N27_1.OpeningWord.length_left_le o)) _ _ fun j => ?_
        obtain ⟨m, -, hm⟩ := N27_1.OpeningWord.mem_left (List.get_mem o.word.left j)
        refine hmin _ ?_
        rw [hm]
        exact N27_1.OpeningWord.lifted_ρ_eq o ha m
      have hRr : -2 < ∑ i, min (o.word.ρR i) 0 := by
        refine N27_1.OpeningWord.sum_gt_of_subsingleton
          (hsub _ (N27_1.OpeningWord.length_right_le o)) _ _ fun j => ?_
        obtain ⟨m, -, hm⟩ := N27_1.OpeningWord.mem_right (List.get_mem o.word.right j)
        refine hmin _ ?_
        rw [hm]
        exact N27_1.OpeningWord.lifted_ρ_eq o ha m
      have hgood : ∀ᵐ q ∂paired k o.word,
          (c', ((N4_6.idLaunch o.word).segment M q.1,
            (N4_6.idLaunch o.word).localField M k q.2)) ∈ slitSet N M G R := by
        filter_upwards [meets_edge hk.1 hN hM hBv hBmap hw hL hRr,
          N4_1.ae_paired_geom hk.1 hw.1, hBw ▸ huniv B hBv hBm] with q h1 h2 h3
        obtain ⟨hs, htr, hmeet, hfin⟩ := h1
        have hread := hRspec c' B hBv hBm hBφ hBmap _
          ((N4_6.idLaunch o.word).localField M k q.2) hs htr hmeet
        obtain ⟨hr1, hr2⟩ := read_through hN hM hBv hBmap hw k
        refine ⟨hs, htr, hfin, ?_⟩
        rw [hread]
        show G (coordField N.middle.inside (localCoord B.embed) B.arg (chi k) _)
          = B.segment N _
        rw [hr2, hr1 q.1 h2.1 h2.2]
        exact h3
      have hslice : MeasurableSet {v | (c', v) ∈ slitSet N M G R} :=
        measurable_prodMk_left (measurableSet_slitSet N M hG hR)
      have hexp : o.model.experiment M k = (paired k o.word).map (fun q =>
          ((N4_6.idLaunch o.word).segment M q.1,
            (N4_6.idLaunch o.word).localField M k q.2)) := rfl
      have h5 : ∀ᵐ v ∂o.model.experiment M k, (c', v) ∈ slitSet N M G R := by
        rw [hexp]
        have hae := N4_1.aemeasurable_segField hk.1 hM (N4_6.idLaunch_valid hM hw)
        exact (ae_map_iff hae hslice).2 hgood
      exact ht.1.1.ae_le h5
    filter_upwards [hist_tests hk hM (measurableSet_slitSet N M hG hR) T.z T.R T.x hown d P z θ
      h γ hfam i hKc r s₀ n] with x hx
    intro u τ σ α a hcut hs₀ hτ e heg hec hbe hreg φ' β' o M' B husable hunf hmatchM hMaps hBv
      hmatchN hmapN hφ' f y hread1 hread2 hf
    subst hf
    set b := γ x i n with hbd
    set Te := e.exitTime W with hTed
    have hb : b = e.absolute Te := hbe
    have hW0 : (0 : ℂ) ∈ points W := (hreg.1.1 n).1.1
    have hbdd : BddBelow {v | e.η v ∉ points W} := bddBelow_exit_of_generated heg hW0
    have hτb : τ < b.exitTime W := hτ
    have hτT : τ ≤ Te := by
      by_contra hcon
      have hcon' : Te < τ := not_le.1 hcon
      have hbη' : ∀ v, b.η v = e.η (min Te v) := fun v => by
        rw [hb]
        rfl
      by_cases hne : {v | e.η v ∉ points W}.Nonempty
      · have hcont : Continuous e.η := by
          refine continuous_iff_continuousAt.2 fun t => ?_
          exact (heg (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))
        have hcl : IsClosed {v | e.η v ∉ points W} := W.isOpen.isClosed_compl.preimage hcont
        have hmem : e.η Te ∉ points W := hcl.csInf_mem hne hbdd
        have h1 : b.η Te ∉ points W := by rwa [hbη', min_self]
        have h2 : b.exitTime W ≤ Te := by
          obtain ⟨lb, hlb⟩ := hbdd
          refine csInf_le ⟨lb, fun v hv => ?_⟩ h1
          have h3 : e.η (min Te v) ∉ points W := by rw [← hbη']; exact hv
          exact (hlb h3).trans (min_le_right _ _)
        exact lt_irrefl _ (hτb.trans (h2.trans_lt hcon'))
      · have h0 : {v | e.η v ∉ points W} = ∅ := not_nonempty_iff_eq_empty.1 hne
        have hT0 : Te = 0 := by
          show sInf {v | e.η v ∉ points W} = 0
          rw [h0, Real.sInf_empty]
        have h1 : {v | b.η v ∉ points W} = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
          have h3 : e.η (min Te v) ∉ points W := by rw [← hbη']; exact hv
          exact hne ⟨_, h3⟩
        have h2 : b.exitTime W = 0 := by
          show sInf {v | b.η v ∉ points W} = 0
          rw [h1, Real.sInf_empty]
        rw [h2] at hτb
        rw [hT0] at hcon'
        exact lt_irrefl _ (hτb.trans hcon')
    have hbη : ∀ v ≤ τ, b.η v = e.η v := fun v hv => by
      rw [hb]
      exact N27_1.StopAgree.absolute_eta_of_le (hv.trans hτT)
    have hbinv : b.inv τ = e.inv τ := by
      rw [hb]
      exact N27_1.StopAgree.inv_absolute hτT
    have hbabs : b.absolute τ = e.absolute τ := by
      rw [hb]
      exact N27_1.Galmarino.absolute_absolute_of_le hτT
    have hblift : b.lifted p.ρ τ = e.lifted p.ρ τ := by
      rw [hb]
      exact N27_1.ExitChainStep.lifted_absolute hτT
    have haI : ∀ v ≤ τ, v ∈ a.I := fun v hv => ⟨n, hv.trans hτ.le⟩
    have hapos : ∀ v ≤ τ, a.pos v = b.η v + z i := fun v hv => by
      rw [Transfer.passage_pos hreg (haI v hv)]
      exact Transfer.atPoint_stage hreg (hv.trans hτ.le)
    have hbbdd : BddBelow {v | b.η v ∉ points W} := by
      obtain ⟨lb, hlb⟩ := hbdd
      refine ⟨min lb Te, fun v hv => ?_⟩
      by_cases hvT : v ≤ Te
      · have h3 : e.η v ∉ points W := by
          rw [← N27_1.StopAgree.absolute_eta_of_le (e := e) hvT, ← hb]
          exact hv
        exact (min_le_left _ _).trans (hlb h3)
      · exact (min_le_right _ _).trans (le_of_not_ge hvT)
    have hin : ∀ v ≤ τ, b.η v ∈ points W := by
      intro v hv
      by_contra h1
      exact absurd (hτb.trans_le ((csInf_le hbbdd h1).trans hv)) (lt_irrefl _)
    have hstop : τ = diskStop Kc r s₀ W b := by
      have hmem : τ ∈ insert (s₀ : ℝ) {v | b.η v ∉ points W ∨ ((r : ℝ) ≤ v ∧ b.η v ∈ Kc)} := by
        refine mem_insert_of_mem _ (Or.inr ⟨hcut.rτ.le, ?_⟩)
        show b.η τ + z i ∉ c.inn.disk
        rw [← hapos τ le_rfl]
        exact hcut.tip
      have hlow : τ ∈ lowerBounds
          (insert (s₀ : ℝ) {v | b.η v ∉ points W ∨ ((r : ℝ) ≤ v ∧ b.η v ∈ Kc)}) := by
        rintro v (rfl | hv | ⟨hrv, hv⟩)
        · exact hs₀.le
        · by_contra h1
          exact hv (hin v (not_le.1 h1).le)
        · by_contra h1
          have h2 : v < τ := not_le.1 h1
          apply hv
          rw [← hapos v h2.le]
          exact hcut.inner v ⟨hrv, h2⟩
      exact (IsLeast.csInf_eq ⟨hmem, hlow⟩).symm
    have hbc : b ∈ N20_0.planeCont := by
      rw [hb]
      exact ⟨⟨hec.1.1.comp (continuous_const.min continuous_id),
        hec.1.2.comp (continuous_const.min continuous_id)⟩,
        hec.2.comp (continuous_const.min continuous_id)⟩
    have hbabsc : b.absolute τ ∈ N20_0.planeCont :=
      ⟨⟨hbc.1.1.comp (continuous_const.min continuous_id),
        hbc.1.2.comp (continuous_const.min continuous_id)⟩,
        hbc.2.comp (continuous_const.min continuous_id)⟩
    have hopen : N27_1.CapOpening.opening p.ρ T (τ, b.absolute τ) = o := by
      have h1 := N27_1.CapOpening.opening_a (T := T) (ρ := p.ρ) (x := (τ, b.absolute τ)) hbabsc
      have h2 : (b.absolute τ).lifted p.ρ τ = b.lifted p.ρ τ :=
        N27_1.ExitChainStep.lifted_absolute le_rfl
      change Opening.mk _ T.z T.R T.x = Opening.mk _ _ _ _
      exact congrArg (fun a => Opening.mk a T.z T.R T.x) (h1.trans h2)
    have hz : 0 < o.z.im := by linarith [husable.1.2.1, husable.1.2.2.1]
    have hφfill : ∀ w' ∈ points N.outer.inside, localCoord φ' w' = φ ((τ, b.absolute τ), w') := by
      intro w' hw'
      set q : ℂ → ℂ := fun v => localCoord (Φ c (a.piece u τ)) v - z i with hq
      have hUo : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
      have hcont : ContinuousOn (localCoord φ') (points N.outer.inside) :=
        hBv.2.2.2.2.2.2.1.continuousOn
      refine (hφspec (τ, b.absolute τ) (localCoord φ') _ hUo hcont ?_ w' hw').symm
      have hgood : ∀ v ∈ points N.outer.inside, (∃ x' ∈ D, b.inv τ (pt x') = pt (q v)) →
          ψ ((τ, b.absolute τ), v) = localCoord φ' v := by
        intro v hv hex
        obtain ⟨x₀, hx₀, hx₀q⟩ := hex
        set v₀ := b.jCoord τ (q v) with hv₀
        have hspec : v₀ ∈ D ∧ b.inv τ (pt v₀) = pt (q v) := by
          have hex' : ∃ y' : Sph, y' ∈ disc ∧ b.inv τ y' = pt (q v) :=
            ⟨pt x₀, mem_image_of_mem _ hx₀, hx₀q⟩
          have h1 := Classical.epsilon_spec hex'
          obtain ⟨y₁, hy₁, hy₂⟩ := h1.1
          have h2 : v₀ = y₁ := by
            show value (b.j τ (pt (q v))) = y₁
            rw [show b.j τ (pt (q v)) = pt y₁ from hy₂.symm]
            rfl
          rw [h2]
          exact ⟨hy₁, hy₂ ▸ h1.2⟩
        have hvs : pt v ∈ onSphere N.outer.inside := mem_image_of_mem _ hv
        have hcl : v ∈ closure (points N.outer.inside) := subset_closure hv
        set ζ := localCoord φ' v with hζ
        have hζo : ζ = o.inv v₀ := by
          show value (φ' (pt v)) = o.inv v₀
          rw [hφ' _ hvs]
          rfl
        have hζH := (N4_1.embed_pt hBv hv).2
        have hζK : ζ ∈ K := ⟨hmapN hcl, (le_of_lt hζH : 0 ≤ ζ.im)⟩
        have hvpole : v₀ ≠ o.poleImage := by
          intro h1
          have h2 : ζ = 0 := by
            rw [hζo, h1]
            unfold Opening.inv
            rw [sub_self, div_zero]
          have h3 : 0 < ζ.im := hζH
          rw [h2] at h3
          exact lt_irrefl _ h3
        have hfζ : o.f ζ = v₀ := by
          rw [hζo]
          exact N27_1.OpeningLift.f_inv o hz hvpole
        have hKim : ∀ y' ∈ K, 0 ≤ y'.im := fun y' hy' => hy'.2
        have hzK : o.z ∉ K := by
          intro h1
          refine husable.2.2 ?_
          refine closure_mono ?_ h1.1
          exact (N4_1.inner_subset_outer hM)
        obtain ⟨hfc, hfm, hf0⟩ := open_data o hz hKim hzK
        have heinv : e.inv τ = b.inv τ := hbinv.symm
        have hopen' : N27_1.CapOpening.opening p.ρ T (τ, e.absolute τ) = o := by
          rw [← hbabs]
          exact hopen
        have hval : localCoord (e.inv τ) v₀ = q v := by
          show value (e.inv τ (pt v₀)) = q v
          rw [heinv, hspec.2]
          rfl
        have hcontK : ContinuousOn (fun y' => localCoord (e.inv τ) (o.f y')) K := by
          refine (inv_chart heg τ).1.comp hfc fun y' hy' => ⟨hfm hy', ?_⟩
          exact hf0 y' hy'
        have h1 := hψspec e heg hec a τ u (hcut.ur.trans hcut.rτ).le
          (fun y' hy' => by rw [hapos y' hy', hbη y' hy']) hcut.hit
          (fun y' hy' => hcut.before y' (haI y' (hy'.le.trans
            (hcut.ur.trans hcut.rτ).le)) hy')
          v ζ hζK
        rw [hopen', ← hbabs] at h1
        refine h1 hcontK hfm (by rw [hfζ]; exact hval) fun ζ' hζ' hζ'val => ?_
        have h2 := (inv_chart heg τ).2 (o.f ζ') (hfm hζ') (hf0 ζ' hζ') v₀ hspec.1 (q v)
          (by rw [heinv]; exact hspec.2) hζ'val
        have h3 : ζ' ≠ star o.z := by
          intro h4
          have h5 := hKim ζ' hζ'
          rw [h4] at h5
          simp at h5
          linarith
        rw [← N27_1.ChartCond.inv_f o hz h3, h2, ← hζo]
      intro v1 hv1 v2 hv2
      have hj : ∀ v ∈ {w ∈ points N.outer.inside | ψ ((τ, b.absolute τ), w) ≠ localCoord φ' w},
          b.j τ (pt (q v)) = Classical.epsilon (fun _ : Sph => False) := by
        intro v hv
        have hno : ¬∃ x' ∈ D, b.inv τ (pt x') = pt (q v) := fun hex => hv.2 (hgood v hv.1 hex)
        have hpred : (fun x' => x' ∈ disc ∧ b.inv τ x' = pt (q v)) = fun _ : Sph => False := by
          funext x'
          refine propext ⟨fun hx' => ?_, False.elim⟩
          obtain ⟨⟨y₁, hy₁, hy₂⟩, h2⟩ := hx'
          exact hno ⟨y₁, hy₁, hy₂ ▸ h2⟩
        exact congrArg Classical.epsilon hpred
      have h1 : φ' (pt v1) = φ' (pt v2) := by
        rw [hφ' _ (mem_image_of_mem _ hv1.1), hφ' _ (mem_image_of_mem _ hv2.1)]
        have h2 : b.jCoord τ (q v1) = b.jCoord τ (q v2) := by
          show value (b.j τ (pt (q v1))) = value (b.j τ (pt (q v2)))
          rw [hj v1 hv1, hj v2 hv2]
        show pt (o.inv (b.jCoord τ (q v1))) = pt (o.inv (b.jCoord τ (q v2)))
        rw [h2]
      have h2 := hBv.2.2.2.1 (subset_closure (mem_image_of_mem pt hv1.1))
        (subset_closure (mem_image_of_mem pt hv2.1)) h1
      exact OnePoint.coe_injective h2
    have hQ : slitHist k T N M φ (τ, b.absolute τ) := by
      refine ⟨φ', β', ?_⟩
      dsimp only
      rw [hopen]
      exact ⟨hBv, hmatchN, hmapN, hφfill⟩
    have hyT := hx τ hstop hτ o (by rw [hopen.symm]; exact hopen.trans rfl) husable hunf hmatchM
      hMaps hQ
    obtain ⟨hys, hytr, hyfin, hyG⟩ := hyT
    have hmeet := meets_of_finish hN hM hBv hmapN hys hytr hyfin
    have hread := hRspec (τ, b.absolute τ) B hBv hmatchN hφfill hmapN y.1 y.2 hys hytr hmeet
    change G (R ((τ, b.absolute τ), y)).1 = (R ((τ, b.absolute τ), y)).2 at hyG
    change R ((τ, b.absolute τ), y)
      = (coordField N.middle.inside (localCoord φ') β' (chi k) y.2, B.segment N y.1) at hread
    rw [hread] at hyG
    change G (coordField N.middle.inside (localCoord φ') β' (chi k) y.2) = B.segment N y.1 at hyG
    rwa [hread1, hread2] at hyG
  have hall := ae_all_iff.2 fun i => ae_all_iff.2 fun r => ae_all_iff.2 fun s₀ =>
    ae_all_iff.2 fun n => ae_all_iff.2 fun idx => key i r s₀ n idx
  filter_upwards [hall, stage_source hk d P z θ h γ hfam, ae_regular_rays hfam] with x hx hsrc hreg
  intro i r u τ σ n α a hcut hτ hreach
  obtain ⟨idx, φ', β', husable, hunf, hmatchM, hMaps, hBv, hmatchN, hmapN, hφ', hread⟩ := hreach
  obtain ⟨e, heg, hec, hbe⟩ := hsrc i n
  obtain ⟨s₀, hs₀⟩ := exists_rat_gt τ
  obtain ⟨hr1, hr2⟩ := hread (h x)
  exact hx i r s₀ n idx u τ σ α hcut hs₀ hτ e heg hec hbe (hreg i) φ' β' husable hunf hmatchM
    hMaps hBv hmatchN hmapN hφ' (h x) hr1 hr2 rfl

end IGBlueprint.Lib.N27_3
