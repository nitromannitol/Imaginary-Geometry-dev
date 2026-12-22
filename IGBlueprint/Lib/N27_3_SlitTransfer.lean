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
      (((N4_6.idLaunch w).segment M p.1).trace ∩ B.embed '' N.inner.edge.trace).Nonempty := by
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
  rw [hseg]
  refine ⟨hstart.1, hstart.2, ?_⟩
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

end IGBlueprint.Lib.N27_3
