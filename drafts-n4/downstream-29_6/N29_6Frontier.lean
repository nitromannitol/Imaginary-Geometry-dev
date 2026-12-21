import IGBlueprint.Lib.N23_1StationaryFrontier
import IGBlueprint.Lib.N23_1StationaryLawLift
import IGBlueprint.Lib.N23_1SmallWindowStep
import IGBlueprint.Lib.ArcNonconstancy

/-!
# Node 29.6 (Stage 1): Full Periodic Frontiers at Every Real Fresh Tip

Transfers the full `LocalWindowFull` and rational-cut separation invariants of
`N23_1StationaryFrontier` to `p.rayLaw` (using the exact `RadTransfer.ae_map_of_leftInverse`
mechanism of `N23_1StationaryLawLift`), and deduces for `p.rayLaw`-almost every `e`:
1. **`X_mem_Ioo_of_freshTip`**: At every real fresh tip `e.freshTip t`, `e.X t ∈ Ioo 0 fullTurn`.
2. **`periodicFrontier_at_freshTip`**: At every real fresh tip `e.freshTip t` and every rational
   cut `a < t`, `PeriodicFrontier (e.inward a).W (fun r => 2*π - e.X (a + r)) (t - a).toNNReal`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N29_6

open IGBlueprint IGBlueprint.Lib N20_0 N23_1 WinDet RadSew RadTransfer QuantumZipper.RS

/-- Fresh-tip predicate (matching `IGBlueprint.PlaneRay.freshTip`, defined here so `N29_6*`
stays strictly `S29Banks`-free and acyclic). -/
def FreshTip (e : PlaneRay) (t : ℝ) : Prop :=
  e.η t ≠ 0 ∧ e.η t ∉ e.η '' Iio t

/-- Full local window + rational separation bundle on `PlaneRay`. -/
def RayFrontierBundle (e : PlaneRay) : Prop :=
  e.generated ∧ Continuous e.X ∧
  (∀ s : ℚ, LocalWindowFull (e.inward s).W (fun r => 2 * π - e.X ((s : ℝ) + r))) ∧
  (∀ s : ℚ, e.X s ∈ Ioo (0 : ℝ) fullTurn)

/-- Stationary Brownian version of `RayFrontierBundle` (extending `ae_phaseDriver_frontiers`
by retaining `LocalWindowFull` and rational gap separation explicitly). -/
theorem ae_phaseDriver_bundle {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ,
      let X := entranceGap q ρ μ B ω
      let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
      let e : PlaneRay := ⟨U, X, exteriorTipM U⟩
      RayFrontierBundle e := by
  have hAll := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun pole : ℚ =>
    ae_relative_window_full (μ := μ) hq hρ hBm hBc hB (s : ℝ) pole 0 0
  have hSep := ae_all_iff.2 fun s : ℚ => ae_entranceGap_interior (μ := μ) hq.1 hρ hBm hBc hB hB₀ (s : ℝ)
  filter_upwards [hAll, hSep, ae_generated_phaseDriver (μ := μ) hq.1 hρ hBm hBc hB,
    ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB] with ω hAll hSep hGen hGap θ
  dsimp only
  let X := entranceGap q ρ μ B ω
  let U := normalizedPhaseDriver q ρ μ θ (fun t => B t ω) X
  let e : PlaneRay := ⟨U, X, exteriorTipM U⟩
  have he : e.generated := hGen θ
  have hU : Continuous U := N24_5.continuous_U_of_generated he
  refine ⟨he, hGap.1, ?_, fun s => hSep s⟩
  intro s a ha
  dsimp only
  intro T hT hT1 hTc hosc
  let W := (e.inward s).W
  let g : Angle := fun r => 2 * π - X ((s : ℝ) + r)
  let a' := (a : ℝ).toNNReal
  let b : ℚ := s + a
  let R : Angle := fun r => relativeDriver q ρ μ B (b : ℝ) r ω
  let f : Angle := fun r => 2 * π - X ((b : ℝ) + r)
  let c := W a'
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hab : (b : ℝ) = (s : ℝ) + (a' : ℝ) := by
    change ((s + a : ℚ) : ℝ) = (s : ℝ) + ((a : ℝ).toNNReal : ℝ)
    push_cast; rw [Real.coe_toNNReal _ ha']
  have hR (r : ℝ≥0) : R r = -(U ((b : ℝ) + r) - U b) := relativeDriver_eq_phaseDriver q ρ μ θ B b r ω
  have hR0 : R 0 = 0 := by rw [hR]; simp
  have hRc : Continuous R := by
    rw [show R = fun r : ℝ≥0 => -(U ((b : ℝ) + r) - U b) from funext hR]
    exact ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const).neg
  have hWshift : (fun r => c + R r) = shiftW W a' := by
    funext r
    rw [hR, hab]
    dsimp [c, W, PlaneRay.inward, shiftW, e]
    change _ = e.w s - (U ((s : ℝ) + ((a' + r : ℝ≥0) : ℝ)) - U s)
    push_cast
    rw [show (s : ℝ) + (a' : ℝ) + (r : ℝ) = (s : ℝ) + ((a' : ℝ) + r) by ring]
    ring
  have hgshift : f = shiftW g a' := by
    funext r
    dsimp [f, g, shiftW]
    rw [hab]; push_cast; rw [add_assoc]
  obtain ⟨pole, hpole1, hpole2, havoid⟩ := exists_rat_avoids
    (show π / 2 < 3 * π / 2 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (f 0)
  have hy : (pole : ℝ) ∈ Icc (π / 2) (3 * π / 2) := ⟨hpole1.le, hpole2.le⟩
  have hclear := canonical_window_clear_of_osc (continuous_wOf hRc 0) hy hT.le hTc (fun r hr => by
    have hh := hosc r hr
    have h := congrFun hWshift r.toNNReal
    change c + R r.toNNReal = W (a' + r.toNNReal) at h
    change |W (a' + r.toNNReal) - c| ≤ 1 / 4 at hh
    rw [← h, add_sub_cancel_left] at hh
    simpa [wOf, shiftW, hR0] using hh)
  have hloc := hAll b pole
  dsimp only at hloc
  have hloc' := hloc havoid T hT hT1 (by simpa using hclear)
  obtain ⟨hgeom, hread, hc⟩ := hloc'
  have hgen' (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : diskGenerated (fun r => c + R r) r := by
    rw [hWshift]
    apply (diskGenerated_of_cis (W := shiftW W a') (V := exteriorDriver U b) (fun v => ?_) r).2
    · exact (exteriorGenerated_of_generated he b).2 r
    · rw [show exteriorDriver U b v = exteriorDriver U s (a' + v) by
        dsimp [exteriorDriver]; rw [hab]; push_cast; rw [add_assoc]]
      exact inward_cis_exteriorDriver e s (a' + v)
  have hgeom' := RadialWindowGeometry.rotate hgeom hRc c hgen'
  have hread' := RadialWindowForceRead.rotate hread hRc c hgeom.1 hgen'
  have htip (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : radialTip (fun r => c + R r) r = cis c * radialTip R r :=
    N20_1.radialTip_rotate hRc (hgeom.1 r hr) c (hgen' r hr)
  have hc' : ContinuousOn (radialTip (fun r => c + R r)) {r : ℝ≥0 | (r : ℝ) ≤ T} :=
    (continuousOn_const.mul hc).congr htip
  rw [hWshift] at hgeom' hread' hc'
  change RadialWindowForceRead (shiftW W a') f T at hread'
  rw [hgshift] at hread'
  refine ⟨c + pole, pole, hy, rfl, ?_, hread', hc'⟩
  simp only [Int.cast_zero, mul_zero, sub_zero] at hgeom'
  change RadialWindowGeometry (shiftW W a') (c + pole) pole (f 0) T at hgeom'
  rw [hgshift] at hgeom'
  simpa [shiftW] using hgeom'

/-- Transfer `RayFrontierBundle` to the actual frozen whole-plane law `p.rayLaw`. -/
theorem ae_rayFrontierBundle_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, RayFrontierBundle e := by
  obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let P := (W.prod W).prod circleAngleLaw
  obtain ⟨R, hm, hc, he, hLeft, hg⟩ := exists_entranceRay_version (μ := p.μ) hp.1 hp.2 hB hW₀
  have hL := entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg
  have hEq : p.rayLaw = P.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) hL
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hgood := ae_phaseDriver_bundle (μ := p.μ) ⟨hp.1, hq⟩ hp.2 measurable_bilateralNoise continuous_bilateralNoise hBr
    (fun ω => by simp [bilateralNoise, canonBM0_zero])
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) P (W.prod W) := measurePreserving_fst
  have hraw : ∀ᵐ ω ∂P, RayFrontierBundle (rawEntranceRay p.q p.ρ p.μ ω) := by
    filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hgood)] with ω hω
    exact hω (phaseAngle ω.2)
  have hread := measurable_readEntranceSample p.q p.ρ p.μ
  let E := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R (readEntranceSample p.q p.ρ p.μ a) = a}
  have hEm : MeasurableSet E := measurableSet_plane_fixed (hm.comp hread) (fun a => hc _)
  rw [hEq]
  apply RadTransfer.ae_map_of_leftInverse hm hread hEm (fun _ h => h.2.2) ?_ ?_
  · filter_upwards [hLeft] with ω hω
    exact ⟨⟨(hc ω).1, (hc ω).2, by rw [hω]⟩, hω⟩
  · filter_upwards [hraw, he] with ω hω hh
    rwa [hh]

/-- At any real fresh tip `FreshTip e t`, the radial inward tip from any earlier cut `s < t`
cannot lie on `circle` (since `e.inv s` sends `circle` into `frontier (e.domain s) ⊆ pt '' e.trace s`). -/
theorem radialTip_notMem_circle_of_freshTip {e : PlaneRay} (he : e.generated)
    {s t : ℝ} (hst : s < t) (hfresh : FreshTip e t) :
    radialTip (e.inward s).W (t - s).toNNReal ∉ circle := by
  intro hcirc
  let r : ℝ≥0 := (t - s).toNNReal
  have hsr : s + (r : ℝ) = t := by
    dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; ring
  have hstep := ((he t).2.2.2 s hst.le).2.2.2 r (by rw [hsr])
  have htip_eq : e.inv s (pt (radialTip (e.inward s).W r)) = pt (e.η t) := by
    simpa only [hsr] using hstep.2.1
  have hf := (N24_5Ray.atTip_of_generated he s).1
  have hb := ArcNonconstancy.mapsTo_frontier hf.1 (show pt (radialTip (e.inward s).W r) ∈ unitCircle from ⟨_, hcirc, rfl⟩)
  rw [htip_eq] at hb
  -- `frontier (e.domain s) ⊆ pt '' e.trace s` because `e.domain s` is a component of `(pt '' e.trace s)ᶜ`!
  have hcl_tr : IsClosed (pt '' e.trace s) := by
    have hcomp : IsCompact (e.trace s) := by
      -- Prove `IsCompact (e.trace s)` directly via continuous image of `Icc 0 1`!
      let φ : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η (s + Real.log u)
      have hφc : ContinuousOn φ (Icc 0 1) := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
          have hlim : Tendsto (fun x : ℝ => e.η (s + Real.log x)) (𝓝[>] 0) (𝓝 0) :=
            (he s).1.comp (tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero)
          have h0 : Tendsto φ (𝓝[Icc 0 1] 0) (𝓝 0) := by
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε hε
            obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
            refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδpos, fun x ⟨hxB, hxI⟩ => ?_⟩
            rcases eq_or_lt_of_le hxI.1 with rfl | hx0
            · simp [φ, hε]
            · rw [show φ x = e.η (s + Real.log x) by simp [φ, not_le.2 hx0]]
              exact hδ ⟨hxB, hx0⟩
          exact h0
        · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu0)
          have hc_at : ContinuousWithinAt (fun x : ℝ => e.η (s + Real.log x)) (Icc 0 1) u := by
            have hmaps : MapsTo (fun x : ℝ => s + Real.log x) (Ioo 0 2 ∩ Icc 0 1) (Iic s) := fun x hx => by
              have : Real.log x ≤ 0 := Real.log_nonpos hx.2.1 hx.2.2
              linarith
            have hcont_log : ContinuousAt (fun x : ℝ => s + Real.log x) u :=
              continuousAt_const.add (Real.continuousAt_log hu0.ne')
            have hcont_η : ContinuousWithinAt e.η (Iic s) (s + Real.log u) :=
              (he s).2.2.1 _ (by have := Real.log_nonpos hu.1 hu.2; linarith)
            exact (hcont_η.comp hcont_log.continuousWithinAt fun x hx => by
              have := Real.log_nonpos hx.1 hx.2; linarith)
          exact hc_at.congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun x hx => by simp [φ, not_le.2 hx.2])
            (by simp [φ, not_le.2 hu0])
      have himg : φ '' Icc 0 1 = e.trace s := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exact Or.inl (by simp [φ])
          · right; exact ⟨s + Real.log u, by have := Real.log_nonpos hu.1 hu.2; linarith, by simp [φ, not_le.2 hu0]⟩
        · rintro (rfl | ⟨r', hr', rfl⟩)
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
          · refine ⟨Real.exp (r' - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
            simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
      rw [← himg]
      exact isCompact_Icc.image_of_continuousOn hφc
    exact (hcomp.image OnePoint.continuous_coe).isClosed
  have hfr_sub : frontier (e.domain s) ⊆ pt '' e.trace s := by
    intro y hy
    by_contra hnot
    have hopen : IsOpen (pt '' e.trace s)ᶜ := hcl_tr.isOpen_compl
    have hcc : IsOpen (connectedComponentIn (pt '' e.trace s)ᶜ y) := hopen.connectedComponentIn
    have hdisj : Disjoint (e.domain s) (connectedComponentIn (pt '' e.trace s)ᶜ y) := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      have heq := connectedComponentIn_eq hz1
      have heq2 := connectedComponentIn_eq hz2
      have : y ∈ e.domain s := by
        show y ∈ connectedComponentIn (pt '' e.trace s)ᶜ pole
        rw [← heq, heq2]; exact mem_connectedComponentIn hnot
      exact (hf.1.1.2.1.1.frontier_eq ▸ hy).2 this
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hy) _
      (hcc.mem_nhds (mem_connectedComponentIn hnot))
    exact Set.disjoint_left.1 hdisj hz2 hz1
  have hmem_tr : e.η t ∈ e.trace s := by
    obtain ⟨w, hw, heq⟩ := hfr_sub hb
    exact OnePoint.coe_injective heq ▸ hw
  rcases hmem_tr with h0 | ⟨u, hu, hueq⟩
  · exact hfresh.1 h0
  · exact hfresh.2 ⟨u, hu.trans_lt hst, hueq⟩

/-- **First clause of `banksAt`**: At every real fresh tip `t`, `e.X t ∈ Ioo 0 fullTurn`! -/
theorem X_mem_Ioo_of_freshTip {e : PlaneRay} (hB : RayFrontierBundle e)
    {t : ℝ} (hfresh : FreshTip e t) : e.X t ∈ Ioo (0 : ℝ) fullTurn := by
  have he := hB.1
  have hU : Continuous e.U := N24_5.continuous_U_of_generated he
  have hX_Icc : e.X t ∈ Icc (0 : ℝ) fullTurn := ((he t).2.2.2 t le_rfl).1
  -- Pick `T ∈ (0, 1)` small enough for `cot(1/8) * T ≤ 1/4` and oscillation of `e.U` ≤ `1/4` on `[t - T, t + T]`!
  let C : ℝ := max 1 |Real.cot (1 / 8)|
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x := t)) (1 / 8) (by norm_num)
  let T : ℝ := min (1 / 2) (min (1 / (4 * C)) (δ / 2))
  have hTpos : 0 < T := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hT1 : T < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hTc : Real.cot (1 / 8) * T ≤ 1 / 4 := by
    have h1 : T ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Real.cot (1 / 8) ≤ C := (le_abs_self _).trans (le_max_right _ _)
    have hcot_nn : 0 ≤ Real.cot (1 / 8) := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩)
        (Real.sin_pos_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩).le
    calc Real.cot (1 / 8) * T ≤ C * (1 / (4 * C)) := mul_le_mul h2 h1 hTpos.le hC.le
      _ = 1 / 4 := by field_simp [hC.ne']
  -- Pick rational `s ∈ (t - T / 2, t)`!
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show t - T / 2 < t by linarith)
  let W := (e.inward s).W
  let g : Angle := fun r => 2 * π - e.X ((s : ℝ) + r)
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hosc : ∀ a ∈ Icc (0 : ℝ) T, |W (0 + a.toNNReal) - W 0| ≤ 1 / 4 := fun a ha => by
    have hW0 : W 0 = e.w s := by simp [W, PlaneRay.inward]
    have hWa : W (0 + a.toNNReal) - W 0 = -(e.U ((s : ℝ) + a) - e.U s) := by
      simp [W, PlaneRay.inward, Real.coe_toNNReal _ ha.1]
    rw [hWa, abs_neg]
    have hds : dist (s : ℝ) t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hTδ : T ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith
    have hdsa : dist ((s : ℝ) + a) t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hTδ : T ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith [ha.1, ha.2]
    have h1 := hδ hdsa; have h2 := hδ hds
    rw [Real.dist_eq] at h1 h2
    calc |e.U ((s : ℝ) + a) - e.U s| = |(e.U ((s : ℝ) + a) - e.U t) - (e.U s - e.U t)| := by ring_nf
      _ ≤ |e.U ((s : ℝ) + a) - e.U t| + |e.U s - e.U t| := abs_sub _ _
      _ ≤ 1 / 4 := by linarith
  have hloc := hB.2.2.1 s 0 le_rfl T hTpos hT1 hTc (by simpa using hosc)
  obtain ⟨pole, y, hy, hpole, hgeom, hread, hc⟩ := hloc
  let r : ℝ≥0 := (t - s).toNNReal
  have hr_coe : (r : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hs2.le)
  have hrT : (r : ℝ) < T := by rw [hr_coe]; linarith
  have hsr : (s : ℝ) + r = t := by rw [hr_coe]; ring
  have hgen : ∀ q ≤ r, diskGenerated W q := fun q hq =>
    (((he ((s : ℝ) + q)).2.2.2 s (le_add_of_nonneg_right q.2)).2.2.2 q le_rfl).1
  have hW_shift : shiftW W 0 = W := by funext q; simp [shiftW]
  have hg_shift : shiftW g 0 = g := by funext q; simp [shiftW]
  rw [hW_shift] at hread hc
  rw [hg_shift] at hread
  obtain ⟨τ, hτr, hτc, hlast⟩ := exists_last_circle_contact hW hgen (hc.mono fun q hq => (NNReal.coe_le_coe.2 hq.2).trans hrT.le)
  have hread' := hread r τ hrT hτr hτc hlast
  -- `radialInv W r (cis (W r + g r)) ∈ circle`, whereas `radialInv W r (cis (W r)) = radialTip W r ∉ circle`!
  have hforce_circ : radialInv W r (cis (W r + g r)) ∈ circle := by
    rw [hread']
    split_ifs
    · exact mem_sphere_zero_iff_norm.2 (norm_cis _)
    · exact hτc
  have htip_not : radialTip W r ∉ circle := radialTip_notMem_circle_of_freshTip he hs2 hfresh
  have htip_eq : radialInv W r (cis (W r)) = radialTip W r := by
    have h1 := (radialCoverInv_spec hW (hgen r le_rfl)).2.2.2.2.2.1 (W r : ℂ) (by simp)
    rw [show Complex.exp (Complex.I * (W r : ℂ)) = cis (W r) by unfold cis; rw [mul_comm]] at h1
    rw [← h1]
    exact radialCoverTip_exp hW (hgen r le_rfl)
  have hne_cis : cis (W r + g r) ≠ cis (W r) := fun heq => htip_not (htip_eq ▸ heq ▸ hforce_circ)
  have hgr_eq : g r = fullTurn - e.X t := by dsimp [g, fullTurn]; rw [hsr]
  constructor
  · rcases eq_or_lt_of_le hX_Icc.1 with h0 | hpos
    · exfalso
      apply hne_cis
      rw [hgr_eq, ← h0, sub_zero]
      unfold cis fullTurn; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · exact hpos
  · rcases eq_or_lt_of_le hX_Icc.2 with h2pi | hlt
    · exfalso
      apply hne_cis
      rw [hgr_eq, h2pi, sub_self, add_zero]
    · exact hlt

/-- **Real-time Periodic Frontier at any fresh tip**:
For any `RayFrontierBundle e`, any real fresh tip `FreshTip e t`, and any rational cut `a < t`,
`PeriodicFrontier (e.inward a).W (fun r => 2*π - e.X (a + r)) (t - a).toNNReal` holds! -/
theorem periodicFrontier_at_freshTip {e : PlaneRay} (hB : RayFrontierBundle e)
    {t : ℝ} (hfresh : FreshTip e t) (a : ℚ) (hat : (a : ℝ) < t) :
    PeriodicFrontier (e.inward a).W (fun r => 2 * π - e.X ((a : ℝ) + r)) (t - a).toNNReal := by
  have he := hB.1
  have hU : Continuous e.U := N24_5.continuous_U_of_generated he
  let W := (e.inward a).W
  let g : Angle := fun r => 2 * π - e.X ((a : ℝ) + r)
  let r_end : ℝ≥0 := (t - a).toNNReal
  have hr_coe : (r_end : ℝ) = t - a := Real.coe_toNNReal _ (sub_nonneg.2 hat.le)
  have hr_pos : 0 < r_end := by rw [← NNReal.coe_pos, hr_coe]; linarith
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hg : Continuous g := continuous_const.sub (hB.2.1.comp (continuous_const.add NNReal.continuous_coe))
  have hgen : ∀ r : ℝ≥0, diskGenerated W r := fun r =>
    (((he ((a : ℝ) + r)).2.2.2 a (le_add_of_nonneg_right r.2)).2.2.2 r le_rfl).1
  have hwin : LocalWindowFull W g := hB.2.2.1 a
  have hgap : ∀ s : ℚ, 0 ≤ s → g ((s : ℝ).toNNReal) ∈ Ioo (0 : ℝ) (2 * π) := fun s hs => by
    have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
    have hx := hB.2.2.2 (a + s)
    dsimp [g]; rw [Real.coe_toNNReal _ hs']; push_cast at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgap_end : g r_end ∈ Ioo (0 : ℝ) (2 * π) := by
    have hx := X_mem_Ioo_of_freshTip hB hfresh
    dsimp [g]; rw [hr_coe, add_sub_cancel]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- Choose uniform mesh size `d = 1 / n` smaller than `δ, δ', r_end` so `k = ⌊r_end * n⌋` steps reach `q = k / n < r_end`
  -- with `0 < r_end - q ≤ d < T = 2 / n`!
  have hWu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (r_end + 1)) hW.continuousOn
  have hFu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (r_end + 1)) (hW.add hg).continuousOn
  obtain ⟨δ, hδ, hδW⟩ := Metric.uniformContinuousOn_iff.1 hWu (1 / 100) (by norm_num)
  obtain ⟨δ', hδ', hδF⟩ := Metric.uniformContinuousOn_iff.1 hFu (π / 2) (by positivity)
  let C := max 1 |Real.cot (1 / 8)|
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left ..)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max (2 / δ) (2 / δ')) (max (max 10000 (8 * C)) (2 / (r_end : ℝ))))
  have hnδ : 2 / δ < (n : ℝ) := (le_max_left ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnδ' : 2 / δ' < (n : ℝ) := (le_max_right ..).trans_lt ((le_max_left ..).trans_lt hn)
  have hnbig : (10000 : ℝ) < n := (le_max_left ..).trans_lt ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt hn))
  have hnC : 8 * C < (n : ℝ) := (le_max_right ..).trans_lt ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt hn))
  have hnr : 2 / (r_end : ℝ) < (n : ℝ) := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hn)
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  let d : ℝ≥0 := 1 / (n : ℝ≥0)
  let T : ℝ := 2 / n
  have hd : (d : ℝ) = 1 / (n : ℝ) := by simp [d]
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hdT : (d : ℝ) < T := by rw [hd]; dsimp [T]; gcongr; norm_num
  have hTδ : T < δ := (div_lt_iff₀ hnR).2 (by have hh := (div_lt_iff₀ hδ).1 hnδ; nlinarith)
  have hTδ' : T < δ' := (div_lt_iff₀ hnR).2 (by have hh := (div_lt_iff₀ hδ').1 hnδ'; nlinarith)
  have hT1 : T < 1 := (div_lt_iff₀ hnR).2 (by linarith)
  have hdsmall : (d : ℝ) ≤ (1 / 100 : ℝ) ^ 2 := by rw [hd]; exact (div_le_iff₀ hnR).2 (by norm_num; linarith)
  have hTc : Real.cot (1 / 8) * T ≤ 1 / 4 := by
    dsimp [T]; rw [← mul_div_assoc, div_le_iff₀ hnR]
    have hh : Real.cot (1 / 8) ≤ C := (le_abs_self _).trans (le_max_right ..)
    linarith
  let grid (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * d
  let b (j : ℕ) : ℚ := (j : ℚ) / n
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hab (j : ℕ) : ((b j : ℚ) : ℝ).toNNReal = grid j := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by exact_mod_cast hb j)]
    simp [grid, b, hd, div_eq_mul_inv]
  have hgrid (j : ℕ) : (grid j : ℝ) = (j : ℝ) / n := by simp [grid, hd, div_eq_mul_inv]
  have hsucc (j : ℕ) : grid (j + 1) = grid j + d := by simp [grid, Nat.cast_add, add_mul]
  have hgap' (j : ℕ) : g (grid j) ∈ Ioo (0 : ℝ) (2 * π) := by rw [← hab]; exact hgap (b j) (hb j)
  -- Pick `k : ℕ` so `grid k < r_end ≤ grid (k + 1)` (using `⌈r_end * n⌉ - 1`!)
  let m : ℕ := Nat.ceil ((r_end : ℝ) * n)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (mul_pos (NNReal.coe_pos.2 hr_pos) hnR)
  let k : ℕ := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hk_lt : grid k < r_end := by
    rw [← NNReal.coe_lt_coe, hgrid]
    apply (div_lt_iff₀ hnR).2
    have hk_lt_m : (k : ℕ) < m := by omega
    by_contra hge; push_neg at hge
    exact not_lt_of_ge (Nat.ceil_le.2 hge) hk_lt_m
  have hr_le : r_end ≤ grid (k + 1) := by
    rw [← NNReal.coe_le_coe, hgrid, hkm]
    exact (le_div_iff₀ hnR).2 (Nat.le_ceil _)
  -- Induct `PeriodicFrontier W g (grid j)` for all `j ≤ k`!
  have hmain (j : ℕ) (hj : j ≤ k) : PeriodicFrontier W g (grid j) := by
    induction j with
    | zero =>
      have h0 : grid 0 = 0 := by simp [grid]
      rw [h0]
      have h0g := hgap' 0; rw [h0] at h0g
      exact periodicFrontier_zero hW (hgen 0) ⟨h0g.1.le, h0g.2.le⟩
    | succ j ih =>
      have hjs : grid j ≤ r_end := (mul_le_mul_right' (Nat.cast_le.2 (Nat.le_of_succ_le hj)) d).trans hk_lt.le
      have hI (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : grid j + r ∈ Icc (0 : ℝ≥0) (r_end + 1) :=
        ⟨zero_le, add_le_add hjs (NNReal.coe_le_coe.1 (hr.trans hT1.le))⟩
      have hIs : grid j ∈ Icc (0 : ℝ≥0) (r_end + 1) := ⟨zero_le, hjs.trans (le_add_right le_rfl)⟩
      have hosc (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : |W (grid j + r) - W (grid j)| ≤ 1 / 100 := by
        have hdist : dist (grid j + r) (grid j) < δ := by
          rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact hr.trans_lt hTδ
        exact (by simpa only [Real.dist_eq] using (hδW (grid j + r) (hI r hr) (grid j) hIs hdist).le)
      have hmotion : |W (grid j + d) + g (grid j + d) - (W (grid j) + g (grid j))| < π / 2 := by
        have hdist : dist (grid j + d) (grid j) < δ' := by
          rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact hdT.trans hTδ'
        exact hδF (grid j + d) (hI d hdT.le) (grid j) hIs hdist
      have hlocal := hwin (b j) (hb j)
      dsimp only at hlocal; rw [hab] at hlocal
      obtain ⟨pole, y, hy, hpole, hgeom', hread, hc⟩ := hlocal T hT hT1 hTc (fun r hr =>
        (hosc r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)).trans (by norm_num))
      have hnext := (ih (Nat.le_of_succ_le hj)).step_of_small_window hW (fun r _ => hgen r) hdpos hdT hgeom' hread hc hy
        (k := 0) (by simpa using hpole) (hgap' j) (by rw [← hsucc]; exact hgap' (j + 1)) hdsmall
        (fun r hr => hosc r ((NNReal.coe_le_coe.2 hr).trans hdT.le)) hmotion
      rwa [hsucc]
  -- Final step from `grid k` to `r_end = grid k + rem` (`0 < rem ≤ d < T`)!
  let rem : ℝ≥0 := r_end - grid k
  have hrem_pos : 0 < rem := tsub_pos_of_lt hk_lt
  have hrem_add : grid k + rem = r_end := add_tsub_cancel_of_le hk_lt.le
  have hrem_le_d : rem ≤ d := by
    have : grid k + rem ≤ grid k + d := by rw [hrem_add, ← hsucc]; exact hr_le
    exact le_of_add_le_add_left this
  have hremT : (rem : ℝ) < T := (NNReal.coe_le_coe.2 hrem_le_d).trans_lt hdT
  have hrem_small : (rem : ℝ) ≤ (1 / 100 : ℝ) ^ 2 := (NNReal.coe_le_coe.2 hrem_le_d).trans hdsmall
  have hI (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : grid k + r ∈ Icc (0 : ℝ≥0) (r_end + 1) :=
    ⟨zero_le, add_le_add hk_lt.le (NNReal.coe_le_coe.1 (hr.trans hT1.le))⟩
  have hIs : grid k ∈ Icc (0 : ℝ≥0) (r_end + 1) := ⟨zero_le, hk_lt.le.trans (le_add_right le_rfl)⟩
  have hosc (r : ℝ≥0) (hr : (r : ℝ) ≤ T) : |W (grid k + r) - W (grid k)| ≤ 1 / 100 := by
    have hdist : dist (grid k + r) (grid k) < δ := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hr.trans_lt hTδ
    exact (by simpa only [Real.dist_eq] using (hδW (grid k + r) (hI r hr) (grid k) hIs hdist).le)
  have hmotion : |W (grid k + rem) + g (grid k + rem) - (W (grid k) + g (grid k))| < π / 2 := by
    have hdist : dist (grid k + rem) (grid k) < δ' := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hremT.trans hTδ'
    exact hδF (grid k + rem) (hI rem hremT.le) (grid k) hIs hdist
  have hlocal := hwin (b k) (hb k)
  dsimp only at hlocal; rw [hab] at hlocal
  obtain ⟨pole, y, hy, hpole, hgeom', hread, hc⟩ := hlocal T hT hT1 hTc (fun r hr =>
    (hosc r.toNNReal (by rw [Real.coe_toNNReal _ hr.1]; exact hr.2)).trans (by norm_num))
  have hfinal := (hmain k le_rfl).step_of_small_window hW (fun r _ => hgen r) hrem_pos hremT hgeom' hread hc hy
    (k := 0) (by simpa using hpole) (hgap' k) (by rwa [hrem_add]) hrem_small
    (fun r hr => hosc r ((NNReal.coe_le_coe.2 hr).trans hremT.le)) hmotion
  rwa [hrem_add] at hfinal

end IGBlueprint.Lib.N29_6
