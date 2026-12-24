import IGBlueprint.Lib.N80_5FinMlf
import IGBlueprint.Lib.N80_5FinGrfHul

/-!
# Node 80.5: `MeanLimitE` from the two pieces of `MeanLimitF`

`meanLimitE_of`: the pieces `CutGroundedStep` and `GapStep` of `N80_5FinMlf` give the exterior form directly. The proofs of
`limit_at` and `meanLimitF_of` are taken over; the grounded field `N` and its banks do not occur.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinGrf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGlt IGBlueprint.Lib.N80_5FinApf LQGMetric
open IGBlueprint.Lib.N80_5FinMlf
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {K : LevelIndex s → markedHistory M → AnnularCut} {V : Window} {c : ℝ}

theorem groundMean_eq {e : PlaneRay} {t : ℝ} (ho : IsOpen (e.exterior t)) {q : Seed} {U : Window} {m ψ : ℂ → ℝ} (φ : Test U) :
    groundMean U (extW e t) m ψ (e.extMean q t) φ = groundVal e q U m t ψ φ := by
  have hpE : points (extW e t) = e.exterior t := points_extW ho
  have h1 : points (U ⊓ extW e t) = points U ∩ e.exterior t := by
    show points U ∩ points (extW e t) = _; rw [hpE]
  unfold groundMean groundVal src srcE
  rw [h1, hpE]

/-- `limit_at` (`N80_5FinMlf`) with the exterior value in place of a grounded field; the proof is that one, only the last
reading of the limit is new. -/
theorem limit_atE (hp : p.good) (hC : CutGroundedStep p) (hX : GapStep p) (hMg : M.good) (hMm : M.matched p) (hV : (0 : ℂ) ∈ points V) {a : PlaneRay}
    {x : markedHistory M} (h : Hist p M s K V c a x) {t : ℝ} (ht : t ≤ a.exitTime V) {m : ℂ → ℝ}
    (hm : Harmonic (points (win (pt ⁻¹' M.region))) m) (hmo : ∀ z ∈ points (win (pt ⁻¹' M.region)), z ≠ 0 → m z = outerMean p c M z)
    {ψ : ℂ → ℝ} (hψa : plateau (a.exterior t)ᶜ (win (pt ⁻¹' M.region)) ψ 1)
    (φ : Test (win (pt ⁻¹' M.region))) (idx : ℕ → LevelIndex s) (hA : Approaches M a t fun n => K (idx n) x) (hφ : tsupport φ ⊆ a.exterior t) :
    Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop
      (𝓝 (groundVal a (p.seed c) (win (pt ⁻¹' M.region)) (fun z => m z + twist p M z) t ψ φ - twistField p M φ)) := by
  have hcov := (cov_limit M a t _ hA φ hφ).1
  obtain ⟨e, he, hea, hJ, hu⟩ := hA
  obtain ⟨R, hR, hRa, hRe, hRX, hRJ⟩ := level_lift hp hX hV h ht he hea
  have htw := twistHarmonic p M hMg
  have hadm : ZBAdmissible (win (pt ⁻¹' M.region)) := by
    have h1 := outer_admissible (hJ 0).1
    rwa [(hJ 0).2.1] at h1
  have hm' : Harmonic (points (win (pt ⁻¹' M.region))) (fun z => m z + twist p M z) := fun z hz => (hm z hz).add (htw z hz)
  have hq : 0 < (p.seed c).q := hp.1.1
  have hstub : ∀ n, (K (idx n) x).stub = R.prefixTo (K (idx n) x).time := fun n => (hRJ _ (hJ n).2.2.2 (hJ n).2.2.1).1.1
  have hUp : points (win (pt ⁻¹' M.region)) = pt ⁻¹' M.region := (N80_5FinFix.chart_facts hMg).1.interior_eq
  have hEo : ∀ r, IsOpen (R.exterior r) := N21_2Fin.isOpen_exterior hR
  have hDo : ∀ r, IsOpen (R.domain r) := fun r => (N24_5Ray.atTip_of_generated hR r).1.1.1.2.1.1
  have hKc : ∀ r, IsCompact (R.trace r) := N28_1Fin.isCompact_trace hR
  have hwin : ∀ n, points (K (idx n) x).window = points (win (pt ⁻¹' M.region)) ∩ R.exterior (K (idx n) x).time ∧ R.trace (K (idx n) x).time ⊆ points (win (pt ⁻¹' M.region)) := by
    intro n
    obtain ⟨-, -, hfill, -, hreg, -⟩ := QLines.cut_data (hJ n).1 hR (hstub n)
    rw [(hJ n).2.1] at hreg hfill
    have h1 : pt ⁻¹' (K (idx n) x).region = pt ⁻¹' M.region ∩ R.exterior (K (idx n) x).time := by rw [hreg]; rfl
    refine ⟨?_, fun z hz => ?_⟩
    · show interior (pt ⁻¹' (K (idx n) x).region) = _
      rw [h1, hUp]
      exact ((N80_5FinFix.chart_facts hMg).1.inter (hEo _)).interior_eq
    · rw [hUp]
      exact hfill fun h2 => connectedComponentIn_subset _ _ h2 ⟨z, hz, rfl⟩
  have hψ : plateau (R.trace t) (win (pt ⁻¹' M.region)) ψ 1 := by
    obtain ⟨h1, h2, h3, B, hB, hKB, hB1⟩ := hψa
    refine ⟨h1, h2, h3, B, hB, fun z hz => hKB fun hx => ?_, hB1⟩
    rw [hRa.trace le_rfl] at hz
    exact exterior_sub a t hx hz
  obtain ⟨hψ1, hψc, hψU, B, hB, hKB, hB1⟩ := id hψ
  -- the plateau serves the stubs after `t`
  have hpl : ∀ᶠ n in atTop, plateau (R.trace (K (idx n) x).time) (win (pt ⁻¹' M.region)) ψ 1 := by
    have hη : Continuous R.η := N24_5.continuous_η_of_generated hR
    have h1 : R.η ⁻¹' B ∈ 𝓝 t := (hB.preimage hη).mem_nhds (hKB (mem_insert_of_mem _ ⟨t, mem_Iic.2 le_rfl, rfl⟩))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [hu.eventually (gt_mem_nhds (show t < t + δ by linarith))] with n hn
    refine ⟨hψ1, hψc, hψU, B, hB, ?_, hB1⟩
    rintro z (rfl | ⟨r, hr, rfl⟩)
    · exact hKB (mem_insert _ _)
    · by_cases hrt : r ≤ t
      · exact hKB (mem_insert_of_mem _ ⟨r, hrt, rfl⟩)
      · refine hball ?_
        rw [mem_ball, Real.dist_eq, abs_lt]
        have : r ≤ (K (idx n) x).time := hr
        constructor <;> linarith [not_le.1 hrt]
  have hpE : ∀ r, points (extW R r) = R.exterior r := fun r => points_extW (hEo r)
  have hext : a.exterior t = R.exterior t := (hRa.exterior le_rfl).symm
  -- the limit
  have hlim := ground_lim (U := win (pt ⁻¹' M.region)) (W := extW R t) hadm hm' hψ1 hψc hψU hB hB1
    (by rw [hpE]; exact band_compact hψc (hKc t).isClosed (hDo t) hB hKB) (fun n => extW R (K (idx n) x).time)
    (fun n => interior_mono (N21_2Fin.exterior_anti R (hJ n).2.2.2))
    (fun C hC hCW => by
      rw [hpE] at hCW
      filter_upwards [domain_exhaust hR (fun n => (hJ n).2.2.2) hu hC hCW] with n hn
      rw [hpE]; exact hn)
    (f := fun n => R.extMean (p.seed c) (K (idx n) x).time) (g := R.extMean (p.seed c) t)
    (fun n => by rw [hpE]; exact N21_2Fin.extMean_harmonic hR _ _) (by rw [hpE]; exact N21_2Fin.extMean_harmonic hR _ _)
    (fun C hC hCW => mean_lim hR hq (fun n => (hJ n).2.2.2) hu
      (hRX.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun n => (hJ n).2.2.2⟩)) hC (hpE t ▸ hCW))
    φ (by rw [hpE]; exact hext ▸ hφ)
  -- the limit is the prescribed value
  have hae : a.extMean (p.seed c) t = R.extMean (p.seed c) t := (hRa.extMean le_rfl _).symm
  have hWa : extW a t = extW R t := by unfold extW; rw [hext]
  rw [← hWa, ← hae, groundMean_eq (hext ▸ hEo t)] at hlim
  have htl : LocallyIntegrableOn (twist p M) (points (win (pt ⁻¹' M.region))) := (harm_cont htw).locallyIntegrableOn (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have h9 := hlim.sub_const (∫ z, twist p M z * φ z)
  rw [show twistField p M φ = _ from N25_2.regular_apply htl φ]
  refine h9.congr' ?_
  filter_upwards [hpl, hcov] with n h1 h2
  obtain ⟨h3, h4⟩ := hRJ _ (hJ n).2.2.2 (hJ n).2.2.1
  rw [← hC M _ R c m ψ hMm (hJ n).1 (hJ n).2.1 hR h3 h4 hm hmo h1 φ h2]
  -- the remainder is taken off again
  have hz0 : ∀ z ∈ points (K (idx n) x).window, z ≠ 0 := fun z hz h0 => by
    rw [(hwin n).1] at hz
    exact N21_2Fin.zero_notMem_exterior R _ (h0 ▸ hz.2)
  have hc1 : ContinuousOn (fun z => (K (idx n) x).physicalMean p z + c * Real.log ‖z‖) (points (K (idx n) x).window) :=
    (harm_cont (QLines.physicalMean_harmonic p (hJ n).1)).add (continuousOn_const.mul
      (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hz0 z hz)))
  have i1 := int_mul (K (idx n) x).window.isOpen hc1 φ h2
  have i2 := int_mul (win (pt ⁻¹' M.region)).isOpen (harm_cont htw) φ φ.tsupport_subset
  have h5 : ∫ z, cutMean p c (K (idx n) x) z * φ z = levelMean p c φ (K (idx n) x) + ∫ z, twist p M z * φ z := by
    unfold levelMean
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (_ + _ + twist p (K (idx n) x).outer z) * φ z = _
    rw [(hJ n).2.1]; ring
  rw [h5, add_sub_cancel_right]

/-- **`MeanLimitE` from the two pieces of `MeanLimitF`.** The hypotheses `N79_1`, `Nested`, `DrivenLines`, `GrowthVersion` are those of `levelApproachF`. -/
theorem meanLimitE_of (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hG : GrowthVersion p)
    (hC : CutGroundedStep p) (hX : GapStep p) : MeanLimitE p (TailCoupled p) := by
  intro M hMg hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  filter_upwards [N80_5FinClk.fibres hMm hsel hR L hRL hfib hT, hfib] with c hc hcf
  intro hlaw V a hV ha hax hlift m H hmd hH hgff hres τ hτ K hK φ
  have := hcf.1
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  have hmo := outer_mean hMg hlaw hmd.2.2.2.2 hgff hres
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V := ae_of_ae_map hpair hτ.2
  filter_upwards [hc.1.stubs hp h79 hN hD hG hK, hax, hc.1.good, grown_all hc.1 hp h79 hG hK,
    (N80_5FinClk.clock hc.1 hc.2 hp h79 hN hD hG K hK).2, hlift, hτle] with x h1 h2 h3 h4 h5 h6 h7
  intro idx hA hφ ψ hψ
  have hH' : Hist p M s K V c (a x) x := ⟨h1, h2, fun n => ⟨(h3 n).1.1, (h3 n).1.2.1⟩, h4, h5.2.2.1, h6⟩
  exact limit_atE hp hC hX hMg hMm hV.1 hH' h7 hmd.2.2.2.2 hmo hψ φ idx hA hφ

end IGBlueprint.Lib.N80_5FinGrf
