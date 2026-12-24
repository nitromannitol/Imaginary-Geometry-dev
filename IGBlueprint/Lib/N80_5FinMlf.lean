import IGBlueprint.Lib.N80_5FinMlfRay
import IGBlueprint.Lib.N80_5FinMlfTxt
import IGBlueprint.Lib.N80_5FinMlfOut
import IGBlueprint.Lib.N80_5FinApf
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N80_5FinFixTw

/-!
# Node 80.5: `MeanLimitF`, from two pieces

* `CutGroundedStep` (deterministic, one cut): the mean outside a cut is the grounded mean of the ray which carries its stub with the right lift.
* `GapStep` (deterministic, one history): the force mark of the level cuts is the gap of the ray, continued along the stub, and the gap is continuous
  from the right at the stop.

`meanLimitF_of`: the two pieces give `MeanLimitF p (TailCoupled p)`. The convergence is `ground_lim` with `mean_lim`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinGlt IGBlueprint.Lib.N80_5FinApf LQGMetric
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)

/-- PIECE `CutGroundedStep` (proved: `cutGroundedStep` in `N80_5FinMlfCut`). The cut `J` in the domain of `M`; the ray `e` carries its stub, has the right lift and the gap of its force mark; `m` is the
outer mean; `ψ` is a plateau of the stub. Then the mean outside `J` is the cutoff mean plus the Green potential of the source, in the window of `J`. -/
def CutGroundedStep (p : PairParameters) : Prop :=
  ∀ (M : OuterObservation) (J : AnnularCut) (e : PlaneRay) (c : ℝ) (m ψ : ℂ → ℝ), M.matched p → J.marked → J.outer = M → e.generated →
    SameLift p c J e → ReadsForce J e → Harmonic (points (win (pt ⁻¹' M.region))) m →
    (∀ z ∈ points (win (pt ⁻¹' M.region)), z ≠ 0 → m z = outerMean p c M z) →
    plateau (e.trace J.time) (win (pt ⁻¹' M.region)) ψ 1 →
    ∀ φ : Test (win (pt ⁻¹' M.region)), tsupport φ ⊆ points J.window →
      ∫ z, cutMean p c J z * φ z =
        groundMean (win (pt ⁻¹' M.region)) (extW e J.time) (fun z => m z + twist p M z) ψ (e.extMean (p.seed c) J.time) φ

/-- PIECE `GapStep` (proved: `gapStep` in `N80_5FinMlfGap`). `Hist` (`N80_5FinApfDet`) is what is used of one history. The path `e` continues the stopped ray `a` beyond `t`. One gap `X` along `e`
continues the passive gap of `a`, is continuous from the right at `t`, and is the force mark of every level cut after `t` which lies on `e`. -/
def GapStep (p : PairParameters) : Prop :=
  ∀ (M : OuterObservation) (s : ℕ → ℝ) (K : LevelIndex s → markedHistory M → AnnularCut) (V : Window) (c : ℝ) (a : PlaneRay)
    (x : markedHistory M), (0 : ℂ) ∈ points V → Hist p M s K V c a x → ∀ t ≤ a.exitTime V, ∀ e : PlaneRay, e.generated →
    (∀ r ≤ t, e.η r = a.η r) →
    ∃ X : ℝ → ℝ, (∀ r, X r ∈ Icc 0 fullTurn) ∧ (∀ r ≤ t, X r = a.X r) ∧ ContinuousWithinAt X (Ici t) t ∧
      ∀ i, t ≤ (K i x).time → (K i x).stub = e.prefixTo (K i x).time → ReadsForce (K i x) ⟨e.U, X, e.η⟩

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {K : LevelIndex s → markedHistory M → AnnularCut} {V : Window} {c : ℝ}

/-- A ray with the turn `n` taken off its driver and another gap is still generated. -/
theorem regap {e : PlaneRay} (he : e.generated) (n : ℤ) {X : ℝ → ℝ} (hX : ∀ r, X r ∈ Icc 0 fullTurn) :
    PlaneRay.generated ⟨(e.addIndex n).U, X, e.η⟩ := fun T => by
  obtain ⟨h1, h2, h3, h4⟩ := N26_1.geometricTo_addIndex (he T) n
  exact ⟨h1, h2, h3, fun s hs => ⟨hX s, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩

/-- The driver of a ray enters `ReadsForce` only up to turns. -/
theorem reads_turn {J : AnnularCut} {e : PlaneRay} {X : ℝ → ℝ} (n : ℤ) (h : ReadsForce J ⟨e.U, X, e.η⟩) :
    ReadsForce J ⟨(e.addIndex n).U, X, e.η⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  have e1 : PlaneRay.v ⟨(e.addIndex n).U, X, e.η⟩ J.time = PlaneRay.v ⟨e.U, X, e.η⟩ J.time := by
    show -fracTurn (e.U J.time + n * fullTurn) - X J.time = -fracTurn (e.U J.time) - X J.time
    rw [N26_1Fin.fracTurn_add_turns]
  rw [e1]; exact h1

/-- **The lift at the level cuts after `t`**: one generated ray `R` which is the ray `a` up to `t` carries, with the right lift and the right gap, all level cuts
which lie on the path `e`. -/
theorem level_lift (hp : p.good) (hX : GapStep p) (hV : (0 : ℂ) ∈ points V) {a : PlaneRay} {x : markedHistory M} (h : Hist p M s K V c a x)
    {t : ℝ} (ht : t ≤ a.exitTime V) {e : PlaneRay} (he : e.generated) (hea : ∀ r ≤ t, e.η r = a.η r) :
    ∃ R : PlaneRay, R.generated ∧ N22_1Fin.SamePast R a t ∧ R.η = e.η ∧ ContinuousWithinAt R.X (Ici t) t ∧
      ∀ i, t ≤ (K i x).time → (K i x).stub = e.prefixTo (K i x).time → SameLift p c (K i x) R ∧ ReadsForce (K i x) R := by
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := hX M s K V c a x hV h t ht e he hea
  have hga : a.geometricTo t := N30_1PastGeometry.geometricTo_mono h.ray.2.1.1 ht
  obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to (he t) hga fun r hr => hea r hr
  set R : PlaneRay := ⟨(e.addIndex (-n)).U, X, e.η⟩ with hR
  have hRg : R.generated := regap he (-n) hX1
  have hRU : ∀ r, R.U r = e.U r + ((-n : ℤ) : ℝ) * fullTurn := fun r => rfl
  refine ⟨R, hRg, ⟨fun r hr => ?_, fun r hr => hX2 r hr, fun r hr => hea r hr⟩, rfl, hX3, fun i hti hst => ?_⟩
  · rw [hRU, hn r hr]; push_cast; ring
  have hf : ReadsForce (K i x) R := reads_turn (-n) (hX4 i hti hst)
  refine ⟨⟨hst, fun y hy => ?_⟩, hf⟩
  have hm := (h.st.1 i).1
  -- the integer of the level cut, read on the ray of `driver_read`
  obtain ⟨g, k, hg, hgs, hgk, hga'⟩ := driver_read hp (bankTurn hp) hV h i
  obtain ⟨g1, n', g2⟩ := geo_match hg (hRg (K i x).time) (hgs.symm.trans hst)
  have e1 : (n' : ℝ) = k := by
    have a1 := (hga' t ht).2
    have a2 := g2 t hti
    have a3 : R.U t = a.U t := by rw [hRU, hn t le_rfl]; push_cast; ring
    rw [a1, a3] at a2
    have : (0 : ℝ) < fullTurn := Real.two_pi_pos
    exact mul_right_cancel₀ this.ne' (by linarith)
  have e2 : n' = k := by exact_mod_cast e1
  have hk : OnLift (K i x) R (k + -n') := onLift_congr (fun r hr => (g1 r hr).symm) (by rw [g2 _ le_rfl]; push_cast; ring) hgk
  rw [e2, add_neg_cancel] at hk
  have h5 := bankTurn hp (K i x) R 0 hm (hRg _) hst hf hk c y hy
  simpa using h5

/-- **The convergence on one history.** -/
theorem limit_at (hp : p.good) (hC : CutGroundedStep p) (hX : GapStep p) (hMg : M.good) (hMm : M.matched p) (hV : (0 : ℂ) ∈ points V) {a : PlaneRay}
    {x : markedHistory M} (h : Hist p M s K V c a x) {t : ℝ} (ht : t ≤ a.exitTime V) {m : ℂ → ℝ}
    (hm : Harmonic (points (win (pt ⁻¹' M.region))) m) (hmo : ∀ z ∈ points (win (pt ⁻¹' M.region)), z ≠ 0 → m z = outerMean p c M z)
    {N : Fld (win (pt ⁻¹' M.region))} (hg : a.grounded (p.seed c) (fun z => m z + twist p M z) t (N + twistField p M))
    (φ : Test (win (pt ⁻¹' M.region))) (idx : ℕ → LevelIndex s) (hA : Approaches M a t fun n => K (idx n) x) (hφ : tsupport φ ⊆ a.exterior t) :
    Tendsto (fun n => levelMean p c φ (K (idx n) x)) atTop (𝓝 (N φ)) := by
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
  have hKU : R.trace t ⊆ points (win (pt ⁻¹' M.region)) := (insert_subset_insert (image_mono (Iic_subset_Iic.2 (hJ 0).2.2.2))).trans (hwin 0).2
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau (hKc t) hKU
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
  -- the limit is the prescribed mean
  have hgR : a.trace t = R.trace t := (hRa.trace le_rfl).symm
  have hae : a.extMean (p.seed c) t = R.extMean (p.seed c) t := (hRa.extMean le_rfl _).symm
  have hda : a.domain t = R.domain t := by unfold PlaneRay.domain; rw [hgR]
  have hval := grounded_eq (e := a) (t := t) hadm hm' (hgR ▸ (hKc t).isClosed) (hgR ▸ hKU) (hda ▸ hDo t) (hext ▸ hEo t)
    (by rw [hae, hext]; exact N21_2Fin.extMean_harmonic hR _ _) hg (hgR ▸ hψ) φ hφ
  have hWa : extW a t = extW R t := by unfold extW; rw [hext]
  rw [hWa, hae] at hval
  rw [← hval] at hlim
  have htl : LocallyIntegrableOn (twist p M) (points (win (pt ⁻¹' M.region))) := (harm_cont htw).locallyIntegrableOn (win (pt ⁻¹' M.region)).isOpen.measurableSet
  have hNφ : (N + twistField p M) φ = N φ + ∫ z, twist p M z * φ z := by
    show N φ + twistField p M φ = _
    rw [show twistField p M φ = _ from N25_2.regular_apply htl φ]
  rw [hNφ] at hlim
  have h9 := hlim.sub_const (∫ z, twist p M z * φ z)
  rw [add_sub_cancel_right] at h9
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

/-- **`MeanLimitF` from its two open pieces.** The hypotheses `N79_1`, `Nested`, `DrivenLines`, `GrowthVersion` are those of `levelApproachF`. -/
theorem meanLimitF_of (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hG : GrowthVersion p)
    (hC : CutGroundedStep p) (hX : GapStep p) : MeanLimitF p (TailCoupled p) := by
  intro M hMg hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  filter_upwards [N80_5FinClk.fibres hMm hsel hR L hRL hfib hT, hfib] with c hc hcf
  intro hlaw V a hV ha hax hlift m H hmd hH hgff hres τ hτ K hK N hN1 φ
  have := hcf.1
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  have hmo := outer_mean hMg hlaw hmd.2.2.2.2 hgff hres
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V := ae_of_ae_map hpair hτ.2
  have hgr := ae_of_ae_map hpair hN1
  filter_upwards [hc.1.stubs hp h79 hN hD hG hK, hax, hc.1.good, grown_all hc.1 hp h79 hG hK,
    (N80_5FinClk.clock hc.1 hc.2 hp h79 hN hD hG K hK).2, hlift, hτle, hgr] with x h1 h2 h3 h4 h5 h6 h7 h8
  intro idx hA hφ
  have hH' : Hist p M s K V c (a x) x := ⟨h1, h2, fun n => ⟨(h3 n).1.1, (h3 n).1.2.1⟩, h4, h5.2.2.1, h6⟩
  exact limit_at hp hC hX hMg hMm hV.1 hH' h7 hmd.2.2.2.2 hmo h8 φ idx hA hφ

end IGBlueprint.Lib.N80_5FinMlf
