import IGBlueprint.Lib.N80_5FinMlfEdg
import IGBlueprint.Lib.N80_5FinMlf
import IGBlueprint.Lib.N80_5FinMlfGap
import IGBlueprint.Lib.N80_5FinJnDsk4

/-!
# Node 80.5: `CutGroundedStep` and `MeanLimitF`

`cutGroundedStep`: outside one cut, the mean is the grounded mean of the ray which carries its stub with the right lift. The difference of the mean and the
cutoff mean is bounded in the strip, has the source of the cutoff mean, and has zero limits at both edges off a countable set of heights; so it is the Green
potential of the source (`StripMap.green_zero`).
`meanLimitF`: `MeanLimitF p (TailCoupled p)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix LQGMetric N26_1Fin
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce)
open IGBlueprint.Lib.N79_2 (strip isOpen_strip)
open IGBlueprint.Lib.N79_1PosSta (E)
open IGBlueprint.Lib.N79_1Cmn (outChart phys)
open IGBlueprint.Lib.N79_1Cmn.Out (edgeVal)

variable {p : PairParameters} {J : AnnularCut} {e : PlaneRay}

/-- **The disk mean at the circle.** -/
theorem disk_edge (p : PairParameters) (M : OuterObservation) : (∃ C, ∀ z ∈ D, |M.diskMean p z| ≤ C) ∧
    ∃ B : Set ℝ, B.Countable ∧ ∀ θ ∉ B, Tendsto (M.diskMean p) (𝓝[D] (cis θ)) (𝓝 (edgeVal p M θ)) := by
  have hdm : Harmonic D (M.diskMean p) ∧ (∃ L, ∀ z ∈ D, |M.diskMean p z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto (M.diskMean p) (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p * y)) := by
    obtain ⟨h0, hh, hb, hlim⟩ := exists_disk_poisson (diskData p.r M.jumps)
      (measurable_diskData _ _) (diskData_periodic _ _) (abs_diskData_le p.r M.jumps)
    unfold OuterObservation.diskMean
    refine Classical.epsilon_spec
      (p := fun h : ℂ → ℝ => Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
        ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
          (𝓝 (M.boundary.value y + AnnularCut.γ p * y)))
      ⟨h0, hh, ⟨_, hb⟩, fun y hy hyc => ?_⟩
    have htp : turnPart y = y := turnPart_of_mem ⟨hy.1.le, hy.2⟩
    have h1 := hlim y (continuousAt_diskData p.r M.jumps (by rw [htp]; exact ne_of_gt hy.1)
      (fun m hm h => hyc (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, h.trans htp⟩))))
    have e2 : diskData p.r M.jumps y = M.boundary.value y + AnnularCut.γ p * y := by
      unfold diskData
      rw [htp]
      rfl
    rw [e2] at h1
    exact h1
  refine ⟨hdm.2.1, ⋃ k : ℤ, (fun x : ℝ => x + k * (2 * π)) '' (insert 0 (M.boundary.changes : Set ℝ)),
    countable_iUnion fun k => ((M.boundary.changes.countable_toSet).insert 0).image _, fun θ hθ => ?_⟩
  set k : ℤ := ⌊θ / (2 * π)⌋ with hk
  have ht : turnPart θ = θ - 2 * π * k := rfl
  have hbad : turnPart θ ∉ insert 0 (M.boundary.changes : Set ℝ) := fun h => hθ (mem_iUnion.2 ⟨k, _, h, by rw [ht]; ring⟩)
  have h0 : turnPart θ ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne (turnPart_mem θ).1 fun h => hbad (Or.inl h.symm), (turnPart_mem θ).2⟩
  have h1 := hdm.2.2 _ h0 fun h => hbad (Or.inr h)
  have e1 : cis (turnPart θ) = cis θ := by
    have := N79_2.cis_add_int (turnPart θ) k
    rw [← this, ht]; congr 1; ring
  have e2 : M.boundary.value (turnPart θ) + AnnularCut.γ p * turnPart θ = edgeVal p M θ := by
    unfold edgeVal OuterObservation.height AnnularCut.γ fullTurn
    rw [ht, ← hk]
    field_simp
    ring
  rwa [e1, e2] at h1

/-- The mean of the cut minus the outer mean, read in the disk. -/
theorem right_read (c : ℝ) (w : ℂ) :
    cutMean p c J (E J w) - (outerMean p c J.outer (E J w) + twist p J.outer (E J w)) =
      J.physicalMean p (phys J w) - J.outer.diskMean p (J.diskLog w) + c * Real.log ‖J.diskLog w‖ := by
  have e1 : cutMean p c J (E J w) = J.physicalMean p (phys J w) + c * Real.log ‖E J w‖ + twist p J.outer (E J w) := rfl
  have e2 : outerMean p c J.outer (E J w) = J.outer.diskMean p (J.diskLog w) + c * (Real.log ‖E J w‖ - Real.log ‖J.diskLog w‖) := rfl
  rw [e1, e2]; ring

theorem disk_in (hJ : J.marked) (y : ℝ) : Tendsto J.diskLog (𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I)) (𝓝[D] (cis (J.edgeAngle y))) :=
  tendsto_nhdsWithin_iff.2 ⟨N79_1Cmn.Out.diskLog_edge hJ y,
    eventually_nhdsWithin_of_forall fun _ hw => mem_ball_zero_iff.2 (N79_1Cmn.Out.diskLog_lt hJ hw)⟩

theorem log_edge (hJ : J.marked) (c y : ℝ) :
    Tendsto (fun w => c * Real.log ‖J.diskLog w‖) (𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I)) (𝓝 0) := by
  have h1 := (N79_1Cmn.Out.diskLog_edge hJ y).norm
  rw [N79_1Cmn.Out.norm_cis] at h1
  have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul c
  rwa [Real.log_one, mul_zero] at this

/-- **The two means at the right edge.** -/
theorem right_bdd (hJ : J.marked) (c y : ℝ) : ∃ C, ∀ᶠ w in 𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I),
    |cutMean p c J (E J w) - (outerMean p c J.outer (E J w) + twist p J.outer (E J w))| ≤ C := by
  obtain ⟨C₁, h1⟩ := N79_1Cmn.Out.mean_near p hJ y
  obtain ⟨C₂, h2⟩ := (disk_edge p J.outer).1
  obtain ⟨C₃, h3⟩ := lim_bdd (log_edge hJ c y)
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h1, h3, self_mem_nhdsWithin] with w a1 a3 hw
  rw [right_read c w]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 (h2 _ (mem_ball_zero_iff.2 (N79_1Cmn.Out.diskLog_lt hJ hw))))) a3)

theorem right_lim (p : PairParameters) (hJ : J.marked) (c : ℝ) : ∃ B : Set ℝ, B.Countable ∧ ∀ y ∉ B,
    Tendsto (fun w => cutMean p c J (E J w) - (outerMean p c J.outer (E J w) + twist p J.outer (E J w)))
      (𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I)) (𝓝 0) := by
  obtain ⟨-, B, hB, hlim⟩ := disk_edge p J.outer
  obtain ⟨-, -, hm, -, -⟩ := cut_lift (cutOk J hJ) (cut_fits J hJ)
  refine ⟨J.edgeAngle ⁻¹' B ∪ ⋃ k : ℤ, (fun x : ℝ => x + fullTurn * k) '' (J.rightBank.changes : Set ℝ),
    (hB.preimage hm.injective).union (countable_iUnion fun k => J.rightBank.changes.countable_toSet.image _), fun y hy => ?_⟩
  have h1 := N79_1Cmn.Out.mean_edge p hJ (y := y) fun h => hy (Or.inr (mem_iUnion.2 ⟨⌊y / fullTurn⌋, _, h, by ring⟩))
  have h2 := (hlim _ fun h => hy (Or.inl h)).comp (disk_in hJ y)
  have h3 := (h1.sub h2).add (log_edge hJ c y)
  rw [sub_self, add_zero] at h3
  exact h3.congr' (eventually_nhdsWithin_of_forall fun w _ => (right_read c w).symm)

/-- **The open piece of `N80_5FinMlf` holds.** -/
theorem cutGroundedStep (hp : p.good) : CutGroundedStep p := by
  rintro M J e c m ψ - hJ rfl he hlift - hm hmo hψ
  obtain ⟨hs, hlim⟩ := hlift
  obtain ⟨hψ1, hψc, hψU, B, hB, hKB, hB1⟩ := id hψ
  set U : Window := win (pt ⁻¹' J.outer.region) with hUd
  intro φ hφ
  set T := J.time with hT
  set h := e.extMean (p.seed c) T with hh
  set m' : ℂ → ℝ := fun z => m z + twist p J.outer z with hm'd
  have hUp : points U = pt ⁻¹' J.outer.region := (N80_5FinFix.chart_facts hJ.1).1.interior_eq
  have hU : ZBAdmissible U := outer_admissible hJ
  have hEo : IsOpen (e.exterior T) := N21_2Fin.isOpen_exterior he T
  have hDo : IsOpen (e.domain T) := (N24_5Ray.atTip_of_generated he T).1.1.1.2.1.1
  have hKc : IsCompact (e.trace T) := N28_1Fin.isCompact_trace he T
  have hpE : points (extW e T) = e.exterior T := points_extW hEo
  have hm' : Harmonic (points U) m' := fun z hz => (hm z hz).add (twistHarmonic p J.outer hJ.1 z hz)
  have hhE : Harmonic (points (extW e T)) h := by rw [hpE]; exact N21_2Fin.extMean_harmonic he _ _
  -- the window of the cut
  have hwin : points J.window = points U ∩ e.exterior T := by
    obtain ⟨-, -, -, -, hreg, -⟩ := QLines.cut_data hJ he hs
    have h1 : pt ⁻¹' J.region = pt ⁻¹' J.outer.region ∩ e.exterior T := by rw [hreg]; rfl
    show interior (pt ⁻¹' J.region) = _
    rw [h1, hUp]
    exact ((N80_5FinFix.chart_facts hJ.1).1.inter hEo).interior_eq
  have hW : U ⊓ extW e T = J.window := TopologicalSpace.Opens.ext (by
    show points U ∩ points (extW e T) = points J.window
    rw [hpE, hwin])
  have hWU : J.window ≤ U := hW ▸ inf_le_left
  have hWs : points J.window ⊆ points U := hWU
  have hWE : points J.window ⊆ points (extW e T) := by rw [hpE, hwin]; exact inter_subset_right
  -- the source
  have hband : IsCompact (tsupport ψ ∩ points (extW e T) ∩ Bᶜ) := by rw [hpE]; exact band_compact hψc hKc.isClosed hDo hB hKB
  obtain ⟨S, hS, hSs⟩ := src_test (E := extW e T) (W := extW e T) le_rfl hψ1 hψU hm' hhE hB hB1 hband fun z hz => hz.1.2
  have hSW : tsupport S ⊆ points J.window := fun z hz => by
    have h1 := hSs hz
    rw [hwin, ← hpE]; exact ⟨hψU h1.1.1, h1.1.2⟩
  -- the difference
  have h0W : ∀ z ∈ points J.window, z ≠ 0 := fun z hz h0 => by
    rw [hwin] at hz
    exact exterior_sub_outside e T hz.2 (h0 ▸ mem_insert _ _)
  have hcm : Harmonic (points J.window) (cutMean p c J) := fun z hz =>
    ((N79_1PosSta.harmonic_mean p hJ z hz).add ((analyticAt_id.harmonicAt_log_norm (h0W z hz)).const_smul (c := c))).add
      (twistHarmonic p J.outer hJ.1 z (hWs hz))
  set Df : ℂ → ℝ := fun z => (cutMean p c J - m') z - (ψ * (h - m')) z with hDf
  have hcut : ∀ z ∈ points J.window, ContDiffAt ℝ 2 (ψ * (h - m')) z := fun z hz =>
    (cutoff_smooth hψ1 hψU hm' hhE (hWE hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hsub : ∀ z ∈ points J.window, InnerProductSpace.HarmonicAt (cutMean p c J - m') z := fun z hz => (hcm z hz).sub (hm' z (hWs hz))
  have hD2 : ContDiffOn ℝ 2 Df (points J.window) := fun z hz => ((hsub z hz).1.sub (hcut z hz)).contDiffWithinAt
  have hDS : ∀ z ∈ points J.window, negLap Df z = S z := fun z hz => by
    have h1 := (hsub z hz).1.laplacian_sub (hcut z hz)
    have h2 : Laplacian.laplacian (cutMean p c J - m') z = 0 := (hsub z hz).2.self_of_nhds
    have h3 : Df = (cutMean p c J - m') - ψ * (h - m') := rfl
    rw [hS, src, indicator_of_mem (hWE hz), h3, N22_1.negLap_eq_at (f := (cutMean p c J - m') - ψ * (h - m')) ((hsub z hz).1.sub (hcut z hz)), N22_1.negLap_eq_at (hcut z hz), h1, h2]
    ring
  have hEW : ∀ w ∈ strip J.modulus, E J w ∈ points J.window := fun w hw => (cut_map hJ).im ▸ mem_image_of_mem _ hw
  -- the left edge
  have hleft : ∀ y : ℝ, ∀ᶠ w in 𝓝[strip J.modulus] ((y : ℂ) * I), Df (E J w) = cutMean p c J (E J w) - h (E J w) := fun y => by
    filter_upwards [left_near hJ he hs hB hKB y] with w hw
    show cutMean p c J (E J w) - m' (E J w) - ψ (E J w) * (h (E J w) - m' (E J w)) = _
    rw [hB1 hw]; ring
  -- the right edge
  have hright : ∀ y : ℝ, ∀ᶠ w in 𝓝[strip J.modulus] ((J.modulus : ℂ) + y * I),
      Df (E J w) = cutMean p c J (E J w) - (outerMean p c J.outer (E J w) + twist p J.outer (E J w)) := fun y => by
    filter_upwards [right_far hJ hψc (hUp ▸ hψU) y, self_mem_nhdsWithin] with w h1 hw
    show cutMean p c J (E J w) - (m (E J w) + twist p J.outer (E J w)) - ψ (E J w) * _ = _
    rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, sub_zero, hmo _ (hWs (hEW w hw)) (h0W _ (hEW w hw))]
  obtain ⟨A, hA, hAl⟩ := right_lim p hJ c
  set A' : Set ℝ := A ∪ ((range fun j : ℤ => J.driver + fullTurn * j) ∪ range fun j : ℤ => J.force + fullTurn * j) with hA'
  have hval := (cut_map hJ).green_zero hU hWU S hSW hD2 hDS
    (fun y => (left_bdd hp hJ (he T) hs c y).imp fun C hC => by filter_upwards [hC, hleft y] with w h1 h2; rwa [h2])
    (fun y => (right_bdd (p := p) hJ c y).imp fun C hC => by filter_upwards [hC, hright y] with w h1 h2; rwa [h2])
    (A := A') (hA.union ((countable_range _).union (countable_range _)))
    (fun y hy => (hlim y fun j => ⟨fun h => hy (Or.inr (Or.inl ⟨j, h.symm⟩)), fun h => hy (Or.inr (Or.inr ⟨j, h.symm⟩))⟩).congr'
      ((hleft y).mono fun _ h => h.symm))
    (fun y hy => (hAl y fun h => hy (Or.inl h)).congr' ((hright y).mono fun _ h => h.symm)) φ hφ
  -- the sum
  unfold groundMean
  rw [hW, ← hS, ← hval]
  unfold against
  have hWo : IsOpen (points J.window) := J.window.isOpen
  have hc1 : ContinuousOn (ψ * (h - m')) (points J.window) := fun z hz => (hcut z hz).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (m' + ψ * (h - m')) (points J.window) := ((harm_cont hm').mono hWs).add hc1
  rw [← integral_add (int_mul hWo hc2 φ hφ) (int_mul hWo hD2.continuousOn φ hφ)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show cutMean p c J z * φ z = (m' z + ψ z * (h z - m' z)) * φ z + (cutMean p c J z - m' z - ψ z * (h z - m' z)) * φ z
  ring

/-- **the means of the approaching level cuts converge to the grounded mean at the stop.** -/
theorem meanLimitF (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hG : GrowthVersion p) :
    MeanLimitF p (TailCoupled p) :=
  meanLimitF_of hp h79 hN hD hG (cutGroundedStep hp) (gapStep p)

end IGBlueprint.Lib.N80_5FinMlf
