import IGBlueprint.Lib.PrintedP4BdryTipCap
import IGBlueprint.Lib.PrintedP4Parts
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N37_3Hcap
import IGBlueprint.Lib.N37_3Gm
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N27_1FinCap
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.PrintedP4BdryTipCanon
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.AeFactor

/-!
# The germ of the future at a tip depends only on the field near the tip

The last sentence of Theorem 1.8 of Imaginary Geometry IV for a start on the boundary reads the
future of a line at its tip in the chart which unzips the line. The curve of this future depends
only on the driver, and the field in the chart near the opening reads the original field only near
the tip.
So the event that the future is the cap graph near the opening is a measurable function of the
driver and of the field near the tip.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMapInv logDerivFwd fwdHull)

/-- A function of a record and of a field which the record reads is a.s. a function of the record. -/
theorem record_factor {Ω : Type} [MeasurableSpace Ω] {C Z : Type} [MeasurableSpace C]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] (P : Measure Ω) (R : Ω → C)
    (hR : Measurable R) (M : Ω → HField) (hMm : Measurable M)
    (hM : ∀ φ : HTest, ∃ F : C → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, M ω φ = F (R ω))
    (g : C × HField → Z) (hg : Measurable g) :
    ∃ G : C → Z, Measurable G ∧ ∀ᵐ ω ∂P, g (R ω, M ω) = G (R ω) := by
  have key : ∀ n : ℕ, ∃ B : Set C, MeasurableSet B ∧
      ∀ᵐ ω ∂P, (MeasurableSpace.mapNatBool Z (g (R ω, M ω)) n = true ↔ R ω ∈ B) := by
    intro n
    have hS : MeasurableSet
        ((fun p : C × HField => MeasurableSpace.mapNatBool Z (g p) n) ⁻¹' {true}) :=
      ((measurable_pi_apply n).comp ((MeasurableSpace.measurable_mapNatBool Z).comp hg))
        (measurableSet_singleton true)
    have hA : MeasurableSet[readSigma P (fun ω => (R ω, M ω))]
        ((fun ω => (R ω, M ω)) ⁻¹'
          ((fun p : C × HField => MeasurableSpace.mapNatBool Z (g p) n) ⁻¹' {true})) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨(hR.prodMk hMm) hS, _, ⟨_, hS, rfl⟩, .of_forall fun _ => Iff.rfl⟩
    rw [PrintedIV.readSigma_record_pair P R M hM] at hA
    obtain ⟨B, ⟨B', hB', rfl⟩, hAB⟩ := N21_3.known_of_readSigma P R hA
    exact ⟨B', hB', hAB⟩
  choose B hB hae using key
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Z) :=
    (MeasurableSpace.measurable_mapNatBool Z).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool Z)
  refine ⟨fun r => Function.extend (MeasurableSpace.mapNatBool Z) id
    (fun _ => Classical.arbitrary Z) (fun n => decide (r ∈ B n)),
    (he.measurable_extend measurable_id measurable_const).comp ?_, ?_⟩
  · exact measurable_pi_iff.2 fun n => measurable_to_bool (by
      have e : (fun r => decide (r ∈ B n)) ⁻¹' {true} = B n := by
        ext r
        simp
      rw [e]
      exact hB n)
  · filter_upwards [ae_all_iff.2 hae] with ω hω
    have e : (fun n => decide (R ω ∈ B n)) = MeasurableSpace.mapNatBool Z (g (R ω, M ω)) := by
      funext n
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hω n).symm
    rw [e, he.injective.extend_apply]
    rfl

/-- The half disk window of radius `2 * R` lies in the half plane. -/
theorem hCap_le_hWin (R : ℝ) : hCap (2 * R) ≤ hWin := by
  intro z hz
  have h : z ∈ halfDisk (2 * R) := by
    rw [← N27_1Q3.points_hCap]
    exact hz
  exact h.1

/-- The field in the chart of a tip, on a small half disk, reads the field only near the tip. -/
theorem active_patch_local {a : Stage} (hWc : Continuous a.W) (hW0 : a.W 0 = 0) (x a' k : ℝ)
    (s : ℝ≥0) (R : ℝ) (c : ℂ) (ρ : ℝ)
    (hmap : ∀ z ∈ halfDisk (2 * R), a.unzip s z + (x : ℂ) ∈ ball c ρ) (h : HField) :
    restrictField (hCap (2 * R)) (a.active k (back (-x) (-a') h) s) =
      pullAdd (hCap (2 * R)) (fun z => a.unzip s z + (x : ℂ))
        (fun z => a' + chi k * (logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im)
        (restrictField (win (H ∩ ball c ρ)) h) := by
  have hr : Continuous a.toDrive.realDriver := hWc.comp continuous_real_toNNReal
  have hr0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, hW0]
  have hs : (0 : ℝ) ≤ s := s.2
  have hgH : ∀ w : ℂ, 0 < w.im → a.unzip s w ∈ H \ fwdHull a.toDrive.realDriver s := fun w hw =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hr hr0 hs hw
  have hd : DifferentiableOn ℂ (a.unzip s) (points hWin) :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hr hr0 hs
  have hi : InjOn (a.unzip s) (points hWin) := QuantumZipper.RS.injOn_fwdMapInv hr hr0 hs
  have hm : MapsTo (a.unzip s) (points hWin) (points hWin) := fun w hw => (hgH w hw).1
  have hc : ContinuousOn
      (fun z => chi k * (logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im) (points hWin) := by
    intro w hw
    have h1 := N6_3Arg.continuousAt_logDerivFwd hr hs (hgH w hw)
    have h2 : ContinuousAt (a.unzip s) w :=
      (hd.differentiableAt (hWin.isOpen.mem_nhds hw)).continuousAt
    exact (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h1.comp h2))).continuousWithinAt
  have hpts : points (hCap (2 * R)) = halfDisk (2 * R) := N27_1Q3.points_hCap _
  have hsub : points (hCap (2 * R)) ⊆ points hWin := fun z hz => hCap_le_hWin R hz
  have hshift : DifferentiableOn ℂ (fun z : ℂ => z + (x : ℂ)) (points hWin) :=
    (differentiable_id.add_const _).differentiableOn
  have hshifti : InjOn (fun z : ℂ => z + (x : ℂ)) (points hWin) := fun _ _ _ _ e =>
    add_right_cancel e
  have hshiftm : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => by
    show 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  have hb : back (-x) (-a') h = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => a') h := by
    simp only [back, neg_neg]
  have hB : win (H ∩ ball c ρ) ≤ hWin := by
    intro z hz
    have h1 : z ∈ H ∩ ball c ρ := by
      rw [← N27_1Fin.points_win
        (show IsOpen (H ∩ ball c ρ) from QuantumZipper.isOpen_H.inter isOpen_ball)]
      exact hz
    exact h1.1
  have hF : DifferentiableOn ℂ (fun z => a.unzip s z + (x : ℂ)) (points (hCap (2 * R))) :=
    (hd.mono hsub).add_const _
  have hFi : InjOn (fun z => a.unzip s z + (x : ℂ)) (points (hCap (2 * R))) :=
    fun u hu v hv e => hi (hsub hu) (hsub hv) (add_right_cancel e)
  have hFm : MapsTo (fun z => a.unzip s z + (x : ℂ)) (points (hCap (2 * R)))
      (points (win (H ∩ ball c ρ))) := by
    intro z hz
    rw [N27_1Fin.points_win
        (show IsOpen (H ∩ ball c ρ) from QuantumZipper.isOpen_H.inter isOpen_ball)]
    refine ⟨?_, hmap z (hpts ▸ hz)⟩
    exact hshiftm (hm (hsub hz))
  have hFc : ContinuousOn
      (fun z => a' + chi k * (logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im)
      (points (hCap (2 * R))) := continuousOn_const.add (hc.mono hsub)
  rw [N27_1.pullAdd_restrict_input hB hF hFi hFm hFc]
  show restrictField (hCap (2 * R)) (pullAdd hWin (a.unzip s)
      (fun z => chi k * (logDerivFwd a.toDrive.realDriver s (a.unzip s z)).im)
      (back (-x) (-a') h)) = _
  rw [N21_2.restrictField_pullAdd (hCap_le_hWin R) hd hi hm hc, hb,
    N4_6FieldCompose.pullAdd_comp hshift hshifti hshiftm continuousOn_const (hd.mono hsub)
      (hi.mono hsub) (hm.mono_left hsub) (hc.mono hsub) h]
  rfl

/-- The event that the future at a tip is the cap graph at radius `R`, for a measurable family of
drivers, is a measurable function of the parameter and of the field near the tip, on the parameters
whose chart maps the half disk near the tip. -/
theorem germ_factor {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (k : ℝ) (hk : 0 < k)
    (a : Y → Stage) (ha : Measurable a) (hWc : ∀ y, Continuous (a y).W) (hW0 : ∀ y, (a y).W 0 = 0)
    (x a' : ℝ) (c : ℂ) (ρ ρ' : ℝ) (hρ : ρ' < ρ) (R : ℝ) (hR : 0 < R) :
    ∃ D : Set (Y × ℝ≥0), MeasurableSet D ∧
      (∀ q : Y × ℝ≥0, (∀ z ∈ halfDisk (2 * R), (a q.1).unzip q.2 z + (x : ℂ) ∈ closedBall c ρ') →
        q ∈ D) ∧
      ∃ g : (Y × ℝ≥0) × Fld (win (H ∩ ball c ρ)) → Bool, Measurable g ∧
        ∀ q ∈ D, ∀ h : HField,
          ((Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a q.1) q.2)),
              (a q.1).active k (back (-x) (-a') h) q.2) ∈ capSet k R ↔
            g (q, restrictField (win (H ∩ ball c ρ)) h) = true) := by
  have hopen : IsOpen (halfDisk (2 * R)) := N27_1Q3.isOpen_hd _
  set E : Set ℕ := {n | TopologicalSpace.denseSeq ℂ n ∈ halfDisk (2 * R)} with hE
  set D : Set (Y × ℝ≥0) := {q | ∀ n ∈ E,
    (a q.1).unzip q.2 (TopologicalSpace.denseSeq ℂ n) + (x : ℂ) ∈ closedBall c ρ'} with hD
  have hr : ∀ y, Continuous (a y).toDrive.realDriver := fun y =>
    (hWc y).comp continuous_real_toNNReal
  have hr0 : ∀ y, (a y).toDrive.realDriver 0 = 0 := fun y => by simp [Drive.realDriver, hW0 y]
  have hDm : MeasurableSet D := by
    have e : D = ⋂ n ∈ E, {q : Y × ℝ≥0 |
        (a q.1).unzip q.2 (TopologicalSpace.denseSeq ℂ n) + (x : ℂ) ∈ closedBall c ρ'} := by
      ext q
      simp only [hD, mem_setOf_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.biInter (to_countable E) fun n hn => ?_
    have hn0 : 0 < (TopologicalSpace.denseSeq ℂ n).im := (show _ ∈ halfDisk (2 * R) from hn).1
    have hu : Measurable fun q : Y × ℝ≥0 =>
        (a q.1).unzip q.2 (TopologicalSpace.denseSeq ℂ n) :=
      N37_3Gm.measurable_unzip (G := fun q : Y × ℝ≥0 => a q.1) (ha.comp measurable_fst)
        (fun q => hWc q.1) (fun q => hW0 q.1) measurable_snd hn0
    exact (hu.add_const _) measurableSet_closedBall
  have hmapD : ∀ q ∈ D, ∀ z ∈ halfDisk (2 * R),
      (a q.1).unzip q.2 z + (x : ℂ) ∈ ball c ρ := by
    intro q hq z hz
    have hcont : ContinuousOn (fun z => (a q.1).unzip q.2 z + (x : ℂ)) (halfDisk (2 * R)) :=
      ((QuantumZipper.RS.differentiableOn_fwdMapInv (hr q.1) (hr0 q.1) q.2.2).continuousOn.mono
        fun z hz => hz.1).add continuousOn_const
    have hz' : z ∈ closure (halfDisk (2 * R) ∩ range (TopologicalSpace.denseSeq ℂ)) :=
      (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hopen hz
    have hmem : (a q.1).unzip q.2 z + (x : ℂ) ∈ closure (closedBall c ρ') := by
      refine ((hcont z hz).mono inter_subset_left).mem_closure hz' ?_
      rintro w ⟨hw, n, rfl⟩
      exact hq n hw
    rw [isClosed_closedBall.closure_eq] at hmem
    exact closedBall_subset_ball hρ hmem
  refine ⟨D, hDm, fun q hq n hn => hq _ hn, ?_⟩
  let B := win (H ∩ ball c ρ)
  have : StandardBorelSpace (Fld B) := LQGMetric.standardBorelSpace_distOn B
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let π : (Y × ℝ≥0) × HField → (Y × ℝ≥0) × Fld B := fun p => (p.1, restrictField B p.2)
  let φ : (Y × ℝ≥0) × HField → Bool := fun p =>
    decide ((Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a p.1.1) p.1.2)),
      (a p.1.1).active k (back (-x) (-a') p.2) p.1.2) ∈ capSet k R)
  let ψ : (Y × ℝ≥0) × Fld B → Bool := fun p =>
    decide ((Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a p.1.1) p.1.2))).through
        (outerCircle R) =
      capGraph k (Word.bare, R, (⟨hCap (2 * R), pullAdd (hCap (2 * R))
        (fun z => (a p.1.1).unzip p.1.2 z + (x : ℂ))
        (fun z => a' + chi k *
          (logDerivFwd (a p.1.1).toDrive.realDriver p.1.2 ((a p.1.1).unzip p.1.2 z)).im)
        p.2⟩ : Patch)))
  have hπ : Measurable π := by
    have hres : Measurable fun h : HField => restrictField B h := by
      have hBW : B ≤ hWin := by
        intro z hz
        have h1 : z ∈ H ∩ ball c ρ := by
          rw [← N27_1Fin.points_win
        (show IsOpen (H ∩ ball c ρ) from QuantumZipper.isOpen_H.inter isOpen_ball)]
          exact hz
        exact h1.1
      exact N2_3R.measurable_restrictField hBW
    exact measurable_fst.prodMk (hres.comp measurable_snd)
  have hφ : Measurable φ := by
    have hcurve : Measurable fun p : (Y × ℝ≥0) × HField =>
        Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a p.1.1) p.1.2)) :=
      PathMeasurable.measurable_path'.comp (N62_4.measurable_futureStage.comp
        ((ha.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))
    have hact : Measurable fun p : (Y × ℝ≥0) × HField =>
        (a p.1.1).active k (back (-x) (-a') p.2) p.1.2 :=
      N37_3Hc.measurable_active' (G := fun p : (Y × ℝ≥0) × HField => a p.1.1)
        (ha.comp (measurable_fst.comp measurable_fst)) (fun p => hWc p.1.1) (fun p => hW0 p.1.1)
        (s := fun p => p.1.2) (measurable_snd.comp measurable_fst)
        (F := fun p => back (-x) (-a') p.2) ((measurable_back _ _).comp measurable_snd) k
    refine measurable_to_bool ?_
    have e : φ ⁻¹' {true} = (fun p : (Y × ℝ≥0) × HField =>
        (Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a p.1.1) p.1.2)),
          (a p.1.1).active k (back (-x) (-a') p.2) p.1.2)) ⁻¹' capSet k R := by
      ext p
      simp [φ]
    rw [e]
    exact (hcurve.prodMk hact) (measurableSet_capSet hk R)
  have hfac : ∀ p ∈ Prod.fst ⁻¹' D, φ p = ψ (π p) := by
    intro p hp
    have e := active_patch_local (hWc p.1.1) (hW0 p.1.1) x a' k p.1.2 R c ρ (hmapD p.1 hp) p.2
    simp only [φ, ψ, π, capSet, mem_setOf_eq, tipPatch]
    rw [e]
  obtain ⟨g, hg, hgf⟩ := AeFactor.exists_factor hπ hφ (measurable_fst hDm) hfac
  refine ⟨g, hg, fun q hq h => ?_⟩
  have h1 := hgf (q, h) hq
  simp only [φ, π] at h1
  rw [← h1, decide_eq_true_iff]

/-- Near the opening the chart of a tip maps small half disks near the tip. -/
theorem eventually_maps_near {a : Stage} {x : ℝ} {c : ℂ} {ρ' : ℝ} {s : ℝ≥0} {v : ℂ}
    (ht : Tendsto (a.unzip s) (𝓝[H] 0) (𝓝 v)) (hv : dist (v + (x : ℂ)) c < ρ') :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ halfDisk (2 * (1 / 2 : ℝ) ^ m),
      a.unzip s z + (x : ℂ) ∈ closedBall c ρ' := by
  have h1 : ∀ᶠ z in 𝓝[H] (0 : ℂ), a.unzip s z + (x : ℂ) ∈ closedBall c ρ' := by
    have h2 : Tendsto (fun z => a.unzip s z + (x : ℂ)) (𝓝[H] 0) (𝓝 (v + (x : ℂ))) :=
      ht.add_const _
    filter_upwards [h2.eventually (isOpen_ball.mem_nhds (mem_ball.2 hv))] with z hz
    exact ball_subset_closedBall hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h3 : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hδ)] with m hm z hz
  exact hsub ⟨mem_ball.2 (lt_trans (mem_ball.1 hz.2) hm), hz.1⟩

end IGBlueprint.PrintedIV.BdryTip
