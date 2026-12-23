import IGBlueprint.Lib.N79_1LwcMea
import IGBlueprint.Lib.N79_1LwcLft
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.GaMeasurable79

/-!
# Node 79.1, `LawCode`: Borel versions of the window and of the mean of a cut

On marked cuts the window and the mean of the field at the physical point have versions which are Borel in the cut and the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Lib.N79_1Lwc

/-- The graph of the codes of a cut. -/
abbrev CutGraph : Set (AnnularCut × Maps × Code) :=
  Graph (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) (fun I => I.stub) fun I => I.modulus

/-- The codes of a marked cut read the disk coordinate and the physical point. -/
theorem cut_graph {I : AnnularCut} (hI : I.marked) : ∃ (f : Maps) (κ : Code), (I, f, κ) ∈ CutGraph ∧
    (∀ w ∈ I.openStrip, sfun κ I.modulus w = I.diskLog w) ∧
    ∀ w ∈ I.openStrip, phys f κ I.modulus w = N79_1PosSta.E I w := by
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hI
  obtain ⟨h1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ cut (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) I :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  obtain ⟨f, hf, hfv⟩ := exists_disk (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) I I.outer.diskChart
    hpole h0 hD hre him
  obtain ⟨κ, hκ, h2, h3⟩ := exists_ring (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) I I.outer.diskChart I.map hpole h0 hD
    hs (QMeas.zero_mem_fill I hI) hfill hfc hm hfits.1 hfits.2.2 f hf hfv
  refine ⟨f, κ, ⟨hpole, hf, hκ⟩, h2, fun w hw => ?_⟩
  have hb : ‖sfun κ I.modulus w‖ < 1 := (hκ.maps _).1
  have h4 : ((clamp (sfun κ I.modulus w) : Ball) : ℂ) = sfun κ I.modulus w := clamp_of_mem (mem_closedBall_zero_iff.2 hb.le)
  show value (f (clamp (sfun κ I.modulus w))) = value (I.logPoint w)
  rw [hfv, h4]
  exact congrArg value (h3 w hw)

theorem meas_a : Measurable fun I : AnnularCut => I.outer.paths.1 :=
  (QMeas.measurable_outer_data.fst.comp QMeas.measurable_cut.fst).fst
theorem meas_b : Measurable fun I : AnnularCut => I.outer.paths.2 :=
  (QMeas.measurable_outer_data.fst.comp QMeas.measurable_cut.fst).snd
theorem meas_c : Measurable fun I : AnnularCut => I.stub := QMeas.measurable_cut.snd.fst
theorem meas_jumps : Measurable fun I : AnnularCut => I.outer.jumps :=
  QMeas.measurable_outer_data.snd.snd.fst.comp QMeas.measurable_cut.fst

/-- The Poisson integral of the two edges is the regular mean. -/
theorem regularMean_eq (p : PairParameters) {I : AnnularCut} (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) :
    cyl I.modulus (fun y => N79_2.leftData p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y)
      (fun y => N79_2.rightData p.r (N79_2.readSteps (N79_2.jumpSteps I.outer.jumps) I.edgeAngle (2 * π)).value y + p.r / (2 * π) * y) w =
    I.regularMean p w := by
  have hm := hI.2.2.2.1
  have h1 := cyl_isCylinder hm p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) I.outer.jumps
    (I.edgeAngle_continuous hI) (I.edgeAngle_mono hI).injective
  have h2 := (N79_1PosSta.cylinder_iff p I _).2 (N79_1PosSta.mean_spec p hI)
  exact N79_2.isCylinder_unique hm (bank := I.rightBank) h1 h2 w hw

/-- The point of the strip which `physicalMean` takes lies in the first turn. -/
theorem back_spec {I : AnnularCut} (hI : I.marked) {z : ℂ} (hz : z ∈ points I.window) :
    N79_1PosSta.back I z ∈ fund I.modulus ∧ N79_1PosSta.E I (N79_1PosSta.back I z) = z := by
  rw [N79_1PosSta.points_window hI] at hz
  have hex : ∃ v : ℂ, v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧ I.logPoint v = pt z := by
    obtain ⟨w, hw, rfl⟩ := hz
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨deck (-⌊w.im/(2*π)⌋) w, I.deck_mem_openStrip _ hw, ?_, ?_⟩
    · have e : (deck (-⌊w.im/(2*π)⌋) w).im = 2*π * Int.fract (w.im/(2*π)) := by
        have h3 : (deck (-⌊w.im/(2*π)⌋) w).im = w.im - ⌊w.im/(2*π)⌋ * (2*π) := by
          simp [deck, fullTurn]
          ring
        rw [h3, Int.fract]
        field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _), mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    · rw [logPoint_deck]
      exact ((I.logPoint_read hI).1 w hw).symm
  obtain ⟨h1, h2, h3⟩ := Classical.epsilon_spec hex
  refine ⟨⟨h1, h2⟩, ?_⟩
  show value (I.logPoint (N79_1PosSta.back I z)) = z
  rw [show I.logPoint (N79_1PosSta.back I z) = pt z from h3]
  rfl

/-- The window of a marked cut is the image of one turn of the strip. -/
theorem window_eq {I : AnnularCut} (hI : I.marked) : points I.window = N79_1PosSta.E I '' fund I.modulus :=
  Subset.antisymm (fun z hz => ⟨_, (back_spec hI hz).1, (back_spec hI hz).2⟩) (by
    rintro _ ⟨w, hw, rfl⟩
    exact N79_1PosSta.maps_window hI hw.1)

/-- What the choice of `diskTurn` gives for a marked cut. -/
theorem diskTurn_spec {I : AnnularCut} (hI : I.marked) :
    Lift I.openStrip I.diskLift I.diskTurn ∧ Tendsto I.diskTurn (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := N78_Member.diskLift_spec I hI
  have hpole := N78_Member.pole_notMem_region I hI
  have hzero := N78_Member.zero_mem_fill I hI
  obtain ⟨hgood, hfill, -, hm, hext, -⟩ := hI
  obtain ⟨-, -, hd0, hdisk, -⟩ := hgood
  obtain ⟨-, -, τ, b1, b2, -⟩ := N79_2.disk_turn (O := I.outer.region) (Dm := I.fillᶜ) hm hext (N79_1PosSta.isOpen_outer I)
    isPreconnected_connectedComponentIn hpole (N79_1PosSta.isOpen_compl_fill I) (by rw [compl_compl]; exact hfill)
    (by rw [compl_compl]; exact ⟨_, hzero⟩) hdisk (by rw [hd0]; exact fun h => h.2 hzero) h1 h2 h3
  exact Classical.epsilon_spec (p := fun a : ℂ → ℝ => Lift I.openStrip I.diskLift a ∧ Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0))
    ⟨τ, b1, b2⟩

/-- **Borel versions of the window and of the mean.** -/
theorem exists_mean_borel (p : PairParameters) (μ : Measure AnnularCut) [IsFiniteMeasure μ] (hμ : ∀ᵐ I ∂μ, I.marked) :
    ∃ (M : AnnularCut × ℂ → ℝ) (B : Set (AnnularCut × ℂ)), Measurable M ∧ MeasurableSet B ∧
      ∀ᵐ I ∂μ, I.marked ∧ (∀ z, (I, z) ∈ B ↔ z ∈ points I.window) ∧ ∀ z ∈ points I.window, M (I, z) = I.physicalMean p z := by
  obtain ⟨θ, hθ, hθe⟩ := QMeas.edgeAngle_borel μ inferInstance hμ
  obtain ⟨D, f, κ, hD, hf, hκ, hG, hGu⟩ := exists_param meas_a meas_b meas_c QMeas.cut_modulus
  have hs := QMeas.cut_modulus
  obtain ⟨⟨B, hB, hBe⟩, hback⟩ := exists_back hs hD hf hκ hG
  let gL : AnnularCut → ℝ → ℝ := fun I y =>
    N79_2.leftData p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) y + p.r / (2 * π) * y
  let gR : AnnularCut → ℝ → ℝ := fun I y =>
    N79_2.rightData p.r (N79_2.readSteps (N79_2.jumpSteps I.outer.jumps) (fun y => θ (I, y)) (2 * π)).value y + p.r / (2 * π) * y
  have hgL : Measurable fun q : AnnularCut × ℝ => gL q.1 q.2 :=
    (measurable_leftData_comp p.r (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) QMeas.cut_driver QMeas.cut_force).add
      (measurable_snd.const_mul _)
  have hgR : Measurable fun q : AnnularCut × ℝ => gR q.1 q.2 :=
    (measurable_rightData_comp p.r (b := fun I => (N79_2.readSteps (N79_2.jumpSteps I.outer.jumps) (fun y => θ (I, y)) (2 * π)).value)
      (measurable_readSteps meas_jumps hθ)).add (measurable_snd.const_mul _)
  have hF : Measurable fun q : AnnularCut × ℂ => sfun (κ q.1) q.1.modulus q.2 :=
    measurable_sfun (hκ.comp measurable_fst) (hs.comp measurable_fst) measurable_snd
  let Z : AnnularCut → ℂ → ℂ := fun I w => Lw (sfun (κ I) I.modulus) I.modulus w
  have hZ : Measurable fun q : AnnularCut × ℂ => Z q.1 q.2 := measurable_Lw (F := fun I => sfun (κ I) I.modulus) hF hs
  have hT := measurable_Tw hZ hs
  have hcyl := measurable_cyl hs hgL hgR
  obtain ⟨M, hM, hMe⟩ := hback (fun q => cyl q.1.modulus (gL q.1) (gR q.1) q.2 + γ p * ((Z q.1 q.2).im - q.2.im) +
    chi p.q * Tw (Z q.1) q.1.modulus q.2)
    ((hcyl.add (((Complex.measurable_im.comp hZ).sub (Complex.measurable_im.comp measurable_snd)).const_mul _)).add (hT.const_mul _))
  refine ⟨M, B, hM, hB, ?_⟩
  filter_upwards [hμ, hθe] with I hI hθI
  obtain ⟨f', κ', h1, h2, h3⟩ := cut_graph hI
  obtain ⟨hID, hf', hκ'⟩ := hGu I f' κ' h1
  subst hf' hκ'
  have hm : 0 < I.modulus := hI.2.2.2.1
  have himg : phys (f I) (κ I) I.modulus '' fund I.modulus = points I.window := by
    rw [window_eq hI]
    exact image_congr fun w hw => h3 w hw.1
  refine ⟨hI, fun z => by rw [hBe I hID z, himg], fun z hz => ?_⟩
  obtain ⟨hw, hz2⟩ := back_spec hI hz
  set w := N79_1PosSta.back I z with hwd
  have hwS : w ∈ I.openStrip := hw.1
  have h4 := hMe I hID w hw
  rw [h3 w hwS, hz2] at h4
  rw [h4]
  obtain ⟨l1, l2, l3⟩ := N78_Member.diskLift_spec I hI
  have h5 : EqOn (Z I) I.diskLift I.openStrip := fun v hv =>
    Lw_eq hm l1.continuousOn (fun v hv => by rw [l2 v hv, h2 v hv]) l3 hv
  have hτ := diskTurn_spec hI
  have h6 : Tw (Z I) I.modulus w = I.diskTurn w := Tw_eq hm l1 h5 hτ.1 hτ.2 hwS
  have h7 : (fun y => θ (I, y)) = I.edgeAngle := funext hθI
  have h8 : cyl I.modulus (gL I) (gR I) w = I.regularMean p w := by
    rw [← regularMean_eq p hI hwS]
    simp only [gL, gR, h7]
  show cyl I.modulus (gL I) (gR I) w + γ p * ((Z I w).im - w.im) + chi p.q * Tw (Z I) I.modulus w = _
  rw [h5 hwS, h6, h8]
  rfl

end IGBlueprint.Lib.N79_1Lwc
