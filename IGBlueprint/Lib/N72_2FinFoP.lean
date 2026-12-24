import IGBlueprint.Lib.N72_2FinFoO
import IGBlueprint.Lib.N24_1FinLaw
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N63_3FinEvo
import IGBlueprint.Lib.N63_3FinBVew
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 72.2, FollowStep: the prefixes up to the exit of a wide opening

`follow_wide`: under the disk law of a legal circle word, the field `XF` on the half-plane is absolutely continuous with respect to the field of
the chordal word, and each radial prefix up to the exit is the image of a prefix of the path which `jointGraph` reads from `XF`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open ProbabilityTheory
open IGBlueprint.Lib.StrongMarkov (cl cl_mem)
open QuantumZipper (H Hbar)

/-- The chart of an opening on the sphere. -/
def chS (o : Opening) : SphereMap := fun x => x.elim (pt o.poleImage) fun w => pt (o.f w)

theorem chS_pt (o : Opening) (w : ℂ) : chS o (pt w) = pt (o.f w) := rfl

theorem chS_pole (o : Opening) : chS o pole = pt o.poleImage := rfl

theorem tendsto_f (o : Opening) : Tendsto o.f (Bornology.cobounded ℂ) (𝓝 o.poleImage) := by
  have h1 : Tendsto (fun w : ℂ => w - star o.z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    simp [sub_eq_add_neg]
  have h2 : Tendsto (fun w : ℂ => o.poleImage * (1 + (star o.z - o.z) * (w - star o.z)⁻¹)) (Bornology.cobounded ℂ)
      (𝓝 (o.poleImage * (1 + (star o.z - o.z) * 0))) :=
    ((((tendsto_inv₀_cobounded.comp h1).const_mul _).const_add 1).const_mul _)
  rw [mul_zero, add_zero, mul_one] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ star o.z := by
    filter_upwards [(Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := star o.z)))] with w hw using hw
  filter_upwards [h3] with w hw
  have : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  unfold Opening.f
  field_simp
  ring

/-- The chart is continuous on the closed half-plane. -/
theorem chS_cont {o : Opening} (hz : 0 < o.z.im) : ContinuousOn (chS o) (closure half) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    refine ContinuousAt.continuousWithinAt ?_
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact (OnePoint.continuous_coe.tendsto _).comp (tendsto_f o)
  | coe w =>
    have hw : 0 ≤ w.im := N27_4Fin.closure_half_im' hx
    refine ContinuousAt.continuousWithinAt ?_
    refine OnePoint.continuousAt_coe.2 ?_
    refine (OnePoint.continuous_coe.continuousAt).comp ?_
    have hd : w - star o.z ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
      linarith
    unfold Opening.f
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div (continuousAt_id.sub continuousAt_const) hd

variable {o : Wop} {r : Radial}

namespace Reg

variable (h : Reg o r) (g : Geo o)
include h g

/-- **The radial prefix is the image of the segment of a chordal stage with the same trace.** -/
theorem arc_eq {a : Stage} (ha : a.generated) (hη : ∀ v : ℝ≥0, (v : ℝ) ≤ eo o r → a.η v = ηo o r v)
    {t : ℝ≥0} (ht : t ≤ o.time r) : r.arc t = (a.segment (Uo o r.W t).toNNReal).map (chS o) := by
  have hw := h.win g
  have hz := g.z_pos
  have hac := (PathMeasurable.good_of_generated ha).1
  set s : ℝ≥0 := (Uo o r.W t).toNNReal with hs
  have hsc : (s : ℝ) = Uo o r.W t := h.coe_u g ht
  have hsub : ∀ v : unitInterval, (t : ℝ) * v ∈ Icc 0 (t : ℝ) := fun v =>
    ⟨mul_nonneg t.coe_nonneg v.2.1, mul_le_of_le_one_right t.coe_nonneg v.2.2⟩
  have hsub' : ∀ v : unitInterval, (t : ℝ) * v ∈ Icc 0 (o.time r : ℝ) := fun v => ⟨(hsub v).1, (hsub v).2.trans ht⟩
  have hmono := hw.strictMonoOn_u.monotoneOn
  have hus : ∀ v : unitInterval, Uo o r.W ((t : ℝ) * v) ∈ Icc 0 (s : ℝ) := fun v => by
    rw [hsc]
    exact ⟨(h.u_mem g (hsub' v)).1, hmono (hsub' v) ⟨t.coe_nonneg, ht⟩ (hsub v).2⟩
  -- the point of the radial arc
  have hpt : ∀ v : unitInterval, pt (r.tip ((t : ℝ) * v).toNNReal) =
      chS o (pt (a.η (Uo o r.W ((t : ℝ) * v)).toNNReal)) := fun v => by
    have h1 : (((t : ℝ) * v).toNNReal : ℝ) = (t : ℝ) * v := Real.coe_toNNReal _ (hsub v).1
    have h2 : ((t : ℝ) * v).toNNReal ≤ o.time r := Real.toNNReal_le_iff_le_coe.2 (hsub' v).2
    have h3 : ((Uo o r.W ((t : ℝ) * v)).toNNReal : ℝ) = Uo o r.W ((t : ℝ) * v) := Real.coe_toNNReal _ (hus v).1
    have h4 := h.ηo_u g h2
    rw [h1] at h4
    rw [chS_pt, hη _ (by rw [h3]; exact (h.u_mem g (hsub' v)).2), h3, h4, f_inv hz ((h.exit_spec g).2.2.2 _ h2)]
    rfl
  -- the raw curves
  have hseg : a.segment s = Curve.ofRaw (N37_3Ed.segRaw a hac s) := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hin : ∀ u, N37_3Ed.segRaw a hac s u ∈ closure half := fun u =>
    N63_3Fin.cl_pt (N37_3.im_nonneg ha _)
  rw [hseg, N17_2Chart.map_ofRaw isClosed_closure.isCompact hin (chS_cont hz)]
  set q := N17_2Chart.comp (chS o) (N37_3Ed.segRaw a hac s) (chS_cont hz) hin with hq
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht0 | ht0
  · -- the constant prefix
    refine N1_2.ofFun_eq_ofRaw fun v => ?_
    have e0 : s = 0 := by rw [hs, ← ht0, NNReal.coe_zero, hw.u_zero, Real.toNNReal_zero]
    rw [hq, N17_2Chart.comp_apply, hpt v]
    show chS o (pt (a.η ((s : ℝ) * v).toNNReal)) = _
    rw [e0, ← ht0]; simp [hw.u_zero]
  · have he : 0 < (s : ℝ) := by
      rw [hsc]
      have := hw.strictMonoOn_u (left_mem_Icc.2 hw.nonneg) ⟨t.coe_nonneg, ht⟩ (NNReal.coe_pos.2 ht0)
      rwa [hw.u_zero] at this
    set ψ : unitInterval → unitInterval := fun v => ⟨Uo o r.W ((t : ℝ) * v) / s,
      div_nonneg (hus v).1 he.le, (div_le_one he).2 (hus v).2⟩ with hψ
    have hψc : Continuous ψ := by
      refine Continuous.subtype_mk (Continuous.div_const ?_ _) _
      exact hw.continuousOn_u.comp_continuous (continuous_const.mul continuous_subtype_val) hsub'
    have hψm : Monotone ψ := fun v w hvw => by
      show Uo o r.W ((t : ℝ) * v) / s ≤ Uo o r.W ((t : ℝ) * w) / s
      exact div_le_div_of_nonneg_right (hmono (hsub' v) (hsub' w) (mul_le_mul_of_nonneg_left hvw t.coe_nonneg)) he.le
    have h0 : ψ 0 = 0 := Subtype.ext (by simp [hψ, hw.u_zero])
    have h1 : ψ 1 = 1 := Subtype.ext (by
      show Uo o r.W ((t : ℝ) * (1 : ℝ)) / s = 1
      rw [mul_one, ← hsc]; exact div_self he.ne')
    rw [← N6_1.ofRaw_compRaw hψc hψm h0 h1]
    refine N1_2.ofFun_eq_ofRaw fun v => ?_
    rw [hpt v]
    show chS o (pt (a.η ((s : ℝ) * (ψ v : ℝ)).toNNReal)) = _
    have e1 : (s : ℝ) * (ψ v : ℝ) = Uo o r.W ((t : ℝ) * v) := by
      show (s : ℝ) * (_ / s) = _
      field_simp
    rw [e1]

end Reg

/-- The field of a wide opening for the disk law is absolutely continuous with respect to the field of the word. -/
theorem follow_wide {q b C : ℝ} (hq : 0 < q) (g : Geo o) (ha : o.a.legal) (hw : o.word.legal) :
    ((diskK q b C o.a).map fun x => XF g q b C x.2) ≪ o.word.field q ∧
    ∀ᵐ x ∂diskK q b C o.a, Reg o x.1 ∧ ∀ t ≤ o.time x.1, ∃ τ ∈ Icc (0 : ℝ) 1,
      x.1.arc t = ((N47_2Fin.jointGraph ((q, o.word), XF g q b C x.2)).part 0 τ).map (chS o) := by
  set J := diskK q b C o.a with hJ
  have hS : Surv g q b C J := surv_diskK hq g ha
  have hP := hS.prob
  obtain ⟨A⟩ := exists_gset (ae_gd hq ha g hS)
  obtain ⟨Q, Ω', mΩ', P', hP', π, X, hQJ, hJQ, hXm, hπ, hπQ, hN, hcoup, hX⟩ := exists_stage_disk hq g hS A
  have hXF := measurable_XF g q b C
  have hord := hw.1
  have hYm : Measurable fun p => (X p, XF g q b C (π p).2) := hXm.prodMk (hXF.comp (measurable_snd.comp hπ))
  constructor
  · -- the law of the field
    have h1 : (coupled q o.word).map Prod.snd = o.word.field q := N37_3.coupled_snd hq hord
    have h2 : Q.map (fun x => XF g q b C x.2) = o.word.field q := by
      rw [← h1, hcoup, Measure.map_map measurable_snd hYm, ← hπQ]
      exact Measure.map_map (hXF.comp measurable_snd) hπ
    rw [← h2]
    exact hJQ.map (hXF.comp measurable_snd)
  · have hlife : ∀ᵐ p ∂P', (X p).life = ⊤ ∧ (X p) ∈ N63_3Fin.seedSet := by
      have h1 := N63_3Fin.ae_seeds hq hw
      rw [hcoup] at h1
      filter_upwards [ae_of_ae_map hYm.aemeasurable h1] with p hp using ⟨hp.2, hp.1⟩
    have hgr : ∀ᵐ p ∂P', N47_2Fin.jointGraph ((q, o.word), XF g q b C (π p).2) = (X p).path := by
      have h1 := N57_2Fin.graph_ae hq hord
      have h2 : paired q o.word = P'.map fun p => ((X p).path, XF g q b C (π p).2) := by
        unfold paired; rw [hcoup, AEMeasurable.map_map_of_aemeasurable (by
          have := N37_3.aemeasurable_pathPair hq hord
          rwa [hcoup] at this) hYm.aemeasurable]; rfl
      rw [h2] at h1
      exact ae_of_ae_map (by
        have h3 := N37_3.aemeasurable_pathPair hq hord
        rw [hcoup] at h3
        exact h3.comp_aemeasurable hYm.aemeasurable) h1
    have hA : ∀ᵐ p ∂P', (π p).1 ∈ A.G := by
      have h1 := hQJ.ae_le A.ae
      rw [← hπQ] at h1
      exact ae_of_ae_map hπ.aemeasurable h1
    refine hJQ.ae_le (hN {x | Reg o x.1 ∧ ∀ t ≤ o.time x.1, ∃ τ ∈ Icc (0 : ℝ) 1,
      x.1.arc t = ((N47_2Fin.jointGraph ((q, o.word), XF g q b C x.2)).part 0 τ).map (chS o)} ?_)
    filter_upwards [hX, hlife, hgr, hA] with p h1 h2 h3 h4
    have h := (A.good _ h4).reg
    refine ⟨h, fun t ht => ?_⟩
    have hη : ∀ v : ℝ≥0, (v : ℝ) ≤ eo o (π p).1 → (X p).η v = ηo o (π p).1 v := fun v hv => by
      refine h1.2.2 v ?_
      rw [ed_of A _ h4, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hv
    refine ⟨cl (X p) (Uo o (π p).1.W t).toNNReal, cl_mem _ _, ?_⟩
    rw [h3, ← StrongMarkov.segment_eq_part h1.1 h2.1]
    exact h.arc_eq g h1.1 hη ht

end IGBlueprint.Lib.N72_2Fin.Fo
