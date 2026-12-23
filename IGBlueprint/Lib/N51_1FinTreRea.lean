import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N51_1FinStp
import IGBlueprint.Lib.N49_1FinRml
import IGBlueprint.Lib.N28_2P3HlpTail

/-!
# Node 51.1, the step `CodeStep`: the cut and its code are measurable

`law_rad`: the law of the radial path read from the field. `Rd`: a random radial path with a random time. `Rd.past`, `Rd.eval`, `Rd.side`,
`Rd.kk`: the image of the arc, the values of a driver, the side and the chart at an interior point are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run ae_run)
open IGBlueprint.Lib.N33_1Fin (hd)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc measurable_decodeAngle_eval diskInvRead measurable_diskInvRead)
open InteractingSLE.Sec2.Assembly (enc)

variable {K : ℝ} {w : Word} {q : ℂ}

/-- **The law of the radial path read from the field.** -/
theorem law_rad (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    AEMeasurable (radialTarget K w q) (w.field K) ∧ (w.field K).map (radialTarget K w q) = radial K 0 (w.circular K q) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc := N35_3.circular35 K w hK.1 hw q hq
  have hl := diskLaw h35 K w hK.1 hw q hq hc
  have hs := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K q) hK0).2 _ hc.1.1).1
  have hv := (jointDisk_spec (b := 0) hK0).2 (w.diskConstant K q) _ hc.1
  set F : DiskField → Radial := fun h => IGBlueprint.jointDisk K 0 ((w.diskConstant K q, w.circular K q), h) with hF
  have h2 : (w.field K).map (fun g => F (diskTargetField K q g)) = radial K 0 (w.circular K q) := by
    have e1 := hs.1
    rw [zero_div] at e1
    have e2 : (w.field K).map (diskTargetField K q) = (diskK K 0 (w.diskConstant K q) (w.circular K q)).map Prod.snd :=
      hl.2.trans hs.2.symm
    rw [← e1, ← Measure.map_congr hv.2]
    show Measure.map (F ∘ diskTargetField K q) _ = Measure.map (F ∘ Prod.snd) _
    rw [← AEMeasurable.map_map_of_aemeasurable hv.1.aemeasurable hl.1, e2, Measure.map_map hv.1 measurable_snd]
  exact ⟨hv.1.comp_aemeasurable hl.1, h2⟩

/-- The path starts at the angle of the word. -/
theorem start_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, Run (w.circular K q) (radialTarget K w q g) ∧ (radialTarget K w q g).W 0 = (w.circular K q).w := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hm, hl⟩ := law_rad h35 hK hw hq
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (N35_3.circular35 K w hK.1 hw q hq).1
  have h1 : ∀ᵐ r ∂radial K 0 (w.circular K q), Run (w.circular K q) r ∧ r.W 0 = (w.circular K q).w := by
    filter_upwards [ae_run hK hw hq, N35_2Fin.ae_good (μ := 0) hK0 hε hcl] with r h1 h2
    exact ⟨h1, congrArg CircleWord.w h2.2⟩
  rw [← hl] at h1
  exact ae_of_ae_map hm h1

/-- The time of the full fusion is measurable. -/
theorem meas_time (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    AEMeasurable (fun g => (radialTarget K w q g).firstFull (w.circular K q)) (w.field K) := by
  obtain ⟨hm, hl⟩ := law_rad h35 hK hw hq
  have h1 := (stop_full (ρ := radial K 0 (w.circular K q)) (a := w.circular K q) (by
    filter_upwards [ae_run hK hw hq] with r hr
    exact ⟨hr.cont, hr.fused.imp fun t ht => Or.inl ht⟩)).1
  rw [← hl] at h1
  exact h1.comp_aemeasurable hm

section Random

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} {T : Ω → ℝ≥0} {a : CircleWord}

/-- A random radial path with a random time. -/
structure Rd (P : Measure Ω) (R : Ω → Radial) (T : Ω → ℝ≥0) (a : CircleWord) : Prop where
  mR : AEMeasurable R P
  mT : AEMeasurable T P
  run : ∀ᵐ x ∂P, Run a (R x)

/-- The value of a continuous reading at the random time. -/
theorem Rd.eval (h : Rd P R T a) {f : Radial → Angle} (hf : Measurable f) (hc : ∀ᵐ x ∂P, Continuous (f (R x))) :
    AEMeasurable (fun x => f (R x) (T x)) P := by
  have h1 : AEMeasurable (fun x => decodeAngle (enc (f (R x))) (T x)) P :=
    measurable_decodeAngle_eval.comp_aemeasurable (((OneStrong.measurable_enc.comp hf).comp_aemeasurable h.mR).prodMk h.mT)
  refine h1.congr ?_
  filter_upwards [hc] with x hx
  rw [decodeAngle_enc hx]

theorem Rd.drv (h : Rd P R T a) : AEMeasurable (fun x => (R x).W (T x)) P :=
  h.eval (f := fun r => r.W) N20_1T.measurable_W (h.run.mono fun _ hx => hx.gen.cont)

theorem Rd.gap (h : Rd P R T a) (i : a.Idx) : AEMeasurable (fun x => (R x).gap a i (T x)) P := by
  refine h.eval (f := fun r => r.gap a i) (measurable_pi_iff.2 fun t => ?_) (h.run.mono fun _ hx => hx.cont i)
  have h1 : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp N20_1T.measurable_W
  have h2 : Measurable fun r : Radial => r.V i.val t := (measurable_pi_apply t).comp ((measurable_pi_apply i.val).comp N20_1Z.measurable_V)
  exact (h2.add_const _).sub h1

theorem Rd.side (h : Rd P R T a) : AEMeasurable (fun x => if (R x).fullFusion a (T x) then Side.right else Side.left) P := by
  have h1 : Measurable fun v : a.Idx → ℝ => if ∀ i, v i = 0 then Side.right else Side.left := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {v : a.Idx → ℝ | ∀ i, v i = 0} = ⋂ i, {v | v i = 0} := by ext v; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  refine (h1.comp_aemeasurable (aemeasurable_pi_iff.2 fun i => h.gap i)).congr (ae_of_all _ fun x => ?_)
  show (if ∀ i, (R x).gap a i (T x) = 0 then Side.right else Side.left) = if (R x).fullFusion a (T x) then Side.right else Side.left
  by_cases h2 : (R x).fullFusion a (T x)
  · rw [ite_eq_left h2, ite_eq_left (show ∀ i, (R x).gap a i (T x) = 0 from h2)]
  · rw [ite_eq_right h2, ite_eq_right (show ¬ ∀ i, (R x).gap a i (T x) = 0 from h2)]

/-- The chart at an interior point. -/
theorem Rd.kk (h : Rd P R T a) (hq : q ∈ H) {z : ℂ} (hz : z ∈ H) : AEMeasurable (fun x => KK q (R x).W (T x) (pt z)) P := by
  have hcis : Measurable fun x : ℝ => cis x := by unfold cis; fun_prop
  have h1 : AEMeasurable (fun x => cis ((R x).W (T x)) * hd Complex.I z) P := (hcis.comp_aemeasurable h.drv).mul_const _
  have h2 : AEMeasurable (fun x => diskInvRead (enc (R x).W, (T x, cis ((R x).W (T x)) * hd Complex.I z))) P :=
    measurable_diskInvRead.comp_aemeasurable
      (((OneStrong.measurable_enc.comp N20_1T.measurable_W).comp_aemeasurable h.mR).prodMk (h.mT.prodMk h1))
  have h3 := ((aemeasurable_const (b := q)).sub (h2.mul_const (star q))).div ((aemeasurable_const (b := (1:ℂ))).sub h2)
  refine (PathMeasurable.measurable_pt.comp_aemeasurable h3).congr ?_
  filter_upwards [h.run] with x hx
  have hc : Ck q (R x).W (T x) := ⟨hq, hx.gen.cont, hx.gen.gen0 _⟩
  rw [hc.K_pt hz]
  have e : diskInvRead (enc (R x).W, (T x, cis ((R x).W (T x)) * hd Complex.I z)) = radialInv (R x).W (T x) (Gg (R x).W (T x) z) := by
    unfold diskInvRead
    refine (ite_eq_left (show Gg (R x).W (T x) z ∈ D from G_mem hz)).trans ?_
    show radialInv (decodeAngle (enc (R x).W)) _ _ = _
    rw [decodeAngle_enc hx.gen.cont]; rfl
  show pt ((q - diskInvRead _ * star q) / (1 - diskInvRead _)) = _
  rw [e]; rfl

/-- **The image of the arc is a random curve.** -/
theorem Rd.arc (h : Rd P R T a) (hq : q ∈ H) : AEMeasurable (fun x => ((R x).arc (T x)).map (diskToHalf q)) P := by
  have hb : BorelSpace Sph := PathMeasurable.sph_borel
  have h1 : AEMeasurable (fun x => Curve.ofFun fun t => diskToHalf q (pt ((R x).tip ((T x : ℝ) * t).toNNReal))) P := by
    refine N28_2P3.aemeas_curve (E := fun (t : ℝ) (x : Ω) => diskToHalf q (pt ((R x).tip ((T x : ℝ) * t).toNNReal))) (fun u => ?_) ?_
    · have h2 : AEMeasurable (fun x => ((T x : ℝ) * u).toNNReal) P := (h.mT.coe_nnreal_real.mul_const _).real_toNNReal
      have h3 := N28_2P3.aemeas_tip h.mR h2 (by
        filter_upwards [h.run] with x hx
        exact ⟨hx.gen.cont, hx.whole.tip_cont.continuousOn, fun v _ => hx.gen.gen0 v⟩)
      exact (N59_2Fin.continuous_diskToHalf q hq).measurable.comp_aemeasurable (PathMeasurable.measurable_pt.comp_aemeasurable h3)
    · filter_upwards [h.run] with x hx
      exact (N49_3Fin.cut_cont hx.whole hq (T x)).comp_continuous continuous_subtype_val fun u => u.2
  refine h1.congr ?_
  filter_upwards [h.run] with x hx
  exact (N49_3Fin.cut_eq hx.whole hq (T x)).symm

end Random

end IGBlueprint.Lib.N51_1Fin.Tre
