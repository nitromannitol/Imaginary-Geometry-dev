import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1ForLoc
import IGBlueprint.Lib.N79_1ForGen
import IGBlueprint.Lib.N79_1FobTop
import IGBlueprint.Lib.N79_1FstSta
import IGBlueprint.Lib.N79_1RecChart
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N31_1FinN6
import IGBlueprint.Lib.N24_5J

/-!
# Node 79.1, `DiskStep`: the chart of the stub is read from the survey

The chart of the stub, its summand and the constant of the sheet are measurable functions of the record of the stub, so they are known in `Gw` (`exists_read`).
The driver at the end of the stub is read from its phases (`exists_driver`). The sheet of the first line is a measurable field (`sheet_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

/-- A family which is measurable at every point is measurable at a measurable point, where it is continuous. -/
theorem joint_eval {X : Type} [MeasurableSpace X] {F : X → ℂ → ℂ} (hF : ∀ w, Measurable fun z => F z w) :
    ∃ F' : X × ℂ → ℂ, Measurable F' ∧ ∀ z w, ContinuousAt (F z) w → F' (z, w) = F z w := by
  refine ⟨_, N79_1RecChart.measurable_gridLim (fun n k z => F z (N79_1RecChart.gridPt n k)) fun n k => hF _, fun z w h => ?_⟩
  exact (h.tendsto.comp (N79_1RecChart.tendsto_gridPt w)).limUnder_eq

theorem joint_eval' {X : Type} [MeasurableSpace X] {F : X → ℂ → ℝ} (hF : ∀ w, Measurable fun z => F z w) :
    ∃ F' : X × ℂ → ℝ, Measurable F' ∧ ∀ z w, ContinuousAt (F z) w → F' (z, w) = F z w := by
  obtain ⟨F', h1, h2⟩ := joint_eval (F := fun z w => (F z w : ℂ)) fun w => Complex.measurable_ofReal.comp (hF w)
  exact ⟨fun y => (F' y).re, Complex.measurable_re.comp h1, fun z w h => by
    show (F' (z, w)).re = _
    rw [h2 z w (Complex.continuous_ofReal.continuousAt.comp h), Complex.ofReal_re]⟩

variable {p : PairParameters}

theorem ae_canon (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, (one p k).canonical :=
  N79_1For.ae_one hp (Q := fun x => x.1.canonical) (N24_5.Closed.isEntrance (ps_good hp)).2.2.1

theorem rec_meas' (hp : p.good) : Measurable fun k : Smp p => (one p k).record (ps p).ρ 1 :=
  (N21_3Fin.measurable_record_const _ _).comp (one_version hp).1

/-- The record of the stub is known in the survey. -/
theorem rec_meas (hp : p.good) (v : ℝ) (Y : Smp p → Radial) (t : ℝ≥0) : Measurable[Gw p v Y t] fun k : Smp p => (one p k).record (ps p).ρ 1 := fun B hB =>
  N22_1Fin.mem_readSigma.2 ⟨rec_meas' hp hB, B ×ˢ univ, hB.prod MeasurableSet.univ, ae_of_all _ fun k => by simp⟩

/-- **The driver at the end of the stub is read from its phases.** -/
theorem exists_driver (hp : p.good) : ∃ g : ExteriorRecord → ℝ, Measurable g ∧ ∀ᵐ k ∂wpField (ps p).r, (one p k).U 1 = g ((one p k).record (ps p).ρ 1) := by
  have hP := N79_1Fst.prob_wp hp
  let f : ExteriorRecord → ℚ → ℂ := fun z q => (z.2.1 (q : ℝ)).1
  have hf : Measurable f := Measurable.of_eval fun q => measurable_fst.comp ((measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp measurable_snd))
  have hU : Measurable fun k : Smp p => (one p k).U 1 := ((measurable_pi_apply 1).comp N20_0.measurable_planeU).comp (one_version hp).1
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (std_wp hp) (F := fun k => f ((one p k).record (ps p).ρ 1)) (hf.comp (rec_meas' hp)).aemeasurable
    (G := fun k => (one p k).U 1) hU.aemeasurable (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) (E := {k | (one p k).canonical}) (ae_canon hp)
    fun k hk k' hk' he => by
      have c : ∀ e : PlaneRay, e.canonical → Continuous fun s : ℝ => e.U (min s 1) := fun e h =>
        (h.2 1).1.2.1.comp_continuous (continuous_id.min continuous_const) fun s => mem_Iic.2 (min_le_right _ _)
      have e1 : (fun s : ℝ => cis ((one p k).U (min s 1))) = fun s : ℝ => cis ((one p k').U (min s 1)) :=
        Rat.isDenseEmbedding_coe_real.dense.equalizer (N27_1Fin.cis_cont.comp (c _ hk)) (N27_1Fin.cis_cont.comp (c _ hk')) (funext fun q => congrFun he q)
      have e2 := N24_5.eq_of_cis_comp (c _ hk) (c _ hk') (congrFun e1) (by
        have h1 := congrFun e1 0
        simp only [min_eq_left (zero_le_one' ℝ)] at h1 ⊢
        rw [show (one p k).U 0 = fracTurn ((one p k).U 0) from hk.1, show (one p k').U 0 = fracTurn ((one p k').U 0) from hk'.1]
        unfold fracTurn; rw [h1])
      have h3 := congrFun e2 1
      simpa using h3
  exact ⟨g ∘ f, hg.comp hf, h⟩

/-- The chart with the unknown lift of the driver. -/
def smd (p : PairParameters) (v : ℝ) (k : Smp p) (u : ℂ) : ℝ :=
  p.d - (one p k).chartTerm (ps p) 1 (chart p v k u) + (rot p v k / (2 * π) - N79_1For.whole p k 0) * (ps p).r

/-- **The chart and its summand are read from the survey.** -/
theorem exists_read (hp : p.good) (v : ℝ) (Y : Smp p → Radial) (t : ℝ≥0) : ∃ (γ : Smp p → ℂ → ℂ) (β : Smp p → ℂ → ℝ),
    (∀ w, Measurable[Gw p v Y t] fun k => γ k w) ∧ (∀ w, Measurable[Gw p v Y t] fun k => β k w) ∧
    ∀ᵐ k ∂wpField (ps p).r, EqOn (γ k) (chart p v k) (D \ {0}) ∧ EqOn (β k) (smd p v k) (D \ {0}) := by
  obtain ⟨g, hg, hgU⟩ := exists_driver hp
  obtain ⟨F, F₁, hF, hF₁, hc, hFe⟩ := N29_2.exists_measurable_exteriorCorrection_from_trace (ps p) 1
  let η : ExteriorRecord → ℝ → ℂ := fun z s => (z.2.1 s).2.2
  have hη : Measurable η := Measurable.of_eval fun s => measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
  obtain ⟨Φ, hΦ, hΦe⟩ := joint_eval (F := fun z w => F (η z) w) fun w => (measurable_pi_apply w).comp (hF.comp hη)
  obtain ⟨Ψ, hΨ, hΨe⟩ := joint_eval' (F := fun z w => F₁ (η z) w) fun w => (measurable_pi_apply w).comp (hF₁.comp hη)
  let α : ExteriorRecord → ℝ := fun z => RMk.headV z.2.2 - v
  have hα : Measurable α := (RMk.measurable_headV.comp measurable_snd.snd).sub_const _
  have hαc : ∀ w : ℂ, Measurable fun z => (z, cis (α z) * w) := fun w => measurable_id.prodMk ((N24_2Fin.measurable_cis'.comp hα).mul_const w)
  have hr := rec_meas hp v Y t
  let b : ℂ → ExteriorRecord → ℝ := fun w z => p.d + Ψ (z, cis (α z) * w) + (α z / (2 * π) - (((0 : ℤ) : ℝ) + (g z - fracTurn (g z)) / (2 * π))) * (ps p).r
  have hb : ∀ w, Measurable (b w) := fun w =>
    (measurable_const.add (hΨ.comp (hαc w))).add (((hα.div_const _).sub (measurable_const.add ((hg.sub (N21_2Fin.measurable_fracTurn.comp hg)).div_const _))).mul_const _)
  refine ⟨fun k w => Φ ((one p k).record (ps p).ρ 1, cis (α ((one p k).record (ps p).ρ 1)) * w), fun k w => b w ((one p k).record (ps p).ρ 1),
    fun w => (hΦ.comp (hαc w)).comp hr, fun w => (hb w).comp hr, ?_⟩
  filter_upwards [ae_canon hp, hgU] with k h1 h2
  have hgen : (one p k).generated := fun T => (h1.2 T).1
  have hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1) := (N24_5Ray.atTip_of_generated hgen 1).1
  have hrot : α ((one p k).record (ps p).ρ 1) = rot p v k := rfl
  have hηe : ∀ s ∈ Iic (1 : ℝ), η ((one p k).record (ps p).ρ 1) s = (one p k).η s := fun s hs => by
    show (one p k).η (min s 1) = _
    rw [min_eq_left hs]
  obtain ⟨e1, e2⟩ := hc _ _ hηe
  obtain ⟨e3, e4⟩ := hFe _ hgen
  have hpu : points punctured = D \ {0} := N79_1For.points_punct
  rw [hpu] at e3 e4
  -- the two families are continuous in the punctured disc
  have c1 : ContinuousOn (localCoord ((one p k).inv 1)) (D \ {0}) := (N21_3.isConformalBijection_chart hf).1.continuousOn
  have c2 : ContinuousOn (fun w => -(one p k).chartTerm (ps p) 1 (localCoord ((one p k).inv 1) w)) (D \ {0}) := by
    have h3 := (N79_1For.term_cont (v := v) hf).comp (f := fun w => cis (-rot p v k) * w) (s := D \ {0}) (by fun_prop) fun u hu => N79_1For.turn_mem _ hu
    refine (h3.congr fun u hu => ?_).neg
    show _ = (one p k).chartTerm (ps p) 1 (localCoord ((one p k).inv 1) (cis (rot p v k) * (cis (-rot p v k) * u)))
    rw [← mul_assoc, ← N42_1Fin.cis_add, add_neg_cancel, show cis 0 = 1 by unfold cis; simp, one_mul]
  have key : ∀ w ∈ D \ {0}, Φ ((one p k).record (ps p).ρ 1, w) = localCoord ((one p k).inv 1) w ∧
      Ψ ((one p k).record (ps p).ρ 1, w) = -(one p k).chartTerm (ps p) 1 (localCoord ((one p k).inv 1) w) := fun w hw => by
    have hn : D \ {0} ∈ 𝓝 w := N79_1For.open_D.mem_nhds hw
    have a1 : ContinuousAt (F (η ((one p k).record (ps p).ρ 1))) w := by
      rw [e1]; exact (c1.continuousAt hn).congr (by filter_upwards [hn] with x hx using (e3 hx).symm)
    have a2 : ContinuousAt (F₁ (η ((one p k).record (ps p).ρ 1))) w := by
      rw [e2]; exact (c2.continuousAt hn).congr (by filter_upwards [hn] with x hx using (e4 hx).symm)
    rw [hΦe _ _ a1, hΨe _ _ a2, e1, e2]
    exact ⟨e3 hw, e4 hw⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · show Φ (_, cis (α _) * w) = _
    rw [hrot, (key _ (N79_1For.turn_mem _ hw)).1]; rfl
  · show p.d + Ψ (_, cis (α _) * w) + (α _ / (2 * π) - (((0 : ℤ) : ℝ) + (g _ - fracTurn (g _)) / (2 * π))) * (ps p).r = _
    rw [hrot, (key _ (N79_1For.turn_mem _ hw)).2, ← h2]
    unfold smd N79_1For.whole chart; ring

/-- **The sheet of the first line is a measurable field**, and its lift is aligned. -/
theorem sheet_meas (hp : p.good) : AEMeasurable (sheet p) (wpField (ps p).r) ∧ ∀ᵐ k ∂wpField (ps p).r, ((one p k).addIndex (lift p k)).aligned (ps p) k.rep := by
  have hs := ps_good hp
  have hr := N21_2.seed_r_pos hs
  have hg : ∀ᵐ k ∂wpField (ps p).r, (one p k).generated := (ae_canon hp).mono fun k h T => (h.2 T).1
  have ha := (N40_2Rep.ae_version_aligned hs (show (ps p).q < 4 from hp.1.2)).mono fun _ h => h.2
  obtain ⟨J, hJ, hJa, hJm, -⟩ := N31_1Fin.exists_index hs (one_version hp).1 (N21_2.measurable_rep hr) hg ha
  obtain ⟨J₀, -, hj⟩ := N29_2.exists_measurable_alignedIndex_on_generated hs
  have hl : ∀ᵐ k ∂wpField (ps p).r, ((one p k).addIndex (lift p k)).aligned (ps p) k.rep := ha.mono fun k h =>
    Classical.epsilon_spec (p := fun i : ℤ => ((one p k).addIndex i).aligned (ps p) k.rep) h
  refine ⟨⟨_, hJm, ?_⟩, hl⟩
  filter_upwards [hl, hJa, hg] with k h1 h2 h3
  have e : lift p k = J k := (hj (⟨one p k, h3⟩, k.rep) _ h1).symm.trans (hj (⟨one p k, h3⟩, k.rep) _ h2)
  show shift k.rep (-(lift p k : ℝ) * (ps p).r) = _
  rw [e]

end IGBlueprint.Lib.N79_1Fsd
