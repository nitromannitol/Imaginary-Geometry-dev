import IGBlueprint.Lib.N72_0FinVse
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N20_1P
import IGBlueprint.Lib.N28_2P3Opn

/-!
# Node 72.0: one mark

`one_germ`: from the survey of 34.2 and its two conclusions: in each open interval of angles there is a word with one mark for which the banks of the path
are, near the target, almost surely the two lines of minus the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Vis

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N34_5Fin (Rcp)

/-- The driving function at the rational times, and the field. -/
def cd (x : Radial × DiskField) : (ℚ → ℝ) × DiskField := (fun q : ℚ => x.1.W (q : ℝ).toNNReal, x.2)

theorem meas_cd : Measurable cd :=
  (measurable_pi_iff.2 fun _ => (LbFin.measurable_W_apply _).comp measurable_fst).prodMk measurable_snd

theorem W_of_cd {r r' : Radial} (h : Continuous r.W) (h' : Continuous r'.W) (e : ∀ q : ℚ, r.W (q : ℝ).toNNReal = r'.W (q : ℝ).toNNReal) : r.W = r'.W := by
  have h1 : (fun t : ℝ => r.W t.toNNReal) = fun t : ℝ => r'.W t.toNNReal :=
    Rat.denseRange_cast.equalizer (h.comp continuous_real_toNNReal) (h'.comp continuous_real_toNNReal) (funext e)
  funext t
  have := congrFun h1 t
  simpa using this

/-- The statement about the banks depends on the driving function only. -/
theorem germ_same {V O : Window} {c : Side → Fld O → RayPath} {r r' : Radial} {φ : DiskField} (hl : r.life = r'.life) (hW : r.W = r'.W)
    (h : Germ V O c r φ) : Germ V O c r' φ := by
  obtain ⟨W, v, l⟩ := r
  obtain ⟨W', v', l'⟩ := r'
  obtain rfl : W = W' := hW
  obtain rfl : l = l' := hl
  exact h

theorem one_total (w v ρ : ℝ) : (CircleWord.reciprocal w v ρ).total = ρ := Fin.sum_univ_one _

theorem whole_of {r : Radial} (hl : r.life = ⊤) (hA : AllGen r.W) (h : r.W ∈ N20_1P.EvAll) : Whole r := by
  have hv : r.valid := ⟨hA.tip0.continuousOn, fun t _ => hA.gen0 t⟩
  exact ⟨hl, hv, N20_1P.tendsto_of_mem_EvAll hA.cont hv hl h, hA.cont⟩

section
variable {Y : Type} [MeasurableSpace Y] {K : ℝ} {p : Seed} {d : InwardSurvey (p.exteriorSeed K) (WPField p.r) Y} {L : WPField p.r → InwardLift}
  {V O : Window} {c : Side → Fld O → RayPath}

theorem word_ok (S : Sv K p d L) (j : ℕ) : ∀ᵐ x ∂d.law (wpField p.r) j, (d.e x).w (d.s j x) - (d.e x).v (d.s j x) ∈ Icc 0 fullTurn ∧ (d.Z j x).2.2.legal := by
  have hp := S.sec
  have hac : d.law (wpField p.r) j ≪ wpField p.r := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [hac.ae_le S.val.2.1] with x hx
  have h1 := (hx.1.2.1.2.2 (d.s j x) (mem_univ _)).1
  refine ⟨h1, N28_2P3.one_legal (N46_3Fin.ext_good hp).2 ?_⟩
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **At a visit the later path is whole.** -/
theorem visit_whole (S : Sv K p d L) (hr : d.restarts (wpField p.r)) (j : ℕ) : ∀ᵐ x ∂d.law (wpField p.r) j, Whole (d.tail j x) := by
  have hp := S.sec
  have hK : 0 < K := by linarith [hp.1]
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_2.seed_r_pos hp.2.2.1)).1
  have hfin : IsFiniteMeasure (d.law (wpField p.r) j) := by unfold InwardSurvey.law; infer_instance
  have hac : d.law (wpField p.r) j ≪ wpField p.r := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hne : Nonempty (Radial × DiskField) := ⟨(⟨0, 0, 0⟩, 0)⟩
  have h1 := N40_2Rep.ae_given (hr j) (S := {z | z.2.1.W ∈ N20_1P.EvAll})
    (((measurable_pi_iff.2 fun t => LbFin.measurable_W_apply t).comp (measurable_fst.comp measurable_snd)) N20_1P.measurableSet_EvAll) (by
      filter_upwards [word_ok S j] with x hx
      have hc : -2 < ((d.Z j x).2.2).total := by
        rw [show ((d.Z j x).2.2).total = _ from one_total _ _ _]; exact (N46_3Fin.ext_good hp).2
      have h2 := N35_4FinRad.ae_fine (μ := p.b / Real.sqrt K) hK hx.2 hc
      rw [← ((N35_2Fin.diskK_spec K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) hK).2 _ hx.2.1).1.1] at h2
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with y hy
      exact N20_1P.mem_EvAll hy.cont hy.valid hy.life hy.lim)
  filter_upwards [h1, hac.ae_le S.drv] with x x1 x2
  refine whole_of rfl ?_ x1
  have hW : (d.tail j x).W = fun t => N45_1Fin.drv (d.e x).w (d.s j x) t + fullTurn * (d.turn j x) := by
    funext t; show (d.e x).w _ + (d.turn j x : ℝ) * fullTurn = _; rw [mul_comm fullTurn]; rfl
  rw [hW]
  exact allGen_turn ((N45_1Fin.drives_pre x2.1.drv).allGen _) _

/-- **The words at the visits.** -/
theorem words_germ (S : Sv K p d L) (hr : d.restarts (wpField p.r)) (j : ℕ) (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ))) :
    ∀ᵐ x ∂d.law (wpField p.r) j, ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (d.Z j x).2.2, Germ V O c y.1 (-y.2) := by
  have hp := S.sec
  have hK : 0 < K := by linarith [hp.1]
  have hr0 := N21_2.seed_r_pos hp.2.2.1
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr0).1
  have hS := std_mod hr0
  have hfin : IsFiniteMeasure (d.law (wpField p.r) j) := by unfold InwardSurvey.law; infer_instance
  have hsO : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  let T : Set ((ℚ → ℝ) × DiskField) := {z | ∀ r : Radial, r.life = ⊤ → Continuous r.W → (∀ q : ℚ, r.W (q:ℝ).toNNReal = z.1 q) → Germ V O c r (-z.2)}
  have hw := visit_whole S hr j
  have h1 : ∀ᵐ x ∂d.law (wpField p.r) j, cd (d.tail j x, d.chart j x) ∈ T := by
    filter_upwards [visit_germ S j hO hV hc hl hw, hw] with x x1 x2 r a1 a2 a3
    exact germ_same (r := d.tail j x) (x2.life.trans a1.symm) (W_of_cd x2.cont a2 fun q => (a3 q).symm) x1
  have hm : AEMeasurable (fun x => cd (d.tail j x, d.chart j x)) (d.law (wpField p.r) j) := meas_cd.comp_aemeasurable (hr j).2.1
  have h2 : ∀ᵐ z ∂(d.law (wpField p.r) j).map (fun x => cd (d.tail j x, d.chart j x)), z ∈ T := by
    rw [Measure.map_congr hm.ae_eq_mk]
    refine AeFactor.ae_map_of_ae (p := fun z => z ∈ T) hm.measurable_mk ?_
    filter_upwards [h1, hm.ae_eq_mk] with x x1 x2 using x2 ▸ x1
  have h3 : (d.law (wpField p.r) j).map (fun x => cd (d.tail j x, d.chart j x)) (toMeasurable ((d.law (wpField p.r) j).map (fun x => cd (d.tail j x, d.chart j x))) Tᶜ) = 0 := by
    rw [measure_toMeasurable]; exact h2
  set N := toMeasurable ((d.law (wpField p.r) j).map (fun x => cd (d.tail j x, d.chart j x))) Tᶜ with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h4 := (hr j).2.2.2.2 univ (cd ⁻¹' N) MeasurableSet.univ (meas_cd hNm)
  rw [Measure.map_apply_of_aemeasurable hm hNm] at h3
  have h5 : ∫⁻ x in d.Z j ⁻¹' univ, diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (d.Z j x).2.2 (cd ⁻¹' N) ∂d.law (wpField p.r) j = 0 := by
    rw [← h3]; refine h4.symm.trans (congrArg _ ?_); ext x; simp [mem_preimage]
  rw [preimage_univ, Measure.restrict_univ] at h5
  obtain ⟨hκm, -⟩ := (hr j).2.2
  have h6 : AEMeasurable (fun x => diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (d.Z j x).2.2 (cd ⁻¹' N)) (d.law (wpField p.r) j) :=
    (Measure.measurable_coe (meas_cd hNm)).comp_aemeasurable (hκm.comp_aemeasurable (hr j).1)
  filter_upwards [(lintegral_eq_zero_iff' h6).1 h5, word_ok S j] with x x1 x2
  have hc' : -2 < ((d.Z j x).2.2).total := by
    rw [show ((d.Z j x).2.2).total = _ from one_total _ _ _]; exact (N46_3Fin.ext_good hp).2
  have h7 := N35_4FinRad.ae_fine (μ := p.b / Real.sqrt K) hK x2.2 hc'
  rw [← ((N35_2Fin.diskK_spec K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) hK).2 _ x2.2.1).1.1] at h7
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 x1, ae_of_ae_map measurable_fst.aemeasurable h7] with y y1 y2
  by_contra hn
  exact y1 (subset_toMeasurable _ _ fun h => hn (h y.1 y2.life y2.cont fun _ => rfl))

/-- **One mark.** -/
theorem one_germ (S : Sv K p d L) (hr : d.restarts (wpField p.r)) {X : WPField p.r → PlaneRay}
    (hX : HasLawOn (wpField p.r) (fun x => (X x, invertedField (p.exteriorSeed K) (d.h x))) (entrance (p.exteriorSeed K)))
    (hXi : ∀ᵐ x ∂wpField p.r, (d.e x).inverts (X x)) (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O)
    (hV : closure (points V) ⊆ Metric.ball 0 1) (hc : ∀ s, Reads p (s.θ+π) V O (c s)) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ fullTurn) :
    ∃ w v : ℝ, w - v ∈ Ioo α β ∧
      ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal w v (p.exteriorSeed K).ρ), Germ V O c y.1 (-y.2) := by
  have hp := S.sec
  have hq := N46_3Fin.ext_good hp
  have hP : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_2.seed_r_pos hp.2.2.1)).1
  have hXm : AEMeasurable X (wpField p.r) := measurable_fst.comp_aemeasurable hX.1
  have e1 : (wpField p.r).map X = (p.exteriorSeed K).rayLaw := by
    rw [← N22_1Fin.entrance_fst hq, ← hX.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX.1]; rfl
  have mX0 : Measurable fun a : PlaneRay => a.X 0 := by
    have := N73_1Fin.measurable_st 0
    exact measurable_snd.comp this
  have e2 : (wpField p.r).map (fun x => (X x).X 0) = gapLaw (p.exteriorSeed K).q (p.exteriorSeed K).ρ (p.exteriorSeed K).μ := by
    rw [← N56_1Fin.gap_law hq.1 hq.2]
    show _ = (p.exteriorSeed K).rayLaw.map _
    rw [← e1, AEMeasurable.map_map_of_aemeasurable mX0.aemeasurable hXm]; rfl
  have hpos : wpField p.r {x | (X x).X 0 ∈ Ioo α β} ≠ 0 := fun h0 => by
    have h1 : gapLaw (p.exteriorSeed K).q (p.exteriorSeed K).ρ (p.exteriorSeed K).μ (Ioo α β) = 0 := by
      have h3 : AEMeasurable (fun x => (X x).X 0) (wpField p.r) := mX0.comp_aemeasurable hXm
      rw [← e2, Measure.map_apply_of_aemeasurable h3 measurableSet_Ioo]; exact h0
    have h2 := N38_6Fin.restrict_ac_gapLaw (p.exteriorSeed K).μ hq.1 hq.2 h1
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo α β ⊆ Ioo 0 (2 * π) from Ioo_subset_Ioo hα hβ), Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    linarith
  have hall : ∀ᵐ x ∂wpField p.r, ∀ j, x ∈ d.active j →
      ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (d.Z j x).2.2, Germ V O c y.1 (-y.2) :=
    ae_all_iff.2 fun j => (ae_restrict_iff'₀ (S.val.2.2 j).1).1 (words_germ S hr j hO hV hc hl)
  have hf : ∃ᵐ x ∂wpField p.r, (X x).X 0 ∈ Ioo α β := frequently_ae_iff.2 hpos
  obtain ⟨x, x0, x1, x2, x3⟩ := (hf.and_eventually (hall.and (hXi.and S.val.2.1))).exists
  obtain ⟨⟨a1, a2, -⟩, a3⟩ := x3
  have hcg : Continuous fun s => (d.e x).w s - (d.e x).v s :=
    (continuousOn_univ.1 a2.1).sub (continuousOn_univ.1 a2.2.1)
  obtain ⟨-, ⟨i, hi⟩, -⟩ := x2
  rw [(hi 0).2] at x0
  obtain ⟨b1, b2, -, -, b5, b6, b7, -⟩ := a1
  have hG : IsOpen {s | (d.e x).w s - (d.e x).v s ∈ Ioo α β} := isOpen_Ioo.preimage hcg
  obtain ⟨t₀, ht₀, e₀⟩ : (0:ℝ) ∈ (d.e x).A '' (d.e x).I := by rw [b7]; exact mem_univ _
  have hN : ∀ᶠ t in 𝓝 t₀, t ∈ (d.e x).I ∧ (d.e x).w ((d.e x).A t) - (d.e x).v ((d.e x).A t) ∈ Ioo α β := by
    refine (b1.eventually_mem ht₀).and ?_
    exact (b5.continuousAt (b1.mem_nhds ht₀)).eventually (hG.mem_nhds (by rw [e₀]; exact x0))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hN
  have hm : ∀ t, |t - t₀| < ε → t ∈ (d.e x).I ∧ (d.e x).w ((d.e x).A t) - (d.e x).v ((d.e x).A t) ∈ Ioo α β := fun t ht => hb (by rwa [Real.dist_eq])
  obtain ⟨j, hj, h1, h2⟩ := a3 (t₀ - ε/2) (hm _ (by rw [abs_lt]; constructor <;> linarith)).1 (t₀ + ε/2) (hm _ (by rw [abs_lt]; constructor <;> linarith)).1 (by linarith)
  have h3 := (hm (d.time j x) (by rw [abs_lt]; constructor <;> linarith)).2
  refine ⟨(d.e x).w (d.s j x) + d.turn j x * fullTurn, (d.e x).v (d.s j x) + d.turn j x * fullTurn, ?_, x1 j hj⟩
  rw [add_sub_add_right_eq_sub]; exact h3

end

end IGBlueprint.Lib.N72_0Fin.Vis
