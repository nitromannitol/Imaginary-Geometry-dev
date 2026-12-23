import IGBlueprint.Lib.N8_3FarEnd
import IGBlueprint.Lib.N78_MvpCvg
import IGBlueprint.Lib.N78_Mae

/-!
# Node 78.1, `TipStep`: the end of the boundary line is not in the open half plane

`end_real`: if a stage of the coupling dies, a force point hits the driver, so the tip is real. `ae_end`: the last point of the boundary line is not in `half`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_2Up IGBlueprint.Lib.StageLaw

/-- **The tip is real when the stage dies.** -/
theorem end_real {k : ℝ} {v : Word} (hvo : v.ordered) {a : Stage} {b : ℝ≥0 → ℝ} (hg : a.generated) (hfrz : a.toDrive.frozen v)
    (hp : IsIntegratedSLEPath k v.xL v.xR v.ρL v.ρR a.W (a.toDrive.left v) (a.toDrive.right v) b a.life) (hne0 : a.life ≠ 0) (hfin : a.life < ⊤) :
    (a.η a.life.toNNReal).im = 0 := by
  have hW : Continuous a.W := hfrz.1
  have hW0 : a.W 0 = 0 := hp.1
  have hgc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  set T : ℝ≥0 := a.life.toNNReal with hTdef
  have hTe : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
  have hT0 : 0 < T := ENNReal.toNNReal_pos hne0 hfin.ne
  have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have hfp := hp.isSLEPathUpTo le_rfl
  have hVL_eq : ∀ i : Fin v.left.length, a.toDrive.left v i T = limg a.realDriver (v.xL i) T := fun i =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .left i).continuousOn (continuous_imgL hgc v i).continuousOn
      fun s hs => path_imgL hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) i
  have hVR_eq : ∀ j : Fin v.right.length, a.toDrive.right v j T = rightImg a.realDriver (v.xR j) T := fun j =>
    Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .right j).continuousOn (continuous_imgR hgc v j).continuousOn
      fun s hs => path_imgR hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) j
  have htend : Tendsto (fun s => (a.W s, fun i => a.toDrive.left v i s, fun j => a.toDrive.right v j s))
      (𝓝[<] T) (𝓝 (a.W T, fun i => a.toDrive.left v i T, fun j => a.toDrive.right v j T)) :=
    ((hW.prodMk ((continuous_pi fun i : Fin v.left.length => hfrz.2.1 .left i.val).prodMk
      (continuous_pi fun j : Fin v.right.length => hfrz.2.1 .right j.val))).tendsto T).mono_left nhdsWithin_le_nhds
  have hthr := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T hT0 hTe _ _ _ htend
  -- some force point is at the driver
  have pick : ∀ {n : ℕ} {f : Fin n → ℝ} {ρ : Fin n → ℝ} {x : ℝ}, (∑ i ∈ Finset.univ.filter (fun i => f i = x), ρ i) ≤ -2 → ∃ i, f i = x := by
    intro n f ρ x h
    by_contra! h1
    rw [Finset.filter_false_of_mem fun i _ => h1 i, Finset.sum_empty] at h
    norm_num at h
  rcases hthr with h | h
  · obtain ⟨i, hi⟩ := pick h
    have h1 := hVL_eq i
    rw [hi, limg] at h1
    have h2 : rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i) T = -a.W T := by
      change a.W T = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-v.xL i) T at h1
      linarith
    have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 (Continuous.neg hW)
      (by show -a.W 0 = 0; rw [hW0, neg_zero]) (neg_nonneg.2 (hvo.2.1 i)) hT0 hTe.le h2
    have h3 : ((N1_1.reflStage a).η T).im = (a.η T).im := by
      show (-(starRingEnd ℂ) (a.η T)).im = (a.η T).im; simp
    rw [← h3]; exact htip.1
  · obtain ⟨j, hj⟩ := pick h
    have h1 := hVR_eq j
    rw [hj] at h1
    exact (N2_4Swallow.tip_at_contact hg.1 hW hW0 (hvo.2.2.2 j) hT0 hTe.le h1.symm).1

/-- The last point of the path. -/
theorem end_off {a : Stage} (hg : a.generated) (h : a.life < ⊤ → (a.η a.life.toNNReal).im = 0) : a.path.run 1 ∉ half := by
  rw [N59_1Fin.path_one hg]
  unfold Stage.endPoint
  split_ifs with h1
  · rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  · intro h2
    exact (show 0 < (a.η a.life.toNNReal).im from N4_5.mem_H_of_pt h2).ne' (h (lt_top_iff_ne_top.2 h1))

/-- **The boundary line does not end in the open half plane.** -/
theorem ae_end {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) : ∀ᵐ h ∂w.field q, (graphPath q w h).run 1 ∉ half := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hS⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec (n2_3.1 q hq.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hS.1
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts w (X ω) := (N78_Kmv.ae_facts ⟨hq.1, hq.2.le⟩ hw hS hXm hfg).mono fun _ h => h.1
  obtain ⟨R, -, hRae⟩ := N2_2.announced_of_coupling hq.1 hw hS (N2_2.recordedDrive_of_coupling hS)
  have hω : ∀ᵐ ω ∂e.law, (X ω).path.run 1 ∉ half := by
    filter_upwards [hF, hS.2.1.1.2.2.2.2, hRae] with ω a b ⟨_, hl, _⟩
    exact end_off a.gen fun hf => end_real hw.1 a.gen a.frozen b (bot_le.trans_lt (hl 0).1).ne' hf
  have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hS.2.1.2.1
  have h1 := N37_3.aemeasurable_pathPair hq.1 hw.1
  have h1' := h1
  rw [← hlaw] at h1
  have e1 : e.law.map (fun ω => (X ω).path) = chordal q w := by
    rw [← N15_6.paired_fst hq.1 hw.1]
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1', ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp_aemeasurable h1) hXh.aemeasurable]
    rfl
  have h2 : AEMeasurable (fun ω => (X ω).path) e.law := (measurable_fst.comp_aemeasurable h1).comp_measurable hXh
  have hM : MeasurableSet {c : Curve | c.run 1 ∉ half} := (N1_1.measurable_run 1 N1_1.isOpen_half.measurableSet).compl
  have h3 : ∀ᵐ c ∂chordal q w, c.run 1 ∉ half := by rw [← e1]; exact (ae_map_iff h2 hM).2 hω
  rw [← N78_Mae.graph_law hq.1 hw.1] at h3
  exact ae_of_ae_map (N47_3Fin.graph_spec hq.1 hw.1).1.aemeasurable h3

end IGBlueprint.Lib.N78_Mvo
