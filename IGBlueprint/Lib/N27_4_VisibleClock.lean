import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_ChartPrefix
import IGBlueprint.Lib.N27_4_ChartCompare
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N2_5Stage

/-! The visible incoming curve on the clock of the held pocket, and a rational cut just after the
tip of the incoming curve (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The visible incoming curve runs forward on the clock of the pocket stage. -/
theorem visible_clock {k b : ℝ} {e : Side} {p : Pocket} {A B Q : Stage}
    (h : HeldPocket k b e p A B Q) {f : ℂ → ℂ} {sB : ℝ≥0} {c : ℝ → ℂ} {τc : ℝ → ℝ}
    (hb : VisibleRead f B sB c τc) (hout : ∀ z ∈ QuantumZipper.H, f z ∉ B.track sB) :
    ∃ q : ℝ → ℝ≥0, ContinuousOn q (Icc 0 1) ∧ StrictMonoOn q (Icc 0 1) ∧
      B.η sB = chartRead p.chart Q (q 0) ∧
      B.path.run (τc 1) = pt (chartRead p.chart Q (q 1)) ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, f (c u) = chartRead p.chart Q (q u) := by
  have hg := isReadChart_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
  set Φ : ℝ≥0 → ℂ := chartRead p.chart Q with hΦdef
  have hQinj : Function.Injective Q.η := fun s t hst =>
    h.simple.1 (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top) hst
  have hQbar : ∀ t : ℝ≥0, Q.η t ∈ QuantumZipper.Hbar := fun t =>
    h.gen.2.1 t (by rw [h.life]; exact le_top)
  have hΦinj : Function.Injective Φ := injective_chartRead hg h.gen h.life hQinj
  have hΦc : Continuous Φ := continuous_chartRead hg h.gen h.life
    (N2_5.continuous_eta_of_generated h.gen)
  have hΦpt : ∀ t, pt (Φ t) = p.chart (pt (Q.η t)) := pt_chartRead hg h.gen h.life
  have hΦtop : Tendsto Φ atTop (cocompact ℂ) := by
    have h1 : Tendsto (fun t => pt (Q.η t)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨h.gen.2.2.2 h.life,
        Eventually.of_forall fun t => N1_1.pt_mem_cl (hQbar t)⟩
    have h2 : Tendsto (fun t => p.chart (pt (Q.η t))) atTop (𝓝 pole) := by
      have h3 := (hg.cont pole N1_1.pole_mem_closure_half).tendsto.comp h1
      rwa [hg.top] at h3
    have h4 : Tendsto (fun t => ((Φ t : ℂ) : OnePoint ℂ)) atTop (𝓝 (OnePoint.infty)) :=
      h2.congr fun t => (hΦpt t).symm
    have h5 : comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty) = cocompact ℂ := by
      rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact]
    rw [← h5]
    exact tendsto_comap_iff.2 h4
  have hΦemb : Topology.IsClosedEmbedding Φ := by
    have h1 : IsProperMap Φ := isProperMap_iff_tendsto_cocompact.2
      ⟨hΦc, by rwa [cocompact_eq_atTop]⟩
    exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hΦc hΦinj h1.isClosedMap
  have hbr := branch_path_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
    h.incoming.2.2.2.2.2.1 h.incoming.2.2.2.2.1 h.follows
  have hfol : B.path.trace ⊆ p.chart '' closure half := hbr.1
  have hpath : B.path.map (InverseOn p.chart (closure half)) = Q.path := hbr.2.symm.trans h.branch
  have hBg : B.generated := h.incoming.1
  have hBl : B.life = ⊤ := h.incoming.2.2.2.1
  have hBs : InjOn B.path.run unitInterval := h.incoming.2.2.2.2.1
  have hbI : ∀ u ∈ Icc (0 : ℝ) 1, τc u ∈ Ioo (0 : ℝ) 1 := fun u hu => hb.clock_mem hu
  -- a time of `B` and a time of `Q` for each visible parameter
  have hex : ∀ u : ℝ, ∃ t : ℝ≥0, u ∈ Icc (0 : ℝ) 1 →
      pt (Φ t) = B.path.run (τc u) ∧ ∃ s, B.η s = Φ t := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, -, hz⟩ := h.incoming.2.2.2.2.2.2 (hbI u hu)
      have hmem : pt z ∈ B.path.trace := ⟨τc u, Ioo_subset_Icc_self (hbI u hu), hz.symm⟩
      obtain ⟨s, hs⟩ := exists_eta_eq_of_mem_trace hBg hBl hmem
      obtain ⟨t, ht, -⟩ := exists_chart_time hg hBg h.gen h.life hfol hpath s
      refine ⟨t, fun _ => ⟨?_, s, ht⟩⟩
      have h1 : Φ t = z := ht.symm.trans hs
      rw [h1]
      exact hz
    · exact ⟨0, fun h' => absurd h' hu⟩
  choose q hq using hex
  have hqc : ContinuousOn q (Icc 0 1) := by
    refine hΦemb.isEmbedding.continuousOn_iff.2 ?_
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
    have h1 : ContinuousOn (fun u => B.path.run (τc u)) (Icc 0 1) :=
      (N17_2Window.continuous_run B.path).comp_continuousOn hb.clock_cont
    exact h1.congr fun u hu => (hq u hu).1
  have hqinj : InjOn q (Icc 0 1) := by
    intro u hu v hv huv
    have h1 : B.path.run (τc u) = B.path.run (τc v) := by
      rw [← (hq u hu).1, ← (hq v hv).1, huv]
    exact hb.clock_mono.injOn hu hv
      (hBs (Ioo_subset_Icc_self (hbI u hu)) (Ioo_subset_Icc_self (hbI v hv)) h1)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hBL : 0 < Curve.clock (PathMeasurable.raw B) 1 :=
    StrongMarkov.clock_raw_pos (PathMeasurable.good_of_generated hBg) hBl hBg.1.1
  have hq0 : B.η sB = Φ (q 0) := by
    apply OnePoint.coe_injective
    change pt (B.η sB) = pt (Φ (q 0))
    rw [(hq 0 h0I).1, hb.start, N4_6ClockAlive.run_cl_eq hBg hBL]
  have hread : ∀ u ∈ Ioc (0 : ℝ) 1, f (c u) = Φ (q u) := by
    intro u hu
    apply OnePoint.coe_injective
    change pt (f (c u)) = pt (Φ (q u))
    rw [(hq u (Ioc_subset_Icc_self hu)).1, hb.read u hu]
  have h01 : q 0 < q 1 := by
    obtain ⟨s, hs⟩ := (hq 1 h1I).2
    have hc1 : f (c 1) = Φ (q 1) := hread 1 ⟨zero_lt_one, le_rfl⟩
    have hnot : B.η s ∉ B.track sB := by
      rw [hs, ← hc1]
      exact hout _ (hb.mem ⟨zero_lt_one, le_rfl⟩)
    obtain ⟨tv, htv, hBs', -⟩ :=
      exists_later_chart_time hg hBg h.gen h.life hQinj hfol hpath hq0 hnot
    have h2 : q 1 = tv := hΦinj (hs.symm.trans hBs')
    rw [h2]
    exact htv
  exact ⟨q, hqc, hqc.strictMonoOn_of_injOn_Icc zero_le_one h01.le hqinj, hq0, (hq 1 h1I).1.symm, hread⟩

/-- A rational cut just after the tip of the incoming curve: the pocket stage is in the open half
plane there, and the visible curve has not reached the set `K` yet. -/
theorem exists_good_cut {Q : Stage} (hgen : Q.generated) (hW : Continuous Q.W) (hW0 : Q.W 0 = 0)
    (hl : Q.life = ⊤) {Φ : ℝ≥0 → ℂ} {q : ℝ → ℝ≥0} (hqc : ContinuousOn q (Icc 0 1))
    (hqm : StrictMonoOn q (Icc 0 1)) {f : ℂ → ℂ} {c : ℝ → ℂ}
    (hread : ∀ u ∈ Ioc (0 : ℝ) 1, f (c u) = Φ (q u)) (hc : MapsTo c (Ioc 0 1) QuantumZipper.H)
    (hf : InjOn f QuantumZipper.H) {K : Set ℂ} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hK : ∀ u ∈ Icc (0 : ℝ) δ, c u ∉ K) :
    ∃ r : ℚ, 0 < r ∧ q 0 < (r : ℝ).toNNReal ∧ Q.η (r : ℝ).toNNReal ∈ QuantumZipper.H ∧
      ∀ t ∈ Ioc (q 0) (r : ℝ).toNNReal, ∀ z ∈ QuantumZipper.H, f z = Φ t → z ∉ K := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.le⟩
  have h01 : q 0 < q δ := hqm h0I hδI hδ.1
  obtain ⟨r₀, hr₀, him⟩ := N7_3Geometry.not_real_interval_of_generated hgen hW hW0 h01
    (by rw [hl]; exact ENNReal.coe_lt_top)
  have hηc : Continuous fun x : ℝ => (Q.η x.toNNReal).im :=
    Complex.continuous_im.comp ((N2_5.continuous_eta_of_generated hgen).comp continuous_real_toNNReal)
  have hO : IsOpen {x : ℝ | (q 0 : ℝ) < x ∧ x < q δ ∧ 0 < (Q.η x.toNNReal).im} :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hηc))
  obtain ⟨r, hr0, hrδ, hrH⟩ := Rat.denseRange_cast.exists_mem_open hO
    ⟨(r₀ : ℝ), NNReal.coe_lt_coe.2 hr₀.1, NNReal.coe_lt_coe.2 hr₀.2, by
      rw [Real.toNNReal_coe]
      exact him⟩
  have hrpos : (0 : ℝ) < r := (q 0).2.trans_lt hr0
  have hr0' : q 0 < (r : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr0
  have hrδ' : (r : ℝ).toNNReal < q δ := (Real.toNNReal_lt_iff_lt_coe hrpos.le).2 hrδ
  refine ⟨r, by exact_mod_cast hrpos, hr0', hrH, fun t ht z hz he => ?_⟩
  have hcδ : ContinuousOn q (Icc 0 δ) := hqc.mono (Icc_subset_Icc_right hδ.2.le)
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc hδ.1.le hcδ ⟨ht.1.le, (ht.2.trans_lt hrδ').le⟩
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 fun h => ?_
    rw [← h] at hut
    exact ht.1.ne hut
  have hu1 : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu.2.trans hδ.2.le⟩
  have hzu : z = c u := hf hz (hc hu1) (he.trans ((congrArg Φ hut).symm.trans (hread u hu1).symm))
  rw [hzu]
  exact hK u hu

end IGBlueprint.Lib.N27_4
