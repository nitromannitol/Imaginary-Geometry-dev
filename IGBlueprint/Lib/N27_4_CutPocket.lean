import IGBlueprint.Lib.N27_4_CutSimple
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N17_2Window

/-! The facts about the held pocket at one cut of the incoming curve (Node 27.4, H3c). -/

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.N27_4HeldCut

/-- The zip chart of a stage maps the open half plane off the filled initial curve. -/
theorem zipChart_off_fillH {Q : Stage} (hg : Q.generated) (hW : Continuous Q.W) (hW0 : Q.W 0 = 0)
    (hl : Q.life = ⊤) {r : ℝ≥0} (hr : 0 < r) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    ∃ z ∈ IGBlueprint.H, z ∉ fillH (Q.track r) ∧ Q.zipChart r (pt w) = pt z := by
  have hU : Continuous Q.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have hlife : (r : ℝ≥0∞) < Q.life := by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨R, V, γ, hR, hV, hV0, hγ, hVE, -⟩ := N4_6Zip.exists_global_prefix hg hW hW0 hlife
  have hVU : EqOn V Q.toDrive.realDriver (Icc 0 (r : ℝ)) := fun s hs =>
    hVE ⟨hs.1, hs.2.trans hR.le⟩
  have hhull : QuantumZipper.fwdHull V r = fillH (Q.track r) := by
    rw [QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hV hU hr0 hVU]
    exact InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 hlife
  have hZ := N4_6Zip.zipChart_of_global hr hγ hV hV0 hR hVE
  have hwb : w ∈ QuantumZipper.Hbar := QuantumZipper.H_subset_Hbar hw
  have hm := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hV hV0 hr0 hw
  refine ⟨QuantumZipper.fwdMapInv V r w, hm.1, hhull ▸ hm.2, ?_⟩
  rw [hZ.2 (N1_1.pt_mem_cl hwb), N6_3Inv.uzChart_pt hV hV0 hr0 hw]

/-- A read chart takes finite values on the closed half plane. -/
theorem IsReadChart.pt_value {g : SphereMap} (hg : IsReadChart g) {w : ℂ}
    (hw : w ∈ QuantumZipper.Hbar) : pt (value (g (pt w))) = g (pt w) := by
  have hne : g (pt w) ≠ pole := by
    intro hcon
    exact OnePoint.coe_ne_infty w
      (hg.inj (N1_1.pt_mem_cl hw) N1_1.pole_mem_closure_half (hcon.trans hg.top.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
  rw [← hz]
  rfl

/-- **H3c.** The pocket facts at one cut of the incoming curve. -/
theorem cutPocket_facts {k b : ℝ} {e : Side} {p : Pocket} {A B Q Qc : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H)
    (hc : CutStage e.opp b Q r Qc)
    {f : ℂ → ℂ} {Bh : Set ℂ} {sA sB T T₁ : ℝ≥0} {a c : ℝ → ℂ} {τa τc : ℝ → ℝ}
    (hfd : DifferentiableOn ℂ f IGBlueprint.H)
    (hf : BijOn f IGBlueprint.H (IGBlueprint.H \ Bh))
    (hAB : A.track sA ⊆ Bh) (hBB : B.track sB ⊆ Bh)
    (ha : VisibleRead f A sA a τa) (hb : VisibleRead f B sB c τc)
    (hT : B.η sB = chartRead p.chart Q T)
    (hT₁ : B.path.run (τc 1) = pt (chartRead p.chart Q T₁))
    (hrT : r ∈ Ioo T T₁) :
    ∃ (X : ℝ → ℝ) (φ : ℝ → ℝ≥0) (s₁ t₀ : ℝ),
      PocketCut e.opp.sign Qc (cutMap p Q r (cutScale e.opp Q b r)) f a c X φ s₁ t₀ ∧
      t₀ ∈ Ioo (0 : ℝ) 1 ∧ f (c t₀) = chartRead p.chart Q r ∧
      ∀ u ∈ Ioc 0 t₀, ∃ t ∈ Ioc T r, f (c u) = chartRead p.chart Q t := by
  obtain ⟨hℓ, hPc, -, -, -, hPo, hPi, hPr, hPp, hPA, hPQ⟩ := cutMap_facts h hr hrH
  obtain ⟨hsimple, hhits, c₀, hc₀, hθ⟩ := cutStage_affine h hr hrH hc
  set σ : ℝ := e.opp.sign with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; cases e <;> simp [Side.opp, Side.sign]
  have hσ2 : σ * σ = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
  set ℓ : ℝ := cutScale e.opp Q b r with hℓdef
  set P : ℂ → ℂ := cutMap p Q r ℓ with hPdef
  have hg := isReadChart_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
  set Φ : ℝ≥0 → ℂ := chartRead p.chart Q with hΦdef
  have hQinj : Function.Injective Q.η := fun s t hst =>
    h.simple.1 (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, h.life]; exact ENNReal.coe_lt_top) hst
  have hQbar : ∀ t : ℝ≥0, Q.η t ∈ QuantumZipper.Hbar := fun t =>
    h.gen.2.1 t (by rw [h.life]; exact le_top)
  have hΦinj : Function.Injective Φ := injective_chartRead hg h.gen h.life hQinj
  have hΦc : Continuous Φ := continuous_chartRead hg h.gen h.life (N2_5.continuous_eta_of_generated h.gen)
  have hΦpt : ∀ t, pt (Φ t) = p.chart (pt (Q.η t)) := pt_chartRead hg h.gen h.life
  -- the clock of `Q` is a closed embedding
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
  -- the incoming curve read at the times of `Q`
  have hbr := branch_path_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
    h.incoming.2.2.2.2.2.1 h.incoming.2.2.2.2.1 h.follows
  have hfol : B.path.trace ⊆ p.chart '' closure half := hbr.1
  have hpath : B.path.map (InverseOn p.chart (closure half)) = Q.path :=
    hbr.2.symm.trans h.branch
  have hBg : B.generated := h.incoming.1
  have hBl : B.life = ⊤ := h.incoming.2.2.2.1
  have hBs : InjOn B.path.run unitInterval := h.incoming.2.2.2.2.1
  have hbI : ∀ u ∈ Icc (0 : ℝ) 1, τc u ∈ Ioo (0 : ℝ) 1 := fun u hu => hb.clock_mem hu
  have hex : ∀ u : ℝ, ∃ t : ℝ≥0, u ∈ Icc (0 : ℝ) 1 → pt (Φ t) = B.path.run (τc u) := by
    intro u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, -, hz⟩ := h.incoming.2.2.2.2.2.2 (hbI u hu)
      have hmem : pt z ∈ B.path.trace := ⟨τc u, Ioo_subset_Icc_self (hbI u hu), hz.symm⟩
      obtain ⟨s, hs⟩ := exists_eta_eq_of_mem_trace hBg hBl hmem
      obtain ⟨t, ht, -⟩ := exists_chart_time hg hBg h.gen h.life hfol hpath s
      refine ⟨t, fun _ => ?_⟩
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
    exact h1.congr fun u hu => hq u hu
  have hqinj : InjOn q (Icc 0 1) := by
    intro u hu v hv huv
    have h1 : B.path.run (τc u) = B.path.run (τc v) := by
      rw [← hq u hu, ← hq v hv, huv]
    exact hb.clock_mono.injOn hu hv
      (hBs (Ioo_subset_Icc_self (hbI u hu)) (Ioo_subset_Icc_self (hbI v hv)) h1)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hBL : 0 < Curve.clock (PathMeasurable.raw B) 1 :=
    StrongMarkov.clock_raw_pos (PathMeasurable.good_of_generated hBg) hBl hBg.1.1
  have hq0 : q 0 = T := by
    apply hΦinj
    apply OnePoint.coe_injective
    change pt (Φ (q 0)) = pt (Φ T)
    rw [hq 0 h0I, hb.start, N4_6ClockAlive.run_cl_eq hBg hBL, hT]
  have hq1 : q 1 = T₁ := by
    apply hΦinj
    apply OnePoint.coe_injective
    change pt (Φ (q 1)) = pt (Φ T₁)
    rw [hq 1 h1I, hT₁]
  have hqm : StrictMonoOn q (Icc 0 1) :=
    hqc.strictMonoOn_of_injOn_Icc zero_le_one
      (by rw [hq0, hq1]; exact (hrT.1.trans hrT.2).le) hqinj
  have hivt : ∀ t ∈ Ioo T T₁, ∃ u ∈ Ioo (0 : ℝ) 1, q u = t := fun t ht =>
    intermediate_value_Ioo zero_le_one hqc (by rw [hq0, hq1]; exact ht)
  obtain ⟨t₀, ht₀, hqt₀⟩ := hivt r hrT
  have hread : ∀ u ∈ Ioc (0 : ℝ) 1, f (c u) = Φ (q u) := by
    intro u hu
    apply OnePoint.coe_injective
    change pt (f (c u)) = pt (Φ (q u))
    rw [hq u (Ioc_subset_Icc_self hu), hb.read u hu]
  have hsub0 : Ioc 0 t₀ ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right ht₀.2.le
  have hle_r : ∀ u ∈ Ioc 0 t₀, q u ≤ r := fun u hu =>
    hqt₀ ▸ hqm.monotoneOn (Ioc_subset_Icc_self (hsub0 hu)) (Ioo_subset_Icc_self ht₀) hu.2
  have htrackB : B.track sB = Φ '' Icc 0 T :=
    track_eq_chart_image hg hBg h.gen h.life hQinj hfol hpath hT
  have hgt_T : ∀ u ∈ Ioc 0 t₀, T < q u := fun u hu => by
    rw [← hq0]
    exact hqm h0I (Ioc_subset_Icc_self (hsub0 hu)) hu.1
  -- the receiver read through the chart
  have hAg : A.generated := h.receiver.1
  have hAl : A.life = ⊤ := h.receiver.2.2.2.1
  have hAs : InjOn A.path.run unitInterval := h.receiver.2.2.2.2.1
  have hA1 : A.path.run 1 = pole := h.receiver.2.2.2.2.2.1.2.1
  have hAL : 0 < Curve.clock (PathMeasurable.raw A) 1 :=
    StrongMarkov.clock_raw_pos (PathMeasurable.good_of_generated hAg) hAl hAg.1.1
  have haI : ∀ u ∈ Icc (0 : ℝ) 1, τa u ∈ Ioo (0 : ℝ) 1 := fun u hu => ha.clock_mem hu
  have haread : ∀ u ∈ Ioo (0 : ℝ) 1, pt (f (a u)) = A.path.run (τa u) := fun u hu =>
    ha.read u (Ioo_subset_Ioc_self hu)
  set E : Icc (0 : ℝ) 1 → Sph := fun v => A.path.run v with hEdef
  have hEemb : Topology.IsClosedEmbedding E :=
    ((N17_2Window.continuous_run A.path).comp continuous_subtype_val).isClosedEmbedding
      fun v w hvw => Subtype.ext (hAs v.2 w.2 hvw)
  have hσre : ∀ y : ℝ, σ * (σ * y) = y := fun y => by rw [← mul_assoc, hσ2, one_mul]
  have hexβ : ∀ y : ℝ, ∃ v : Icc (0 : ℝ) 1, 1 < y → E v = pt (P ((σ * y : ℝ) : ℂ)) := by
    intro y
    by_cases hy : 1 < y
    · obtain ⟨s, hs⟩ := hPA (σ * y) (by rw [hσre]; exact hy)
      refine ⟨⟨StrongMarkov.cl A s, StrongMarkov.cl_mem A s⟩, fun _ => ?_⟩
      change A.path.run (StrongMarkov.cl A s) = _
      rw [N4_6ClockAlive.run_cl_eq hAg hAL, hs]
    · exact ⟨⟨0, h0I⟩, fun h' => absurd h' hy⟩
  choose β hβ using hexβ
  set βr : ℝ → ℝ := fun y => (β y : ℝ) with hβrdef
  have hβrun : ∀ y, 1 < y → A.path.run (βr y) = pt (P ((σ * y : ℝ) : ℂ)) := fun y hy => hβ y hy
  have hβlt : ∀ y, 1 < y → βr y < 1 := by
    intro y hy
    refine lt_of_le_of_ne (β y).2.2 fun he => ?_
    have h1 := hβrun y hy
    rw [he, hA1] at h1
    exact OnePoint.coe_ne_infty _ h1.symm
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ QuantumZipper.Hbar := fun x => by
    change (0 : ℝ) ≤ (x : ℂ).im
    simp
  have hβc : ContinuousOn βr (Ioi 1) := by
    have h1 : ContinuousOn β (Ioi 1) := by
      refine hEemb.isEmbedding.continuousOn_iff.2 ?_
      have h2 : ContinuousOn (fun y : ℝ => pt (P ((σ * y : ℝ) : ℂ))) (Ioi 1) := by
        refine OnePoint.continuous_coe.comp_continuousOn ?_
        exact hPc.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).continuousOn fun y _ => hreal _
      exact h2.congr fun y hy => hβ y hy
    exact continuous_subtype_val.comp_continuousOn h1
  have hβinj : InjOn βr (Ioi 1) := by
    intro y hy z hz hyz
    have h1 : P ((σ * y : ℝ) : ℂ) = P ((σ * z : ℝ) : ℂ) := by
      apply OnePoint.coe_injective
      change pt (P ((σ * y : ℝ) : ℂ)) = pt (P ((σ * z : ℝ) : ℂ))
      rw [← hβrun y hy, ← hβrun z hz, hyz]
    have hm : ∀ w : ℝ, 1 < w → ((σ * w : ℝ) : ℂ) ∈
        IGBlueprint.H ∪ Complex.ofReal '' {x | 1 < σ * x} := fun w hw =>
      Or.inr ⟨σ * w, by rw [mem_setOf_eq, hσre]; exact hw, rfl⟩
    have h2 := Complex.ofReal_injective (hPi (hm y hy) (hm z hz) h1)
    have h3 := congrArg (fun t => σ * t) h2
    simpa only [hσre] using h3
  have hβtop : Tendsto βr atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ => ((σ * y : ℝ) : ℂ)) atTop
        (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun y => hreal _)⟩
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h2 : (fun y : ℝ => ‖((σ * y : ℝ) : ℂ)‖) = fun y => |y| := by
        funext y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        rcases hσ with h' | h' <;> rw [h'] <;> simp
      rw [h2]
      exact tendsto_abs_atTop_atTop
    have h3 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact tendsto_iff_comap.2 OnePoint.comap_coe_nhds_infty.ge
    have h4 : Tendsto (fun y : ℝ => pt (P ((σ * y : ℝ) : ℂ))) atTop (𝓝 pole) :=
      h3.comp (hPp.comp h1)
    have h5 : Tendsto β atTop (𝓝 ⟨1, h1I⟩) := by
      refine hEemb.isEmbedding.tendsto_nhds_iff.2 ?_
      have h6 : E ⟨1, h1I⟩ = pole := hA1
      rw [h6]
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact (hβ y hy).symm
    exact (continuous_subtype_val.tendsto _).comp h5
  have hβm : StrictMonoOn βr (Ioi 1) := by
    intro y hy z hz hyz
    have h1 : ∀ᶠ M in atTop, max (βr y) (βr z) < βr M ∧ z < M :=
      (hβtop.eventually (eventually_gt_nhds (max_lt (hβlt y hy) (hβlt z hz)))).and
        (eventually_gt_atTop z)
    obtain ⟨M, hM, hzM⟩ := h1.exists
    have hsub : Icc y M ⊆ Ioi 1 := fun w hw => lt_of_lt_of_le hy hw.1
    have hyM : y ≤ M := (hyz.trans hzM).le
    have hm := (hβc.mono hsub).strictMonoOn_of_injOn_Icc hyM
      (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)) (hβinj.mono hsub)
    exact hm (left_mem_Icc.2 hyM) ⟨hyz.le, hzM.le⟩ hyz
  set β₁ : ℝ := sInf (βr '' Ioi 1) with hβ₁def
  have hbdd : BddBelow (βr '' Ioi 1) := ⟨0, by
    rintro _ ⟨y, -, rfl⟩
    exact (β y).2.1⟩
  have hβ₁lt : ∀ y, 1 < y → β₁ < βr y := by
    intro y hy
    have h1 : 1 < (1 + y) / 2 := by linarith
    have h2 : (1 + y) / 2 < y := by linarith
    exact lt_of_le_of_lt (csInf_le hbdd ⟨_, h1, rfl⟩) (hβm h1 hy h2)
  have hβsurj : ∀ v, β₁ < v → v < 1 → ∃ y ∈ Ioi (1 : ℝ), βr y = v := by
    intro v hv hv1
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (show (βr '' Ioi 1).Nonempty from ⟨_, 2, by norm_num, rfl⟩) hv
    obtain ⟨y₂, h2, h12⟩ := ((hβtop.eventually (eventually_gt_nhds hv1)).and
      (eventually_gt_atTop y₁)).exists
    have hsub : Icc y₁ y₂ ⊆ Ioi 1 := fun w hw => lt_of_lt_of_le hy₁ hw.1
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc h12.le (hβc.mono hsub) ⟨hlt.le, h2.le⟩
    exact ⟨y, hsub hy, he⟩
  -- the part of the receiver on the boundary of the new pocket
  set S : Set ℝ := Icc 0 1 ∩ τa ⁻¹' Iic β₁ with hSdef
  have hScpt : IsCompact (insert 0 S) := by
    refine (isCompact_Icc.of_isClosed_subset ?_ inter_subset_left).insert 0
    exact ha.clock_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s₁ : ℝ := sSup (insert 0 S) with hs₁def
  have hs₁0 : 0 ≤ s₁ := le_csSup hScpt.bddAbove (mem_insert _ _)
  have hs₁ : ∀ u ∈ Ioo (0 : ℝ) 1, (s₁ < u ↔ β₁ < τa u) := by
    intro u hu
    constructor
    · intro hlt
      by_contra hcon
      exact absurd (le_csSup hScpt.bddAbove
        (mem_insert_of_mem _ ⟨Ioo_subset_Icc_self hu, not_lt.1 hcon⟩)) (not_le.2 hlt)
    · intro hlt
      by_contra hcon
      have hmem : s₁ ∈ insert 0 S := hScpt.sSup_mem (insert_nonempty _ _)
      rcases mem_insert_iff.1 hmem with h0 | hS
      · exact absurd (h0 ▸ not_lt.1 hcon) (not_le.2 hu.1)
      · have h1 := ha.clock_mono.monotoneOn (Ioo_subset_Icc_self hu) hS.1 (not_lt.1 hcon)
        exact absurd (h1.trans hS.2) (not_le.2 hlt)
  set Y : ℝ → ℝ := fun u => Function.invFunOn βr (Ioi 1) (τa u) with hYdef
  have hIoo : ∀ u ∈ Ioo s₁ 1, u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨lt_of_le_of_lt hs₁0 hu.1, hu.2⟩
  have hY : ∀ u ∈ Ioo s₁ 1, 1 < Y u ∧ βr (Y u) = τa u := by
    intro u hu
    have h1 : ∃ y ∈ Ioi (1 : ℝ), βr y = τa u :=
      hβsurj _ ((hs₁ u (hIoo u hu)).1 hu.1) (haI u (Ioo_subset_Icc_self (hIoo u hu))).2
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hYm : StrictMonoOn Y (Ioo s₁ 1) := by
    intro u hu v hv huv
    refine (hβm.lt_iff_lt (hY u hu).1 (hY v hv).1).1 ?_
    rw [(hY u hu).2, (hY v hv).2]
    exact ha.clock_mono (Ioo_subset_Icc_self (hIoo u hu)) (Ioo_subset_Icc_self (hIoo v hv)) huv
  have hYc : ContinuousOn Y (Ioo s₁ 1) := by
    intro u₀ hu₀
    refine ContinuousAt.continuousWithinAt ?_
    have hτ : ContinuousAt τa u₀ := by
      have h01 := hIoo u₀ hu₀
      exact ha.clock_cont.continuousAt (Icc_mem_nhds h01.1 h01.2)
    have hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo s₁ 1 := isOpen_Ioo.mem_nhds hu₀
    obtain ⟨hY1, hY2⟩ := hY u₀ hu₀
    refine tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · set y := max ((1 + Y u₀) / 2) ((a' + Y u₀) / 2) with hydef
      have hy1 : 1 < y := lt_max_of_lt_left (by linarith)
      have hyY : y < Y u₀ := max_lt (by linarith) (by linarith)
      have hay : a' < y := lt_max_of_lt_right (by linarith)
      have h1 : βr y < τa u₀ := hY2 ▸ hβm hy1 hY1 hyY
      filter_upwards [hτ (eventually_gt_nhds h1), hnear] with u hu hum
      refine hay.trans ((hβm.lt_iff_lt hy1 (hY u hum).1).1 ?_)
      rw [(hY u hum).2]
      exact hu
    · set y := (Y u₀ + b') / 2 with hydef
      have hyY : Y u₀ < y := by rw [hydef]; linarith
      have hyb : y < b' := by rw [hydef]; linarith
      have hy1 : 1 < y := hY1.trans hyY
      have h1 : τa u₀ < βr y := hY2 ▸ hβm hY1 hy1 hyY
      filter_upwards [hτ (eventually_lt_nhds h1), hnear] with u hu hum
      refine ((hβm.lt_iff_lt (hY u hum).1 hy1).1 ?_).trans hyb
      rw [(hY u hum).2]
      exact hu
  set X : ℝ → ℝ := fun u => σ * Y u with hXdef
  set φ : ℝ → ℝ≥0 := fun u => (q u - r) / c₀ with hφdef
  have hr_le : ∀ u ∈ Ico t₀ 1, r ≤ q u := fun u hu =>
    hqt₀ ▸ hqm.monotoneOn (Ioo_subset_Icc_self ht₀) ⟨ht₀.1.le.trans hu.1, hu.2.le⟩ hu.1
  have htco : Ico t₀ 1 ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨ht₀.1.le.trans hu.1, hu.2.le⟩
  -- the receiver does not meet the new pocket
  have hchartH : ∀ w ∈ IGBlueprint.H, ∃ z ∈ IGBlueprint.H, z ∉ fillH (Q.track r) ∧
      pt (P w) = p.chart (pt z) := by
    intro w hw
    have hℓw : (ℓ : ℂ) * w ∈ IGBlueprint.H := by
      change 0 < ((ℓ : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hℓ hw
    obtain ⟨z, hz, hzf, hze⟩ := zipChart_off_fillH h.gen h.cont h.zero h.life hr hℓw
    refine ⟨z, hz, hzf, ?_⟩
    have h1 : P w = value (p.chart (pt z)) := by
      change value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * w)))) = _
      rw [hze]
    rw [h1]
    exact hg.pt_value (QuantumZipper.H_subset_Hbar hz)
  have ha_off : ∀ u ∈ Ioo (0 : ℝ) 1, f (a u) ∉ P '' IGBlueprint.H := by
    rintro u hu ⟨w, hw, he⟩
    obtain ⟨z, hz, -, hze⟩ := hchartH w hw
    have h1 : A.path.run (τa u) ∈ bank p.chart p.side.opp := by
      rw [h.chord.2.2.2.2.2.2.2.1]
      have h3 : p.arc A.path = A.path := by
        unfold Pocket.arc
        rw [h.first, h.last]
        exact N1_1.part_zero_one _
      rw [h3]
      exact ⟨τa u, haI u (Ioo_subset_Icc_self hu), rfl⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1
    have h2 : p.chart (pt z) = p.chart (pt (x : ℂ)) := by
      rw [← hze, he, haread u hu]
      exact hx.symm
    have h3 := OnePoint.coe_injective
      (hg.inj (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hz)) (N1_1.pt_mem_cl (hreal x)) h2)
    have h4 : (0 : ℝ) < z.im := hz
    rw [h3] at h4
    simp at h4
  refine ⟨X, φ, s₁, t₀, ?_, ht₀, ?_, fun u hu => ?_⟩
  · exact
      { sign := hσ
        gen := hc.gen
        cont := hc.cont
        zero := hc.zero
        life := hc.life
        simple := hsimple
        hits := hhits
        P_cont := hPc
        P_open := hPo
        P_inj := hPi
        P_past := by
          intro x hx y hy he
          have hfy := hf.mapsTo hy
          rcases hPQ x hx with him | ⟨t, htr, hte⟩
          · rw [he] at him
            exact absurd him (ne_of_gt hfy.1)
          have hΦt : f y = Φ t := he.symm.trans hte
          have hTt : T < t := by
            by_contra hcon
            refine hfy.2 (hBB ?_)
            rw [htrackB, hΦt]
            exact ⟨t, ⟨zero_le, not_lt.1 hcon⟩, rfl⟩
          obtain ⟨u, hu, hqu⟩ := hivt t ⟨hTt, lt_of_le_of_lt htr hrT.2⟩
          have hut : u ≤ t₀ := (hqm.le_iff_le (Ioo_subset_Icc_self hu)
            (Ioo_subset_Icc_self ht₀)).1 (by rw [hqu, hqt₀]; exact htr)
          refine ⟨u, ⟨hu.1, hut⟩, hf.injOn (hb.mem (Ioo_subset_Ioc_self hu)) hy ?_⟩
          rw [hread u (Ioo_subset_Ioc_self hu), hqu, hΦt]
        P_after := by
          intro x hx v hv he
          have hy : 1 < σ * x := hx
          have h1 : βr (σ * x) = τa v := by
            refine hAs (β (σ * x)).2 (Ioo_subset_Icc_self (haI v (Ioo_subset_Icc_self hv))) ?_
            rw [hβrun _ hy, hσre, he, haread v hv]
          have hsv : s₁ < v := (hs₁ v hv).2 (h1 ▸ hβ₁lt _ hy)
          refine ⟨hsv, ?_⟩
          have h2 := hY v ⟨hsv, hv.2⟩
          have h3 : Y v = σ * x := hβm.injOn h2.1 hy (h2.2.trans h1.symm)
          change σ * Y v = x
          rw [h3, hσre]
        P_real := hPr
        P_proper := hPp
        f_cont := hfd.continuousOn
        f_inj := hf.injOn
        s_nonneg := hs₁0
        a_H := fun u hu => ha.mem (Ioo_subset_Ioc_self hu)
        a_cont := ha.cont.mono Ioo_subset_Icc_self
        a_inj := by
          intro u hu v hv huv
          have h1 : A.path.run (τa u) = A.path.run (τa v) := by
            rw [← haread u hu, ← haread v hv, huv]
          exact ha.clock_mono.injOn (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)
            (hAs (Ioo_subset_Icc_self (haI u (Ioo_subset_Icc_self hu)))
              (Ioo_subset_Icc_self (haI v (Ioo_subset_Icc_self hv))) h1)
        a_off := ha_off
        X_cont := continuousOn_const.mul hYc
        X_mono := by
          intro u hu v hv huv
          change σ * (σ * Y u) < σ * (σ * Y v)
          rw [hσre, hσre]
          exact hYm hu hv huv
        X_eq := by
          intro u hu
          apply OnePoint.coe_injective
          change pt (f (a u)) = pt (P ((σ * Y u : ℝ) : ℂ))
          rw [haread u (hIoo u hu), ← (hY u hu).2, hβrun _ (hY u hu).1]
        t_mem := ⟨ht₀.1.le, ht₀.2⟩
        b_H := fun u hu => hb.mem (Ioo_subset_Ioc_self hu)
        b_cont := hb.cont.mono Ioo_subset_Icc_self
        φ_mono := by
          intro u hu v hv huv
          have h1 : q u < q v := hqm (htco hu) (htco hv) huv
          have h2 : q u - r < q v - r := tsub_lt_tsub_right_of_le (hr_le u hu) h1
          exact div_lt_div_of_pos_right h2 hc₀
        φ_cont := by
          have h1 : Continuous (fun t : ℝ≥0 => (t - r) / c₀) :=
            (continuous_id.sub continuous_const).div_const _
          exact h1.comp_continuousOn (hqc.mono htco)
        φ_zero := by
          change (q t₀ - r) / c₀ = 0
          rw [hqt₀, tsub_self, zero_div]
        φ_eq := by
          intro u hu
          have huI : u ∈ Ioc (0 : ℝ) 1 := ⟨ht₀.1.trans hu.1, hu.2.le⟩
          rw [hread u huI, hθ (φ u)]
          have h1 : r + c₀ * φ u = q u := by
            change r + c₀ * ((q u - r) / c₀) = q u
            rw [mul_div_cancel₀ _ hc₀.ne', add_tsub_cancel_of_le (hr_le u ⟨hu.1.le, hu.2⟩)]
          rw [h1]
        b_past := by
          rintro u hu ⟨w, hw, he⟩
          obtain ⟨z, hz, hzf, hze⟩ := hchartH w hw
          have h1 : p.chart (pt z) = p.chart (pt (Q.η (q u))) := by
            rw [← hze, he, hread u (hsub0 hu), hΦpt]
          have h2 := OnePoint.coe_injective (hg.inj
            (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hz)) (N1_1.pt_mem_cl (hQbar _)) h1)
          exact hzf ⟨hz, Or.inl (subset_closure ⟨q u, ⟨zero_le, hle_r u hu⟩, h2.symm⟩)⟩ }
  · rw [hread t₀ ⟨ht₀.1, ht₀.2.le⟩, hqt₀]
  · exact ⟨q u, ⟨hgt_T u hu, hle_r u hu⟩, hread u (hsub0 hu)⟩

end IGBlueprint.Lib.N27_4
