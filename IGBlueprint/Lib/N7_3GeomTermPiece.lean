import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomTermActive

/-! # Node 7.3, Module 3: the terminal active factorization of a pass

Split from `N7_3Geometry`, same namespace and statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Geometry

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

set_option maxHeartbeats 1600000 in
/-- Terminal active branch for a `Pass` `p`, corollary of `terminal_active_affine_of_cursor`. -/
theorem terminal_active_affine {k : ℝ} (hk : ordinary k) {p : Pass} (hpk : p.k = k)
    (hu : p.data.valid) (N : ℕ) (hlen : p.length = N + 1)
    (hgeomN : CursorGeom k p.side p.data p.field (p.cursor N))
    (hgeomDone : CursorGeom k p.side p.data p.field (p.cursor (N + 1)))
    (hndN : (p.cursor N).done = false) (hrdyN : (p.cursor N).w.ready)
    (haN : let aN := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
      aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace p.side.opp.physicalRay) :
    let aN := sampleStage (k, (p.cursor N).w, (p.cursor N).h)
    let qN := incident aN.path p.side.opp.sign
    let qN_mean := Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension
      (qN.pocketHeights (p.cursor N).w k) (qN.changes (p.cursor N).w))
    ∃ (lam_s y₀ : ℝ), 0 < lam_s ∧
      (∀ z ∈ QH, localCoord p.retained.chart z =
        localCoord ((p.cursor N).chart ∘ qN.chart) ((lam_s : ℂ) * z + (y₀ : ℂ))) ∧
      p.noise = pullAdd hWin (fun z => (lam_s : ℂ) * z + (y₀ : ℂ)) (fun _ => 0) (qN.inPocket k (p.cursor N).h) ∧
      (∀ z ∈ QH, qN_mean ((lam_s : ℂ) * z + (y₀ : ℂ)) =
        (passWord k p.side p.remaining).mean k z) := by
  have hterm : p.terminates := by
    by_contra hnt
    have hemp : {n | (p.cursor n).done = true} = ∅ := by
      ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hd => hnt ⟨n, hd⟩
    rw [Pass.length, hemp, Nat.sInf_empty] at hlen
    omega
  have hstep : p.cursor (N + 1) = (p.cursor N).activeStep p.k := by
    rw [Pass.cursor, Function.iterate_succ_apply']
    change (p.cursor N).step p.k p.side = (p.cursor N).activeStep p.k
    unfold Cursor.step; rw [if_neg (by simp [hndN]), if_pos hrdyN]
  have haN_top : (sampleStage (k, (p.cursor N).w, (p.cursor N).h)).life = ⊤ := by
    by_contra hne
    have hdone_next : (p.cursor (N + 1)).done = true := hlen ▸ Nat.sInf_mem hterm
    rw [hstep] at hdone_next; unfold Cursor.activeStep at hdone_next; dsimp only at hdone_next
    rw [hpk, if_neg hne] at hdone_next; exact Bool.noConfusion hdone_next
  have harc : p.arc = (p.cursor N).past.join ((sampleStage (k, (p.cursor N).w, (p.cursor N).h)).path.map (p.cursor N).chart) := by
    show (p.cursor p.length).past = _; rw [hlen, hstep]; unfold Cursor.activeStep; dsimp only; rw [hpk, if_pos haN_top]; rfl
  have hdoneL : CursorGeom k p.side p.data p.field (p.cursor p.length) := by rw [hlen]; exact hgeomDone
  intro aN qN qN_mean
  have hqof : qN.ofChord aN.path :=
    (N7_3ActiveStep.full_ray_pocket_ext haN.2.2.2.1 haN.2.2.2.2.1 haN.2.2.2.2.2).2.1
  exact terminal_active_affine_aux hk (p := p.toTermArc) hpk hgeomN hndN haN_top haN harc hdoneL.piece
    (qN := qN) rfl (Classical.epsilon_spec (N7_3Base.exists_pocket_bhe hqof (p.cursor N).w k))

set_option maxHeartbeats 1600000 in
/-- `PieceSpec` for the terminal active join `cN.past.join (aN.path.map cN.chart)` for ANY
regular infinite-lifetime stage `aN` (independent of `cN.h`), matching `cursorGeom_activeStep`'s
`a.life = ⊤` branch. -/
theorem pieceSpec_terminal_active_of_cursor {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall}
    {h0 : HField} {cN : Cursor} (hgeomN : CursorGeom k s u h0 cN) (hndN : cN.done = false)
    {aN : Stage} (haN_top : aN.life = ⊤)
    (haN : aN.generated ∧ Continuous aN.W ∧ aN.W 0 = 0 ∧
      aN.path.Simple ∧ halfChord aN.path ∧ Disjoint aN.path.trace s.opp.physicalRay) :
    PieceSpec s u (cN.past.join (aN.path.map cN.chart)) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeomN.chart_spec hndN
  obtain ⟨hgen, hW, hW0, hasimp, hachord, hadisj⟩ := haN
  have hpc := hgeomN.piece
  have hfin_c : cN.past.finish = cN.chart (pt 0) := by simpa [hndN] using hgeomN.finish_eq
  let d := aN.path.map cN.chart
  have ha_cl : aN.path.trace ⊆ closure half := path_in_closure_half hgen
  let pAct : RawCurve := ⟨fun r : unitInterval => cN.chart (aN.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run aN.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : d = Curve.ofRaw pAct := by
    dsimp only [d]; unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : d.start = cN.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; change cN.chart (aN.path.start) = _; rw [N4_3Start.path_start hgen]; rfl
  have hd_in_cl : d.trace ⊆ closure half := by
    rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨r, rfl⟩; exact hmaps (ha_cl ⟨r, r.2, rfl⟩)
  -- Classify points of `aN.path.trace`: interior `half`, `pt 0` (at `r = 0`), `s.physicalRay`, or `pole` (at `r = 1` when `aN.life = ⊤`)!
  have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
      aN.path.run r = pt 0 ∨ aN.path.run r = pole ∨ aN.path.run r ∈ half ∨ aN.path.run r ∈ s.physicalRay := fun r hr => by
    have hcl := ha_cl ⟨r, hr, rfl⟩
    by_cases hp : aN.path.run r = pole
    · exact Or.inr (Or.inl hp)
    · have hv : aN.path.run r = pt (value (aN.path.run r)) := (N17_2Chart.pt_value hp).symm
      have him : 0 ≤ (value (aN.path.run r)).im := by
        by_contra hneg; push_neg at hneg
        have hmem_cl := mem_closure_iff.1 hcl _
          (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
            Filter.inter_mem (isOpen_ne.mem_nhds hz.1) ((Complex.continuous_im.continuousAt.comp
              (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
          ⟨hp, hneg⟩
        obtain ⟨w, ⟨hwne, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
        simp [value, pt] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
      rcases eq_or_lt_of_le him with him0 | himpos
      · have hre : aN.path.run r = realPt (value (aN.path.run r)).re := by
          rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
        rcases lt_trichotomy (s.sign * (value (aN.path.run r)).re) 0 with hneg | hzero | hpos
        · exfalso
          have hopp : (value (aN.path.run r)).re ∈ s.opp.ray := by
            show 0 < s.opp.sign * (value (aN.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
          exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
        · left
          have hre0 : (value (aN.path.run r)).re = 0 := by
            cases s <;> simp only [Side.sign] at hzero <;> linarith
          rw [hre, hre0]; rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
  -- `cN.chart` is injective on `aN.path.trace`, so `d = aN.path.map cN.chart` is `Simple`!
  have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
    apply Subtype.ext
    apply hasimp r₁.2 r₂.2
    have hpt_H : ∀ z ∈ QH, cN.chart (pt z) = pt (localCoord cN.chart z) ∧ localCoord cN.chart z ∈ QH := fun z hz =>
      ⟨(N17_2Chart.pt_value (hgeomN.finite_on_cl hndN z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, cN.chart (pt z) ∉ s.physicalRay ∧ cN.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by
        have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
        rw [this] at hmem; simp [QuantumZipper.H] at hmem, hgeomN.finite_on_cl hndN z (le_of_lt hz)⟩
    have hc_ray_ne_0 : ∀ x ∈ s.ray, cN.chart (realPt x) ≠ cN.chart (pt 0) := fun x hxr he =>
      Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
        (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hc_H_ne_0 : ∀ z ∈ QH, cN.chart (pt z) ≠ cN.chart (pt 0) := fun z hz he => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      have hmem_tr : pt (localCoord cN.chart z) ∈ cN.past.trace := hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hmem_tr⟩)
    dsimp only [pAct, ContinuousMap.coe_mk] at heq
    rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
    rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
    · exact h10.trans h20.symm
    · exfalso; rw [h10, h2p, hpole] at heq; exact hgeomN.finite_on_cl hndN 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hgeomN.finite_on_cl hndN 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hgeomN.finite_on_cl hndN (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hgeomN.finite_on_cl hndN (x₁ : ℂ) (by simp) heq
    · exfalso; rw [← h1R, ← h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
    · rw [← h1R, ← h2R]; congr 1
      have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      by_contra hne
      have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
      rw [← h1R, ← h2R] at heq
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (hs_mono hx₁ hx₂ hlt).ne (by dsimp only; rw [← h1', ← h2', heq])
      · exact (hs_mono hx₂ hx₁ hgt).ne' (by dsimp only; rw [← h1', ← h2', heq])
  have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
  have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev (isOpen_Ioo.mem_nhds ht))
    have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
    let r₁ := t - δ / 2; let r₂ := t + δ / 2
    have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; dsimp only [r₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
    have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; dsimp only [r₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
    obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
    obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
    have hu12 : u₁ < u₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
      exact (not_le.2 (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)) this
    have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
      rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
      exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
    have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
      rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
      exact hr2.2.ne (congrArg Subtype.val hu₂).symm
    have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), aN.path.run r ∉ half := fun r hr hhalf => by
      let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
      have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
        ⟨(congrArg Subtype.val hu₁).symm.trans_le (show (N4_3Rep.Phi pAct u₁ : ℝ) ≤ (N4_3Rep.Phi pAct ur : ℝ) from N4_3Rep.Phi_mono pAct hr.1),
         (show (N4_3Rep.Phi pAct ur : ℝ) ≤ (N4_3Rep.Phi pAct u₂ : ℝ) from N4_3Rep.Phi_mono pAct hr.2).trans_eq (congrArg Subtype.val hu₂)⟩
      have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
        rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hPhi_r; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
      have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = cN.chart (aN.path.run r) := by
        rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
          N1_1.rep_ofRaw_Phi hLd ur]; rfl
      obtain ⟨z, hz, hzr⟩ := hhalf
      have hmem_dom : localCoord cN.chart z ∈ QH := (hdom ▸ mem_image_of_mem _ hz).1
      have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN z (le_of_lt hz))).symm
      change d.run (N4_3Rep.Phi pAct ur : ℝ) ∈ s.physicalRay at hmem
      rw [hrun_d, ← hzr, hpt] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have : localCoord cN.chart z = (x : ℂ) := OnePoint.coe_injective hx.symm
      rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
    exact path_leaves_half hgen hW hW0 hasimp haN_top ⟨hu1_pos, lt_trans (show (u₁ : ℝ) < u₂ from hu12) hu2_lt1⟩
      ⟨lt_trans hu1_pos (show (u₁ : ℝ) < u₂ from hu12), hu2_lt1⟩ hu12 hnot_half
  have hdis_tr : cN.past.trace ∩ d.trace = {cN.past.finish} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨r, rfl⟩ := hz2
      dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
      rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
      · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
      · exact (hgeomN.pole_not_mem hndN (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord cN.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
    rw [hd_raw, N4_1.trace_ofRaw] at hz1; obtain ⟨r, rfl⟩ := hz1
    dsimp only [pAct, ContinuousMap.coe_mk] at hz2
    rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
    · exact Set.disjoint_left.1 hpc.disj_opp
        (by rw [hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
    · obtain ⟨y, _, hy⟩ := hz2
      rw [hrp, hpole] at hy
      exact OnePoint.coe_ne_infty (y : ℂ) hy
    · have hpt := (N17_2Chart.pt_value (hgeomN.finite_on_cl hndN w (le_of_lt hw))).symm
      have hmem := (hdom ▸ mem_image_of_mem (localCoord cN.chart) hw).1
      obtain ⟨y, _, hy⟩ := hz2
      rw [← hrH, hpt] at hy
      have heq_y : value (cN.chart (pt w)) = (y : ℂ) := OnePoint.coe_injective hy.symm
      change value (cN.chart (pt w)) ∈ QH at hmem
      rw [heq_y] at hmem; simp [QuantumZipper.H] at hmem
    · have h1 := hs_ray x hx
      rw [← hrR] at hz2
      obtain ⟨a1, ha1, h1'⟩ := h1; obtain ⟨a2, ha2, h2'⟩ := hz2
      have heq := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans h2'.symm))
      subst heq; have : 0 < s.sign * a1 := ha1; have : 0 < -s.sign * a1 := by simpa [Side.ray, Side.opp_sign] using ha2
      linarith
  exact pieceSpec_join_active hpc hd_simp (hfin_c.trans hd_start.symm) hdis_tr hd_in_cl hd_disj_opp hd_no_real

end IGBlueprint.Lib.N7_3Geometry
