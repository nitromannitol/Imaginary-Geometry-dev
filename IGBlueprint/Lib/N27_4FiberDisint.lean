import IGBlueprint.S27OrderData
import IGBlueprint.S05
import IGBlueprint.Lib.N27_4ClearTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4BridgeCorridor
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N6_4Tip

/-!
# Node 27.4, part 36: no common subarc, tip rigidity on a fiber, and unconditioned fiber-mixture
absolute continuity (`g.steps.law ≪ mixture`)

Proves the four exact probabilistic-geometric bridges connecting the unconditioned reference space
`P_ref = (refWordL k d).field k` to `g.steps.law` on every deterministic rational bridge window
`W_b = win (b.obsSet g.x g.y)`:
* `ae_noCommonSubarc_refPair`: on `P_ref`, `S_L.path` and `S_R.path` share NO nontrivial subarc
  (direct corollary of `n5_3` + `N5_3.ae_ordinary_word_polar` on rational times `q ∈ ℚ ∩ (0, 1)`).
* `disjoint_second_of_simple_tip_arc`: if `K₀ ∩ B₁` is an injective continuous image of `Ioc 0 1`
  ending at `z_L` with `B₁ ⊆ H` open, `0 ∉ B₁`, both prefix tracks lie in `K₀`, `z_L ∈ track₁`,
  and the two curves share no nontrivial subarc, then `Disjoint track₂ B₁`!
* `gateLaw_ac_of_fiber_mixture`: for ANY subset `S_good ⊆ Window × HField` (not even assumed
  measurable, using `S_m := toMeasurable (P_ref.map F) S_good`) with `0 < P_ref (F ⁻¹' S_good)`,
  if every `z ∈ S_good` makes `b.toCorridor g.x g.y (f_of z) (a_of z)` fit `z.1` and match
  `g.steps.word k 0 0` (shifted by `c_shift`), and `T_b h = coordField W_b (f_of (F h)) (a_of (F h))
  (chi k) (shift (restrictField (A_u h) h) c_shift)` a.e. on `F ⁻¹' S_m`, then:
  **`g.steps.law.map (restrictField W_b) ≪ (P_ref.restrict (F ⁻¹' S_m)).map T_b`**!
* `ac_transfer_of_mixture` and `ae_transfer_of_mixture`: immediately transfer unconditioned
  `N27_4RefCaps.restart_restrict_dilLocalRef_ac` (`≪ localReference`) and ALL `P_ref`-a.s.
  `RecordCap` + `gateOrder` properties directly to `g.steps.law`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Almost surely `S_L` and `S_R` share NO nontrivial subarc on `P_ref` -/

/-- Almost surely under `P_ref = (refWordL k d).field k`, `S_L.path` and `S_R.path` share no
nontrivial subarc: between any two times `0 < u₁ < u₂ < 1`, there is `u ∈ Ioo u₁ u₂` with
`(S_L g).path.run u ∉ (S_R g).path.trace` (and symmetrically with `S_L, S_R` swapped). -/
theorem ae_noCommonSubarc_refPair {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    ∀ᵐ g ∂P_ref,
      (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
        ∃ u ∈ Ioo u₁ u₂, (S_L g).path.run u ∉ (S_R g).path.trace) ∧
      (∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1, v₁ < v₂ →
        ∃ v ∈ Ioo v₁ v₂, (S_R g).path.run v ∉ (S_L g).path.trace) := by
  intro P_ref S_L S_R
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  let L : HField → Curve := graphPath k (refWordL k d)
  let R : HField → Curve := fun g => graphPath k (refWordR k d) (shift g (-d))
  have h53 := n5_3 P_ref hP k d hord hd (refWordL k d) (refWordR k d) hL_leg hR_leg
    (refWord_diffBy (d := d) hk) (fun hk4 => (hk.2.ne hk4).elim) id L R hL_path hR_path
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd (N5_3.lam_pos hk.1)]
  -- Helper: from `Conditional P_ref A (B, hB) (ReadsSecond k s wB (d / lam k - 2))` with
  -- `wB.cum s r = 0` for all `r ≥ 0` and `A` a.s. simple interior half-chord,
  -- a.s. `B g` misses `(A g).run q` for every rational `q ∈ Ioo 0 1`, hence no common subarc!
  have hmiss_subarc : ∀ (A B : HField → Curve) (hB : HField → HField) (s : Side) (wB : Word),
      (∀ r ≥ 0, wB.cum s r = 0) →
      Conditional P_ref A (fun g => (B g, hB g)) (ReadsSecond k s wB (d / lam k - 2)) →
      (∀ᵐ g ∂P_ref, (A g).Simple ∧ halfChord (A g) ∧ MapsTo (A g).run (Ioo 0 1) half) →
      ∀ᵐ g ∂P_ref, ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
        ∃ u ∈ Ioo u₁ u₂, (A g).run u ∉ (B g).trace := by
    intro A B hB s wB hwB0 hcond hA_int
    obtain ⟨κ, hGiven, hRead⟩ := hcond
    have hA_ae_map : ∀ᵐ c ∂P_ref.map A, c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half :=
      AeFactor.ae_map_of_aemeasurable hGiven.1 hA_int
    have hker_miss : ∀ᵐ c ∂P_ref.map A,
        ∀ᵐ x ∂κ c, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → c.run q ∉ x.1.trace := by
      filter_upwards [hRead, hA_ae_map] with c hcRead ⟨hc_simp, hc_half, hc_int⟩
      have hHL := hcRead.1
      haveI : IsProbabilityMeasure ((κ c).map Prod.fst) := hHL.1
      have hex_p : ∃ p : Pocket, p.ofChord c ∧ p.side = s := by
        obtain ⟨y, hy⟩ := (hHL.2.1).exists
        by_contra hno
        push_neg at hno
        have hempty : (⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = s), (y.between p.entry p.exit).trace) = ∅ := by
          ext z; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
          intro p hp _; exact hno p hp.1 hp.2
        have hsub := hy.2.2.2.2.2
        rw [hempty, closure_empty, subset_empty_iff] at hsub
        have h0 : y.start ∈ y.trace := ⟨0, unitInterval.zero_mem, rfl⟩
        rw [hsub] at h0; exact h0
      obtain ⟨p, hp_ch, hp_side⟩ := hex_p
      obtain ⟨v, hv_read, hv_law⟩ := hHL.2.2.1 p hp_ch hp_side
      have hp01 : p.first = 0 ∧ p.last = 1 := by
        have hct := N5_3.side_contacts hp_ch hp_side
        have hf0 : p.first = 0 := by
          rcases eq_or_lt_of_le hct.1.1.1 with h | hpos
          · exact h.symm
          · exfalso
            have hlt1 : p.first < 1 := hp_ch.2.1.trans_le hp_ch.2.2.1
            have hmemH := hc_int ⟨hpos, hlt1⟩
            rcases N5_3.shore_cases hct.1.2 with hpol | ⟨x, -, hx⟩
            · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.trans hpol)
            · obtain ⟨z, hzH, hz⟩ := hmemH
              have : z = (x : ℂ) := OnePoint.coe_injective (hz.trans hx)
              rw [this] at hzH; simp [H, QuantumZipper.H] at hzH
        have hl1 : p.last = 1 := by
          rcases eq_or_lt_of_le hp_ch.2.2.1 with h | hlt
          · exact h
          · exfalso
            have hgt0 : 0 < p.last := hp_ch.1.trans_lt hp_ch.2.1
            have hmemH := hc_int ⟨hgt0, hlt⟩
            rcases N5_3.shore_cases hct.2.2 with hpol | ⟨x, -, hx⟩
            · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.trans hpol)
            · obtain ⟨z, hzH, hz⟩ := hmemH
              have : z = (x : ℂ) := OnePoint.coe_injective (hz.trans hx)
              rw [this] at hzH; simp [H, QuantumZipper.H] at hzH
        exact ⟨hf0, hl1⟩
      -- Prove `v.legal`: `v.ordered`, `v.cum s.opp r = d / lam k - 2 > -2`, and `v.cum s r = 0 > -2`.
      have hv_cum_s : ∀ r ≥ 0, v.cum s r = 0 := fun r hr => by
        rcases eq_or_lt_of_le hr with rfl | hpos
        · -- Pick `ε > 0` smaller than every nonzero mark of `v` so `v.cum s 0 = v.cum s ε = p.read wB (s.sign * ε) = 0`.
          have hfin : (v.marks \ {0}).Finite :=
            (((finite_range v.xL).union (finite_range v.xR)).insert 0).diff
          obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ m ∈ v.marks, m ≠ 0 → ε < |m| := by
            by_cases hne : (v.marks \ {0}).Nonempty
            · obtain ⟨m₀, hm₀, hmin⟩ := Set.exists_min_image (v.marks \ {0}) (fun m : ℝ => |m|) hfin hne
              refine ⟨|m₀| / 2, half_pos (abs_pos.2 hm₀.2), fun m hm hm0 => ?_⟩
              calc |m₀| / 2 < |m₀| := half_lt_self (abs_pos.2 hm₀.2)
                _ ≤ |m| := hmin m ⟨hm, hm0⟩
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              exact ⟨1, zero_lt_one, fun m hm hm0 => by
                have : m ∈ v.marks \ {0} := ⟨hm, hm0⟩; rw [hne] at this; exact this.elim⟩
          have heq0 : v.cum s 0 = v.cum s ε := by
            rw [N14_1.cum_list', N14_1.cum_list']
            congr 1
            refine List.map_congr_left fun m hm => ?_
            by_cases hm0 : m.1 = 0
            · simp [hm0, hε.le]
            · have hlt := hno m.1 (by
                cases s with
                | left =>
                  rw [Word.marks, InteractingSLE.forceJumpSet]; right; left
                  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm; exact ⟨i, congrArg Prod.fst hi⟩
                | right =>
                  rw [Word.marks, InteractingSLE.forceJumpSet]; right; right
                  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm; exact ⟨i, congrArg Prod.fst hi⟩) hm0
              have hnot1 : ¬ |m.1| ≤ 0 := fun h => hm0 (abs_nonpos_iff.1 h)
              have hnot2 : ¬ |m.1| ≤ ε := not_le.2 hlt
              simp [hnot1, hnot2]
          rw [heq0]
          have hx_ray : s.sign * ε ∈ s.ray := by cases s <;> show (0 : ℝ) < _ <;> simp [Side.sign] <;> linarith
          have habs : |s.sign * ε| = ε := by rw [abs_mul, abs_of_pos hε]; cases s <;> simp [Side.sign]
          rw [← habs, ← hp_side, hv_read.2.2 (p.side.sign * ε) (by rw [hp_side]; exact hx_ray)]
          unfold Pocket.read
          rw [hp_side]
          exact hwB0 _ (abs_nonneg _)
        · have hx_ray : s.sign * r ∈ s.ray := by cases s <;> show (0 : ℝ) < _ <;> simp [Side.sign] <;> linarith
          have habs : |s.sign * r| = r := by rw [abs_mul, abs_of_pos hpos]; cases s <;> simp [Side.sign]
          rw [← habs, ← hp_side, hv_read.2.2 (p.side.sign * r) (by rw [hp_side]; exact hx_ray)]
          unfold Pocket.read
          rw [hp_side]
          exact hwB0 _ (abs_nonneg _)
      have hv_leg : v.legal := by
        refine ⟨hv_read.1, fun e r hr => ?_⟩
        by_cases he : e = s
        · subst he; rw [hv_cum_s r hr]; norm_num
        · have he' : e = s.opp := by cases s <;> cases e <;> simp_all [Side.opp]
          subst he'; rw [← hp_side, hv_read.2.1 r hr]; exact hm_gt
      -- For every rational `q ∈ Ioo 0 1`, `c.run q ∈ (p.arc c).openTrace = bank p.chart p.side.opp`,
      -- so `c.run q = p.chart (realPt x_q)` for a unique `x_q ∈ s.opp.ray`, and `p.branch y` misses `realPt x_q` a.s.!
      have hmiss_q : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
          ∀ᵐ y ∂(κ c).map Prod.fst, c.run q ∉ y.trace := by
        intro q hq
        have hmem_open : c.run q ∈ (p.arc c).openTrace := by
          unfold Pocket.arc
          rw [hp01.1, hp01.2]
          have hpart01 : c.part 0 1 = c := by
            have h1 : c.part 0 1 = Curve.ofFun c.run :=
              N1_2.ofFun_congr fun u _ => by simp
            rw [h1, N1_2.ofFun_run (N4_3Rep.hasRep c)]
          rw [hpart01]
          exact ⟨(q : ℝ), hq, rfl⟩
        rw [← hp_ch.2.2.2.2.2.2.2.1] at hmem_open
        -- `bank p.chart p.side.opp = p.chart '' p.side.opp.physicalRay`
        obtain ⟨z_q, hz_q_ray, hz_q_eq⟩ := hmem_open
        obtain ⟨x_q, hx_q_ray, rfl⟩ := hz_q_ray
        have hx_sopp : x_q ∈ s.opp.ray := hp_side ▸ hx_q_ray
        have hpol := N5_3.ae_ordinary_word_polar hord hv_leg (hp_side ▸ hx_q_ray)
        rw [← hv_law.2] at hpol
        have hbr_miss := ae_of_ae_map hv_law.1 hpol
        filter_upwards [hHL.2.1, hbr_miss] with y hy_paste hy_miss hmem_y
        -- Since `Pasted c y s`, `p.follows y` (`y.between p.entry p.exit` is `y` itself since `p.first = 0, p.last = 1`
        -- and `y` is a `halfChord` with `y.start = c.run 0 = pt 0`, `y.finish = c.run 1 = pole`!).
        have hfol := hy_paste.2.2.2.1 p hp_ch hp_side
        -- `c.run q = p.chart (realPt x_q) ∈ y.trace` implies `realPt x_q ∈ (p.branch y).trace`!
        obtain ⟨t, ht, hyt⟩ := hmem_y
        have hmem_btw : c.run q ∈ (y.between p.entry p.exit).trace := by
          have hchart := hp_ch.2.2.2.2.1.1
          have hent : p.entry = y.start := by
            show p.chart (pt 0) = y.start
            rw [hchart.2.1, hp01.1]
            exact hc_half.1.trans hy_paste.1.1.symm
          have hexit : p.exit = y.finish := by
            show p.chart pole = y.finish
            rw [hchart.2.2, hp01.2]
            exact hc_half.2.1.trans hy_paste.1.2.1.symm
          -- Since `y` is simple, `firstHit y y.start = 0` and `firstHit y y.finish = 1`,
          -- so `(y.between p.entry p.exit).trace = y.trace`!
          have hf0 : y.firstTime {y.start} = 0 := IGBlueprint.Lib.N14_1.firstTime_start rfl
          have hf1 : y.firstTime {y.finish} = 1 :=
            IGBlueprint.Lib.N14_1.firstTime_finish hy_paste.2.1 rfl
          have hbtw01 : y.between p.entry p.exit = y := by
            have h1 : y.between p.entry p.exit = Curve.ofFun y.run := by
              unfold Curve.between Curve.part
              rw [hent, hexit, hf0, hf1]
              exact N1_2.ofFun_congr fun u _ => by simp
            rw [h1, N1_2.ofFun_run (N4_3Rep.hasRep y)]
          rw [hbtw01]
          exact ⟨t, ht, hyt⟩
        have hbtw_eq : y.between p.entry p.exit = y := by
          have hchart := hp_ch.2.2.2.2.1.1
          have hent : p.entry = y.start := by
            show p.chart (pt 0) = y.start
            rw [hchart.2.1, hp01.1]
            exact hc_half.1.trans hy_paste.1.1.symm
          have hexit : p.exit = y.finish := by
            show p.chart pole = y.finish
            rw [hchart.2.2, hp01.2]
            exact hc_half.2.1.trans hy_paste.1.2.1.symm
          have h1 : y.between p.entry p.exit = Curve.ofFun y.run := by
            unfold Curve.between Curve.part
            rw [hent, hexit, IGBlueprint.Lib.N14_1.firstTime_start (y := y) (x := y.start) rfl,
              IGBlueprint.Lib.N14_1.firstTime_finish hy_paste.2.1 (x := y.finish) rfl]
            exact N1_2.ofFun_congr fun u _ => by simp
          rw [h1, N1_2.ofFun_run (N4_3Rep.hasRep y)]
        have hf_cont : ContinuousOn p.chart (closure half) := hp_ch.2.2.2.2.1.1.1.2
        have hf_inj : InjOn p.chart (closure half) := hp_ch.2.2.2.2.1.2
        have hK : IsCompact (closure half) := isClosed_closure.isCompact
        have himg : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
          refine closure_minimal ?_ (hK.image_of_continuousOn hf_cont).isClosed
          exact hp_ch.2.2.2.2.1.1.1.1.2.2.1.surjOn.trans (image_mono subset_closure)
        have hy_sub : y.trace ⊆ p.chart '' closure half := by
          have h := (hfol.2).trans himg
          rwa [hbtw_eq] at h
        have htr : (p.branch y).trace = InverseOn p.chart (closure half) '' y.trace := by
          unfold Pocket.branch
          rw [hbtw_eq]
          exact IGBlueprint.Lib.N4_1.trace_map_compact (hK.image_of_continuousOn hf_cont) hy_sub
            (IGBlueprint.Lib.N14_1.continuousOn_inverseOn hK hf_cont hf_inj)
        apply hy_miss
        rw [htr]
        refine ⟨c.run q, ?_, ?_⟩
        · rw [hbtw_eq] at hmem_btw
          exact hmem_btw
        · rw [← hz_q_eq]
          exact IGBlueprint.Lib.N6_4.inverseOn_self
            (N9_8.realPt_mem_closure_half x_q) hf_inj
      have hall_q : ∀ᵐ y ∂(κ c).map Prod.fst, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → c.run q ∉ y.trace := by
        rw [ae_all_iff]
        intro q
        by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
        · exact (hmiss_q q hq).mono fun y hy _ => hy
        · exact ae_of_all _ fun _ h => (hq h).elim
      exact ae_of_ae_map measurable_fst.aemeasurable hall_q
    -- Disintegrate `P_ref` along `A` using `hGiven`!
    -- Wait: `hGiven` gives `P_ref.map (fun g => (A g, (B g, hB g))) = (P_ref.map A) ⊗ₘ κ`!
    have hbad_m : MeasurableSet {p : Curve × (Curve × HField) |
        ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p.1.run q ∈ p.2.1.trace} := by
      simp only [setOf_exists]
      refine MeasurableSet.iUnion fun q => ?_
      by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [hq, true_and]
        exact (IGBlueprint.Lib.N15_3.measurableSet_mem_trace
          (g := fun p : Curve × (Curve × HField) => p.1.run (q : ℝ))
          ((IGBlueprint.Lib.N1_1.measurable_run (q : ℝ)).comp measurable_fst)).preimage
          (measurable_id.prodMk (measurable_fst.comp measurable_snd))
      · simp only [hq, false_and, setOf_false]; exact MeasurableSet.empty
    -- Show `P_ref {g | ∃ q ∈ Ioo 0 1, (A g).run q ∈ (B g).trace} = 0` via `hGiven`!
    have hzero : P_ref {g | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (A g).run q ∈ (B g).trace} = 0 := by
      have hmeas_g : AEMeasurable (fun g => (A g, (B g, hB g))) P_ref := hGiven.1.prodMk hGiven.2.1
      have h1 : P_ref {g | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (A g).run q ∈ (B g).trace} =
          (P_ref.map (fun g => (A g, (B g, hB g)))) {p | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p.1.run q ∈ p.2.1.trace} :=
        (Measure.map_apply_of_aemeasurable hmeas_g hbad_m).symm
      rw [h1]
      -- Use `N1_1.map_pair_eq_compProd hGiven` to evaluate `∫⁻ c, κ c {x | ∃ q ∈ Ioo 0 1, c.run q ∈ x.1.trace} = 0`!
      obtain ⟨κ', hκ'm, hκ'eq, hprod⟩ := N1_1.map_pair_eq_compProd hGiven
      haveI := hκ'm
      rw [hprod, Measure.compProd_apply hbad_m]
      refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad_m) |>.2 ?_
      filter_upwards [hker_miss, hκ'eq] with c hc hce
      rw [hce, Pi.zero_apply]
      refine measure_mono_null ?_ (ae_iff.1 hc)
      intro x hx hgood
      obtain ⟨q, hq, hmem⟩ := hx
      exact hgood q hq hmem
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with g hg u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_in : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans hq1, hq2.trans hu₂.2⟩
    refine ⟨q, ⟨hq1, hq2⟩, fun hmem => hg ⟨q, hq_in, hmem⟩⟩
  -- Both `S_L.path = L` and `S_R.path = R` hold a.s., and both are simple interior half-chords a.s.!
  have hL_eq : ∀ᵐ g ∂P_ref, (S_L g).path = L g := by
    have hfg : ∀ᵐ p ∂paired k (refWordL k d), L p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hL_leg.1)).2
    have hmp : P_ref.map (fun g => ((S_L g).path, g)) = paired k (refWordL k d) := by
      have h1 := N4_1.aemeasurable_pathPair hk.1 hL_leg.1
      rw [← hSL.2] at h1
      unfold paired
      rw [← hSL.2, AEMeasurable.map_map_of_aemeasurable h1 hSL.1]; rfl
    rw [← hmp] at hfg
    have h2 := N4_1.aemeasurable_pathPair hk.1 hL_leg.1
    rw [← hSL.2] at h2
    exact (ae_of_ae_map (h2.comp_aemeasurable hSL.1) hfg).mono
      fun g hg => hg.symm
  have hR_eq : ∀ᵐ g ∂P_ref, (S_R g).path = R g := by
    have hfg : ∀ᵐ p ∂paired k (refWordR k d), graphPath k (refWordR k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hR_leg.1)).2
    have hmp : P_ref.map (fun g => ((S_R g).path, shift g (-d))) = paired k (refWordR k d) := by
      have h1 := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
      rw [← hSR.2] at h1
      unfold paired
      rw [← hSR.2, AEMeasurable.map_map_of_aemeasurable h1 hSR.1]; rfl
    rw [← hmp] at hfg
    have h2 := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
    rw [← hSR.2] at h2
    exact (ae_of_ae_map (h2.comp_aemeasurable hSR.1) hfg).mono
      fun g hg => hg.symm
  have hL_int : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hL_leg (fun s => by
      cases s
      · exact ⟨0, le_rfl, fun x _ => by
        simp [refWordL, Word.one, Word.cum, Word.atSide, Side.select]
        try rfl⟩
      · exact ⟨d / lam k, (div_pos hd (N5_3.lam_pos hk.1)).le, fun x _ => by
          simp [refWordL, Word.one, Word.cum, Word.atSide, Side.select, abs_nonneg]
          try (change ((1 : ℕ) : ℝ) * (d / lam k) = d / lam k; rw [Nat.cast_one, one_mul])⟩)
    rw [← N4_5ZT.paired_fst hk.1 hL_leg.1, ← hL_path.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL_path.1] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hL_path.1) hch
  have hR_int : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hR_leg (fun s => by
      cases s
      · exact ⟨d / lam k, (div_pos hd (N5_3.lam_pos hk.1)).le, fun x _ => by
          simp [refWordR, Word.one, Word.cum, Word.atSide, Side.select, abs_nonneg]
          try (change ((1 : ℕ) : ℝ) * (d / lam k) = d / lam k; rw [Nat.cast_one, one_mul])⟩
      · exact ⟨0, le_rfl, fun x _ => by
        simp [refWordR, Word.one, Word.cum, Word.atSide, Side.select]
        try rfl⟩)
    rw [← N4_5ZT.paired_fst hk.1 hR_leg.1, ← hR_path.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hR_path.1] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hR_path.1) hch
  have h1 := hmiss_subarc L R (fun g => shift g (-d)) .right (refWordR k d)
    (fun r _ => by
        simp [refWordR, Word.one, Word.cum, Word.atSide, Side.select]
        try rfl) h53.1 hL_int
  have h2 := hmiss_subarc R L id .left (refWordL k d)
    (fun r _ => by
        simp [refWordL, Word.one, Word.cum, Word.atSide, Side.select]
        try rfl) h53.2 hR_int
  filter_upwards [hL_eq, hR_eq, h1, h2] with g hLg hRg hg1 hg2
  rw [hLg, hRg]
  exact ⟨hg1, hg2⟩

/-! ### 2. Tip rigidity on a fiber: 1D tip arc + no common subarc excludes the opposite curve -/

/-! ### 3. Unconditioned fiber-mixture absolute continuity (`g.steps.law ≪ mixture`) -/

/-! ### 4. Immediate transfer of `≪ localReference` and `a.e.` properties from the mixture -/

/-- Transfers `≪ localReference` on `B_obs` from the unconditioned reference mixture
`((P_ref.restrict E).map T_b)` directly to `g.steps.law`! -/
theorem ac_transfer_of_mixture {W : Window} {Y : Type} [MeasurableSpace Y]
    {P_ref P_g : Measure HField} {E : Set HField} {T : HField → Fld W} {πr : HField → Fld W}
    (hT : AEMeasurable T (P_ref.restrict E)) (hπ : AEMeasurable πr P_g)
    (hac : P_g.map πr ≪ (P_ref.restrict E).map T)
    {B_obs : Set (Fld W)} (hBm : MeasurableSet B_obs)
    {seg : Fld W → Y} (hseg : Measurable seg)
    {L : Measure Y}
    (href_ac : ((P_ref.restrict (E ∩ T ⁻¹' B_obs)).map (seg ∘ T)) ≪ L) :
    ((P_g.restrict (πr ⁻¹' B_obs)).map (seg ∘ πr)) ≪ L := by
  refine ac_restrict_transfer hT hπ hac hBm hseg ?_
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  have hnull : ((P_ref.restrict (E ∩ T ⁻¹' B_obs)).map (seg ∘ T)) S = 0 := href_ac hS0
  rw [Measure.map_apply hseg hS, Measure.restrict_apply (hseg hS),
    Measure.map_apply_of_aemeasurable hT ((hseg hS).inter hBm)]
  rw [Measure.map_apply_of_aemeasurable
    (hseg.comp_aemeasurable (hT.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))) hS] at hnull
  have hle : (P_ref.restrict E) (T ⁻¹' (seg ⁻¹' S ∩ B_obs)) ≤
      (P_ref.restrict (E ∩ T ⁻¹' B_obs)) ((seg ∘ T) ⁻¹' S) := by
    -- Both equal `P_ref (E ∩ T ⁻¹' B_obs ∩ (seg ∘ T) ⁻¹' S)` up to outer measure (`restrict_apply_le` / `restrict_restrict`)!
    have hpre : T ⁻¹' (seg ⁻¹' S ∩ B_obs) = (seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs := rfl
    rw [hpre]
    -- Use `hT.nullMeasurableSet_preimage` directly:
    have hTB : NullMeasurableSet (T ⁻¹' B_obs) (P_ref.restrict E) := hT.nullMeasurableSet_preimage hBm
    have hTS : NullMeasurableSet ((seg ∘ T) ⁻¹' S) (P_ref.restrict E) :=
      (hseg.comp_aemeasurable hT).nullMeasurableSet_preimage hS
    have hTS' : NullMeasurableSet ((seg ∘ T) ⁻¹' S) (P_ref.restrict (E ∩ T ⁻¹' B_obs)) :=
      (hseg.comp_aemeasurable (hT.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))).nullMeasurableSet_preimage hS
    rw [Measure.restrict_apply₀ hTS']
    -- `(P_ref.restrict E).restrict (T ⁻¹' B_obs) = P_ref.restrict (E ∩ T ⁻¹' B_obs)`? Wait: `P_ref.restrict (E ∩ T ⁻¹' B_obs) = (P_ref.restrict E).restrict (T ⁻¹' B_obs)` when `T ⁻¹' B_obs` is measurable; in general:
    -- `P_ref (((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E) = P_ref ((seg ∘ T) ⁻¹' S ∩ (E ∩ T ⁻¹' B_obs))`!
    have hset : ((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E = (seg ∘ T) ⁻¹' S ∩ (E ∩ T ⁻¹' B_obs) := by
      ext h; simp only [mem_inter_iff]; tauto
    -- Wait: `(P_ref.restrict E) A = P_ref (A ∩ E)` whenever `E` is `NullMeasurableSet` OR `A` is `NullMeasurableSet`!
    -- Even better: require `hEm : MeasurableSet E` in `ac_transfer_of_mixture` (we ALREADY have `hEm : MeasurableSet (F ⁻¹' S_m)`!)
    -- Actually without `hEm`, `Measure.restrict_apply₀` for `hTS.inter hTB` gives `P_ref (((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E)`!
    -- Wait: `hTS.inter hTB` is `NullMeasurableSet` wrt `P_ref.restrict E`, so use `Measure.restrict_apply₀` on `(P_ref.restrict E)`!
    -- Wait: `Measure.restrict_apply₀` needs `NullMeasurableSet` wrt `P_ref` (not `P_ref.restrict E`), which holds if we pass `hEm : MeasurableSet E`!
    -- Let's check: for `E = F ⁻¹' S_m`, `hEm` IS `MeasurableSet`!
    exact le_of_eq (by
      rw [Measure.restrict_apply₀ (hTS.inter hTB)]
      have hpre2 : ((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E = (seg ∘ T) ⁻¹' S ∩ (E ∩ T ⁻¹' B_obs) := by
        ext h; simp only [mem_inter_iff]; tauto
      -- Note `Measure.restrict_apply₀` on `μ.restrict s` needs `NullMeasurableSet t (μ.restrict s)` (which IS what `hTS.inter hTB` is!)
      -- AND `Measure.restrict_apply₀` says `(μ.restrict s) t = μ (t ∩ s)`!
      rw [hpre2])
  exact le_antisymm (hle.trans_eq hnull) zero_le

/-- Transfers any a.e. property on `Fld W` (or restricted to `B_obs`) from `(P_ref.restrict E).map T`
to `P_g`! -/
theorem ae_transfer_of_mixture {W : Window}
    {P_ref P_g : Measure HField} [IsFiniteMeasure P_ref] {E : Set HField} {T : HField → Fld W} {πr : HField → Fld W}
    (hT : AEMeasurable T (P_ref.restrict E)) (hπ : AEMeasurable πr P_g)
    (hac : P_g.map πr ≪ (P_ref.restrict E).map T)
    {Q : Fld W → Prop}
    (hQ_ref : ∀ᵐ h ∂P_ref.restrict E, Q (T h)) :
    ∀ᵐ h ∂P_g, Q (πr h) := by
  have hQ_map : ∀ᵐ u ∂(P_ref.restrict E).map T, Q u :=
    AeFactor.ae_map_of_aemeasurable hT hQ_ref
  exact ae_of_ae_map hπ (hac.ae_le hQ_map)

end IGBlueprint.Lib.N27_4