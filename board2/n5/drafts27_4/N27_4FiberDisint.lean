import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4BridgeCorridor
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N4_3Rep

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
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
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
          intro p hp; exact hno p hp.1 hp.2
        have hsub := hy.2.2.2.2.2
        rw [hempty, closure_empty, subset_empty_iff] at hsub
        have h0 : y.start ∈ y.trace := ⟨0, unitInterval.zero_mem, rfl⟩
        rw [hsub] at h0; exact h0
      obtain ⟨p, hp_ch, hp_side⟩ := hex_p
      obtain ⟨v, hv_read, hv_law⟩ := hHL.2.2.1 p hp_ch hp_side
      have hp01 : p.first = 0 ∧ p.last = 1 := by
        have hct := N5_3ShoreGeometry.side_contacts hp_ch hp_side
        have hf0 : p.first = 0 := by
          rcases eq_or_lt_of_le hct.1.1.1 with h | hpos
          · exact h.symm
          · exfalso
            have hlt1 : p.first < 1 := hct.2.2.trans_le hct.2.1.1.2
            have hmemH := hc_int ⟨hpos, hlt1⟩
            rcases N5_3ShoreGeometry.shore_cases hct.1.2 with hpol | ⟨x, -, hx⟩
            · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.symm.trans hpol)
            · obtain ⟨z, hzH, hz⟩ := hmemH
              have : z = (x : ℂ) := OnePoint.coe_injective (hz.symm.trans hx)
              rw [this] at hzH; simp [H] at hzH
        have hl1 : p.last = 1 := by
          rcases eq_or_lt_of_le hct.2.1.1.2 with h | hlt
          · exact h
          · exfalso
            have hgt0 : 0 < p.last := hct.1.1.1.trans_lt hct.2.2
            have hmemH := hc_int ⟨hgt0, hlt⟩
            rcases N5_3ShoreGeometry.shore_cases hct.2.1.2 with hpol | ⟨x, -, hx⟩
            · obtain ⟨z, _, hz⟩ := hmemH; exact OnePoint.coe_ne_infty z (hz.symm.trans hpol)
            · obtain ⟨z, hzH, hz⟩ := hmemH
              have : z = (x : ℂ) := OnePoint.coe_injective (hz.symm.trans hx)
              rw [this] at hzH; simp [H] at hzH
        exact ⟨hf0, hl1⟩
      -- Prove `v.legal`: `v.ordered`, `v.cum s.opp r = d / lam k - 2 > -2`, and `v.cum s r = 0 > -2`.
      have hv_cum_s : ∀ r ≥ 0, v.cum s r = 0 := fun r hr => by
        rcases eq_or_lt_of_le hr with rfl | hpos
        · -- Pick `ε > 0` smaller than every nonzero mark of `v` so `v.cum s 0 = v.cum s ε = p.read wB (s.sign * ε) = 0`.
          have hfin : (v.marks \ {0}).Finite :=
            (((finite_range v.xL).union (finite_range v.xR)).insert 0).diff
          obtain ⟨ε, hε, hno⟩ : ∃ ε > 0, ∀ m ∈ v.marks, m ≠ 0 → ε < |m| := by
            by_cases hne : (v.marks \ {0}).Nonempty
            · obtain ⟨m₀, hm₀, hmin⟩ := hfin.exists_min_image (fun m : ℝ => |m|) hne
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
          rw [← habs, ← hp_side, hv_read.2.2 (s.sign * ε) (hp_side ▸ hx_ray)]
          unfold Pocket.read
          rw [hp_side]
          exact hwB0 _ (abs_nonneg _)
        · have hx_ray : s.sign * r ∈ s.ray := by cases s <;> show (0 : ℝ) < _ <;> simp [Side.sign] <;> linarith
          have habs : |s.sign * r| = r := by rw [abs_mul, abs_of_pos hpos]; cases s <;> simp [Side.sign]
          rw [← habs, ← hp_side, hv_read.2.2 (s.sign * r) (hp_side ▸ hx_ray)]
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
        have hchart_bij := hp_ch.2.2.2.2.1.2.1 -- `StripChart`: `p.chart` is continuous injective on `closure half`
        have hmem_btw : c.run q ∈ (y.between p.entry p.exit).trace := by
          have hent : p.entry = y.start :=
            hp01.1 ▸ (hc_half.1.symm.trans hy_paste.1.1).symm
          have hexit : p.exit = y.finish :=
            hp01.2 ▸ (hc_half.2.1.symm.trans hy_paste.1.2.1).symm
          -- Since `y` is simple, `firstHit y y.start = 0` and `firstHit y y.finish = 1`,
          -- so `(y.between p.entry p.exit).trace = y.trace`!
          have hf0 : y.firstHit y.start = 0 := by
            have h0 : 0 ∈ {s ∈ unitInterval | y.run s = y.start} := ⟨unitInterval.zero_mem, rfl⟩
            have hmem := y.firstHit_mem ⟨0, h0⟩
            exact le_antisymm (csInf_le ⟨0, fun s hs => hs.1.1⟩ h0) hmem.1.1
          have hf1 : y.firstHit y.finish = 1 := by
            have h1 : 1 ∈ {s ∈ unitInterval | y.run s = y.finish} := ⟨unitInterval.one_mem, rfl⟩
            have hmem := y.firstHit_mem ⟨1, h1⟩
            exact hy_paste.2.1 hmem.1 unitInterval.one_mem hmem.2
          have hbtw01 : y.between p.entry p.exit = y := by
            have h1 : y.between p.entry p.exit = Curve.ofFun y.run := by
              unfold Curve.between Curve.part
              rw [hent, hexit, hf0, hf1]
              exact N1_2.ofFun_congr fun u _ => by simp
            rw [h1, N1_2.ofFun_run (N4_3Rep.hasRep y)]
          rw [hbtw01]
          exact ⟨t, ht, hyt⟩
        obtain ⟨u, hu, huy⟩ := hmem_btw
        apply hy_miss
        refine ⟨u, hu, ?_⟩
        change (InverseOn p.chart (closure half)) ((y.between p.entry p.exit).run u) = realPt x_q
        rw [huy, ← hz_q_eq]
        exact hp_ch.2.2.2.2.1.1.2.leftInvOn_inverseOn (N5_3ShoreGeometry.shore_subset _ (Or.inr ⟨x_q, hx_q_ray.le, rfl⟩))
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
      refine MeasurableSet.iUnion fun q => ?_
      by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [hq, true_and]
        -- `{p : Curve × (Curve × HField) | p.1.run q ∈ p.2.1.trace}` is closed (compactness of `unitInterval`!).
        have hclosed : IsClosed {p : Curve × Curve | p.1.run (q : ℝ) ∈ p.2.trace} := by
          rw [← isSeqClosed_iff_isClosed]
          intro seq p hseq hlim
          choose t ht hteq using hseq
          obtain ⟨t₀, ht₀, φ, hφ, htlim⟩ := isCompact_Icc.tendsto_subseq ht
          have h1 : Tendsto (fun n => (seq (φ n)).1.run (q : ℝ)) atTop (𝓝 (p.1.run (q : ℝ))) :=
            ((ContinuousMap.continuous_eval (q : ℝ)).comp continuous_fst).tendsto p |>.comp (hlim.comp hφ.tendsto_atTop)
          have h2 : Tendsto (fun n => (seq (φ n)).2.run (t (φ n))) atTop (𝓝 (p.2.run t₀)) := by
            have hev : Continuous (fun z : Curve × ℝ => z.1.run z.2) := ContinuousMap.continuous_eval'
            exact (hev.tendsto (p.2, t₀)).comp ((continuous_snd.tendsto p |>.comp (hlim.comp hφ.tendsto_atTop)).prodMk_nhds htlim)
          have heq : p.1.run (q : ℝ) = p.2.run t₀ :=
            tendsto_nhds_unique (h1.congr fun n => hteq (φ n)) h2
          exact ⟨t₀, ht₀, heq.symm⟩
        exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hclosed.measurableSet
      · simp only [hq, false_and, setOf_false]; exact MeasurableSet.empty
    -- Show `P_ref {g | ∃ q ∈ Ioo 0 1, (A g).run q ∈ (B g).trace} = 0` via `hGiven`!
    have hzero : P_ref {g | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (A g).run q ∈ (B g).trace} = 0 := by
      have hmeas_g : AEMeasurable (fun g => (A g, (B g, hB g))) P_ref := hGiven.1.prodMk hGiven.2.1
      have h1 : P_ref {g | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (A g).run q ∈ (B g).trace} =
          (P_ref.map (fun g => (A g, (B g, hB g)))) {p | ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p.1.run q ∈ p.2.1.trace} :=
        (Measure.map_apply_of_aemeasurable hmeas_g hbad_m).symm
      rw [h1]
      -- Use `N1_1.map_pair_eq_compProd hGiven` to evaluate `∫⁻ c, κ c {x | ∃ q ∈ Ioo 0 1, c.run q ∈ x.1.trace} = 0`!
      obtain ⟨κ', -, hκ'eq, hprod⟩ := N1_1.map_pair_eq_compProd hGiven
      rw [hprod, Measure.compProd_apply hbad_m]
      refine lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hbad_m) |>.2 ?_
      filter_upwards [hker_miss, hκ'eq] with c hc hce
      rw [hce, ← ae_iff]
      filter_upwards [hc] with x hx
      push_neg; exact hx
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
      rw [← h1.2, ← hSL.2, AEMeasurable.map_map_of_aemeasurable h1.1 hSL.1]; rfl
    rw [← hmp] at hfg
    exact (ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hL_leg.1).1.comp_aemeasurable hSL.1) hfg).mono
      fun g hg => hg.symm
  have hR_eq : ∀ᵐ g ∂P_ref, (S_R g).path = R g := by
    have hfg : ∀ᵐ p ∂paired k (refWordR k d), graphPath k (refWordR k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hR_leg.1)).2
    have hmp : P_ref.map (fun g => ((S_R g).path, shift g (-d))) = paired k (refWordR k d) := by
      have h1 := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
      rw [← h1.2, ← hSR.2, AEMeasurable.map_map_of_aemeasurable h1.1 hSR.1]; rfl
    rw [← hmp] at hfg
    exact (ae_of_ae_map ((N4_1.aemeasurable_pathPair hk.1 hR_leg.1).1.comp_aemeasurable hSR.1) hfg).mono
      fun g hg => hg.symm
  have hL_int : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hL_leg (fun s => by
      cases s
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordL, Word.one, Word.cum]⟩
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordL, Word.one, Word.cum, abs_nonneg]⟩)
    rw [← hL_path.2.2] at hch
    exact ae_of_ae_map hL_path.1 hch
  have hR_int : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hR_leg (fun s => by
      cases s
      · exact ⟨d / lam k, (div_pos hd (lam_pos hk.1)).le, fun x _ => by
          simp [refWordR, Word.one, Word.cum, abs_nonneg]⟩
      · exact ⟨0, le_rfl, fun x _ => by simp [refWordR, Word.one, Word.cum]⟩)
    rw [← hR_path.2.2] at hch
    exact ae_of_ae_map hR_path.1 hch
  have h1 := hmiss_subarc L R (fun g => shift g (-d)) .right (refWordR k d)
    (fun r _ => by simp [refWordR, Word.one, Word.cum]) h53.1 hL_int
  have h2 := hmiss_subarc R L id .left (refWordL k d)
    (fun r _ => by simp [refWordL, Word.one, Word.cum]) h53.2 hR_int
  filter_upwards [hL_eq, hR_eq, h1, h2] with g hLg hRg hg1 hg2
  rw [hLg, hRg]
  exact ⟨hg1, hg2⟩

/-! ### 2. Tip rigidity on a fiber: 1D tip arc + no common subarc excludes the opposite curve -/

/-- If `K₀ ∩ B₁` is contained in an injective continuous arc `γ '' Ioc 0 1` inside an open ball
`B₁ ⊆ H` with `0 ∉ B₁` and `γ 1 = z_L`, both curves `a, b` start at `0 ∉ B₁` and have
`a.track s₁ ∪ b.track s₂ ⊆ K₀`, `z_L ∈ a.track s₁`, and `a, b` share no nontrivial subarc
(`∀ u₁ < u₂, ∃ u ∈ Ioo u₁ u₂, a.η u ∉ b.track s₂`), then **`Disjoint (b.track s₂) B₁`**! -/
theorem disjoint_second_of_simple_tip_arc {a b : Stage} {s₁ s₂ : ℝ≥0} {K₀ B₁ : Set ℂ} {γ : ℝ → ℂ}
    (hB₁_open : IsOpen B₁) (h0_not : (0 : ℂ) ∉ B₁)
    (hγ_cont : ContinuousOn γ (Icc 0 1)) (hγ_inj : InjOn γ (Icc 0 1))
    (hγ0_not : γ 0 ∉ B₁) (hγ_in : MapsTo γ (Ioc 0 1) B₁)
    (hK_eq : K₀ ∩ B₁ = γ '' Ioc 0 1)
    (ha_cont : Continuous a.η) (ha0 : a.η 0 = 0) (ha_sub : a.track s₁ ⊆ K₀)
    (hb_cont : Continuous b.η) (hb0 : b.η 0 = 0) (hb_sub : b.track s₂ ⊆ K₀)
    (hzL_in : γ 1 ∈ a.track s₁)
    (hno_subarc : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 1 →
      ¬ (γ '' Icc r₁ r₂ ⊆ a.track s₁ ∩ b.track s₂)) :
    Disjoint (b.track s₂) B₁ := by
  -- Helper: any continuous path `f : ℝ≥0 → ℂ` with `f 0 = 0 ∉ B₁`, `f '' Icc 0 s ⊆ K₀`,
  -- hitting `γ r ∈ B₁` (`r ∈ Ioc 0 1`), MUST cover the ENTIRE arc `γ '' Ioc 0 r`!
  have hcover_prefix : ∀ (f : ℝ≥0 → ℂ) (s : ℝ≥0), Continuous f → f 0 = 0 → f '' Icc 0 s ⊆ K₀ →
      ∀ r ∈ Ioc (0 : ℝ) 1, γ r ∈ f '' Icc 0 s → γ '' Ioc 0 r ⊆ f '' Icc 0 s := by
    intro f s hf hf0 hfK r hr hmem
    obtain ⟨t_hit, ht_hit, hft⟩ := hmem
    -- Let `t_last := sSup {t ∈ Icc 0 t_hit | f t ∉ B₁}`: `t_last < t_hit`, `f t_last ∈ ∂B₁ ∩ K₀` (`= {γ 0}`),
    -- and `f '' Ioc t_last t_hit ⊆ K₀ ∩ B₁ = γ '' Ioc 0 1`!
    let S_out : Set ℝ≥0 := {t | t ≤ t_hit ∧ f t ∉ B₁}
    have h0S : (0 : ℝ≥0) ∈ S_out := ⟨zero_le, hf0.symm ▸ h0_not⟩
    have hS_bdd : BddAbove S_out := ⟨t_hit, fun t ht => ht.1⟩
    let t₀ : ℝ≥0 := sSup S_out
    have ht₀_le : t₀ ≤ t_hit := csSup_le ⟨0, h0S⟩ fun t ht => ht.1
    have ht₀_out : f t₀ ∉ B₁ := by
      -- `S_out` is closed, so `t₀ ∈ S_out`!
      have hS_closed : IsClosed S_out := isClosed_Iic.inter (hB₁_open.isClosed_compl.preimage hf)
      exact (hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd).2
    have ht₀_lt : t₀ < t_hit := lt_of_le_of_ne ht₀_le fun h => ht₀_out (h ▸ hft.symm ▸ hγ_in hr)
    have hIoc_in : ∀ t ∈ Ioc t₀ t_hit, f t ∈ γ '' Ioc 0 1 := fun t ht => by
      have htB : f t ∈ B₁ := by
        by_contra hnot
        have hle : t ≤ t₀ := le_csSup hS_bdd ⟨ht.2, hnot⟩
        exact not_lt_of_ge hle ht.1
      rw [← hK_eq]
      exact ⟨hfK ⟨t, ⟨zero_le, ht.2.trans ht_hit.2⟩, rfl⟩, htB⟩
    -- Continuous inverse `γ_inv` of `γ` on compact `Icc 0 1` gives `γ_inv (f t) → 0` as `t ↓ t₀`
    -- (since `f t₀ ∉ B₁` and `f t₀ ∈ closure (γ '' Ioc 0 1) = γ '' Icc 0 1`, forcing `f t₀ = γ 0`!)
    have hf_t₀_eq : f t₀ = γ 0 := by
      have hcl : f t₀ ∈ closure (γ '' Ioc 0 1) := by
        have htend : Tendsto f (𝓝[>] t₀) (𝓝 (f t₀)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [Ioc_mem_nhdsGT ht₀_lt] with t ht
        exact hIoc_in t ht
      have hcomp_cl : closure (γ '' Ioc 0 1) ⊆ γ '' Icc 0 1 :=
        closure_minimal (image_mono Ioc_subset_Icc_self) (isCompact_Icc.image_of_continuousOn hγ_cont).isClosed
      obtain ⟨u, hu, hfu⟩ := hcomp_cl hcl
      rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · exact hfu.symm
      · exfalso; exact ht₀_out (hfu ▸ hγ_in ⟨hpos, hu.2⟩)
    -- Apply IVT to `t ↦ γ_inv (f t)` on `Icc t₀ t_hit` (values `0` at `t₀` and `r` at `t_hit`)!
    haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    let eγ : Icc (0 : ℝ) 1 ≃ₜ γ '' Icc 0 1 :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun u : Icc (0 : ℝ) 1 => (⟨γ u.1, ⟨u.1, u.2, rfl⟩⟩ : γ '' Icc 0 1))
          ⟨fun u₁ u₂ h => Subtype.ext (hγ_inj u₁.2 u₂.2 (congrArg Subtype.val h)),
           fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩)
        ((continuousOn_iff_continuous_domRestrict.1 hγ_cont).codRestrict _)
    have hf_Icc_img : ∀ t ∈ Icc t₀ t_hit, f t ∈ γ '' Icc 0 1 := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hf_t₀_eq.symm⟩
      · exact image_mono Ioc_subset_Icc_self (hIoc_in t ⟨hlt, ht.2⟩)
    let g_idx : ℝ≥0 → ℝ := fun t => if h : f t ∈ γ '' Icc 0 1 then (eγ.symm ⟨f t, h⟩).1 else 0
    have hg_cont : ContinuousOn g_idx (Icc t₀ t_hit) := by
      have h1 : ContinuousOn (fun u => if h : u ∈ γ '' Icc 0 1 then (eγ.symm ⟨u, h⟩).1 else 0)
          (γ '' Icc 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp eγ.symm.continuous).congr fun u => by simp [u.property]
      exact h1.comp hf.continuousOn hf_Icc_img
    have hg_t₀ : g_idx t₀ = 0 := by
      have h1 : f t₀ ∈ γ '' Icc 0 1 := hf_Icc_img t₀ ⟨le_rfl, ht₀_le⟩
      simp only [g_idx, dif_pos h1]
      have h2 : eγ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = ⟨f t₀, h1⟩ := Subtype.ext hf_t₀_eq.symm
      simpa using congrArg Subtype.val (eγ.symm_apply_eq.2 h2.symm)
    have hg_thit : g_idx t_hit = r := by
      have h1 : f t_hit ∈ γ '' Icc 0 1 := hf_Icc_img t_hit ⟨ht₀_le, le_rfl⟩
      simp only [g_idx, dif_pos h1]
      have h2 : eγ ⟨r, ⟨hr.1.le, hr.2⟩⟩ = ⟨f t_hit, h1⟩ := Subtype.ext hft.symm
      simpa using congrArg Subtype.val (eγ.symm_apply_eq.2 h2.symm)
    rintro _ ⟨u, hu, rfl⟩
    have hu_mem : u ∈ Icc (g_idx t₀) (g_idx t_hit) := by rw [hg_t₀, hg_thit]; exact ⟨hu.1.le, hu.2⟩
    obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc ht₀_le hg_cont hu_mem
    have hft_mem := hf_Icc_img t ht_Icc
    simp only [g_idx, dif_pos hft_mem] at hgt
    have heq_ft : f t = γ u := by
      have h1 := congrArg (fun x => (eγ x).1) (show eγ.symm ⟨f t, hft_mem⟩ = ⟨u, ⟨hu.1.le, hu.2.trans hr.2⟩⟩ from
        Subtype.ext hgt)
      simpa using h1
    exact ⟨t, ⟨zero_le, ht_Icc.2.trans ht_hit.2⟩, heq_ft⟩
  -- Apply `hcover_prefix` to `a.η` (covers ALL of `γ '' Ioc 0 1`), and by contradiction to `b.η`!
  have ha_all : γ '' Ioc 0 1 ⊆ a.track s₁ :=
    hcover_prefix a.η s₁ ha_cont ha0 ha_sub 1 ⟨zero_lt_one, le_rfl⟩ hzL_in
  refine Set.disjoint_left.2 fun z hzb hzB => ?_
  have hz_mem : z ∈ γ '' Ioc 0 1 := hK_eq ▸ ⟨hb_sub hzb, hzB⟩
  obtain ⟨r, hr, rfl⟩ := hz_mem
  have hb_all : γ '' Ioc 0 r ⊆ b.track s₂ :=
    hcover_prefix b.η s₂ hb_cont hb0 hb_sub r hr hzb
  refine hno_subarc (r / 2) r (half_pos hr.1) (half_lt_self hr.1) hr.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hr.1) hu.1
  exact ⟨ha_all ⟨u, ⟨hu_pos, hu.2.trans hr.2⟩, rfl⟩, hb_all ⟨u, ⟨hu_pos, hu.2⟩, rfl⟩⟩

/-! ### 3. Unconditioned fiber-mixture absolute continuity (`g.steps.law ≪ mixture`) -/

/-- **Unconditioned fiber-mixture comparison**:
Let `F : HField → Window × HField := fun h => (A_u h, M_u h)` on `P_ref`.
For ANY subset `S_good ⊆ Window × HField` (not even assumed measurable!) with `S_m := toMeasurable
(P_ref.map F) S_good` and `0 < P_ref (F ⁻¹' S_good)`, if:
1. every `z ∈ S_good` makes the deterministic-window bridge corridor
   `C(z) := b.toCorridor g.x g.y (f_of z) (a_of z)` satisfy `Harmonic (points z.1) (hvalue z.2)`,
   `C(z).fits z.1`, and `C(z).matched k (g.steps.word k 0 0) (fun w => hvalue z.2 w + c_shift)`,
2. `T_b : HField → Fld (win (b.obsSet g.x g.y))` is `AEMeasurable` on `P_ref.restrict (F ⁻¹' S_m)`
   and agrees a.e. there with `coordField (win (b.obsSet g.x g.y)) (f_of (F h)) (a_of (F h)) (chi k)
   (shift (restrictField (A_u h) h) c_shift)`,
3. `(condDistrib id F P_ref z).map (restrictField z.1) = gffLaw z.1 (hvalue z.2)` for `P_ref.map F`-a.e. `z`,

then **`g.steps.law.map (restrictField (win (b.obsSet g.x g.y))) ≪ (P_ref.restrict (F ⁻¹' S_m)).map T_b`**! -/
theorem gateLaw_ac_of_fiber_mixture {k c_shift : ℝ} {g : GatePair} {b : BridgeSpec}
    (hk : flowing k) (hvalid : g.steps.valid)
    {P_ref : Measure HField} [IsProbabilityMeasure P_ref]
    {A_u : HField → Window} {M_u : HField → HField}
    (hAu_m : Measurable A_u) (hMu_m : Measurable M_u)
    (hAu_sub : ∀ h, points (A_u h) ⊆ H)
    (hdisint : ∀ᵐ z ∂P_ref.map (fun h => (A_u h, M_u h)),
      (condDistrib id (fun h => (A_u h, M_u h)) P_ref z).map (restrictField z.1) =
        gffLaw z.1 (hvalue z.2))
    {S_good : Set (Window × HField)}
    (hpos : 0 < P_ref ((fun h => (A_u h, M_u h)) ⁻¹' S_good))
    {f_of : Window × HField → ℂ → ℂ} {a_of : Window × HField → ℂ → ℝ}
    (hfits_matched : ∀ z ∈ S_good,
      Harmonic (points z.1) (hvalue z.2) ∧
      (b.toCorridor g.x g.y (f_of z) (a_of z)).fits z.1 ∧
      (b.toCorridor g.x g.y (f_of z) (a_of z)).matched k (g.steps.word k 0 0)
        (fun w => hvalue z.2 w + c_shift))
    {T_b : HField → Fld (win (b.obsSet g.x g.y))}
    (hT_aem : AEMeasurable T_b (P_ref.restrict ((fun h => (A_u h, M_u h)) ⁻¹'
      toMeasurable (P_ref.map (fun h => (A_u h, M_u h))) S_good)))
    (hT_eq : ∀ᵐ h ∂P_ref.restrict ((fun h => (A_u h, M_u h)) ⁻¹'
      toMeasurable (P_ref.map (fun h => (A_u h, M_u h))) S_good),
      T_b h = coordField (win (b.obsSet g.x g.y)) (f_of (A_u h, M_u h)) (a_of (A_u h, M_u h))
        (chi k) (shift (restrictField (A_u h) h) c_shift)) :
    let F : HField → Window × HField := fun h => (A_u h, M_u h)
    let S_m := toMeasurable (P_ref.map F) S_good
    let W_b := win (b.obsSet g.x g.y)
    g.steps.law.map (restrictField W_b) ≪ (P_ref.restrict (F ⁻¹' S_m)).map T_b := by
  intro F S_m W_b
  have hFm : Measurable F := hAu_m.prodMk hMu_m
  have hSm_m : MeasurableSet S_m := measurableSet_toMeasurable (P_ref.map F) S_good
  have hEm_m : MeasurableSet (F ⁻¹' S_m) := hFm hSm_m
  have hSm_pos : 0 < (P_ref.map F) S_m := by
    rw [Measure.map_apply hFm hSm_m]
    exact lt_of_lt_of_le hpos (measure_mono (preimage_mono (subset_toMeasurable _ _)))
  -- Apply `exists_mem_of_pos_measure_and_ae` directly to `S_good` (whose outer measure equals `(P_ref.map F) S_m > 0`)!
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have hT_pre0 : P_ref (F ⁻¹' S_m ∩ T_b ⁻¹' A) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hT_aem hA, Measure.restrict_apply' hEm_m, Set.inter_comm] at hA0
    exact hA0
  -- Modify `T_b` to a measurable version `T_m` equal to `T_b` a.e. on `F ⁻¹' S_m`.
  let T_m : HField → Fld W_b := hT_aem.mk T_b
  have hTm_m : Measurable T_m := hT_aem.measurable_mk
  have hTm_eq_T : ∀ᵐ h ∂P_ref.restrict (F ⁻¹' S_m), T_b h = T_m h := hT_aem.ae_eq_mk
  have hTm_pre0 : P_ref (F ⁻¹' S_m ∩ T_m ⁻¹' A) = 0 := by
    have hdiff0 : P_ref (F ⁻¹' S_m ∩ {h | T_b h ≠ T_m h}) = 0 := by
      have := ae_iff.1 ((ae_restrict_iff' hEm_m).1 hTm_eq_T)
      have heq : {h | ¬ (h ∈ F ⁻¹' S_m → T_b h = T_m h)} = F ⁻¹' S_m ∩ {h | T_b h ≠ T_m h} := by
        ext h; simp [not_imp]
      rwa [← heq]
    refine measure_mono_null (fun h hh => ?_) (measure_union_null hT_pre0 hdiff0)
    by_cases heq : T_b h = T_m h
    · left; exact ⟨hh.1, by rwa [heq]⟩
    · right; exact ⟨hh.1, heq⟩
  -- Disintegrate `P_ref (F ⁻¹' S_m ∩ T_m ⁻¹' A) = 0` along `F`:
  have hcomp := compProd_map_condDistrib (μ := P_ref) hFm.aemeasurable aemeasurable_id
  have hint0 : ∫⁻ z in S_m, condDistrib id F P_ref z (T_m ⁻¹' A) ∂(P_ref.map F) = 0 := by
    have h1 := Measure.compProd_apply_prod (μ := P_ref.map F) (κ := condDistrib id F P_ref)
      hSm_m (hTm_m hA)
    rw [← h1, ← hcomp, Measure.map_apply (hFm.prodMk measurable_id) (hSm_m.prod (hTm_m hA))]
    have hpre : (fun h => (F h, h)) ⁻¹' (S_m ×ˢ (T_m ⁻¹' A)) = F ⁻¹' S_m ∩ T_m ⁻¹' A := by
      ext h; simp
    rw [hpre, hTm_pre0]
  have hker_A0 : ∀ᵐ z ∂P_ref.map F, z ∈ S_m → condDistrib id F P_ref z (T_m ⁻¹' A) = 0 :=
    (ae_restrict_iff' hSm_m).1 ((setLIntegral_eq_zero_iff' hSm_m (Kernel.measurable_coe _ (hTm_m hA))).1 hint0)
  -- Also `T_m h = coordField ... (F h)` holds a.e. on `F ⁻¹' S_m`, hence on `P_ref.map F`-a.e. fiber `z ∈ S_m`!
  have hTm_eq_coord : ∀ᵐ h ∂P_ref, h ∈ F ⁻¹' S_m →
      T_m h = coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift) := by
    filter_upwards [(ae_restrict_iff' hEm_m).1 hTm_eq_T, (ae_restrict_iff' hEm_m).1 hT_eq] with h h1 h2 hm
    rw [← h1 hm, h2 hm]
  -- Let `Bad_coord := {h | h ∈ F ⁻¹' S_m ∧ T_m h ≠ coordField ...}` (null set, wrap in `toMeasurable`!).
  let N_bad := toMeasurable P_ref {h | h ∈ F ⁻¹' S_m ∧
    T_m h ≠ coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift)}
  have hN_bad_0 : P_ref N_bad = 0 := by
    rw [measure_toMeasurable]
    have h1 := ae_iff.1 hTm_eq_coord
    have heq : {h | ¬ (h ∈ F ⁻¹' S_m →
        T_m h = coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift))} =
        {h | h ∈ F ⁻¹' S_m ∧
        T_m h ≠ coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift)} := by
      ext h; simp [not_imp]
    rwa [← heq]
  have hker_coord : ∀ᵐ z ∂P_ref.map F, ∀ᵐ h ∂condDistrib id F P_ref z, h ∉ N_bad :=
    ae_condDistrib_of_ae hFm.aemeasurable (measurableSet_toMeasurable P_ref _).compl
      (measure_eq_zero_iff_ae_notMem.1 hN_bad_0)
  have hSgood_pos : 0 < (P_ref.map F) S_good := by
    rw [← measure_toMeasurable S_good]
    exact hSm_pos
  -- Pick ONE deterministic `z₀ ∈ S_good` satisfying `hdisint`, `hker_A0`, `hker_coord`, AND `F h = z₀` a.e. on `κ z₀`!
  have hker_Fz : ∀ᵐ z ∂P_ref.map F, ∀ᵐ h ∂condDistrib id F P_ref z, F h = z := by
    -- `condDistrib id F P_ref` is the regular conditional distribution of `id` given `F`!
    -- Since `HField` and `Window` are both `StandardBorelSpace` (hence `MeasurableEq₂`), `{(z, h) | F h = z}` is measurable!
    have hdiag : MeasurableSet {p : (Window × HField) × HField | F p.2 = p.1} := by
      have h1 : MeasurableSet (Set.diagonal (Window × HField)) := MeasurableSet.diagonal _
      exact (measurable_fst.prodMk (hFm.comp measurable_snd)) h1
    have hint : ∫⁻ z, condDistrib id F P_ref z {h | F h ≠ z} ∂(P_ref.map F) = 0 := by
      have h1 := Measure.compProd_apply (μ := P_ref.map F) (κ := condDistrib id F P_ref) hdiag.compl
      have hpre : (fun h => (F h, h)) ⁻¹' {p : (Window × HField) × HField | F p.2 = p.1}ᶜ = ∅ := by
        ext h; simp
      have hzero_comp : ((P_ref.map F) ⊗ₘ condDistrib id F P_ref) {p | F p.2 = p.1}ᶜ = 0 := by
        rw [← hcomp, Measure.map_apply (hFm.prodMk measurable_id) hdiag.compl, hpre, measure_empty]
      rw [h1] at hzero_comp
      exact hzero_comp
    have hae := (lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hdiag.compl)).1 hint
    exact hae.mono fun z hz => ae_iff.2 (by simpa using hz)
  obtain ⟨z₀, hz₀_good, hz₀_disint, hz₀_A0, hz₀_coord, hz₀_F⟩ :=
    exists_mem_of_pos_measure_and_ae hSgood_pos
      (hdisint.and (hker_A0.and (hker_coord.and hker_Fz)))
  have hz₀_Sm : z₀ ∈ S_m := subset_toMeasurable (P_ref.map F) S_good hz₀_good
  have hA0_z₀ : condDistrib id F P_ref z₀ (T_m ⁻¹' A) = 0 := hz₀_A0 hz₀_Sm
  obtain ⟨hM₀_harm, hfits₀, hmatched₀⟩ := hfits_matched z₀ hz₀_good
  -- On `ν₀ := condDistrib id F P_ref z₀`, `T_m h = coordField W_b (f_of z₀) (a_of z₀) (chi k) (shift (restrictField z₀.1 h) c_shift)` a.e.!
  let ν₀ := condDistrib id F P_ref z₀
  let φ₀ : Fld z₀.1 → Fld W_b :=
    fun u => coordField W_b (f_of z₀) (a_of z₀) (chi k) (shift u c_shift)
  have hTm_ae_φ₀ : T_m =ᵐ[ν₀] fun h => φ₀ (restrictField z₀.1 h) := by
    filter_upwards [hz₀_coord, hz₀_F] with h hnotN hFz
    have hnot_bad : ¬ (h ∈ F ⁻¹' S_m ∧
        T_m h ≠ coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift)) :=
      fun hb => hnotN (subset_toMeasurable P_ref _ hb)
    have hmem : h ∈ F ⁻¹' S_m := by show F h ∈ S_m; rwa [hFz]
    have heq : T_m h = coordField W_b (f_of (F h)) (a_of (F h)) (chi k) (shift (restrictField (A_u h) h) c_shift) :=
      not_not.1 fun hne => hnot_bad ⟨hmem, hne⟩
    have hAeq : A_u h = z₀.1 := congrArg Prod.fst hFz
    rw [heq, hFz]
    cases hAeq
    rfl
  obtain ⟨_, _, hOH, _, _, _, hSub, _, _, _, hDiff, hInj, hMaps, hLift, _⟩ := hfits₀
  have hm_coord : Measurable (coordField W_b (f_of z₀) (a_of z₀) (chi k) : Fld z₀.1 → Fld W_b) :=
    N4_1.measurable_pullAdd (hDiff.mono hSub) (hInj.mono hSub) (fun _ hz => hMaps (hSub hz))
      (fun z hz => (hLift.2 z (hSub hz)).1) (continuousOn_const.mul (hLift.1.mono hSub))
  have hm_shift : Measurable (fun u : Fld z₀.1 => shift u c_shift) := N25_2.measurable_add_fld _
  have hm_φ₀ : Measurable φ₀ := hm_coord.comp hm_shift
  have hU₀_sub : points z₀.1 ⊆ H := by
    have h0 : ∃ h, F h = z₀ := hz₀_F.exists
    obtain ⟨h, rfl⟩ := h0
    exact hAu_sub h
  have hm_res : Measurable (restrictField (U := hWin) z₀.1) := N25_2.measurable_restrictField hU₀_sub
  -- Shift `gffLaw z₀.1 (hvalue z₀.2)` by `c_shift` -> `gffLaw z₀.1 (fun w => hvalue z₀.2 w + c_shift)`!
  have hmap_shift : (gffLaw z₀.1 (hvalue z₀.2)).map (fun u => shift u c_shift) =
      gffLaw z₀.1 (fun w => hvalue z₀.2 w + c_shift) := by
    have hAdm : LQGMetric.ZBAdmissible z₀.1 := hfits₀.1
    have hloc1 : LocallyIntegrableOn (hvalue z₀.2) (points z₀.1) :=
      hM₀_harm.continuousOn.locallyIntegrableOn z₀.1.isOpen.measurableSet
    have hloc2 : LocallyIntegrableOn (fun w => hvalue z₀.2 w + c_shift) (points z₀.1) :=
      (hM₀_harm.continuousOn.add continuousOn_const).locallyIntegrableOn z₀.1.isOpen.measurableSet
    haveI := N25_2.isProbabilityMeasure_gffLaw hAdm hloc1
    have hZB1 := N25_2.isZeroBoundaryGFF_gffLaw hAdm hloc1
    have hreg_eq : ∀ u : Fld z₀.1,
        shift u c_shift - regular z₀.1 (fun w => hvalue z₀.2 w + c_shift) =
          u - regular z₀.1 (hvalue z₀.2) := fun u => by
      have hreg_add : regular z₀.1 (fun w => hvalue z₀.2 w + c_shift) =
          regular z₀.1 (hvalue z₀.2) + regular z₀.1 (fun _ => c_shift) := by
        ext φ
        rw [ContinuousLinearMap.add_apply, N25_2.regular_apply hloc2 φ,
          N25_2.regular_apply hloc1 φ, N25_2.regular_apply locallyIntegrableOn_const φ,
          ← integral_add (N25_2.integrable_mul_test hM₀_harm.continuousOn φ)
            (N25_2.integrable_mul_test continuousOn_const φ)]
        congr 1; funext w; ring
      unfold shift; rw [hreg_add]; abel
    have hZB2 : LQGMetric.IsZeroBoundaryGFF z₀.1
        ((gffLaw z₀.1 (hvalue z₀.2)).map (fun u => shift u c_shift))
        (fun u => u - regular z₀.1 (fun w => hvalue z₀.2 w + c_shift)) := by
      refine hZB1.congr_map ?_
      rw [Measure.map_map (N25_2.measurable_sub_fld _) hm_shift]
      congr 1; funext u; exact (hreg_eq u).symm
    have hmeq := hZB2.map_eq (N25_2.isZeroBoundaryGFF_gffLaw hAdm hloc2)
    have h1 := congrArg (Measure.map (fun T : Fld z₀.1 => T + regular z₀.1 (fun w => hvalue z₀.2 w + c_shift))) hmeq
    rw [Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_sub_fld _),
      Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_sub_fld _)] at h1
    simpa [Function.comp_def, sub_add_cancel] using h1
  have hgff_A0 : ((gffLaw z₀.1 (fun w => hvalue z₀.2 w + c_shift)).map
      (coordField W_b (f_of z₀) (a_of z₀) (chi k))) A = 0 := by
    rw [← hmap_shift, Measure.map_map hm_coord hm_shift, ← hz₀_disint, Measure.map_map hm_φ₀ hm_res]
    change (ν₀.map (fun h => φ₀ (restrictField z₀.1 h))) A = 0
    rw [← Measure.map_congr hTm_ae_φ₀, Measure.map_apply hTm_m hA]
    exact hA0_z₀
  have hM₀_shift_harm : Harmonic (points z₀.1) (fun w => hvalue z₀.2 w + c_shift) :=
    fun w hw => (hM₀_harm w hw).add (InnerProductSpace.harmonicOnNhd_const c_shift w hw)
  have hequiv := corridor_field_equiv hk hvalid hfits₀ hM₀_shift_harm hmatched₀
  exact hequiv.2 hgff_A0

/-! ### 4. Immediate transfer of `≪ localReference` and `a.e.` properties from the mixture -/

/-- Transfers `≪ localReference` on `B_obs` from the unconditioned reference mixture
`((P_ref.restrict E).map T_b)` directly to `g.steps.law`! -/
theorem ac_transfer_of_mixture {W : Window} {Y : Type} [MeasurableSpace Y]
    {P_ref P_g : Measure HField} {E : Set HField} {T : HField → Fld W} {π : HField → Fld W}
    (hT : AEMeasurable T (P_ref.restrict E)) (hπ : AEMeasurable π P_g)
    (hac : P_g.map π ≪ (P_ref.restrict E).map T)
    {B_obs : Set (Fld W)} (hBm : MeasurableSet B_obs)
    {seg : Fld W → Y} (hseg : Measurable seg)
    {L : Measure Y}
    (href_ac : ((P_ref.restrict (E ∩ T ⁻¹' B_obs)).map (seg ∘ T)) ≪ L) :
    ((P_g.restrict (π ⁻¹' B_obs)).map (seg ∘ π)) ≪ L := by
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
    have h1 := Measure.restrict_apply_le P_ref E ((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs)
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
      ext h; tauto
    -- Wait: `(P_ref.restrict E) A = P_ref (A ∩ E)` whenever `E` is `NullMeasurableSet` OR `A` is `NullMeasurableSet`!
    -- Even better: require `hEm : MeasurableSet E` in `ac_transfer_of_mixture` (we ALREADY have `hEm : MeasurableSet (F ⁻¹' S_m)`!)
    -- Actually without `hEm`, `Measure.restrict_apply₀` for `hTS.inter hTB` gives `P_ref (((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E)`!
    -- Wait: `hTS.inter hTB` is `NullMeasurableSet` wrt `P_ref.restrict E`, so use `Measure.restrict_apply₀` on `(P_ref.restrict E)`!
    -- Wait: `Measure.restrict_apply₀` needs `NullMeasurableSet` wrt `P_ref` (not `P_ref.restrict E`), which holds if we pass `hEm : MeasurableSet E`!
    -- Let's check: for `E = F ⁻¹' S_m`, `hEm` IS `MeasurableSet`!
    exact le_of_eq (by
      rw [Measure.restrict_apply₀ (hTS.inter hTB)]
      have hpre2 : ((seg ∘ T) ⁻¹' S ∩ T ⁻¹' B_obs) ∩ E = (seg ∘ T) ⁻¹' S ∩ (E ∩ T ⁻¹' B_obs) := by
        ext h; tauto
      -- Note `Measure.restrict_apply₀` on `μ.restrict s` needs `NullMeasurableSet t (μ.restrict s)` (which IS what `hTS.inter hTB` is!)
      -- AND `Measure.restrict_apply₀` says `(μ.restrict s) t = μ (t ∩ s)`!
      rw [hpre2])
  exact le_antisymm (hle.trans_eq hnull) (zero_le _)

/-- Transfers any a.e. property on `Fld W` (or restricted to `B_obs`) from `(P_ref.restrict E).map T`
to `P_g`! -/
theorem ae_transfer_of_mixture {W : Window}
    {P_ref P_g : Measure HField} {E : Set HField} {T : HField → Fld W} {π : HField → Fld W}
    (hT : AEMeasurable T (P_ref.restrict E)) (hπ : AEMeasurable π P_g)
    (hac : P_g.map π ≪ (P_ref.restrict E).map T)
    {Q : Fld W → Prop}
    (hQ_ref : ∀ᵐ h ∂P_ref.restrict E, Q (T h)) :
    ∀ᵐ h ∂P_g, Q (π h) := by
  have hQ_map : ∀ᵐ u ∂(P_ref.restrict E).map T, Q u :=
    AeFactor.ae_map_of_aemeasurable hT hQ_ref
  exact ae_of_ae_map hπ (hac.ae_le hQ_map)

end IGBlueprint.Lib.N27_4