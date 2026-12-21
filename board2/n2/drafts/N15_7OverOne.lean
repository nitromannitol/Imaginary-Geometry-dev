import IGBlueprint.Lib.N15_5Accumulate
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N4_5D

/-!
# Node 15.7 (board draft): almost sure `overOne z.2` and `ae_visits_both_ends_adj`

Strict unconditional proof that:
1. For `flowing k`, `-2 < a`, `-2 < b < avoid k`, and any `0 < x`, almost every chord under
   `adjLaw k a b` visits `(x, ∞)` (`ae_visit_gt_adj`) and `(0, x)` (`ae_visit_lt_adj`).
2. For `narrow K` (`k = dual K ∈ (2, 4)`) and any `PlaneArms k (-k/2) μ`, almost surely
   `overOne z.2`: `J = incident z.2 1` satisfies
   `J.ofChord z.2 ∧ J.side = .right ∧ J.entry ∈ realPt '' Ioo 0 1 ∧ J.exit ∈ realPt '' Ioi 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

/-- Deterministic characterization of `overOne`: if `A` is a simple half-plane chord missing
`realPt 1` and visiting both `(0, 1)` and `(1, ∞)`, then `overOne A`. -/
theorem overOne_of_visits {A : Curve} (hAs : A.Simple) (hAh : halfChord A)
    (h1 : realPt 1 ∉ A.trace)
    {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv1 : 1 < v)
    (huA : u ∈ A.realTrace) (hvA : v ∈ A.realTrace) :
    overOne A := by
  let J := incident A 1
  have hJ : N9_8.ispec A 1 J :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hAs hAh.1 hAh.2.1 hAh.2.2 h1)
  have hside : J.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hJ) (by show 0 < Side.right.sign * 1; simp [Side.sign])
  have hpc := hJ.1.2.2.2.2.1.1.1.2
  have hbase_ray : J.base ⊆ J.side.physicalRay := hJ.1.2.2.2.2.2.1
  have hbase_dis : Disjoint J.base A.trace := hJ.1.2.2.2.2.2.2.1
  have hbase_conn : IsPreconnected J.base := by
    have hray : IsPreconnected J.side.physicalRay :=
      (N4_5ZE.convex_ray J.side).isPreconnected.image realPt N6_6.isEmbedding_realPt.continuous.continuousOn
    exact hray.image J.chart (hpc.mono fun _ ⟨y, _, hy⟩ => hy ▸ N9_8.realPt_mem_closure_half y)
  have hpre_conn : IsPreconnected (realPt ⁻¹' J.base) := by
    have hsub : J.base ⊆ range realPt := fun z hz => by
      obtain ⟨y, _, hy⟩ := hbase_ray hz; exact ⟨y, hy⟩
    exact (N6_6.isEmbedding_realPt.isPreconnected_image).mp
      (by rw [Set.image_preimage_eq_of_subset hsub]; exact hbase_conn)
  have hbase_sub : J.base ⊆ realPt '' Ioo u v := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := hbase_ray hz
    have hseg : Icc (min (1 : ℝ) y) (max (1 : ℝ) y) ⊆ realPt ⁻¹' J.base :=
      hpre_conn.Icc_subset
        (by rcases le_total (1 : ℝ) y with h | h <;> simp [h, hJ.2.1, hz])
        (by rcases le_total (1 : ℝ) y with h | h <;> simp [h, hJ.2.1, hz])
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle
      exact disjoint_left.1 hbase_dis
        (hseg ⟨min_le_of_right_le (not_lt.1 hle), le_max_of_le_left hu1.le⟩) huA
    · by_contra hle
      exact disjoint_left.1 hbase_dis
        (hseg ⟨min_le_of_left_le hv1.le, le_max_of_le_right (not_lt.1 hle)⟩) hvA
  have hcl_base : closure J.base ⊆ realPt '' Icc u v :=
    closure_minimal (hbase_sub.trans (image_mono Ioo_subset_Icc_self))
      (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
  have hentry_cl : J.entry ∈ closure J.base := by
    have h0cl : pt 0 ∈ closure J.side.physicalRay := by
      have : pt 0 = realPt 0 := by simp [realPt]
      rw [this]; exact N14_1.zero_mem_closure_ray J.side
    have hsub : J.side.physicalRay ⊆ closure half :=
      fun _ ⟨w, _, hw⟩ => hw ▸ N9_8.realPt_mem_closure_half w
    have hcont := hpc (pt 0) N6_6.pt_zero_mem_closure_half
    haveI : (𝓝[J.side.physicalRay] pt 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0cl
    exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
      (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
  have hexit_cl : J.exit ∈ closure J.base := by
    have h1cl : pole ∈ closure J.side.physicalRay := N14_1.pole_mem_closure_ray J.side
    have hsub : J.side.physicalRay ⊆ closure half :=
      fun _ ⟨w, _, hw⟩ => hw ▸ N9_8.realPt_mem_closure_half w
    have hcont := hpc pole N17_2Chart.pole_mem
    haveI : (𝓝[J.side.physicalRay] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1cl
    exact mem_closure_of_tendsto (hcont.mono_left (nhdsWithin_mono _ hsub))
      (eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz)
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := hcl_base hentry_cl
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := hcl_base hexit_cl
  have hrec := N6_6Rec.rec_of_simple hAs hAh.1 hAh.2.1 hAh.2.2
  have hpf_mem : J.first ∈ unitInterval := ⟨hJ.1.1, hJ.1.2.1.le.trans hJ.1.2.2.1⟩
  have hpl_mem : J.last ∈ unitInterval := ⟨hJ.1.1.trans hJ.1.2.1.le, hJ.1.2.2.1⟩
  have hpf_run : A.run J.first = realPt y₁ := hJ.1.2.2.2.2.1.1.2.1.symm.trans hy₁_eq.symm
  have hpl_run : A.run J.last = realPt y₂ := hJ.1.2.2.2.2.1.1.2.2.symm.trans hy₂_eq.symm
  have hy₁_lt_y₂ : y₁ < y₂ := by
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with heq | hgt
    · have := hAs hpf_mem hpl_mem (hpf_run.trans (by rw [heq, ← hpl_run]))
      exact hJ.1.2.1.ne this
    · have hlt := N4_5D.times_lt hAs hAh.1 hAh.2.1 hrec hpl_mem hpf_mem hpl_run hpf_run
        (by rw [abs_of_pos (hu0.trans_le hy₂.1), abs_of_pos (hu0.trans_le hy₁.1)]; exact hgt)
        (mul_nonneg (hu0.trans_le hy₂.1).le (hu0.trans_le hy₁.1).le)
      linarith [hJ.1.2.1]
  have hy₁_ne1 : y₁ ≠ 1 := fun h => h1 (by rw [← h, ← hpf_run]; exact N9_8.run_mem_trace A J.first)
  have hy₂_ne1 : y₂ ≠ 1 := fun h => h1 (by rw [← h, ← hpl_run]; exact N9_8.run_mem_trace A J.last)
  have hy₁_lt1 : y₁ < 1 := by
    by_contra hge
    have h1_lt : 1 < y₁ := lt_of_le_of_ne (not_lt.1 hge) hy₁_ne1.symm
    have hbase_le : ∀ w ∈ realPt ⁻¹' J.base, w < y₁ := by
      intro w hw
      by_contra hge'
      have hseg := hpre_conn.Icc_subset hJ.2.1 hw
      exact disjoint_left.1 hbase_dis (hseg ⟨h1_lt.le, not_lt.1 hge'⟩)
        (by change realPt y₁ ∈ A.trace; rw [← hpf_run]; exact N9_8.run_mem_trace A J.first)
    have hcl_le : closure J.base ⊆ realPt '' Icc u y₁ :=
      closure_minimal (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hbase_sub hz
        exact ⟨w, ⟨hw.1.le, (hbase_le w hz).le⟩, rfl⟩)
        (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
    obtain ⟨w, hw, hwe⟩ := hcl_le hexit_cl
    have := N4_5D.realPt_inj (hwe.trans hy₂_eq.symm)
    linarith [hw.2]
  have h1_lt_y₂ : 1 < y₂ := by
    by_contra hge
    have hy₂_lt1 : y₂ < 1 := lt_of_le_of_ne (not_lt.1 hge) hy₂_ne1
    have hbase_ge : ∀ w ∈ realPt ⁻¹' J.base, y₂ < w := by
      intro w hw
      by_contra hle'
      have hseg := hpre_conn.Icc_subset hw hJ.2.1
      exact disjoint_left.1 hbase_dis (hseg ⟨not_lt.1 hle', hy₂_lt1.le⟩)
        (by change realPt y₂ ∈ A.trace; rw [← hpl_run]; exact N9_8.run_mem_trace A J.last)
    have hcl_ge : closure J.base ⊆ realPt '' Icc y₂ v :=
      closure_minimal (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hbase_sub hz
        exact ⟨w, ⟨(hbase_ge w hz).le, hw.2.le⟩, rfl⟩)
        (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed
    obtain ⟨w, hw, hwe⟩ := hcl_ge hentry_cl
    have := N4_5D.realPt_inj (hwe.trans hy₁_eq.symm)
    linarith [hw.1]
  exact ⟨hJ.1, hside, ⟨y₁, ⟨hu0.trans_le hy₁.1, hy₁_lt1⟩, hy₁_eq⟩, ⟨y₂, h1_lt_y₂, hy₂_eq⟩⟩

/-- Almost surely under `adjLaw k a b` (`flowing k`, `-2 < a`, `-2 < b < avoid k`), for any
`x > 0` the chord visits `(0, x)`. -/
theorem ae_visit_lt_adj {k a b x : ℝ} (hk : flowing k)
    (ha : -2 < a) (hb : -2 < b) (hba : b < avoid k) (hx : 0 < x) :
    ∀ᵐ c ∂adjLaw k a b, ∃ u ∈ Ioo 0 x, u ∈ c.realTrace := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  let w := Word.adjacent a b
  have hw : w.legal := legal_adjacent ha hb
  have hgood := good_adjacent hko ha hb
  have hearly := N6_2Germ.n6_2_full k w .right hko (N5_2.ready_of_legal hw) (by
    rw [N3_2.cum_adjacent_side _ _ .right le_rfl]; exact hba)
  filter_upwards [hgood, hearly] with c ⟨_, hch⟩ he
  have hball : IsOpen (pt '' Metric.ball (0 : ℂ) x) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hpre : c.run ⁻¹' (pt '' Metric.ball (0 : ℂ) x) ∈ 𝓝 (0 : ℝ) :=
    (N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds
      (hball.mem_nhds ⟨0, Metric.mem_ball_self hx, hch.1.symm⟩)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨t, ht, u, hu, htu⟩ := he δ hδ
  have hu0 : 0 < u := by simpa [Side.ray, Side.sign] using hu
  have htd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _)
  obtain ⟨z, hzB, hze⟩ := hδ_sub htd
  have hzu : z = (u : ℂ) := OnePoint.coe_injective (hze.trans htu)
  have hux : u < x := by
    rw [hzu, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu0] at hzB
    exact hzB
  exact ⟨u, ⟨hu0, hux⟩, t, ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩, htu⟩

/-- Almost surely under `adjLaw k a b` (`flowing k`, `-2 < a`, `-2 < b < avoid k`), for any
`x > 0` the chord visits `(x, ∞)`. -/
theorem ae_visit_gt_adj {k a b x : ℝ} (hk : flowing k)
    (ha : -2 < a) (hb : -2 < b) (hba : b < avoid k) (hx : 0 < x) :
    ∀ᵐ c ∂adjLaw k a b, ∃ v ∈ Ioi x, v ∈ c.realTrace := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  let w := Word.adjacent a b
  have hw : w.legal := legal_adjacent ha hb
  have hpol := N5_3.ae_ordinary_word_polar hko hw (side := .right)
    (by show 0 < Side.right.sign * x; simp [Side.sign, hx])
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  have hS : MeasurableSet {c : Curve | ∃ v ∈ Ioi x, v ∈ c.realTrace} := by
    have heq : {c : Curve | ∃ v ∈ Ioi x, v ∈ c.realTrace} =
        ⋃ M : ℕ, {c : Curve | ∃ y ∈ Icc (x + 1 / ((M : ℝ) + 1)) (x + (M : ℝ) + 1), y ∈ c.realTrace} := by
      ext c; simp only [mem_setOf_eq, mem_Ioi, mem_iUnion]
      constructor
      · rintro ⟨v, hvx, hv⟩
        obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (sub_pos.2 hvx)
        obtain ⟨M₂, hM₂⟩ := exists_nat_gt (v - x)
        refine ⟨max M₁ M₂, v, ⟨?_, ?_⟩, hv⟩
        · have hle : 1 / ((max M₁ M₂ : ℕ) + 1 : ℝ) ≤ 1 / ((M₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (le_max_left M₁ M₂) 1)
          linarith
        · have : (M₂ : ℝ) ≤ (max M₁ M₂ : ℕ) := by exact_mod_cast le_max_right M₁ M₂
          linarith
      · rintro ⟨M, v, hvI, hv⟩
        exact ⟨v, lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / ((M : ℝ) + 1) by positivity]) hvI.1, hv⟩
    rw [heq]
    exact MeasurableSet.iUnion fun M => measurableSet_hits_Icc _ _
  rw [show adjLaw k a b = chordal k w from rfl,
    N6_3.chordal_eq_raw hk.1 hw.1 hR, ae_map_iff hpm.aemeasurable hS]
  obtain ⟨hXm, ⟨F, Bm, hEv⟩, hae⟩ := hR
  haveI := hEv.1
  have hEv2 : InteractingSLE.IsIntegratedSLEEvolution k
      InteractingSLE.LP.twoSeedXL InteractingSLE.LP.twoSeedXR (fun _ => a) (fun _ => b)
      e.law F (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) Bm (fun ω => (X ω).life) := by
    refine N1_1.evo_congr (xL' := InteractingSLE.LP.twoSeedXL) (xR' := InteractingSLE.LP.twoSeedXR)
      (ρL' := fun _ => a) (ρR' := fun _ => b) ?_ ?_ ?_ ?_ hEv.2
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
    · funext i; fin_cases i; rfl
    · funext j; fin_cases j; rfl
  have hlife := InteractingSLE.Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hk.1 hEv2 ha hb
  have hswal := InteractingSLE.RLCJ.ae_swallowed_twoSeed hk.1 ha hb hba hEv2
  have hpol' : ∀ᵐ ω ∂e.law, realPt x ∉ (Curve.ofRaw (PathMeasurable.raw (X ω))).trace := by
    rw [show adjLaw k a b = chordal k w from rfl, N6_3.chordal_eq_raw hk.1 hw.1 hR] at hpol
    exact ae_of_ae_map hpm.aemeasurable hpol
  filter_upwards [hae, hEv.2.2.2.2.2, hlife, hswal, hpol'] with ω ⟨hfr, hg⟩ hp hl hsw hxω
  obtain ⟨T, hT⟩ := hsw x hx
  have hWc : Continuous fun s : ℝ => (X ω).W s.toNNReal := hfr.1.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => (X ω).W s.toNNReal) 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hp.1
  obtain ⟨σ, ⟨hσ0, _⟩, hσ⟩ := InteractingSLE.exists_realSwallowAt hWc hW0 hx T.2 hT
  set t0 : ℝ≥0 := σ.toNNReal
  have ht0_coe : (t0 : ℝ) = σ := Real.coe_toNNReal _ hσ0.le
  have ht0_pos : 0 < t0 := by rw [← NNReal.coe_pos, ht0_coe]; exact hσ0
  have hsw0 : (X ω).toDrive.swallows x t0 := by
    refine ⟨ht0_pos.ne', by rw [hl]; exact le_top, fun hex => hσ.2.2 (ht0_coe ▸ hex),
      fun v hv => hσ.2.1 v ⟨v.2, by rw [← ht0_coe]; exact hv⟩⟩
  obtain ⟨z, hzx, hηz⟩ : ∃ y : ℝ, x ≤ y ∧ (X ω).η t0 = (y : ℂ) := by
    have hγ : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
      have h := hg.1; rwa [hl] at h
    obtain ⟨s, hs, y, hyx, hηs⟩ :=
      InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hfr.1 hp.1 hx hsw0.2.2.1
    rcases hs.lt_or_eq with hlt | rfl
    · exfalso
      obtain ⟨s₀, hs₀, -, -, hswy⟩ :=
        N15_3.first_visit_swallows hfr.1 hp.1 hg hl (hx.trans_le hyx) hηs
      obtain ⟨u, hu⟩ := hsw0.2.2.2 s₀ (hs₀.trans_lt hlt)
      have hW0' : (X ω).toDrive.realDriver 0 = 0 := by
        show (X ω).W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hp.1]
      have hAx : InteractingSLE.MartChar.RealFlow.Alive (X ω).toDrive.realDriver x s₀ :=
        N2_6.alive_of_isForwardSol s₀.2 (by rw [hW0']; exact hx) hu
      have hAy : InteractingSLE.MartChar.RealFlow.Alive (X ω).toDrive.realDriver y s₀ :=
        hAx.of_le (hfr.1.comp continuous_real_toNNReal) hyx s₀.2
      exact hswy.2.2.1 (N2_6.isForwardSol_of_alive hAy)
    · exact ⟨y, hyx, hηs⟩
  have hmem : z ∈ (Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace := by
    have hgood := PathMeasurable.good_of_generated hg
    change realPt z ∈ (Curve.ofRaw (PathMeasurable.raw (X ω))).trace
    rw [N15_3G1Cut.trace_ofRaw]
    set u : unitInterval := ⟨(t0 : ℝ) / (1 + t0), by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
    refine ⟨u, ?_⟩
    rw [PathMeasurable.raw_apply, if_pos hgood]
    have hu1 : (u : ℝ) < 1 := by
      show (t0 : ℝ) / (1 + t0) < 1; rw [div_lt_one (by positivity)]; linarith
    unfold Stage.fromTime
    rw [dif_pos hu1]
    have htu : ((u : ℝ) / (1 - (u : ℝ))).toNNReal = t0 := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (div_nonneg u.2.1 (sub_pos.2 hu1).le)]
      show ((t0 : ℝ) / (1 + t0)) / (1 - (t0 : ℝ) / (1 + t0)) = (t0 : ℝ)
      have hpos : (0 : ℝ) < 1 + t0 := by positivity
      field_simp [hpos.ne']; ring
    rw [htu, dif_pos (by rw [hl]; exact ENNReal.coe_lt_top), hηz]; rfl
  have hzne : z ≠ x := fun heq => hxω (heq ▸ hmem)
  exact ⟨z, lt_of_le_of_ne hzx hzne.symm, hmem⟩

/-- Almost every chord under `adjLaw (dual K) (-2 - (-dual K / 2)) (-dual K / 2)` satisfies `overOne`. -/
theorem ae_overOne_adj {K : ℝ} (hK : narrow K) :
    ∀ᵐ c ∂adjLaw (dual K) (-2 - (-dual K / 2)) (-dual K / 2), overOne c := by
  set k := dual K
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hr1 : -2 < -k / 2 := by linarith [dual_lt_four hK]
  have ha : -2 < -2 - (-k / 2) := neg_two_lt_neg_two_sub hK le_rfl
  have hba : -k / 2 < avoid k := by unfold avoid; linarith [dual_gt_two hK]
  let w := Word.adjacent (-2 - (-k / 2)) (-k / 2)
  have hw : w.legal := legal_adjacent ha hr1
  have hgood := good_adjacent hko ha hr1
  have hpol := N5_3.ae_ordinary_word_polar hko hw (side := .right)
    (by show 0 < Side.right.sign * 1; simp [Side.sign])
  have hlt := ae_visit_lt_adj hk ha hr1 hba one_pos
  have hgt := ae_visit_gt_adj hk ha hr1 hba one_pos
  filter_upwards [hgood, hpol, hlt, hgt] with c ⟨hcs, hch⟩ h1 ⟨u, hu, huA⟩ ⟨v, hv, hvA⟩
  exact overOne_of_visits hcs hch h1 hu.1 hu.2 hv huA hvA

/-- Almost every second coordinate under `PlaneArms (dual K) (-dual K / 2) μ` satisfies `overOne`. -/
theorem ae_overOne_snd {K : ℝ} (hK : narrow K) {μ : Measure Arms}
    (hμ : PlaneArms (dual K) (-dual K / 2) μ) :
    ∀ᵐ z ∂μ, overOne z.2 := by
  have hA := ae_overOne_adj hK
  rw [← hμ.2.1.2] at hA
  exact ae_of_ae_map hμ.2.1.1 hA

end IGBlueprint.Lib.N15_7
