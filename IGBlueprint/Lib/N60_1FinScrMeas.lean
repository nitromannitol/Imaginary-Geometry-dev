import IGBlueprint.Lib.N60_1FinScrDet
import IGBlueprint.Lib.N15_3Good

/-!
# Node 60.1: a measurable form of the screen

`Screened c x pole` quantifies over components. `Scr x` is the same with rational times and finite chains of rational balls. It is
measurable, implies `Screened c x pole`, and follows from it for a curve which meets the pole only at its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_3P (rball rUnion farPt Adm farReg)

/-- The chain `s` hits the trace up to `q`. -/
def Hits (c : Curve) (q : ℝ) (s : Finset (ℚ × ℚ × ℚ)) : Prop := ∃ b ∈ s, ¬ Disjoint (c.part 0 q).trace (pt '' rball b)

def Scr (x : ℝ) : Set Curve :=
  {c | ∀ p q : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) < 1 → (∃ u ∈ Icc (0 : ℝ) p, c.run u = realPt x) →
    ∃ R0 n : ℕ, ∀ R : ℕ, R0 ≤ R → ∀ s : Finset (ℚ × ℚ × ℚ), s ∈ Adm x n R → Hits c q s}

theorem measurableSet_scr (x : ℝ) : MeasurableSet (Scr x) := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun p : ℚ => Measurable.forall fun q : ℚ => ?_)
  by_cases h : 0 ≤ (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) < 1
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, forall_const]
    refine Measurable.imp (measurableSet_setOf.1 (N15_3R.measurableSet_hit le_rfl h1 (h2.le.trans h3.le) _)) ?_
    refine Measurable.exists fun R0 => Measurable.exists fun n => Measurable.forall fun R => Measurable.imp measurable_const ?_
    refine Measurable.forall fun s => Measurable.imp measurable_const ?_
    refine Measurable.exists fun b => Measurable.and measurable_const ?_
    refine Measurable.not (measurableSet_setOf.1 ?_)
    have hm : Measurable fun c : Curve => c.part 0 (q : ℝ) := N17_2Step.measurable_part measurable_const measurable_const
    exact hm (N15_3P.measurableSet_disjoint (N15_3P.isCompact_rball b))
  · have e : ∀ c : Curve, (0 ≤ (p : ℝ) → (p : ℝ) < q → (q : ℝ) < 1 → (∃ u ∈ Icc (0 : ℝ) p, c.run u = realPt x) →
        ∃ R0 n : ℕ, ∀ R : ℕ, R0 ≤ R → ∀ s : Finset (ℚ × ℚ × ℚ), s ∈ Adm x n R → Hits c q s) ↔ True :=
      fun c => iff_true_intro fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    simp only [e]
    exact measurable_const

/-- A compact set without the pole lies in a ball. -/
theorem ball_of_compact {T : Set Sph} (hT : IsCompact T) (hp : pole ∉ T) : ∃ R0 : ℕ, T ⊆ pt '' closedBall (0 : ℂ) R0 := by
  have h1 : IsCompact (pt ⁻¹' T) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hT ?_
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := h1.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ⟨n, fun q hq => ?_⟩
  induction q using OnePoint.rec with
  | infty => exact absurd hq hp
  | coe z => exact ⟨z, closedBall_subset_closedBall hn (hr hq), rfl⟩

theorem far_sub {T : Set Sph} {R0 R : ℕ} (hT : T ⊆ pt '' closedBall (0 : ℂ) R0) (hR : R0 ≤ R) : pt '' farReg R ⊆ half \ T := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨⟨z, hz.1, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy, e⟩ := hT h
  have e' : y = z := OnePoint.coe_injective e
  rw [e', mem_closedBall, dist_zero_right] at hy
  have h2 : (R : ℝ) < ‖z‖ := hz.2
  have h3 : (R0 : ℝ) ≤ R := by exact_mod_cast hR
  linarith

/-- The component next to the pole contains the far region. -/
theorem far_mem {T V : Set Sph} {R0 R : ℕ} (hT : T ⊆ pt '' closedBall (0 : ℂ) R0) (hR : R0 ≤ R) (hV : IsComp (half \ T) V)
    (hp : pole ∈ closure V) : pt (farPt R) ∈ V := by
  obtain ⟨z, hz, rfl⟩ := hV
  have hN : IsOpen ((pt '' closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 _⟩
  obtain ⟨q, hqN, hqU⟩ := mem_closure_iff.1 hp _ hN (by rintro ⟨y, -, hy⟩; exact OnePoint.coe_ne_infty y hy)
  obtain ⟨y, hyH, rfl⟩ := (connectedComponentIn_subset _ _ hqU).1
  have hyR : (R : ℝ) < ‖y‖ := by
    by_contra h
    exact hqN ⟨y, by rw [mem_closedBall, dist_zero_right]; exact not_lt.1 h, rfl⟩
  exact N15_3P.sub_comp rfl ((N15_3P.isPreconnected_farReg (Nat.cast_nonneg R)).image _ OnePoint.continuous_coe.continuousOn)
    (far_sub hT hR) ⟨y, ⟨hyH, hyR⟩, rfl⟩ hqU ⟨_, N15_3P.farPt_mem R, rfl⟩

theorem pole_far {R : ℕ} : pole ∈ closure (pt '' farReg R) := by
  have h1 : Tendsto (fun n : ℕ => farPt (R + n)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [N15_3P.norm_farPt]; push_cast; linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have h2 : Tendsto (fun n : ℕ => pt (farPt (R + n))) atTop (𝓝 pole) :=
    (OnePoint.tendsto_coe_infty.mono_left (by rw [coclosedCompact_eq_cocompact])).comp h1
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ⟨(N15_3P.farPt_mem (R + n)).1, ?_⟩, rfl⟩)
  rw [N15_3P.norm_farPt]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem isOpen_comp {T V : Set Sph} (hT : IsClosed T) (hV : IsComp (half \ T) V) : IsOpen V := by
  obtain ⟨z, -, rfl⟩ := hV
  exact (HydroBdry.isRegion_half'.1.sdiff hT).connectedComponentIn

theorem isConn_comp {T V : Set Sph} (hV : IsComp (half \ T) V) : IsConnected V := by
  obtain ⟨z, hz, rfl⟩ := hV
  exact isConnected_connectedComponentIn_iff.2 hz

theorem compact_part (c : Curve) (u v : ℝ) : IsCompact (c.part u v).trace := N37_3.isCompact_trace _

theorem screened_of_scr {x : ℝ} {c : Curve} (h : c ∈ Scr x) : Screened c x pole := by
  intro s hs t ht hst hsx hpt V hV hVp hVx
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hst
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  have hp0 : 0 ≤ (p : ℝ) := hs.1.trans hp1.le
  have hq0 : 0 ≤ (q : ℝ) := hp0.trans hq1.le
  have hq1' : (q : ℝ) < 1 := hq2.trans_le ht.2
  obtain ⟨R0, n, hR⟩ := h p q hp0 hq1 hq1' ⟨s, ⟨hs.1, hp1.le⟩, hsx⟩
  have hTT : (c.part 0 q).trace ⊆ (c.part 0 t).trace := by
    rw [N15_1.trace_part c le_rfl hq0 hq1'.le, N15_1.trace_part c le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc_right hq2.le)
  obtain ⟨R1, hR1⟩ := ball_of_compact (compact_part c 0 t) hpt
  have hfar := far_mem hR1 (le_max_right R0 R1) hV hVp
  have hVo := isOpen_comp (compact_part c 0 t).isClosed hV
  have hVc := isConn_comp hV
  have hVs : V ⊆ half \ (c.part 0 t).trace := by obtain ⟨z, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hVr : pt '' (pt ⁻¹' V) = V := image_preimage_eq_of_subset fun q hq => by obtain ⟨y, -, rfl⟩ := (hVs hq).1; exact ⟨y, rfl⟩
  have hDo : IsOpen (pt ⁻¹' V) := hVo.preimage OnePoint.continuous_coe
  have hDc : IsPreconnected (pt ⁻¹' V) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    exact hVr.symm ▸ hVc.isPreconnected
  have hnb : pt '' ball (x : ℂ) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (realPt x) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨x, mem_ball_self (by positivity), rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyV⟩ := mem_closure_iff_nhds.1 hVx _ hnb
  obtain ⟨σ, h1, h2, h3, h4⟩ := N15_3P.chain_of_open hDo hDc hyV hfar
  have hA : σ ∈ Adm x n (max R0 R1) :=
    ⟨h1, fun z hz => N1_1.pt_mem_half_iff.1 (hVs (h2 hz)).1, h4, y, h3, by rw [← dist_eq_norm]; exact hy⟩
  obtain ⟨b, hb, hbd⟩ := hR _ (le_max_left _ _) σ hA
  refine hbd (Set.disjoint_left.2 ?_)
  rintro _ hz ⟨z, hzb, rfl⟩
  exact (hVs (h2 (mem_iUnion₂.2 ⟨b, hb, hzb⟩))).2 (hTT hz)

theorem scr_of_screened {x : ℝ} {c : Curve} (h : Screened c x pole) (hpe : N15_3P.PoleEnd c) : c ∈ Scr x := by
  rintro p q hp0 hpq hq1 ⟨u, hu, hux⟩
  have hq0 : 0 ≤ (q : ℝ) := hp0.trans hpq.le
  have hpt : pole ∉ (c.part 0 q).trace := by
    rw [N15_1.trace_part c le_rfl hq0 hq1.le]
    rintro ⟨v, hv, e⟩
    exact hpe v ⟨hv.1, hv.2.trans_lt hq1⟩ e
  obtain ⟨R0, hR0⟩ := ball_of_compact (compact_part c 0 q) hpt
  have hfs := far_sub hR0 le_rfl
  have hf0 : pt (farPt R0) ∈ pt '' farReg R0 := ⟨_, N15_3P.farPt_mem R0, rfl⟩
  set V := connectedComponentIn (half \ (c.part 0 q).trace) (pt (farPt R0)) with hVd
  have hV : IsComp (half \ (c.part 0 q).trace) V := ⟨_, hfs hf0, rfl⟩
  have hfV : pt '' farReg R0 ⊆ V :=
    ((N15_3P.isPreconnected_farReg (Nat.cast_nonneg R0)).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn hf0 hfs
  have hVp : pole ∈ closure V := closure_mono hfV pole_far
  have hx := h u ⟨hu.1, hu.2.trans (hpq.le.trans hq1.le)⟩ q ⟨hq0, hq1.le⟩ (hu.2.trans_lt hpq) hux hpt V hV hVp
  have hN : pt ⁻¹' (closure V)ᶜ ∈ 𝓝 (x : ℂ) :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨R0, n, fun R hR s hs => ?_⟩
  obtain ⟨h1, h2, h3, y, h4, h5⟩ := hs
  by_contra hno
  unfold Hits at hno
  push Not at hno
  have hsub : pt '' rUnion s ⊆ half \ (c.part 0 q).trace := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
    exact ⟨⟨z, h2 hz, rfl⟩, fun hzT => Set.disjoint_left.1 (hno b hb) hzT ⟨z, hzb, rfl⟩⟩
  have hsV := N15_3P.sub_comp hVd (h1.image _ OnePoint.continuous_coe.continuousOn) hsub ⟨_, h3, rfl⟩ (far_mem hR0 hR hV hVp)
  exact hεs (show y ∈ ball (x : ℂ) ε by rw [mem_ball, dist_eq_norm]; exact h5.trans hn) (subset_closure (hsV ⟨y, h4, rfl⟩))

end IGBlueprint.Lib.N60_1Fin
