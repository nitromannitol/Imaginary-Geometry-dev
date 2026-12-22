import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N16_1FinMatch

/-!
# Node 16.1: no fold is impossible at the critical total weight

If the chord with the weights `b` and `K-6-b` has no fold, its future after the first visit of `-x` misses
`(-x,0)`.  In the pocket of the left boundary this future is a fixed chord read up to the first visit of
`-1/x`; it misses the positive axis up to this visit, for every `x = 1/n`.  Then it misses the positive axis,
against `short_hits`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N15_5Fin (Open join join_eq)
open IGBlueprint.Lib.N5_2 (rawOf)

attribute [-instance] curveTopology

open InteractingSLE (leftSideOf)

local notation "I" => unitInterval

variable {A X F : Curve} {p : Pocket} {ψ : SphereMap} {U : Region} {x ℓ u : ℝ}

theorem run_closed (hF : halfChord F) {t : ℝ} (ht : t ∈ I) : F.run t ∈ closure half := hF.2.2 ⟨t, ht, rfl⟩

theorem run_ends (hF : halfChord F) : F.run 0 = pt 0 ∧ F.run 1 = pole := ⟨hF.1, hF.2.1⟩

theorem mem_I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem mem_I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-- **The reading in the pocket.** -/
theorem miss_join (hB : Banks X x ψ U ℓ) (hx : 0 < x) (hℓ : 0 < ℓ) (hA : Open .left A)
    (hin : A.trace ⊆ turn x '' X.trace)
    (hoff : ∀ z ∈ leftSideOf A.finiteTrace, pt z ∉ turn x '' X.trace) :
    ∃ u > 0, ∀ F, halfChord F →
      (∀ y, 0 < y → y < x →
        realPt (-y) ∉ ((((F.map (dilation u)).through {realPt (-ℓ)}).map (mob ℓ⁻¹)).map ψ).trace) →
      Miss ((join .left (A, F)).through {realPt (-x⁻¹)}) := by
  obtain ⟨p, hp⟩ := hA.exists_spec
  have hfit := (N3_2.wallChart_and_fit hp).2
  obtain ⟨u, hu, he⟩ := banks_match hB hx hℓ hA hin hoff hfit
  have hpc : ContinuousOn p.chart (closure half) := hfit.ext.2
  have hψc : ContinuousOn ψ (closure half) := hB.chart.1.2
  refine ⟨u, hu, fun F hF hF' v hv hm => ?_⟩
  have hdc := N61_1.continuous_dilation hu.ne'
  have hGc : ContinuousOn (p.chart ∘ F.run) I :=
    hpc.comp (N1_2.continuousOn_run F) fun t ht => run_closed hF ht
  have hDc : ContinuousOn (dilation u ∘ F.run) I := hdc.comp_continuousOn (N1_2.continuousOn_run F)
  have hGL : 0 < Curve.clock (rawOf (p.chart ∘ F.run)) 1 := by
    refine clock_of_ne hGc mem_I0 mem_I1 fun h => ?_
    have h1 := hfit.inj (run_closed hF mem_I0) (run_closed hF mem_I1) h
    rw [(run_ends hF).1, (run_ends hF).2] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hDL : 0 < Curve.clock (rawOf (dilation u ∘ F.run)) 1 := by
    refine clock_of_ne hDc mem_I0 mem_I1 fun h => ?_
    have h1 := (mob_dilation hu).bij.1 h
    rw [(run_ends hF).1, (run_ends hF).2] at h1
    exact OnePoint.coe_ne_infty _ h1
  rw [join_eq hp hF] at hm
  have hne : realPt v ≠ realPt (-x⁻¹) := fun h => by
    have h1 := N15_5Fin.realPt_injective h
    have h2 := inv_pos.2 hx
    linarith
  obtain ⟨t, ht, h1, h2⟩ := of_mem_through hGc hGL hne hm
  have key : ∀ z ∈ closure half, turn x (ψ (mob ℓ⁻¹ (dilation u z))) = p.chart z := he
  -- the point of the stop
  have h3 : ∀ s ∈ I, s < t → (dilation u ∘ F.run) s ≠ realPt (-ℓ) := by
    intro s hs hst h
    refine h2 s hs hst ?_
    show p.chart (F.run s) = _
    rw [← key _ (run_closed hF hs), show dilation u (F.run s) = realPt (-ℓ) from h,
      mob_blow (neg_ne_zero.2 hℓ.ne') (by rw [mul_neg, inv_mul_cancel₀ hℓ.ne', add_neg_cancel]),
      hB.chart.2.2, turn_pole]
  have h4 : dilation u (F.run t) ∈ ((F.map (dilation u)).through {realPt (-ℓ)}).trace :=
    mem_through_of hDc hDL ht rfl h3
  have h5 : ((F.map (dilation u)).through {realPt (-ℓ)}).trace ⊆ closure half := by
    rw [trace_through]
    rintro _ ⟨s, hs, rfl⟩
    have h6 : (F.map (dilation u)).run s ∈ (F.map (dilation u)).trace :=
      ⟨s, ⟨hs.1, hs.2.trans (ft_mem _ _).2⟩, rfl⟩
    rw [N6_3Fin.map_trace_of hdc] at h6
    obtain ⟨w, hw, h7⟩ := h6
    rw [← h7]
    exact (mob_dilation hu).closed (hF.2.2 hw)
  have hmc := continuous_mob ℓ⁻¹
  have h8 : (((F.map (dilation u)).through {realPt (-ℓ)}).map (mob ℓ⁻¹)).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of hmc]
    rintro _ ⟨w, hw, rfl⟩
    exact (mob_mob ℓ⁻¹).closed (h5 hw)
  -- the point of the axis
  have hxi := inv_pos.2 hx
  set y := (v + x⁻¹)⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 (by linarith)
  have hyx : y < x := by
    rw [hy, inv_lt_comm₀ (by linarith) hx]
    linarith
  refine hF' y hy0 hyx ?_
  rw [N19_2.trace_map_eq h8 hψc, N6_3Fin.map_trace_of hmc]
  refine ⟨_, ⟨_, h4, rfl⟩, (mob_turn x).bij.1 ?_⟩
  rw [key _ (run_closed hF ht), turn_real x (neg_ne_zero.2 hy0.ne')]
  rw [show p.chart (F.run t) = realPt v from h1]
  congr 1
  rw [inv_neg, neg_neg, hy, inv_inv]
  ring

/-- **All initial pieces miss the positive axis.** -/
theorem miss_all (hA : Open .left A) (hF : halfChord F) (hF1 : ∀ t ∈ I, F.run t = pole → t = 1)
    (h : ∀ n : ℕ, Miss ((join .left (A, F)).through {realPt (-((n : ℝ) + 1))})) : Miss (join .left (A, F)) := by
  obtain ⟨p, hp⟩ := hA.exists_spec
  have hfit := (N3_2.wallChart_and_fit hp).2
  have hpc : ContinuousOn p.chart (closure half) := hfit.ext.2
  have hGc : ContinuousOn (p.chart ∘ F.run) I :=
    hpc.comp (N1_2.continuousOn_run F) fun t ht => run_closed hF ht
  have hGL : 0 < Curve.clock (rawOf (p.chart ∘ F.run)) 1 := by
    refine clock_of_ne hGc mem_I0 mem_I1 fun h => ?_
    have h1 := hfit.inj (run_closed hF mem_I0) (run_closed hF mem_I1) h
    rw [(run_ends hF).1, (run_ends hF).2] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hends := N3_2.free_ends hA.2.2 hA.1 hA.2.1 hp.1 (N15_5Fin.spec_side hp)
  have hpp : p.chart pole = pole := hends.2
  rw [join_eq hp hF] at h ⊢
  intro v hv hm
  rw [show (F.map p.chart).trace = (p.chart ∘ F.run) '' I from N5_2.trace_ofFun hGc] at hm
  obtain ⟨t, ht, hte⟩ := hm
  have hs : ∀ n : ℕ, ∃ s ∈ I, s < t ∧ (p.chart ∘ F.run) s = realPt (-((n : ℝ) + 1)) := by
    intro n
    by_contra hn
    push Not at hn
    exact h n v hv (mem_through_of hGc hGL ht hte hn)
  choose s hsI hst hse using hs
  obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := s) (s := Icc 0 t)
    fun n => ⟨(hsI n).1, (hst n).le⟩
  have haI : a ∈ I := ⟨ha.1, ha.2.trans ht.2⟩
  have h1 : Tendsto (fun n => (p.chart ∘ F.run) (s (φ n))) atTop (𝓝 ((p.chart ∘ F.run) a)) :=
    (hGc a haI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hsI _⟩)
  have h2 : Tendsto (fun n : ℕ => realPt (-(((φ n : ℕ) : ℝ) + 1))) atTop (𝓝 pole) := by
    refine (N9_3Fin.tendsto_realPt (l := atBot) tendsto_abs_atBot_atTop).comp (tendsto_neg_atTop_atBot.comp ?_)
    have h7 : Tendsto (fun n => ((φ n : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact h7
  have h3 : (p.chart ∘ F.run) a = pole := by
    refine tendsto_nhds_unique h1 ?_
    simpa only [hse] using h2
  have h4 : F.run a = pole := by
    refine hfit.inj (run_closed hF haI) N4_5.pole_mem_closure_half ?_
    rw [hpp]; exact h3
  have h5 := hF1 a haI h4
  have h6 : t = 1 := le_antisymm ht.2 (h5 ▸ ha.2)
  rw [h6] at hte
  rw [show (p.chart ∘ F.run) 1 = p.chart (F.run 1) from rfl, (run_ends hF).2, hpp] at hte
  exact OnePoint.coe_ne_infty _ hte.symm

/-! ### The contradiction -/

theorem ae_end {K l r : ℝ} (hK : 0 < K) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw K l r, ∀ t ∈ I, c.run t = pole → t = 1 := by
  filter_upwards [ae_nice hK (N3_2.ordered_adj l r), ae_halfChord hK hl hr] with c h1 h2 t ht hte
  obtain ⟨a, ha, rfl⟩ := h1 h2.2.1
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) ha.clock_pos ⟨t, ht⟩
  have hsu : a.path.run t = PathMeasurable.raw a u := by
    rw [← N42_1Fin.run_Phi' ha.clock_pos u, hu, ha.path_eq]
  rcases tauI_cases u with rfl | ⟨T, rfl⟩
  · rw [N4_3Rep.Phi_one _ ha.clock_pos] at hu
    exact congrArg Subtype.val hu.symm
  · rw [hsu, ha.raw_tau] at hte
    exact absurd hte (OnePoint.coe_ne_infty _)

theorem measurableSet_event (n : ℕ) : MeasurableSet
    {z : Curve × Curve | Miss ((join .left z).through {realPt (-((n : ℝ) + 1))})} :=
  ((N37_3.measurable_through isClosed_singleton).comp (N15_5Fin.measurable_join .left)) measurableSet_miss

/-- **The future of a chord without a fold.** -/
theorem future_miss {K b x : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (hx : 0 < x)
    (hNF : ∀ᵐ c ∂adjLaw K b (K - 6 - b), ¬ Fold 0 c) :
    ∀ᵐ c ∂adjLaw K b (K - 6 - b), ∃ ψ U ℓ, 0 < ℓ ∧ Banks (c.through {realPt (-x)}) x ψ U ℓ ∧
      ∀ᵐ F ∂adjLaw K b 0, ∀ y, 0 < y → y < x →
        realPt (-y) ∉ (((F.through {realPt (-ℓ)}).map (mob ℓ⁻¹)).map ψ).trace := by
  have hc : crit K = K / 2 - 4 := rfl
  have h4 := hK.1
  have hK0 : 0 < K := by linarith
  have ha : -2 < K - 6 - b := by linarith
  have hvis : ∀ᵐ c ∂adjLaw K b (K - 6 - b), realPt (-x) ∈ c.trace := by
    filter_upwards [ae_visit hK hb hb' ha] with c h
    exact h _ (by linarith)
  have h1 := rst_ae hK0 hb ha hx hvis
    (p := fun z => ∀ y, 0 < y → y < x → realPt (-y) ∉ z.2.trace) (by
      filter_upwards [hvis, hNF, ae_halfChord hK0 hb ha] with c h1 h2 h3
      exact tail_miss h3 h1 h2)
  filter_upwards [h1] with c h2
  obtain ⟨s, t, ⟨hf, hseg, hm⟩, hd⟩ := h2
  have hav : avoid K ≤ K - 6 - b := by
    show K / 2 - 2 ≤ _
    linarith
  obtain ⟨U, hU⟩ := banks hf.good hf.pos hx hf.at_ hf.first (alive_of_miss hf.good (hm hav) t)
  refine ⟨segChart (s.segment t), U, ell s t, hf.ell_pos, ?_, ?_⟩
  · rw [show c.through {realPt (-x)} = (stopAt x).cut c from rfl, ← hseg]
    exact hU
  · rw [← off_law hK hb hb' hf.ell_pos, ← hseg] at hd
    have hmth : Measurable fun c : Curve => (c.through {realPt (-(ell s t))}).map (mob (ell s t)⁻¹) :=
      (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
    exact ae_of_ae_map hmth.aemeasurable hd

/-- **The chord with the critical total weight has a fold.** -/
theorem fold_crit {K b : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) :
    ¬ ∀ᵐ c ∂adjLaw K b (K - 6 - b), ¬ Fold 0 c := by
  intro hNF
  have hK0 : 0 < K := by linarith [hK.1]
  have hk : 0 < 16 / K := by positivity
  have hr := armR_mem hK hb hb'
  have hfl : flowing (16 / K) := by
    refine ⟨hk, ?_⟩
    rw [div_lt_iff₀ hK0]
    linarith [hK.1]
  have hP0 := N3_2.prob_adj hK0 b 0
  apply short_hits hK hb hb'
  have hev : ∀ n : ℕ, ∀ᵐ A ∂adjLaw (16 / K) (-2 - armR K b) (armR K b), ∀ᵐ F ∂adjLaw K b 0,
      Miss ((join .left (A, F)).through {realPt (-((n : ℝ) + 1))}) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 hn
    obtain ⟨Ω, _, P, _, c, A, hc, hA, hcl, hAl, hL⟩ := joint_turn hK hb hb' hx
    have hS : MeasurableSet {A : Curve | ∀ᵐ F ∂adjLaw K b 0,
        Miss ((join .left (A, F)).through {realPt (-((n : ℝ) + 1))})} := by
      have h1 := measurable_measure_prodMk_left (ν := adjLaw K b 0) (measurableSet_event n).compl
      exact h1 (measurableSet_singleton 0)
    rw [← hAl]
    refine (ae_map_iff hA hS).2 ?_
    have h2 := future_miss hK hb hb' hx hNF
    rw [← hcl] at h2
    have h3 := N15_5Fin.open_ae hfl ⟨hr.1, hr.2.le⟩
    rw [← hAl] at h3
    have h10' := ae_halfChord hK0 hb (show -2 < K - 6 - b by
      have h11 : crit K = K / 2 - 4 := rfl
      linarith [hK.1])
    rw [← hcl] at h10'
    filter_upwards [ae_of_ae_map hc h2, ae_of_ae_map hA h3, hL, ae_of_ae_map hc h10'] with ω h4 h5 h6 h10
    obtain ⟨ψ, U, ℓ, hℓ, hB, hF⟩ := h4
    set X := (c ω).through {realPt (-((n : ℝ) + 1)⁻¹)} with hX
    have htr : ((X.map (mob (((n : ℝ) + 1)⁻¹)⁻¹)).map exchange).trace = turn ((n : ℝ) + 1)⁻¹ '' X.trace := by
      rw [N6_3Fin.map_trace_of mob_exchange.cont, N6_3Fin.map_trace_of (continuous_mob _), image_image]
      rfl
    have hoff : ∀ z ∈ leftSideOf (A ω).finiteTrace, pt z ∉ turn ((n : ℝ) + 1)⁻¹ '' X.trace := by
      intro z hz hm
      rw [← htr] at hm
      exact (Set.eq_empty_iff_forall_notMem.1 h6.2) z ⟨hm, hz⟩
    have hin : (A ω).trace ⊆ turn ((n : ℝ) + 1)⁻¹ '' X.trace := by
      intro q hq
      induction q using OnePoint.rec with
      | infty =>
        refine ⟨pt 0, ?_, turn_zero _⟩
        have h7 : X.start = pt 0 := (N31_6.start_part (c ω) 0 _).trans h10.1
        exact h7 ▸ N9_8.run_mem_trace X 0
      | coe z =>
        rw [← htr]
        exact h6.1 hq
    obtain ⟨u, hu, hj⟩ := miss_join hB hx hℓ h5 hin hoff
    filter_upwards [ae_halfChord hK0 hb (by norm_num : (-2 : ℝ) < 0), ae_dil hK0 hu hF] with F h8 h9
    have := hj F h8 h9
    rwa [inv_inv] at this
  filter_upwards [ae_all_iff.2 hev, N15_5Fin.open_ae hfl ⟨hr.1, hr.2.le⟩] with A h1 h2
  filter_upwards [ae_all_iff.2 h1, ae_halfChord hK0 hb (by norm_num : (-2 : ℝ) < 0),
    ae_end hK0 hb (by norm_num : (-2 : ℝ) < 0)] with F h3 h4 h5
  exact miss_all h2 h4 h5 h3

end IGBlueprint.Lib.N16_1Fin
