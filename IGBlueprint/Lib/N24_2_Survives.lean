import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N24_2_HistRecord

/-! Survival of a compact set is read from the stopped driver, and it lasts a little longer. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (dyad)

/-- The survivor test for one closed ball, applied to the stopped code. -/
theorem survive_ball (z : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ≥0) (x : Run)
    (hv : (decodeRadial x.1).valid) (hl : (decodeRadial x.1).life = ⊤) :
    (N21_2.residualCert (closedBall z δ) s (decodeRadial (hist s x)) ∧
        z ∈ radialDomain (decodeAngle (InteractingSLE.Sec2.Assembly.enc
          (decodeRadial (hist s x)).W)) s) ↔
      closedBall z δ ⊆ (decodeRadial x.1).dom s := by
  set r := decodeRadial x.1 with hr
  set r' := decodeRadial (hist s x) with hr'
  have hc : Continuous r.W := (decodeRadial_continuous x.1).1
  have hc' : Continuous r'.W := (decodeRadial_continuous (hist s x)).1
  have hW : r'.W = fun u => r.W (min s u) :=
    decodeAngle_enc (hc.comp (continuous_const.min continuous_id))
  have heq : ∀ d : ℝ≥0, d ≤ s → EqOn r.W r'.W (Iic d) := by
    intro d hd u hu
    rw [hW]
    simp only [min_eq_right ((mem_Iic.1 hu).trans hd)]
  have hgen : ∀ d : ℝ≥0, diskGenerated r.W d := fun d =>
    hv.2 d (hl.symm ▸ ENNReal.coe_lt_top)
  have htip : ∀ d : ℝ≥0, d ≤ s → N20_1T.tipM d r'.W = N20_1T.tipM d r.W := fun d hd => by
    rw [N27_1.DiskCongr.tipM_congr hc' (heq d hd) (hgen d), N20_1T.tipM_eq hc (hgen d)]
  have hres : N21_2.residualCert (closedBall z δ) s r' ↔
      N21_2.residualCert (closedBall z δ) s r := by
    unfold N21_2.residualCert
    refine and_congr_right fun _ => exists_congr fun n => forall_congr' fun m =>
      forall_congr' fun k => forall_congr' fun hd => ?_
    rw [htip _ hd]
  rw [hres, decodeAngle_enc hc', ← N27_1.DiskCongr.radialDomain_congr (heq s le_rfl),
    N21_2.residualCert_iff (isCompact_closedBall z δ) s hv hl hc]
  have hdom : r.dom s = connectedComponentIn (r.residual s) 0 := (hgen s).2.2.2.2.2
  change (closedBall z δ ⊆ r.residual s ∧ z ∈ r.dom s) ↔ _
  constructor
  · rintro ⟨hB, hz⟩
    rw [hdom] at hz ⊢
    have h := (convex_closedBall z δ).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self hδ) hB
    rwa [← connectedComponentIn_eq hz] at h
  · intro h
    rw [hdom] at h
    exact ⟨h.trans (connectedComponentIn_subset _ _), hdom.symm ▸ h (mem_closedBall_self hδ)⟩

theorem exists_rat_ball {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : ℚ × ℚ × ℚ, z ∈ ball (⟨(i.1 : ℝ), (i.2.1 : ℝ)⟩ : ℂ) (i.2.2 : ℝ) ∧
      closedBall (⟨(i.1 : ℝ), (i.2.1 : ℝ)⟩ : ℂ) (i.2.2 : ℝ) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - (q : ℝ) / 4 < z.re + q / 4 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - (q : ℝ) / 4 < z.im + q / 4 by linarith)
  have hd : dist z (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) < q := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(z - (⟨(a : ℝ), (b : ℝ)⟩ : ℂ)).re| ≤ q / 4 := by
      rw [Complex.sub_re, abs_le]
      constructor <;> simp only [] <;> linarith
    have h2 : |(z - (⟨(a : ℝ), (b : ℝ)⟩ : ℂ)).im| ≤ q / 4 := by
      rw [Complex.sub_im, abs_le]
      constructor <;> simp only [] <;> linarith
    linarith
  refine ⟨(a, b, q), hd, fun w hw => hsub ?_⟩
  rw [mem_closedBall] at hw ⊢
  have h := dist_triangle w (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) z
  rw [dist_comm (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) z] at h
  simp only [] at hw
  linarith

theorem survive_code (K : Set ℂ) (hk : IsCompact K) (s : ℝ≥0) :
    ∃ E : Set RadialCode, MeasurableSet E ∧
      ∀ x : Run, (decodeRadial x.1).valid → (decodeRadial x.1).life = ⊤ →
        (hist s x ∈ E ↔ K ⊆ (decodeRadial x.1).dom s) := by
  set c : ℚ × ℚ × ℚ → ℂ := fun i => ⟨(i.1 : ℝ), (i.2.1 : ℝ)⟩ with hcdef
  set ρ : ℚ × ℚ × ℚ → ℝ := fun i => (i.2.2 : ℝ) with hρdef
  set S : ℚ × ℚ × ℚ → Set RadialCode := fun i =>
    {d | N21_2.residualCert (closedBall (c i) (ρ i)) s (decodeRadial d)} ∩
      {d | c i ∈ radialDomain (decodeAngle (InteractingSLE.Sec2.Assembly.enc
        (decodeRadial d).W)) s} with hSdef
  have hSm : ∀ i, MeasurableSet (S i) := fun i => by
    refine (measurable_decodeRadial (N21_2.measurableSet_residualCert _ _)).inter ?_
    have h : Measurable fun d : RadialCode =>
        ((InteractingSLE.Sec2.Assembly.enc (decodeRadial d).W, s, c i) : DiskFlowInput) :=
      ((measurable_encodeRadial.comp measurable_decodeRadial).fst).prodMk
        (measurable_const.prodMk measurable_const)
    exact h measurableSet_diskSurvives
  refine ⟨{d | ∃ F : Finset {i : ℚ × ℚ × ℚ // 0 ≤ ρ i}, K ⊆ (⋃ i ∈ F, ball (c i.1) (ρ i.1)) ∧
    ∀ i ∈ F, d ∈ S i.1}, ?_, fun x hv hl => ?_⟩
  · simp only [Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
    exact MeasurableSet.iUnion fun F => (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hSm i.1)
  have hball : ∀ i : {i : ℚ × ℚ × ℚ // 0 ≤ ρ i},
      (hist s x ∈ S i.1 ↔ closedBall (c i.1) (ρ i.1) ⊆ (decodeRadial x.1).dom s) := fun i =>
    survive_ball (c i.1) i.2 s x hv hl
  constructor
  · rintro ⟨F, hF, h⟩ z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hz)
    exact (hball i).1 (h i hi) (ball_subset_closedBall hzi)
  · intro h
    have hc : Continuous (decodeRadial x.1).W := (decodeRadial_continuous x.1).1
    have hO : IsOpen ((decodeRadial x.1).dom s) :=
      RadGen.isOpen_radialDomain (RadSew.contW hc s)
    set U : {i : ℚ × ℚ × ℚ // 0 ≤ ρ i} → Set ℂ := fun i =>
      if closedBall (c i.1) (ρ i.1) ⊆ (decodeRadial x.1).dom s then ball (c i.1) (ρ i.1)
      else ∅ with hU
    have hUo : ∀ i, IsOpen (U i) := fun i => by
      rw [hU]
      simp only []
      split
      · exact isOpen_ball
      · exact isOpen_empty
    have hcov : K ⊆ ⋃ i, U i := by
      intro z hz
      obtain ⟨i, hi, hsub⟩ := exists_rat_ball hO (h hz)
      have hρ0 : 0 ≤ ρ i := dist_nonneg.trans (mem_ball.1 hi).le
      refine mem_iUnion.2 ⟨⟨i, hρ0⟩, ?_⟩
      rw [hU]
      simp only []
      rw [if_pos (show closedBall (c i) (ρ i) ⊆ (decodeRadial x.1).dom s from hsub)]
      exact hi
    obtain ⟨F, hF⟩ := hk.elim_finite_subcover U hUo hcov
    refine ⟨F.filter fun i => closedBall (c i.1) (ρ i.1) ⊆ (decodeRadial x.1).dom s,
      fun z hz => ?_, fun i hi => (hball i).2 (Finset.mem_filter.1 hi).2⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hz)
    by_cases hg : closedBall (c i.1) (ρ i.1) ⊆ (decodeRadial x.1).dom s
    · rw [hU] at hzi
      simp only [] at hzi
      rw [if_pos hg] at hzi
      exact mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, hg⟩, hzi⟩
    · rw [hU] at hzi
      simp only [] at hzi
      rw [if_neg hg] at hzi
      exact hzi.elim

theorem survive_later {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    {K : Set ℂ} (hk : IsCompact K) {s : ℝ≥0} (hs : K ⊆ r.dom s) :
    ∃ t : ℝ≥0, s < t ∧ K ⊆ r.dom t := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨s + 1, lt_add_of_pos_right s one_pos, empty_subset _⟩
  have hgen : ∀ d : ℝ≥0, diskGenerated r.W d := fun d =>
    hv.2 d (hl.symm ▸ ENNReal.coe_lt_top)
  have hdom : ∀ d : ℝ≥0, r.dom d = connectedComponentIn (r.residual d) 0 := fun d =>
    (hgen d).2.2.2.2.2
  set U := r.dom s with hUdef
  have hO : IsOpen U := RadGen.isOpen_radialDomain (RadSew.contW hc s)
  have h0res : (0 : ℂ) ∈ r.residual s := by
    have h := hs hz₀
    rw [hUdef, hdom] at h
    exact connectedComponentIn_nonempty_iff.1 ⟨z₀, h⟩
  have h0U : (0 : ℂ) ∈ U := by
    rw [hUdef, hdom]
    exact mem_connectedComponentIn h0res
  have hUc : IsConnected U := ⟨⟨0, h0U⟩, by
    rw [hUdef, hdom]
    exact isPreconnected_connectedComponentIn⟩
  have hUp : IsPathConnected U := hO.isConnected_iff_isPathConnected.1 hUc
  have hpiece : ∀ z : K, ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧
      L ⊆ U ∧ (0 : ℂ) ∈ L ∧ ball (z : ℂ) ε ⊆ L := by
    rintro ⟨z, hz⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hs hz))
    have hj := hUp.joinedIn 0 h0U z (hs hz)
    set γ := hj.somePath with hγ
    have hγU : range γ ⊆ U := range_subset_iff.2 hj.somePath_mem
    refine ⟨ε, hε, range γ ∪ closedBall z ε,
      (isCompact_range γ.continuous).union (isCompact_closedBall _ _), ?_,
      union_subset hγU hsub, Or.inl ⟨0, γ.source⟩,
      ball_subset_closedBall.trans subset_union_right⟩
    exact IsPreconnected.union z ⟨1, γ.target⟩ (mem_closedBall_self hε.le)
      (isPreconnected_range γ.continuous) (convex_closedBall z ε).isPreconnected
  choose ε hε L hLc hLp hLU h0L hbL using hpiece
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover (fun z : K => ball (z : ℂ) (ε z))
    (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hε _)⟩
  set M : Set ℂ := ⋃₀ insert {0} (L '' (F : Set K)) with hM
  have hMc : IsCompact M := by
    refine Set.Finite.isCompact_sUnion ((F.finite_toSet.image L).insert _) ?_
    rintro A (rfl | ⟨z, -, rfl⟩)
    · exact isCompact_singleton
    · exact hLc z
  have hMp : IsPreconnected M := by
    refine isPreconnected_sUnion 0 _ ?_ ?_
    · rintro A (rfl | ⟨z, -, rfl⟩)
      · exact mem_singleton _
      · exact h0L z
    · rintro A (rfl | ⟨z, -, rfl⟩)
      · exact isPreconnected_singleton
      · exact hLp z
  have hMU : M ⊆ U := by
    refine sUnion_subset ?_
    rintro A (rfl | ⟨z, -, rfl⟩)
    · exact singleton_subset_iff.2 h0U
    · exact hLU z
  have h0M : (0 : ℂ) ∈ M := mem_sUnion.2 ⟨{0}, mem_insert _ _, mem_singleton _⟩
  have hKM : K ⊆ M := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hF hz)
    exact mem_sUnion.2 ⟨L y, mem_insert_of_mem _ (mem_image_of_mem L hy), hbL y hzy⟩
  have hMres : M ⊆ r.residual s := by
    refine hMU.trans ?_
    rw [hUdef, hdom]
    exact connectedComponentIn_subset _ _
  have htip : Continuous r.tip := by
    have h := hv.1
    rw [hl] at h
    simpa only [ENNReal.coe_lt_top, setOf_true, continuousOn_univ] using h
  have hVo : IsOpen (r.tip ⁻¹' Mᶜ) := hMc.isClosed.isOpen_compl.preimage htip
  have hsV : s ∈ r.tip ⁻¹' Mᶜ := fun h => (hMres h).2 ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hVo s hsV
  set t : ℝ≥0 := s + Real.toNNReal (e / 2) with ht
  have hst : s < t := lt_add_of_pos_right s (Real.toNNReal_pos.2 (half_pos he))
  have htc : (t : ℝ) = s + e / 2 := by
    rw [ht, NNReal.coe_add, Real.coe_toNNReal _ (half_pos he).le]
  refine ⟨t, hst, hKM.trans ?_⟩
  rw [hdom t]
  refine hMp.subset_connectedComponentIn h0M fun w hw => ⟨(hMres hw).1, ?_⟩
  rintro ⟨u, hu, rfl⟩
  rcases le_or_gt u s with h | h
  · exact (hMres hw).2 ⟨u, ⟨zero_le, h⟩, rfl⟩
  · have h1 : (u : ℝ) ≤ t := by exact_mod_cast hu.2
    have h2 : (s : ℝ) < u := by exact_mod_cast h
    have h3 : u ∈ ball s e := by
      rw [mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 h2)]
      linarith
    exact hball h3 hw

end IGBlueprint.Lib.N24_2
