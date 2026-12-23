import IGBlueprint.Lib.N79_1CovEvt
import IGBlueprint.Lib.N62_6FinQKLaw

/-!
# The corner at the exit of a pocket: for the field

`ae_exit`: almost surely, for each pocket of the line `c` from `x` with a real exit `z` near which the data are a constant between the critical heights, and for
closed sets `F`, `K` of a countable family, `F` a neighbourhood of the exit and `K` not met before the exit: there is a rational `x'` with the event `Evt` for
the line from `x'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N62_6Fin.Qk IGBlueprint.Lib.N62_6Fin

variable {p : Pocket} {c : Curve} {k : ℝ} {b : Steps} {x θ z C₁ : ℝ}

/-- Far base points have real points near the exit. -/
theorem atReal_exit (hp : p.ofChord c) (hz : p.exit = realPt z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ p.side.ray, M < |w| → |p.atReal w - z| < δ := by
  have h0 : p.exit = c.run p.last := hp.2.2.2.2.1.1.2.2
  have hF : pt '' ball (z:ℂ) δ ∈ 𝓝 (c.run p.last) := by
    rw [← h0, hz]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨R, hR⟩ := exit_radius hp hF
  refine ⟨max R 1, by positivity, fun w hw hM => ?_⟩
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  obtain ⟨ζ, h1, h2⟩ := hR (w:ℂ) (N5_2Fin.ray_closure_half p.side (subset_closure ⟨w, hw, rfl⟩)) (by
    rw [Complex.norm_real]; exact (le_max_left _ _).trans_lt hM)
  have h3 : p.chart (realPt w) = realPt (p.atReal w) := hS w hw
  have h4 : ζ = (p.atReal w : ℂ) := OnePoint.coe_injective (h2.trans h3)
  rw [h4, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact h1

/-- The data near a real point where the steps are constant. -/
theorem heights_const (hk : 0 < k) (hb : b.valid) {w : ℝ} (hw : w ≠ 0) (h : ∀ᶠ y in 𝓝 (w + x), b.value y = C₁) :
    (b.word k x θ).heights k w = C₁ + θ * chi k := by
  obtain ⟨h1, h2⟩ := lims_of_eventually h
  have hm : w ∉ (b.word k x θ).marks := by
    rw [N5_2Fin.word_marks hb, h1, h2]; simpa using hw
  rw [N5_2Fin.word_heights hk hb x θ hm, h2]

/-- Words read where the data are a constant between the critical heights are ready. -/
theorem ready_const (hk : 0 < k) (hb : b.valid) {v : ℝ} (hC : |C₁ + θ * chi k| < lam k) (h : ∀ᶠ y in 𝓝 v, b.value y = C₁) : (b.word k v θ).ready := by
  obtain ⟨h1, h2⟩ := lims_of_eventually h
  have hl : 0 < lam k := (abs_nonneg _).trans_lt hC
  refine ready_of_cum (N5_2.word_ordered b k v θ) fun s => ?_
  have h3 := cum_out hk hb v θ s le_rfl
  have h4 : outL b.value s (s.sign * 0 + v) = C₁ := by
    rw [mul_zero, zero_add]; cases s <;> simp [outL, Side.select, h1, h2]
  rw [h4] at h3
  obtain ⟨h5, h6⟩ := abs_lt.1 hC
  cases s <;> simp only [Side.sign] at h3 <;> by_contra hn <;> rw [not_lt] at hn <;> nlinarith

/-- The exit condition. -/
def Ext (b : Steps) (k x θ : ℝ) (F K : Set Sph) (c : Curve) : Prop :=
  ∃ p : Pocket, p.ofChord c ∧ p.last < 1 ∧ (∀ r ∈ Ico 0 p.last, c.run r ∉ K) ∧ F ∈ 𝓝 (c.run p.last) ∧
    ∃ z ∈ p.side.ray, p.exit = realPt z ∧ ∃ C₁, |C₁ + θ * chi k| < lam k ∧ ∀ᶠ y in 𝓝[≠] (z + x), b.value y = C₁

theorem ae_ext (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) {F K : Set Sph} (hF : IsClosed F) (hK : IsClosed K) :
    ∀ᵐ z ∂paired k (b.word k x θ), Ext b k x θ F K z.1 → ∃ v : ℚ, (b.word k v θ).ready ∧
      Evt (v - x) F K z.1 (graphPath k (b.word k v θ) (shiftField (v - x) z.2)) := by
  have hk0 := hk.1
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  have hD : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have Φ : ∀ v : {v : ℚ // (b.word k v θ).ready}, Fam k (b.word k v θ) := fun v => (nonempty_fam h41 v.2).some
  obtain ⟨hl1, hl2⟩ := law_line hk hb x θ
  have hπ : IsProbabilityMeasure (paired k (b.word k x θ)) := by
    rw [← hl2]; exact (Measure.isProbabilityMeasure_map_iff hl1).2 inferInstance
  have hgood : ∀ᵐ z ∂paired k (b.word k x θ), ∀ v : {v : ℚ // (b.word k v θ).ready}, (Φ v).good (shiftField (v - x) z.2) := by
    refine ae_all_iff.2 fun v => ?_
    have h1 := (Φ v).ae_good hk0 (N5_2.word_ordered b k v θ)
    have hshift : ((b.word k x θ).field k).map (shiftField (v - x)) = (b.word k v θ).field k := by
      rw [← (law_mvf hk hb x θ).2, ← (law_mvf hk hb v θ).2,
        AEMeasurable.map_map_of_aemeasurable (measurable_shiftField _).aemeasurable (law_mvf hk hb x θ).1]
      exact congrArg (fun f => b.law.map f) (funext fun h => (mvf_shift k x v θ h).symm)
    rw [← hshift] at h1
    have h2 := ae_of_ae_map (measurable_shiftField _).aemeasurable h1
    rw [← N37_3.paired_snd hk0 hw.1] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  obtain ⟨κ, hκ, hκf⟩ := N4_5ConditionalAll.C2 ⟨hk0, hk.2.le⟩ hw
  have hκg := ae_kernel_pair hκ hgood
  have hSm : MeasurableSet {z : Curve × HField | ∃ v : ℚ, (b.word k v θ).ready ∧ Evt (v - x) F K z.1 (graphPath k (b.word k v θ) (shiftField (v - x) z.2))} := by
    have e : {z : Curve × HField | ∃ v : ℚ, (b.word k v θ).ready ∧ Evt (v - x) F K z.1 (graphPath k (b.word k v θ) (shiftField (v - x) z.2))} =
        ⋃ v : ℚ, ⋃ _ : (b.word k v θ).ready, (fun z : Curve × HField => (z.1, graphPath k (b.word k v θ) (shiftField (v - x) z.2))) ⁻¹'
          {z : Curve × Curve | Evt (v - x) F K z.1 z.2} := by ext z; simp
    rw [e]
    exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
      (measurable_fst.prodMk (((N15_6.fieldGraph_graphPath hk0 (N5_2.word_ordered b k v θ)).1.comp (measurable_shiftField _)).comp measurable_snd))
        (measurableSet_evt _ hF hK)
  refine ae_of_given_on (F := Prod.fst) (G := Prod.snd) hκ hSm (A := Ext b k x θ F K) ?_
  filter_upwards [hκf, hκg, hκ.2.2.2.1] with c h1 h2 h3
  rintro ⟨p, hp, hl, hKc, hFp, z, hzr, hz, C₁, hC, hC₁⟩
  have := h3
  -- the data near the exit
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC₁)
  obtain ⟨M, hM, hMz⟩ := atReal_exit hp hz hδ
  have hnear : ∀ w ∈ p.side.ray, M < |w| → ∀ᶠ y in 𝓝 (p.atReal w + x), b.value y = C₁ := fun w hw hMw =>
by
    have h1 : p.atReal w + x ≠ z + x := by
      intro h
      have h3 : realPt (p.atReal w) = c.run p.last := by rw [add_right_cancel h, ← hz]; exact hp.2.2.2.2.1.1.2.2
      exact disjoint_left.1 hp.2.2.2.2.2.2.1 (base_atReal hp hw) (h3 ▸ mem_image_of_mem _ ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩)
    have h2 : p.atReal w + x ∈ ball (z + x) δ := by rw [mem_ball, Real.dist_eq]; simpa using hMz w hw hMw
    filter_upwards [isOpen_ball.mem_nhds h2, isOpen_ne.mem_nhds h1] with y h3 h4 using hball h3 h4
  have hne : C₁ + θ * chi k ≠ p.side.sign * lam k := by
    intro h; rw [h] at hC
    have hl0 : 0 < lam k := (abs_nonneg _).trans_lt hC
    have e : |p.side.sign * lam k| = lam k := by rw [abs_mul, abs_of_pos hl0]; cases p.side <;> simp [Side.sign]
    exact absurd hC (by rw [e]; exact lt_irrefl _)
  have hFl : FlankWord p.side.opp 1 (wor p.side k (C₁ + θ * chi k)) := by
    have := wor_flank (φ := 0) (c₀ := C₁ + θ * chi k) hp hk0 (by simpa using hC)
    simpa using this
  choose a ha0 han v hv using fun n : ℕ => exists_base hp x (max (n:ℝ) M)
  have hsn : ∀ n, |p.side.sign * a n| = a n := fun n => by rw [abs_mul, abs_of_pos (ha0 n)]; cases p.side <;> simp [Side.sign]
  have hvr : ∀ n, (b.word k (v n) θ).ready := fun n => by
    have h := hnear _ (sign_mem p.side (ha0 n)) (by rw [hsn]; exact (le_max_right _ _).trans_lt (han n))
    rw [hv n, sub_add_cancel] at h
    exact ready_const hk0 hb hC h
  obtain ⟨R, hR⟩ := exit_radius hp hFp
  have hconst : ∀ w ∈ p.side.ray, M < |w| → (pst hp (b.word k x θ) k).value w = C₁ + θ * chi k := by
    intro w hw hMw
    have e : (pst hp (b.word k x θ) k).value w = (b.word k x θ).heights k (p.atReal w) := ite_eq_left hw
    rw [e]
    exact heights_const hk0 hb (atReal_ne hp hw) (hnear w hw hMw)
  have hG := h1.1 p ⟨hp, Or.inl hl⟩
  filter_upwards [exit_kernel hp hk h41 hb hM hne hFl hconst ha0 (tendsto_atTop_mono (fun n => ((le_max_left _ _).trans_lt (han n)).le) tendsto_natCast_atTop_atTop)
    hv hvr (fun n => Φ ⟨v n, hvr n⟩) hG (fun n => by filter_upwards [h2] with h hh using hh ⟨v n, hvr n⟩)] with h hh
  obtain ⟨n, hn⟩ := hh R
  exact ⟨v n, hvr n, evt_of_rch hp hKc hR hn⟩

/-- **The corner at the exit**, for the field. -/
theorem ae_exit (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) {𝓕 𝓚 : Set (Set Sph)} (h𝓕 : 𝓕.Countable) (hcl : ∀ F ∈ 𝓕, IsClosed F)
    (h𝓚 : 𝓚.Countable) (hclK : ∀ K ∈ 𝓚, IsClosed K) :
    ∀ᵐ h ∂b.law, ∀ F ∈ 𝓕, ∀ K ∈ 𝓚, Ext b k x θ F K (chd b k x θ h) → ∃ v : ℚ, (b.word k v θ).ready ∧ Evt (v - x) F K (chd b k x θ h) (chd b k v θ h) := by
  obtain ⟨hl1, hl2⟩ := law_line hk hb x θ
  refine (ae_ball_iff h𝓕).2 fun F hF => (ae_ball_iff h𝓚).2 fun K hK => ?_
  have h1 := ae_ext hk hb hw (hcl F hF) (hclK K hK)
  rw [← hl2] at h1
  filter_upwards [ae_of_ae_map hl1 h1] with h h2 hE
  obtain ⟨v, h3, h4⟩ := h2 hE
  refine ⟨v, h3, ?_⟩
  rw [← mvf_shift] at h4
  exact h4

end IGBlueprint.Lib.N79_1Cov
