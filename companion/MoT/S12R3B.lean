import IGBlueprint.Lib.N78_Thn
import MoT.S12R3A
import MoT.S12R2C

/-! # 12-R3, second part: a forced chord is covered by arcs with summable shadows

On a window of times on which all gaps to the force points are bounded below, the driver is Brownian under an
equivalent law (`N78_1Window.window_bm`), and the later piece of the trace is a conformal image of a piece of
an ordinary trace (`N78_1Join.loewner_join`). Countably many windows cover all times at which the chord is in
the open half-plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.RS (CPath canonBM toCPath measurable_toCPath isBrownianReal_canonBM exists_good_version0)
open QuantumZipper (sleTrace IsSimpleChord)
open scoped NNReal ENNReal Real

namespace MoT.S12R3

/-- The Brownian trace of 12-R2, on any probability space. -/
theorem ae_trace' {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, IsSimpleChord (sleTrace κ B ω) ∧ ∀ T : ℚ, 0 < T → ∃ F, S12R2.Slit (sleTrace κ B ω) T F := by
  obtain ⟨B', hm, hc, -, hB', hae⟩ := exists_good_version0 hB
  have hM := measurable_toCPath hm hc
  have : IsProbabilityMeasure (P.map (toCPath B' hc)) := by infer_instance
  have h := ae_of_ae_map hM.aemeasurable
    (S12R2.ae_trace hκ hκ4 (isBrownianReal_canonBM hB'.toIsPreBrownianReal hm hc))
  filter_upwards [h, hae] with ω h1 h2
  have e : sleTrace κ canonBM (toCPath B' hc ω) = sleTrace κ B ω := by
    rw [QuantumZipper.RS.sleTrace_toCPath]
    unfold sleTrace QuantumZipper.drive
    simp only [h2]
  rw [e] at h1
  exact ⟨h1.1, h1.2.2⟩

/-- **On a window with separated force points the trace is covered.** -/
theorem window_cov {k : ℝ} (hk : 0 < k) (hk4 : k < 4) (w : Word) (e : Experiment) (X : e.space → Stage)
    (hR : Runs k w e.law X) (q q' : ℝ≥0) (hq : q < q') (m n : ℕ) :
    ∀ᵐ ω ∂e.law, ∀ T : ℝ≥0, T ≤ n → q' ≤ T → (T : ℝ≥0∞) < (X ω).life →
      (∀ u ∈ Icc q T, Lib.N78_Thn.Apart w (X ω) m u) → Cov ((X ω).η '' Icc q' T) := by
  obtain ⟨Q, hQ, hac, β, hβ, hae⟩ := Lib.N78_1Window.window_bm k hk w e X hR q m n
  obtain ⟨-, ⟨F, B, -, hE⟩, hfg⟩ := hR
  filter_upwards [hae, hac.ae_le (Lib.N78_Thn.sle_in hk hk4.le hβ), hac.ae_le (ae_trace' hk hk4 hβ), hfg,
    hE.2.2.2.2] with ω h1 h2 h3 h4 h5 T hTn hqT hTl hgap
  obtain ⟨hγ, hγH, hβc, hβ0⟩ := h2
  have hqT' : q ≤ T := hq.le.trans hqT
  obtain ⟨f, hfd, hfi, hf⟩ := Lib.N78_1Join.loewner_join (X ω) h4.2 h4.1.1 h5.1 q T hqT' hTl
    (fun t => Real.sqrt k * β t ω) (continuous_const.mul hβc) (by simp [hβ0]) (h1 T hTn hqT' hTl hgap)
    (fun t : ℝ≥0 => sleTrace k β ω t) hγ hγH
  refine (cov_image h3.1 h3.2 hfd hfi).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have hqt : q ≤ t := hq.le.trans ht.1
  have h0 : 0 < t - q := tsub_pos_of_lt (hq.trans_le ht.1)
  refine ⟨_, ⟨((t - q : ℝ≥0) : ℝ), NNReal.coe_pos.2 h0, rfl⟩, ?_⟩
  have := hf (t - q) h0 (tsub_le_tsub_right ht.2 q)
  rw [add_tsub_cancel_of_le hqt] at this
  exact this.symm

/-- **Countably many windows**: the part of the trace of a run in the open half-plane, before the lifetime,
is covered. -/
theorem run_cov {k : ℝ} (hk : 0 < k) (hk4 : k < 4) (w : Word) (e : Experiment) (X : e.space → Stage)
    (hR : Runs k w e.law X) (hgood : ∀ᵐ ω ∂e.law, X ω ∈ Lib.StrongMarkov.GoodSt) :
    ∀ᵐ ω ∂e.law, Cov ((X ω).η '' {t : ℝ≥0 | (X ω).η t ∈ IGBlueprint.H}) := by
  have hwin : ∀ᵐ ω ∂e.law, ∀ q q' : ℚ, (q : ℝ).toNNReal < (q' : ℝ).toNNReal → ∀ m n : ℕ, ∀ T : ℝ≥0,
      T ≤ n → (q' : ℝ).toNNReal ≤ T → (T : ℝ≥0∞) < (X ω).life →
      (∀ u ∈ Icc (q : ℝ).toNNReal T, Lib.N78_Thn.Apart w (X ω) m u) →
      Cov ((X ω).η '' Icc (q' : ℝ).toNNReal T) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases h : (q : ℝ).toNNReal < (q' : ℝ).toNNReal
    · exact (ae_all_iff.2 fun m => ae_all_iff.2 fun n => window_cov hk hk4 w e X hR _ _ h m n).mono
        fun ω hω _ => hω
    · exact ae_of_all _ fun _ h' => absurd h' h
  filter_upwards [hgood, hR.2.2, Lib.N78_1Gap.gap_ne k w e X hR, hwin] with ω h1 h2 h3 h4
  have hlife : (X ω).life = ⊤ := h1.2.1
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life := fun t => by rw [hlife]; exact ENNReal.coe_lt_top
  -- the good windows
  let I := {i : ℚ × ℚ × ℚ // Cov ((X ω).η '' Icc (i.2.1 : ℝ).toNNReal (i.2.2 : ℝ).toNNReal)}
  refine (Cov.iUnion fun i : I => i.2).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have htH : (0 : ℝ) < ((X ω).η t).im := ht
    rw [h, h2.2.1.1] at htH
    simp at htH
  obtain ⟨m, hm⟩ := Lib.N78_Thn.exists_apart (w := w) h2.1.1 h2.1.2.1 (h3 t (hlt t) ht)
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ ⟨t + 1, lt_add_one t⟩).1 hm
  obtain ⟨q', -, g1, g2⟩ := (NNReal.lt_iff_exists_rat_btwn l t).1 hl
  obtain ⟨q, -, g3, g4⟩ := (NNReal.lt_iff_exists_rat_btwn l _).1 g1
  obtain ⟨T, -, g5, g6⟩ := (NNReal.lt_iff_exists_rat_btwn t r).1 hr
  obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ).toNNReal
  have hC := h4 q q' g4 m n _ hn (g2.trans g5).le (hlt _) fun u hu =>
    hlr ⟨g3.trans_le hu.1, hu.2.trans_lt g6⟩
  exact mem_iUnion.2 ⟨⟨(q, q', T), hC⟩, t, ⟨g2.le, g5.le⟩, rfl⟩

/-- **The part of a forced chord in the open half-plane is covered by countably many arcs with summable
shadows**, and the chord is in the closed half-plane. -/
theorem chord_cov {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, Cov (c.finiteTrace ∩ IGBlueprint.H) ∧ ∀ z ∈ c.finiteTrace, 0 ≤ z.im := by
  have hw := Lib.N7_1.legal_adj hl hr
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := Lib.ExtMillerWu.exists_std_run hk.1 hw.1
  have hX := hRun.1
  obtain ⟨F, B, hP, -⟩ := hRun.2.1
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ Lib.StrongMarkov.GoodSt := by
    have := Lib.N6_5Fin.ae_goodSt_legal hk.1 hw
    rw [← hlaw] at this
    exact ae_of_ae_map hX.aemeasurable this
  refine Lib.ExtMillerWu.chordal_map hX hlaw hgood hstd hP
    (p := fun c => Cov (c.finiteTrace ∩ IGBlueprint.H) ∧ ∀ z ∈ c.finiteTrace, 0 ≤ z.im) ?_
  filter_upwards [run_cov hk.1 hk.2 _ e X hRun hgood, hRun.2.2] with ω h1 h2
  refine ⟨h1.mono ?_, fun z hz => ?_⟩
  · rintro z ⟨hz, hzH⟩
    obtain ⟨t, -, rfl⟩ := (Lib.N72_7Fin.Fpl.mem_trace_iff h2.2).1 hz
    exact ⟨t, hzH, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := (Lib.N72_7Fin.Fpl.mem_trace_iff h2.2).1 hz
    exact h2.2.2.1 t ht

end MoT.S12R3
