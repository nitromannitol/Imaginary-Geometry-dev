import IGBlueprint.Lib.N19_1CorRet
import IGBlueprint.Lib.N17_1FinEdge

/-!
# Node 19.1, corrected: a filling chord and its past on the real line

`Facts`: the path visits every real point, leaves its root and reaches its end once. `fill_facts`: a filling chord has
them. `Facts.edge`: the past up to the visit of `-x`, read through `z ↦ -1/z - 1/x`, on the real line: before `-1/x`
its real points are a half-line, it misses `[-1/x, 0)` and contains the positive ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N16_1Fin IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N17_1Fin (exists_frame)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {x : ℝ}

/-- What is used about a filling path. -/
structure Facts (c : Curve) : Prop where
  half : halfChord c
  nice : ∃ a : Stage, Nice a ∧ a.path = c
  stop : ∀ t ∈ I, c.run t = pole → t = 1
  root : ∀ t ∈ I, c.run t = pt 0 → t = 0
  real : ∀ x, realPt x ∈ c.trace

/-- A property of the path of a frame holds for its chord. -/
theorem frame_ae {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Curve} (hZ : AEMeasurable Z P) {p : Curve → Prop} (h : ∀ᵐ ω ∂P, p (Z ω)) : ∀ᵐ c ∂P.map Z, p c := by
  rw [Measure.map_congr hZ.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hZ.measurable_mk ?_
  filter_upwards [h, hZ.ae_eq_mk] with ω h1 h2
  rwa [← h2]

theorem real_of_rat {c : Curve} (h : ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∈ c.trace) (x : ℝ) : realPt x ∈ c.trace := by
  have hc : IsClosed (realPt ⁻¹' c.trace) :=
    (N9_8.isClosed_trace c).preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  by_contra hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x hn
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  obtain ⟨q', h3, h4⟩ := exists_rat_btwn h1
  have key : ∀ r : ℚ, x < r → (r : ℝ) < x + ε → (r : ℝ) = 0 := fun r h5 h6 => by
    by_contra h0
    have h7 : (r : ℝ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hb h7 (h r h0)
  have := key q h1 h2
  have := key q' h3 (h4.trans h2)
  linarith

/-- **A filling chord.** -/
theorem fill_facts (hK : 4 < K) (hw : w.filling K) : ∀ᵐ c ∂chordal K w, Facts c := by
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK
  have hk4 := N15_1.dual_lt_four hK
  obtain ⟨o1, o2⟩ := outW_facts hK0 hw.1.1
  have hol : (outW K w).legal := ⟨o1, fun s r hr => by rw [outW_cum hK0 hw.1.1 s hr]; exact hw.1.2 s r hr⟩
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (b := outS K w) outS_valid hol rfl
  have hlaw : P.map (fun ω => (X ω).path) = chordal K w := F.law.trans o2
  have hv : ∀ᵐ c ∂P.map (fun ω => (X ω).path), ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∈ c.trace := by
    rw [hlaw]
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) = 0
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (visit_filling hK hw hq).mono fun _ h _ => h
  rw [← hlaw]
  refine frame_ae F.meas ?_
  filter_upwards [F.live, N15_1.relative_facts hk hk4 F.valid F.gff F.flow (F.live.mono fun _ h => h.2.1),
    ae_of_ae_map F.meas hv] with ω h1 h2 h3
  have h4 := h2.2.2 _ h1.trace
  have hsurj : ∀ t ∈ I, ∃ u : I, N4_3Rep.Phi (PathMeasurable.raw (X ω)) u = t ∧
      (X ω).path.run t = PathMeasurable.raw (X ω) u := fun t ht => by
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw (X ω)) h1.clock_pos ⟨t, ht⟩
    exact ⟨u, by rw [hu], by rw [← N42_1Fin.run_Phi' h1.clock_pos u, hu, h1.path_eq]⟩
  refine ⟨h1.halfChord, ⟨_, h1, rfl⟩, fun t ht he => ?_, fun t ht he => ?_, real_of_rat h3⟩
  · obtain ⟨u, hu, hr⟩ := hsurj t ht
    rcases tauI_cases u with rfl | ⟨T, rfl⟩
    · rw [N4_3Rep.Phi_one _ h1.clock_pos] at hu
      exact hu.symm
    · rw [hr, h1.raw_tau] at he
      exact absurd he (OnePoint.coe_ne_infty _)
  · obtain ⟨u, hu, hr⟩ := hsurj t ht
    rcases tauI_cases u with rfl | ⟨T, rfl⟩
    · rw [hr, h1.raw_one] at he
      exact absurd he.symm (OnePoint.coe_ne_infty _)
    · rw [hr, h1.raw_tau] at he
      have hT : T = 0 := by
        by_contra hT
        exact h4 T (pos_iff_ne_zero.2 hT) (OnePoint.coe_injective he)
      subst hT
      rw [← hu, show N15_1.tauI 0 = 0 from Subtype.ext (by simp [N15_1.tauI]), N4_3Rep.Phi_zero _ h1.clock_pos]
      rfl

/-- The real points of the past. -/
structure Edge (e : ℝ) (c : Curve) : Prop where
  down : ∀ u v, u ≤ v → v < -e → realPt v ∈ c.trace → realPt u ∈ c.trace
  gap : ∀ u, -e ≤ u → u < 0 → realPt u ∉ c.trace
  floor : ∀ u, 0 ≤ u → realPt u ∈ c.trace
  far : ∃ u < -e, realPt u ∈ c.trace

namespace Facts

variable {c : Curve}

/-- The first visit of a real point. -/
theorem at_first (h : Facts c) (y : ℝ) : c.run (c.firstTime {realPt y}) = realPt y := by
  obtain ⟨t, ht, he⟩ := h.real y
  have h1 := rep_ft (K := {realPt y}) (c := c) isClosed_singleton
    ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact he⟩
  rw [← N17_2Chart.run_coe] at h1
  exact h1

theorem run_order (h : Facts c) {x y : ℝ} (hxy : (x < y ∧ y < 0) ∨ (0 < y ∧ y < x))
    {s : ℝ} (hs : s ∈ I) (hsx : c.run s = realPt x) : ∃ t ∈ I, t ≤ s ∧ c.run t = realPt y := by
  obtain ⟨a, ha, rfl⟩ := h.nice
  exact ha.order hxy hs hsx (h.real y)

/-- Small points are visited before a given positive time. -/
theorem early (h : Facts c) {T : ℝ} (hT : 0 < T) (_ : T ≤ 1) : ∃ y > 0, ∃ t ∈ Icc 0 T, c.run t = realPt y := by
  by_contra hn
  push Not at hn
  set t : ℕ → I := fun n => ⟨c.firstTime {realPt (1 / ((n : ℝ) + 1))}, ft_mem _ _⟩
  have h1 : ∀ n, T < t n := fun n => by
    by_contra h2
    exact hn _ (by positivity) (t n) ⟨(t n).2.1, not_lt.1 h2⟩ (h.at_first _)
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq t
  have h2 : Tendsto (fun n => c.run (t (φ n))) atTop (𝓝 (c.run a)) :=
    ((N17_2Window.continuous_run c).comp continuous_subtype_val).continuousAt.tendsto.comp ha
  have h3 : Tendsto (fun n => c.run (t (φ n))) atTop (𝓝 (pt 0)) := by
    have h4 : Tendsto (fun n : ℕ => realPt (1 / ((φ n : ℝ) + 1))) atTop (𝓝 (realPt 0)) :=
      ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [show pt 0 = realPt 0 by simp [realPt]]
    exact h4.congr fun n => (h.at_first _).symm
  have h5 := h.root a a.2 (tendsto_nhds_unique h2 h3)
  have h6 : Tendsto (fun n => ((t (φ n) : I) : ℝ)) atTop (𝓝 (a : ℝ)) :=
    (continuous_subtype_val.tendsto a).comp ha
  have := ge_of_tendsto' h6 fun n => (h1 (φ n)).le
  linarith

theorem edge (h : Facts c) (hx : 0 < x) : Edge x⁻¹ ((c.through {realPt (-x)}).map (turn x)) := by
  set τ := c.firstTime {realPt (-x)} with hτ
  have hτI : τ ∈ I := ft_mem _ _
  have hx' := inv_pos.2 hx
  have hle : ∀ {t : ℝ}, t ∈ I → c.run t = realPt (-x) → τ ≤ t := fun ht he => firstTime_le ht he
  have htr : ((c.through {realPt (-x)}).map (turn x)).trace = turn x '' (c.run '' Icc 0 τ) := by
    rw [N6_3Fin.map_trace_of (mob_turn x).cont, trace_through]
  have hval : ∀ {y : ℝ}, y ≠ 0 → turn x (realPt y) = realPt (-y⁻¹ - x⁻¹) := fun hy => turn_real x hy
  have hback : ∀ {u t : ℝ}, u ≠ -x⁻¹ → turn x (c.run t) = realPt u → c.run t = realPt (-(u+x⁻¹)⁻¹) := by
    intro u t hu he
    refine (mob_turn x).bij.1 (he.trans ?_)
    have h1 : u + x⁻¹ ≠ 0 := fun h => hu (by linarith)
    rw [hval (neg_ne_zero.2 (inv_ne_zero h1)), inv_neg, inv_inv]
    congr 1; ring
  have hfwd : ∀ {u t : ℝ}, t ∈ Icc 0 τ → u ≠ -x⁻¹ → c.run t = realPt (-(u+x⁻¹)⁻¹) →
      realPt u ∈ ((c.through {realPt (-x)}).map (turn x)).trace := by
    intro u t ht hu he
    have h1 : u + x⁻¹ ≠ 0 := fun h => hu (by linarith)
    rw [htr]
    refine ⟨_, ⟨t, ht, he⟩, ?_⟩
    rw [hval (neg_ne_zero.2 (inv_ne_zero h1)), inv_neg, inv_inv]
    congr 1; ring
  have hmark : c.run τ = realPt (-x) := h.at_first _
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun h0 => ?_
    rw [← h0, show c.run 0 = pt 0 from h.half.1, show pt 0 = realPt 0 by simp [realPt]] at hmark
    have := N9_8.realPt_injective hmark
    linarith
  refine ⟨fun u v huv hv hm => ?_, fun u hu1 hu0 hm => ?_, fun u hu => ?_, ?_⟩
  · rcases huv.eq_or_lt with rfl | huv
    · exact hm
    rw [htr] at hm
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hm
    have h1 := hback hv.ne he
    have a1 : 0 < -(v + x⁻¹) := by linarith
    have a2 : -(v + x⁻¹) < -(u + x⁻¹) := by linarith
    have a3 := (inv_lt_inv₀ (a1.trans a2) a1).2 a2
    rw [inv_neg, inv_neg] at a3
    have a4 : 0 < -(u+x⁻¹)⁻¹ := by rw [← inv_neg]; exact inv_pos.2 (a1.trans a2)
    obtain ⟨s, hs, hst, hse⟩ := h.run_order (Or.inr ⟨a4, a3⟩) ⟨ht.1, ht.2.trans hτI.2⟩ h1
    exact hfwd ⟨hs.1, hst.trans ht.2⟩ (by linarith) hse
  · rw [htr] at hm
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hm
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hτI.2⟩
    rcases hu1.eq_or_lt with rfl | hu1
    · have h1 : c.run t = pole := (mob_turn x).bij.1 (he.trans (by rw [turn_pole]))
      have h2 := h.stop t htI h1
      have h3 : τ = 1 := le_antisymm hτI.2 (h2 ▸ ht.2)
      rw [h3, ← h2, h1] at hmark
      exact OnePoint.infty_ne_coe _ hmark
    · have h1 := hback hu1.ne' he
      have a1 : 0 < u + x⁻¹ := by linarith
      have a3 : x < (u+x⁻¹)⁻¹ := (lt_inv_comm₀ hx a1).2 (by linarith)
      obtain ⟨s, hs, hst, hse⟩ := h.run_order (y := -x) (Or.inl ⟨by linarith, by linarith⟩) htI h1
      have h2 : t = τ := le_antisymm ht.2 ((hle hs hse).trans hst)
      rw [h2, hmark] at h1
      have := N9_8.realPt_injective h1
      linarith
  · rcases hu.eq_or_lt with rfl | hu
    · exact hfwd ⟨hτI.1, le_rfl⟩ (by linarith) (by rw [hmark, zero_add, inv_inv])
    · have a1 : 0 < u + x⁻¹ := by linarith
      have a3 : (u+x⁻¹)⁻¹ < x := (inv_lt_comm₀ a1 hx).2 (by linarith)
      have a4 := inv_pos.2 a1
      obtain ⟨s, hs, hst, hse⟩ := h.run_order (y := -(u+x⁻¹)⁻¹) (Or.inl ⟨by linarith, by linarith⟩) hτI hmark
      exact hfwd ⟨hs.1, hst⟩ (by linarith) hse
  · obtain ⟨y, hy, t, ht, he⟩ := h.early hτ0 hτI.2
    refine ⟨-y⁻¹ - x⁻¹, by linarith [inv_pos.2 hy], hfwd ht (by linarith [inv_pos.2 hy]) ?_⟩
    rw [he]
    congr 1
    rw [sub_add_cancel, inv_neg, neg_neg, inv_inv]

end Facts

/-- **The past of a filling chord on the real line**, for the counterflow of a frame. -/
theorem past_edge (hK : 4 < K) (hw : w.filling K) (hx : 0 < x) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Steps} {h : Ω → HField} {X : Ω → Stage} {E : History Ω}
    (F : N17_1Fin.Frame K b (pastW K w x) P h X E) : ∀ᵐ ω ∂P, Edge x⁻¹ ((X ω).path.map exchange) := by
  have hK0 : 0 < K := by linarith
  have hm : Measurable fun c : Curve => (c.through {realPt (-x)}).map (mob x⁻¹) :=
    (N61_1.measurable_cmap (continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  have := StageLaw.isProbabilityMeasure_chordal hK0 hw.1.1
  have h1 : ∀ᵐ c ∂chordal K (pastW K w x), Edge x⁻¹ (c.map exchange) := by
    rw [← ret_law hK hw hx]
    refine AeFactor.ae_map_of_ae hm ?_
    filter_upwards [fill_facts hK hw] with c hc
    have h2 := hc.edge hx
    have e : (((c.through {realPt (-x)}).map (mob x⁻¹)).map exchange).trace =
        ((c.through {realPt (-x)}).map (turn x)).trace := by
      rw [N6_3Fin.map_trace_of mob_exchange.cont, N6_3Fin.map_trace_of (continuous_mob _),
        N6_3Fin.map_trace_of (mob_turn x).cont, image_image]
      rfl
    obtain ⟨u, hu, hu'⟩ := h2.far
    exact ⟨fun u v => by rw [e]; exact h2.down u v, fun u => by rw [e]; exact h2.gap u,
      fun u => by rw [e]; exact h2.floor u, u, hu, by rw [e]; exact hu'⟩
  rw [← F.law] at h1
  exact ae_of_ae_map F.meas h1

end IGBlueprint.Lib.N19_1Cor
