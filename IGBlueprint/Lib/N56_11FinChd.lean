import IGBlueprint.Lib.N56_11FinWal
import IGBlueprint.Lib.N55_1FinChd

/-!
# Node 56.11: the double points of a chord

`chart_two`: a critical chord in a chart has no triple point and has a double point on the boundary. `flip_twice`: so a chord with two weights
above the critical one, read from `∞`, has no triple point, visits its ends once, and has a double point in the open half-plane; it lies on a
wall, and not on the real line, since the real points of the walls are a null set known with the walls. `chordStep`: `ChordStep`,
by invariance under dilations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N38_1Fin (Vis Many chartStep vis_trace visits_of_many frontier_strip many_of_visits)
open IGBlueprint.Lib.N38_5Fin (crit_map crit_prob covered_times)
open IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N56_7Fin (wallSet trace_null chart_null between_sub)

attribute [-instance] curveTopology

variable {K : ℝ} {L R c : Curve} {z : Sph}

local notation "cl" => closure (half : Set Sph)

theorem many_mem {k : ℕ} (hk : 0 < k) (h : Many c k z) : z ∈ c.trace := by
  obtain ⟨δ, -, hv⟩ := h; exact vis_trace hv hk

theorem not_three (h : c.visits z ≤ 2) : ¬ Many c 3 z := fun hm => by
  have := (visits_of_many hm).trans h
  exact absurd this (by norm_num)

/-- **A critical chord in a chart.** -/
theorem chart_two (hK : narrow K) {f : SphereMap} {U : Region} {p q : Sph} (hf : StripChart f U p q) :
    ∀ᵐ d ∂inChart f (critical K), (∀ z, ¬ Many d 3 z) ∧ ∃ z ∈ frontier U, Many d 2 z := by
  have := crit_prob hK
  refine N19_1Cor.frame_ae (crit_map hK hf.1.1.2) ?_
  filter_upwards [N55_1Fin.chord_low hK, N55_1Fin.crit_facts hK.1, (scaled_crit hK).trace] with c h1 h2 h3
  constructor
  · intro z hm
    have h4 := many_mem (by norm_num) hm
    rw [N6_4Fin.trace_map_on ccl h3 hf.1.1.2] at h4
    obtain ⟨ξ, h5, rfl⟩ := h4
    rw [chartStep f c hf.1.1.2 hf.2 h3 ξ (h3 h5) 3] at hm
    have h6 := h1.all ξ (h3 h5)
    rw [show intrinsicMax K = 2 from ite_eq_left hK.2] at h6
    exact not_three h6 hm
  · obtain ⟨x, -, hx⟩ := h1.dbl
    have h0 : c.start ≠ c.finish := by rw [h2.half.1, h2.half.2.1]; exact OnePoint.coe_ne_infty _
    refine ⟨f (realPt x), ?_, (chartStep f c hf.1.1.2 hf.2 h3 _ (N9_8.realPt_mem_closure_half x) 2).2 (many_of_visits h0 (by exact_mod_cast hx))⟩
    rw [(frontier_strip hf).1]
    exact mem_image_of_mem _ (N17_2Far.pt_real_mem x)

/-- The three facts on the chord read from `∞`. -/
def Flip (c : Curve) : Prop := (∀ z, ¬ Many c 3 z) ∧ ¬ Many c 2 pole ∧ ∃ z ∈ half, Many c 2 z

theorem measurable_flip : MeasurableSet {c : Curve | Flip c} := by
  have h1 := (measurable_open isOpen_univ 3).compl
  have h2 := (measurable_at pole 2).compl
  have h3 := measurable_open N17_2Far.isOpen_half 2
  convert h1.inter (h2.inter h3) using 1
  ext c
  simp [Flip]

theorem flip_of (h : frontierOrder L R c) (hc : c.trace ⊆ cl)
    (h1 : ∀ C : Chamber, C.gap L R → (∀ z, ¬ Many (C.piece c) 3 z) ∧ (∃ z ∈ frontier C.U, Many (C.piece c) 2 z) ∧
      ∀ x ∈ wallSet L R, ¬ Many (C.piece c) 2 (realPt x)) : Flip c := by
  have hpole : ¬ Many c 2 pole := fun hm => by
    have hZ : pole ∈ L.trace ∩ R.trace := by
      refine ⟨?_, ?_⟩
      · rw [← h.2.2.1.2.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · rw [← h.2.2.2.1.2.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h3 := visits_of_many hm
    rw [h.2.2.2.2.2.2.2.2.2.2.2.1 _ hZ] at h3
    norm_num at h3
  refine ⟨fun z hm => ?_, hpole, ?_⟩
  · obtain ⟨C, hC, h2⟩ := gap_many h hc (by norm_num) hm
    exact (h1 C hC).1 z h2
  · obtain ⟨C, hC, -⟩ := h.2.2.2.2.2.2.2.1.2.2 0 1 le_rfl one_pos le_rfl
    have hC' : C.gap L R := hC
    obtain ⟨-, ⟨z, hz, hm⟩, h3⟩ := h1 C hC'
    have hm' := many_of_piece hc (h.2.2.2.2.2.2.2.1.1 C hC).2 hm
    rcases N5_2Fin.closure_half_cases' (hc (many_mem (by norm_num) hm')) with h4 | rfl | ⟨x, rfl⟩
    · exact ⟨z, h4, hm'⟩
    · exact absurd hm' hpole
    · refine absurd hm (h3 x ?_)
      obtain ⟨-, -, p1, p2, p3, -⟩ := hC'
      rw [p3] at hz
      exact hz.imp (fun h => between_sub p1 h) fun h => between_sub p2 h

/-- **The chord read from `∞`.** -/
theorem flip_twice (hK : narrow K) {l r : ℝ} (hl : crit K < l) (hr : crit K < r) :
    ∀ᵐ c ∂inChart exchange (adjLaw K l r), Flip c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc := N38_4Fin.crit_gt hK
  obtain ⟨Λ, θ, _, hθ, e1, e2, e3⟩ := exists_walls hK hl hr
  have hQ : IsProbabilityMeasure (adjLaw K l r) := N3_2.prob_adj hK0 _ _
  have hsc := scaled_adj hK l r
  have hec := N17_2Rev.continuous_exchange
  have hexm : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hec
  have t1 : ∀ᵐ c ∂inChart exchange (adjLaw K l r), c.trace ⊆ cl :=
    N19_1Rep.ae_inChart hsc.trace hec.continuousOn N3_2.mapsTo_exchange
  have hex : IsProbabilityMeasure (inChart exchange (adjLaw K l r)) :=
    (Measure.isProbabilityMeasure_map_iff hexm.aemeasurable).2 hQ
  have t2 : ∀ᵐ c ∂inChart exchange (adjLaw K l r), volume {x : ℝ | realPt x ∈ c.trace} = 0 := by
    refine trace_null fun x hx => ?_
    obtain ⟨s, hs⟩ := N5_3Fin.ray_cases (neg_ne_zero.2 (inv_ne_zero hx))
    have h1 := (N15_2Fill.n15_2 K l r hK (by linarith) (by linarith) s).2 (by cases s; exacts [hl, hr]) _
      ⟨_, hs, rfl⟩
    refine N19_1Cor.frame_ae hexm.aemeasurable (h1.mono fun c h2 h3 => h2 ?_)
    rw [N6_3Fin.map_trace_of hec] at h3
    obtain ⟨z, hz, he⟩ := h3
    have h4 := congrArg exchange he
    rw [N3_2.exchange_exchange, N9_4Fin.exch_real hx] at h4
    exact h4 ▸ hz
  have hm : Measurable (Prod.snd : (Curve × Curve) × Curve → Curve) := measurable_snd
  have h1 := t1.and t2
  rw [← e1] at h1 ⊢
  refine AeFactor.ae_map_of_ae hm ?_
  have h2 := Measure.ae_ae_of_ae_compProd ((ae_of_ae_map hm.aemeasurable h1).and e3)
  refine (Measure.ae_compProd_iff (p := fun z : (Curve × Curve) × Curve => Flip z.2) (measurable_flip.preimage measurable_snd)).2 ?_
  filter_upwards [h2, e2] with a h3 h4
  obtain ⟨c₀, ⟨-, h5⟩, h6⟩ := h3.exists
  have hN : volume (wallSet a.1 a.2) = 0 := by
    refine measure_mono_null ?_ h5
    rintro x (hx | hx)
    · exact h6.2.2.2.2.2.2.2.2.1.1 hx
    · exact h6.2.2.2.2.2.2.2.2.2.1.1 hx
  have hcount := tiled_countable h6.2.2.2.2.2.2.2.1
  have h7 : ∀ᵐ c ∂θ a, ∀ C ∈ {C : Chamber | C.gap a.1 a.2}, (∀ z, ¬ Many (C.piece c) 3 z) ∧ (∃ z ∈ frontier C.U, Many (C.piece c) 2 z) ∧
      ∀ x ∈ wallSet a.1 a.2, ¬ Many (C.piece c) 2 (realPt x) := by
    refine (ae_ball_iff hcount).2 fun C hC => ?_
    have hC' : C.gap a.1 a.2 := hC
    obtain ⟨b1, b2⟩ := h4.1 C hC
    have h8 := (chart_two hK (chart_spec hC'.1)).and (chart_null hK (chart_spec hC'.1) (N17_1Fin.gap_half hC') hN)
    change (θ a).map C.piece = inChart C.chart (critical K) at b2
    rw [← b2] at h8
    exact (MeasureTheory.ae_of_ae_map b1 h8).mono fun c h => ⟨h.1.1, h.1.2, h.2⟩
  filter_upwards [h7, h3] with c h8 ⟨⟨h9, _⟩, h10⟩
  exact flip_of h10 h9 fun C hC => h8 C hC

/-- The part of the half-plane near `0`. -/
def Nr (s : ℝ) : Set Sph := pt '' (H ∩ Metric.ball 0 s)

theorem isOpen_Nr (s : ℝ) : IsOpen (Nr s) :=
  OnePoint.isOpenMap_coe _ ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball)

theorem dil_near {a s : ℝ} (ha : 0 < a) (hc : c.trace ⊆ cl) (h : ∃ z ∈ Nr s, Many c 2 z) :
    ∃ z ∈ Nr (a * s), Many (c.map (dilation a)) 2 z := by
  obtain ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩ := h
  have hd := N17_2Rev.continuous_dilation ha
  refine ⟨dilation a (pt z), ⟨a * z, ⟨?_, ?_⟩, rfl⟩,
    (chartStep _ c hd.continuousOn (N61_1.dilation_injective ha.ne').injOn hc _ (hc (many_mem (by norm_num) h3)) 2).2 h3⟩
  · show 0 < ((a : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha h1
  · rw [mem_ball_zero_iff] at h2 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_lt_mul_of_pos_left h2 ha

theorem exch_half {z : Sph} (hz : z ∈ half) : exchange z ∈ half := by
  have e := N3_2.exchange_exchange z
  rcases N5_2Fin.closure_half_cases' (N3_2.mapsTo_exchange (subset_closure hz)) with h | h | ⟨x, h⟩
  · exact h
  · rw [h, ← N7_1C.exchange_zero, N3_2.exchange_exchange, ← N7_3Fin.realPt_zero] at e
    exact absurd (e ▸ hz) (N7_3Fin.realPt_not_half 0)
  · rw [h] at e
    by_cases hx : x = 0
    · rw [hx, N7_3Fin.realPt_zero, N7_1C.exchange_zero] at e
      obtain ⟨w, -, hw⟩ := e ▸ hz
      exact absurd hw (OnePoint.coe_ne_infty w)
    · rw [N9_4Fin.exch_real hx] at e
      exact absurd (e ▸ hz) (N7_3Fin.realPt_not_half _)

theorem chordStep : ChordStep := by
  intro K l r hK hl hr
  have hK0 : 0 < K := by linarith [hK.1]
  have hsc := scaled_adj hK l r
  have hQ : IsProbabilityMeasure (adjLaw K l r) := N3_2.prob_adj hK0 _ _
  have hec := N17_2Rev.continuous_exchange
  have hexm : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hec
  have hi : Function.Injective exchange := fun a b h => by
    rw [← N3_2.exchange_exchange a, h, N3_2.exchange_exchange]
  have hback : ∀ᵐ c ∂adjLaw K l r, (∀ z, ¬ Many c 3 z) ∧ ¬ Many c 2 (pt 0) ∧ ∃ z ∈ half, Many c 2 z := by
    filter_upwards [MeasureTheory.ae_of_ae_map hexm.aemeasurable (flip_twice hK hl hr), hsc.trace] with c h1 h2
    have hch : ∀ z ∈ cl, ∀ k, Many (c.map exchange) k (exchange z) ↔ Many c k z :=
      fun z hz k => chartStep exchange c hec.continuousOn hi.injOn h2 z hz k
    refine ⟨fun z hm => ?_, fun hm => ?_, ?_⟩
    · exact h1.1 _ ((hch z (h2 (many_mem (by norm_num) hm)) 3).2 hm)
    · refine h1.2.1 ?_
      rw [← N7_1C.exchange_zero]
      exact (hch _ (h2 (many_mem (by norm_num) hm)) 2).2 hm
    · obtain ⟨z, hz, hm⟩ := h1.2.2
      refine ⟨exchange z, exch_half hz, (hch _ (subset_closure (exch_half hz)) 2).1 ?_⟩
      rwa [N3_2.exchange_exchange]
  let E : ℝ → Set Curve := fun s => {c | ∃ z ∈ Nr s, Many c 2 z}
  have hE : ∀ s, MeasurableSet (E s) := fun s => measurable_open (isOpen_Nr s) 2
  have hmono : ∀ a s : ℝ, 0 < a → adjLaw K l r (E s) ≤ adjLaw K l r (E (a * s)) := fun a s ha => by
    have hd := N17_2Rev.continuous_dilation ha
    have hdm : Measurable fun c : Curve => c.map (dilation a) := N61_1.measurable_cmap hd
    conv_rhs => rw [← hsc.dil a ha]
    rw [inChart, Measure.map_apply hdm (hE _)]
    refine measure_mono_ae ?_
    filter_upwards [hsc.trace] with c h1 h2 using dil_near ha h1 h2
  have hE1 : ∀ s : ℝ, 0 < s → adjLaw K l r (E s) = 1 := fun s hs => by
    have h1 : adjLaw K l r (⋃ n : ℕ, E ((n : ℝ) + 1)) = 1 := by
      refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun n => hE _)).1 (mem_ae_iff.1 ?_)
      filter_upwards [hback] with c hc
      obtain ⟨-, -, z, ⟨w, hw, hwz⟩, hm⟩ := hc
      obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
      exact mem_iUnion.2 ⟨n, z, ⟨w, ⟨hw, mem_ball_zero_iff.2 (by linarith)⟩, hwz⟩, hm⟩
    have h2 : Monotone fun n : ℕ => E ((n : ℝ) + 1) := fun m n hmn c ⟨z, ⟨w, hw, hwz⟩, hm⟩ => by
      have h3 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨z, ⟨w, ⟨hw.1, Metric.ball_subset_ball (by linarith) hw.2⟩, hwz⟩, hm⟩
    rw [h2.measure_iUnion] at h1
    refine le_antisymm prob_le_one ?_
    rw [← h1]
    refine iSup_le fun n => ?_
    have h4 : (0 : ℝ) < n + 1 := by positivity
    have h5 := hmono (s / (n + 1)) (n + 1) (by positivity)
    rwa [div_mul_cancel₀ _ h4.ne'] at h5
  have hall : ∀ᵐ c ∂adjLaw K l r, ∀ n : ℕ, c ∈ E (1 / ((n : ℝ) + 1)) :=
    ae_all_iff.2 fun n => mem_ae_iff.2 ((prob_compl_eq_zero_iff (hE _)).2 (hE1 _ (by positivity)))
  filter_upwards [hback, hall] with c h1 h2
  refine ⟨h1.1, h1.2.1, fun R hR => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hR
  obtain ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hm⟩ := h2 n
  exact ⟨w, hw1, (mem_ball_zero_iff.1 hw2).trans hn, hm⟩

end IGBlueprint.Lib.N56_11Fin
