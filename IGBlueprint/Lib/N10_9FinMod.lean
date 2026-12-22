import IGBlueprint.Lib.N10_9FinNear
import IGBlueprint.Lib.N10_3Fin

/-!
# Node 10.9: uniform moduli of a compact set of simple chords

`mod_loop`: a chord of the set that comes back close to an earlier point has stayed close to it.
`mod_osc`: the number of oscillations of a given size is bounded. The versions `loop_log`, `osc_log` are in
the logarithmic coordinate, in a window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)
open IGBlueprint.Lib.N4_3Rep (Phi Phi_mono eq_of_clock_eq clock_nonneg clock_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **Close curves have close clocks.** -/
theorem transfer {b c : Curve} (h0 : c.start ≠ c.finish) {r : ℝ} (hr : dist b c < r) :
    ∃ φ : I → I, Monotone φ ∧ ∀ x, dist (b.rep x) (c.rep (φ x)) ≤ r := by
  obtain ⟨g, hg, hfg⟩ := CurveBorel.exists_close b.rep c r (by rwa [N17_2Chart.ofRaw_rep])
  have hL : 0 < Curve.clock g 1 := by
    refine lt_of_le_of_ne (clock_nonneg g 1) fun h => h0 ?_
    have h5 := eq_of_clock_eq g (a := 0) (b := 1) zero_le_one (by rw [clock_zero]; exact h)
    rw [← hg, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, h5]
  refine ⟨Phi g, Phi_mono g, fun x => ?_⟩
  have h1 := N15_1.run_ofRaw_Phi hL x
  rw [hg, N17_2Chart.run_coe] at h1
  rw [h1]
  exact (CurveBorel.dist_le_sdist _ _).trans (hfg x).le

/-- The limit of a sequence in a compact set of curves. -/
theorem compact_lim {K : Set Curve} (hK : compactCurves K) {f : ℕ → Curve} (hf : ∀ n, f n ∈ K) :
    ∃ c ∈ K, ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => dist (f (u n)) c) atTop (𝓝 0) := by
  obtain ⟨c, hc, u, hu, hl⟩ := hK.2 f hf
  exact ⟨c, hc, u, hu, hl⟩

theorem rep_inj {c : Curve} (hs : c.Simple) {s t : I} (h : c.rep s = c.rep t) : s = t :=
  Subtype.ext (hs s.2 t.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact h))

/-- **No near loops, uniformly.** -/
theorem mod_loop {K : Set Curve} (hK : compactCurves K) (hKs : ∀ c ∈ K, halfChord c ∧ c.Simple)
    {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ K, ∀ s u t : I, s ≤ u → u ≤ t →
      dist (c.rep s) (c.rep t) ≤ ρ → dist (c.rep s) (c.rep u) ≤ η := by
  by_contra hn
  push Not at hn
  choose c hc s u t h1 h2 h3 h4 using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨b, hb, m, hm, hl⟩ := compact_lim hK hc
  have hb0 := N10_3Fin.halfChord_ne (hKs b hb).1
  have hφ : ∀ n, ∃ φ : I → I, Monotone φ ∧
      ∀ x, dist ((c (m n)).rep x) (b.rep (φ x)) ≤ dist (c (m n)) b + 1 / ((n : ℝ) + 1) := fun n =>
    transfer hb0 (lt_add_of_pos_right _ (by positivity))
  choose φ hφm hφd using hφ
  obtain ⟨⟨x, y, z⟩, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq
    fun n => (φ n (s (m n)), φ n (u (m n)), φ n (t (m n)))
  have l1 : Tendsto (fun n => φ (ψ n) (s (m (ψ n)))) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun n => φ (ψ n) (u (m (ψ n)))) atTop (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have l3 : Tendsto (fun n => φ (ψ n) (t (m (ψ n)))) atTop (𝓝 z) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hz : Tendsto (fun n => dist (c (m (ψ n))) b + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (hl.comp hψ.tendsto_atTop).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)
  have hz' : Tendsto (fun n => 1 / ((m (ψ n) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hm.comp hψ).tendsto_atTop
  have hcr : ∀ {x : ℕ → I} {p : I}, Tendsto x atTop (𝓝 p) →
      Tendsto (fun n => b.rep (x n)) atTop (𝓝 (b.rep p)) :=
    fun h => (b.rep.continuous.tendsto _).comp h
  have o1 : x ≤ y := le_of_tendsto_of_tendsto' l1 l2 fun n => hφm _ (h1 _)
  have o2 : y ≤ z := le_of_tendsto_of_tendsto' l2 l3 fun n => hφm _ (h2 _)
  have m1 : b.rep x = b.rep z := by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto' (g := fun n => 2 * (dist (c (m (ψ n))) b +
      1 / ((ψ n : ℝ) + 1)) + 1 / ((m (ψ n) : ℝ) + 1)) ((hcr l1).dist (hcr l3)) ?_ fun n => ?_)
    · simpa using (hz.const_mul 2).add hz'
    · have a1 := dist_triangle4 (b.rep (φ (ψ n) (s (m (ψ n))))) ((c (m (ψ n))).rep (s (m (ψ n))))
        ((c (m (ψ n))).rep (t (m (ψ n)))) (b.rep (φ (ψ n) (t (m (ψ n)))))
      have a2 := hφd (ψ n) (s (m (ψ n)))
      have a3 := hφd (ψ n) (t (m (ψ n)))
      have a4 := h3 (m (ψ n))
      rw [dist_comm] at a2
      linarith
  have m2 : η ≤ dist (b.rep x) (b.rep y) := by
    have h5 := ((hcr l1).dist (hcr l2)).add (hz.const_mul 2)
    rw [mul_zero, add_zero] at h5
    refine ge_of_tendsto' h5 fun n => ?_
    have a1 := dist_triangle4 ((c (m (ψ n))).rep (s (m (ψ n)))) (b.rep (φ (ψ n) (s (m (ψ n)))))
      (b.rep (φ (ψ n) (u (m (ψ n))))) ((c (m (ψ n))).rep (u (m (ψ n))))
    have a2 := hφd (ψ n) (s (m (ψ n)))
    have a3 := hφd (ψ n) (u (m (ψ n)))
    have a4 := h4 (m (ψ n))
    rw [dist_comm] at a3
    linarith
  have e := rep_inj (hKs b hb).2 m1
  subst e
  rw [le_antisymm o2 o1, dist_self] at m2
  linarith

/-- **Boundedly many oscillations, uniformly.** -/
theorem mod_osc {K : Set Curve} (hK : compactCurves K) (hKs : ∀ c ∈ K, halfChord c ∧ c.Simple)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ c ∈ K, ∀ t : ℕ → I, Monotone t → ∀ S : Finset ℕ,
      (∀ i ∈ S, η ≤ dist (c.rep (t i)) (c.rep (t (i + 1)))) → S.card ≤ N := by
  by_contra hn
  push Not at hn
  choose c hc t h1 S h2 h3 using hn
  obtain ⟨b, hb, m, hm, hl⟩ := compact_lim hK hc
  have hb0 := N10_3Fin.halfChord_ne (hKs b hb).1
  obtain ⟨δ, hδ, H⟩ := N4_3Rep.unif b.rep (ε := η / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨n, hn1, hn2⟩ := ((hl.eventually (gt_mem_nhds (show 0 < η / 4 by positivity))).and
    (eventually_ge_atTop M)).exists
  obtain ⟨φ, hφm, hφd⟩ := transfer hb0 hn1
  have hMn : M ≤ m n := hn2.trans hm.le_apply
  have hmono : ∀ i, (φ (t (m n) i) : ℝ) ≤ φ (t (m n) (i + 1)) := fun i => hφm (h1 (m n) (Nat.le_succ i))
  -- each step costs time `δ`
  have hstep : ∀ i ∈ S (m n), (φ (t (m n) i) : ℝ) + δ ≤ φ (t (m n) (i + 1)) := fun i hi => by
    by_contra hlt
    push Not at hlt
    have h3 := h2 (m n) i hi
    have h4 := hmono i
    have h5 := H (φ (t (m n) i)) (φ (t (m n) (i + 1))) (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    have a1 := dist_triangle4 ((c (m n)).rep (t (m n) i)) (b.rep (φ (t (m n) i)))
      (b.rep (φ (t (m n) (i + 1)))) ((c (m n)).rep (t (m n) (i + 1)))
    have a2 := hφd (t (m n) i)
    have a3 := hφd (t (m n) (i + 1))
    rw [dist_comm] at a3
    have a4 := CurveBorel.dist_le_sdist (b.rep (φ (t (m n) i))) (b.rep (φ (t (m n) (i + 1))))
    linarith
  have hsum : ∀ i : ℕ, (((S (m n)).filter (· < i)).card : ℝ) * δ ≤ φ (t (m n) i) := fun i => by
    induction i with
    | zero => simpa using (φ (t (m n) 0)).2.1
    | succ i ih =>
      by_cases hi : i ∈ S (m n)
      · have e : (S (m n)).filter (· < i + 1) = insert i ((S (m n)).filter (· < i)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h, h'⟩; rcases (Nat.lt_succ_iff.1 h').lt_or_eq with h4 | h4
            · exact Or.inr ⟨h, h4⟩
            · exact Or.inl h4
          · rintro (rfl | ⟨h, h'⟩)
            · exact ⟨hi, Nat.lt_succ_self _⟩
            · exact ⟨h, h'.trans (Nat.lt_succ_self _)⟩
        rw [e, Finset.card_insert_of_notMem (by simp)]
        have := hstep i hi
        push_cast
        linarith
      · have e : (S (m n)).filter (· < i + 1) = (S (m n)).filter (· < i) := by
          ext j; simp only [Finset.mem_filter]
          refine and_congr_right fun h => ⟨fun h' => ?_, fun h' => h'.trans (Nat.lt_succ_self _)⟩
          exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h') fun h4 => hi (h4 ▸ h)
        rw [e]
        exact ih.trans (hmono i)
  have h6 := hsum ((S (m n)).sup id + 1)
  have e : (S (m n)).filter (· < (S (m n)).sup id + 1) = S (m n) :=
    Finset.filter_eq_self.2 fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [e] at h6
  have h7 := (φ (t (m n) ((S (m n)).sup id + 1))).2.2
  have h8 : (M : ℝ) ≤ (S (m n)).card := Nat.cast_le.2 (hMn.trans (h3 (m n)).le)
  rw [div_lt_iff₀ hδ] at hM
  nlinarith

/-! ### The logarithmic coordinate -/

theorem near_dist (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ω : ℝ, 0 < ω ∧ ∀ z ∈ win0 A, ∀ q ∈ closure half,
    dist (logPoint z) q ≤ ω → q ≠ pt 0 ∧ q ≠ pole ∧ ‖z - lg q‖ ≤ ε := by
  obtain ⟨ω, hω, H⟩ := unif_near (K := logPoint '' win0 A) (C := closure half) (f := id) (g := lg)
    (U := {pt 0, pole}ᶜ) ((isCompact_win0 A).image continuous_logPoint) isClosed_closure.isCompact
    (by rintro _ ⟨z, hz, rfl⟩; exact logPoint_mem hz.1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      refine mem_nhdsWithin_of_mem_nhds ((Set.toFinite {pt 0, pole}).isClosed.isOpen_compl.mem_nhds ?_)
      rintro (h | h)
      · exact logPoint_ne.1 h
      · exact logPoint_ne.2 h)
    continuousOn_id (injOn_id _) continuousOn_lg hε
  refine ⟨ω, hω, fun z hz q hq h => ?_⟩
  obtain ⟨h1, h2⟩ := H _ ⟨z, hz, rfl⟩ q hq h
  rw [lg_logPoint hz.1, dist_eq_norm] at h2
  exact ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr e), h2⟩

theorem log_dist (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ win0 A, ∀ w ∈ Sclosed,
    ‖z - w‖ ≤ δ → dist (logPoint z) (logPoint w) ≤ ε := by
  have h1 := (isCompact_win0 (A + 1)).uniformContinuousOn_of_continuous continuous_logPoint.continuousOn
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  refine ⟨min (δ / 2) 1, by positivity, fun z hz w hw h => ?_⟩
  have h2 : |z.re - w.re| ≤ 1 := by
    have := (Complex.abs_re_le_norm (z - w)).trans (h.trans (min_le_right _ _))
    rwa [Complex.sub_re] at this
  have h3 := abs_sub_abs_le_abs_sub w.re z.re
  rw [abs_sub_comm] at h3
  refine (H z ⟨hz.1, hz.2.trans (by linarith)⟩ w ⟨hw, by linarith [hz.2]⟩ ?_).le
  rw [dist_eq_norm]
  exact (h.trans (min_le_left _ _)).trans_lt (by linarith)

/-- **No near loops, in the logarithmic coordinate.** -/
theorem loop_log {K : Set Curve} (hK : compactCurves K) (hKs : ∀ c ∈ K, halfChord c ∧ c.Simple)
    (A : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c ∈ K, ∀ s u t : I, s ≤ u → u ≤ t →
      ∀ x ∈ win0 A, ∀ y ∈ Sclosed, c.rep s = logPoint x → c.rep t = logPoint y → ‖x - y‖ ≤ ρ →
      c.rep u ≠ pt 0 ∧ c.rep u ≠ pole ∧ ‖x - lg (c.rep u)‖ ≤ η := by
  obtain ⟨ω, hω, H1⟩ := near_dist A hη
  obtain ⟨ω', hω', H2⟩ := mod_loop hK hKs hω
  obtain ⟨δ, hδ, H3⟩ := log_dist A hω'
  refine ⟨δ, hδ, fun c hc s u t hsu hut x hx y hy hsx hty hxy => ?_⟩
  refine H1 x hx _ ((hKs c hc).1.2.2 ⟨u, u.2, N17_2Chart.run_coe c u⟩) ?_
  rw [← hsx]
  exact H2 c hc s u t hsu hut (by rw [hsx, hty]; exact H3 x hx y hy hxy)

/-- **Boundedly many oscillations, in the logarithmic coordinate.** -/
theorem osc_log {K : Set Curve} (hK : compactCurves K) (hKs : ∀ c ∈ K, halfChord c ∧ c.Simple)
    (A : ℝ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ c ∈ K, ∀ t : ℕ → I, Monotone t → ∀ S : Finset ℕ,
      (∀ i ∈ S, ∃ x ∈ win0 A, c.rep (t i) = logPoint x ∧
        ∀ y ∈ Sclosed, c.rep (t (i + 1)) = logPoint y → η ≤ ‖x - y‖) → S.card ≤ N := by
  obtain ⟨ω, hω, H1⟩ := near_dist A (ε := η / 2) (by positivity)
  obtain ⟨N, H2⟩ := mod_osc hK hKs hω
  refine ⟨N, fun c hc t ht S h => H2 c hc t ht S fun i hi => ?_⟩
  obtain ⟨x, hx, h1, h3⟩ := h i hi
  rw [h1]
  by_contra hn
  have hq := (hKs c hc).1.2.2 ⟨_, (t (i + 1)).2, N17_2Chart.run_coe c (t (i + 1))⟩
  obtain ⟨h4, h5, h6⟩ := H1 x hx _ hq (not_le.1 hn).le
  obtain ⟨h7, h8⟩ := lg_spec hq h4 h5
  linarith [h3 _ h7 h8.symm]

end IGBlueprint.Lib.N10_9Fin
