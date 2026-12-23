import IGBlueprint.Lib.N5_4FinWord

/-!
# Node 5.4: the corridor followed with positive probability

**`land_pos`**: for a word without marks in the tube `T'` of an arc from `0` to `x₀`, whose reading
at `x₀` is in `(crit k, avoid k)`, the chordal law charges the curves that land near `x₀` with
their part up to the landing in the closed tube. The driver is steered along the arc up to a time
at which the marks below `x₀` are clustered at one point; from there `cluster_land` finishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint QuantumZipper IGBlueprint.Lib.StageMarkov

theorem pastMeasurable_steer (w : Word) (U : ℝ → ℝ) (ε : ℝ) (s : ℝ≥0) :
    PastMeasurable w s {a : Stage | a.toDrive ∈ Steer U ε s} := by
  have e : {a : Stage | a.toDrive ∈ Steer U ε s} =
      {a : Stage | (s : ℝ≥0∞) < a.life ∧ (a.W s, fun i => a.toDrive.left w i s,
        fun j => a.toDrive.right w j s) ∈ (univ : Set (ℝ × (Fin w.left.length → ℝ) ×
          (Fin w.right.length → ℝ)))} ∩
      ⋂ q : ℚ≥0, {a : Stage | (q : ℝ≥0) ≤ s → ((q : ℝ≥0) : ℝ≥0∞) < a.life ∧
        |U (q : ℝ≥0) - a.W q| ≤ ε} := by
    ext a
    simp only [Steer, mem_ofPred_eq, mem_inter_iff, mem_univ, and_true, mem_iInter]
    refine and_congr_right fun hs => forall_congr' fun q => forall_congr' fun hq => ?_
    exact ⟨fun h => ⟨lt_of_le_of_lt (by exact_mod_cast hq) hs, h⟩, fun h => h.2⟩
  rw [e]
  refine (N5_4.past_gen w le_rfl MeasurableSet.univ).inter (MeasurableSet.iInter fun q => ?_)
  by_cases hq : (q : ℝ≥0) ≤ s
  · simp only [hq, forall_const]
    exact N5_4.past_gen w hq (A := {p | |U (q : ℝ≥0) - p.1| ≤ ε})
      (measurableSet_le (measurable_const.sub measurable_fst).abs measurable_const)
  · have : {a : Stage | (q : ℝ≥0) ≤ s → ((q : ℝ≥0) : ℝ≥0∞) < a.life ∧
        |U (q : ℝ≥0) - a.W q| ≤ ε} = univ := by
      ext a; simp [hq]
    rw [this]
    exact MeasurableSet.univ

/-- **The corridor is followed with positive probability.** -/
theorem land_pos {k r : ℝ} (hk : flowing k) (hr : r ∈ Ioo (crit k) (avoid k)) {w : Word}
    (hw : w.ready) {γ : ℝ → ℂ} {x₀ : ℝ} (h : Arc γ x₀) {T' : Set ℂ} (hT' : IsOpen T')
    (hTb : Bornology.IsBounded T') (hsub : γ '' Icc 0 1 ⊆ T')
    (hmk : ∀ d, ∀ p ∈ w.atSide d, ((p.1 : ℝ) : ℂ) ∉ T') {b₁ : ℝ} (hb₁ : 0 < b₁) (hb₁' : b₁ < x₀)
    (hm1 : ((x₀ - b₁ : ℝ) : ℂ) ∉ T') (hm2 : ((x₀ + b₁ : ℝ) : ℂ) ∉ T')
    (hcum : w.cum .right x₀ = r) :
    0 < chordal k w (Land (Icc (x₀ - b₁) (x₀ + b₁)) (closure T')) := by
  have hk0 : 0 < k := hk.1
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨ε, R, hε, hε1, hR2, hcl⟩ := cluster_land hk hr
  obtain ⟨s, hs, U, hU, hU0, L, hL, m, hm, ε₁, hε₁, hreach⟩ :=
    exists_reach h hT' hsub (M := 5 * R + 1) (by linarith) hε
  have h0T : (0 : ℂ) ∈ T' := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, h.zero⟩
  have hx₀T : (x₀ : ℂ) ∈ T' := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, h.one⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set t : ℝ≥0 := (s : ℝ).toNNReal with ht
  have hts : (t : ℝ) = s := Real.coe_toNNReal _ hs0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hs0
  rw [← hts] at hreach
  have hpos := steer_pos hk0 hw.1 (fun d p hp e => hmk d p hp (by rw [e]; exact_mod_cast h0T))
    hU hU0 (s := t) hε₁ hm fun W hW hf d p hp =>
      ⟨(hreach W hW hf).alive _ (by simp) (hmk d p hp),
        (hreach W hW hf).low _ (by simp) (hmk d p hp)⟩
  -- the corridor of the restarted path
  set J' : Set ℝ := Icc (L * (1 + 8 * ε)) (L * R) with hJ'
  set F : Set ℂ := reg ε R L with hF
  have hεL : 0 < ε * L := mul_pos hε hL
  have hJ'0 : ∀ x ∈ J', L < x := fun x hx => by nlinarith [hx.1]
  have hJc : IsCompact J' := isCompact_Icc
  have hJne : J'.Nonempty := nonempty_Icc.2 (mul_le_mul_of_nonneg_left (by linarith) hL.le)
  have hJ0 : (0 : ℝ) ∉ J' := fun hx => by linarith [hJ'0 0 hx]
  have hFc : IsCompact F := isCompact_reg ε R L
  set M : Set Curve := {c | N5_4.CLQ (realPt '' J') (pt '' F) univ c} with hM
  have hFcl : IsClosed (pt '' F) := (hFc.image OnePoint.continuous_coe).isClosed
  have hMm : MeasurableSet M := N5_4.measurableSet_CLQ _ _ _ hFcl
  have hML : ∀ c ∈ M, c ∈ Land J' F := by
    intro c hc
    obtain ⟨u, hu, h1, h2, -⟩ := N5_4.confinedLanding_of_clq (J := J') (T := pt '' F) (U := univ)
      (hJc.image N15_1.continuous_realPt).isClosed (hJne.image _) subset_rfl hFcl subset_rfl
      isOpen_univ subset_rfl hc
    exact mem_land_run.2 ⟨⟨u, hu.1.le, hu.2⟩, h1, fun v hv => h2 ⟨v, ⟨v.2.1, hv⟩, rfl⟩⟩
  -- the run of the stage law
  obtain ⟨e, X, hRun, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk0 hw.1)
  have e1 : stageLaw k w = e.law.map X := hmap.symm
  obtain ⟨F', B', hEv⟩ := hRun.2.1
  have hfacts : ∀ᵐ ω ∂e.law, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0 = 0 ∧
      (X ω).toDrive.transports w := by
    filter_upwards [hRun.2.2, N9_2Flow.ae_driver hRun, N2_1.ae_reciprocal_transports hEv]
      with ω h1 h2 h3
    exact ⟨h1.2, h1.1, h2.2.2, h3.2⟩
  set S : Set Stage := {a | a.toDrive ∈ Steer U ε₁ t} with hS
  have hSpast := pastMeasurable_steer w U ε₁ t
  have hSm : MeasurableSet S := N5_4.measurableSet_of_pastW hSpast
  have hSl : ∀ b ∈ S, (t : ℝ≥0∞) < b.life := fun b hb => hb.1
  have hSr : ∀ b ∈ S, Continuous b.W → Reach b.realDriver (pocket γ) T' t L m (5 * R + 1) ε := by
    intro b hb hW
    refine hreach _ (N5_4.realDriver_cont hW) fun u hu => ?_
    have := steer_all hU hW hb u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rwa [Real.coe_toNNReal u hu.1] at this
  set g : Stage → ℝ≥0∞ := fun b => N6_3.rker hk0 w t b M with hg
  have hgm : Measurable g := Kernel.measurable_coe _ hMm
  have hae1 : ∀ᵐ b ∂stageLaw k w, b ∈ S → chordal k (b.reword w t) M = g b := by
    filter_upwards [N6_3.ae_rker hk0 hw.1 ht0] with b hrk hb
    rw [hrk (hSl b hb)]
  have hae2 : ∀ᵐ b ∂stageLaw k w, b ∈ S → 0 < g b := by
    have hms : MeasurableSet {b : Stage | b ∈ S → 0 < g b} := by
      have : {b : Stage | b ∈ S → 0 < g b} = Sᶜ ∪ {b | 0 < g b} := by
        ext b; simp [imp_iff_not_or]
      rw [this]
      exact hSm.compl.union (measurableSet_lt measurable_const hgm)
    rw [e1]
    refine (ae_map_iff hX hms).2 ?_
    have a1 := hae1
    have a2 := N15_1M.ae_ready_reword hk0 hw.1 t
    rw [e1] at a1 a2
    filter_upwards [hfacts, ae_of_ae_map hX a1, ae_of_ae_map hX a2] with ω h1 h2 h3 hb
    obtain ⟨-, hfr, hW0, htr⟩ := h1
    have hrd := h3 (hSl _ hb)
    obtain ⟨w1, w2, w3⟩ := word_of_reach h (hSr _ hb hfr.1) hL (by linarith) hR2 hfr.1 hW0
      (hSl _ hb) htr hw.1 hrd.1 hx₀T hmk
    have hp := hcl L _ hL hrd.1 w1 w2 (w3.trans hcum)
    rw [← h2 hb]
    refine hp.trans_le (measure_mono_ae ?_)
    filter_upwards [N4_5ZY.ae_rooted_noPole hk' hrd] with c hc hcL
    exact (mem_land_iff_clq hJc hJne hJ0 hFc hc.1).1 hcL
  have hS' : {b : Stage | b ∈ S ∧ (t : ℝ≥0∞) < b.life} = S :=
    Set.ext fun b => ⟨fun h => h.1, fun h => ⟨h, hSl b h⟩⟩
  have hint : 0 < ∫⁻ b in S, chordal k (b.reword w t) M ∂stageLaw k w := by
    rw [setLIntegral_congr_fun_ae hSm hae1,
      lintegral_pos_iff_support hgm, Measure.restrict_apply (measurableSet_support hgm)]
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hae2] with b hb hbS
    exact ⟨(hb hbS).ne', hbS⟩
  have hmk' := stage_markov_restart hk0 hw.1 ht0 hSpast hMm
  rw [hS'] at hmk'
  set Q : Set Stage := {b | b ∈ S ∧ (t : ℝ≥0∞) < b.life ∧ rpath w t b ∈ M} with hQ
  have hQpos : 0 < stageLaw k w Q := by rw [hmk']; exact hint
  have hQm : MeasurableSet Q :=
    hSm.inter ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
      (N6_3.measurable_rpath w t hMm))
  rw [e1, Measure.map_apply hRun.1 hQm] at hQpos
  have hx₀ := h.pos
  have hKc : IsCompact (closure T') := hTb.isCompact_closure
  rw [chordal_land_runs hk' hw hRun isCompact_Icc (nonempty_Icc.2 (by linarith))
    (fun hx => by linarith [hx.1]) hKc]
  refine hQpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hfacts] with ω hfa hω
  obtain ⟨hgen, hfr, hW0, htr⟩ := hfa
  have hbS : X ω ∈ S := hω.1
  have htl := hSl _ hbS
  have hRe := hSr _ hbS hfr.1
  refine pull_back (J' := J') (F := F) hgen hfr hW0 htl
    (fun s hs => subset_closure (hRe.trace_mem hgen hfr.1 hW0 htl s hs)) ?_ ?_ ?_ (hML _ hω.2.2)
  · intro ζ hζ hζF
    refine hRe.tube hgen hfr.1 hW0 htl hζ ?_ ?_
    · refine lt_of_le_of_lt hζF.2.1 ?_
      nlinarith
    · refine lt_of_lt_of_le ?_ hζF.2.2
      nlinarith
  · intro x hx
    refine ⟨hL.trans (hJ'0 x hx), hRe.land hgen hfr.1 hW0 htl (x₁ := x₀ - b₁) (x₂ := x₀ + b₁)
      (by linarith) (by linarith) (h.real_mem_pocket.2 ⟨by linarith, by linarith⟩) hm1
      (fun hp => by linarith [(h.real_mem_pocket.1 hp).2]) hm2 ?_ ?_⟩
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  · intro x hx
    refine ⟨L, hL, hJ'0 x hx, fun hp => ?_⟩
    have := hp.2.2
    rw [sub_self, norm_zero] at this
    nlinarith

end IGBlueprint.Lib.N5_4Fin
