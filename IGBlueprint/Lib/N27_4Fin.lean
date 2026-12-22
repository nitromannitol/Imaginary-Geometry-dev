import IGBlueprint.Lib.N27_4FinWindow

/-!
# Node 27.4: ordered openings and prescribed closed tests

`side_graph`: countably many recorded caps with the local law cover all gate contacts of two ordered
gate lines. With `gate_order` this is the frozen statement (`n27_4`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin InteractingSLE InteractingSLE.Supp9B

/-- Up to a gate time, and a little longer, the line is in the half-plane. -/
theorem Rides.arc_up {f : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides f Γ ζ τ) {s : ℝ}
    (hs : f.gateArc s) : ∃ S > τ s, (S : ℝ≥0∞) < ζ ∧ ∀ u ∈ Ioc 0 S, 0 < (Γ u).im := by
  obtain ⟨hs1, hlt⟩ := h.gate_lt hs
  have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs1.1.le, hs1.2⟩
  have h0 : 0 < τ s := by rw [← h.zero]; exact h.mono ⟨le_rfl, one_pos⟩ hs' hs1.1
  have hup : ∀ u ∈ Ioc 0 (τ s), 0 < (Γ u).im := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := h.surj u ((ENNReal.coe_le_coe.2 hu.2).trans_lt hlt)
    have h1 : 0 < v := by
      refine (h.mono.lt_iff_lt ⟨le_rfl, one_pos⟩ hv).1 ?_
      rw [h.zero]; exact hu.1
    rw [← h.pos v hv]
    exact hs.2.2.2 ⟨h1, (h.mono.le_iff_le hv hs').1 hu.2⟩
  have hO : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < ζ} := isOpen_lt ENNReal.continuous_coe continuous_const
  have hc : ContinuousAt Γ (τ s) := h.path.continuousAt (hO.mem_nhds hlt)
  have h1 : ∀ᶠ u : ℝ≥0 in 𝓝 (τ s), (u : ℝ≥0∞) < ζ := hO.mem_nhds hlt
  have h1' : ∀ᶠ u : ℝ≥0 in 𝓝 (τ s), 0 < (Γ u).im :=
    (Complex.continuous_im.continuousAt.comp hc).eventually (lt_mem_nhds (hup _ ⟨h0, le_rfl⟩))
  have h2 : ∀ᶠ u : ℝ≥0 in 𝓝[>] (τ s), (u : ℝ≥0∞) < ζ ∧ 0 < (Γ u).im :=
    (h1.and h1').filter_mono nhdsWithin_le_nhds
  obtain ⟨S, hS, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h2
  refine ⟨S, hS, (hsub ⟨hS, le_rfl⟩).1, fun u hu => ?_⟩
  rcases le_or_gt u (τ s) with h3 | h3
  · exact hup u ⟨hu.1, h3⟩
  · exact (hsub ⟨h3, hu.2⟩).2

theorem side_graph {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e) :
    g.sideGraph k e := by
  classical
  have hP := prob_steps hk hg.1.1
  have hm := gateM_gt hk hg
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ := exists_window hk hg H
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  let τ : HField → ℝ → ℝ≥0 := fun h => if hh : ∃ τ, Rides (g.first k h) (Γ' h) (ζ h) τ then
    Classical.choose hh else fun _ => 0
  let σ : HField → ℝ → ℝ≥0 := fun h => if hh : ∃ τ, Rides (g.second k h) (Δ' h) (ξ h) τ then
    Classical.choose hh else fun _ => 0
  have hτ : ∀ᵐ h ∂g.steps.law, Rides (g.first k h) (Γ' h) (ζ h) (τ h) ∧ Rides (g.second k h) (Δ' h) (ξ h) (σ h) := by
    filter_upwards [H.rides] with h ⟨h1, h2⟩
    have e1 : τ h = Classical.choose h1 := dite_eq_left h1
    have e2 : σ h = Classical.choose h2 := dite_eq_left h2
    exact ⟨e1 ▸ Classical.choose_spec h1, e2 ▸ Classical.choose_spec h2⟩
  -- the caps of every window
  have key : ∀ j, ∃ (B : CapIx → Set HField) (C : CapIx → HField → RecordCap), (∀ i, MeasurableSet (B i) ∧
      AEMeasurable (fun h => capObs k g.β h (g.second k h) (C i h)) (g.steps.law.restrict (B i)) ∧
      (g.steps.law.restrict (B i)).map (fun h => capObs k g.β h (g.second k h) (C i h)) ≪
        localReference k (Word.one e.opp 0 (gateM g k e)) ∧
      ∀ᵐ h ∂g.steps.law.restrict (B i), (C i h).valid e (g.first k h) (g.second k h)) ∧
      ∀ᵐ h ∂g.steps.law, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (g.first k h).pos s = (g.second k h).pos t →
        (∃ S > τ h s, (S : ℝ≥0∞) < ζ h ∧ ∀ u ≤ S, Γ' h u ∈ V j ∧ (0 < u → 0 < (Γ' h u).im)) →
        (∃ S > σ h t, (S : ℝ≥0∞) < ξ h ∧ ∀ u ≤ S, Δ' h u ∈ V j ∧ (0 < u → 0 < (Δ' h u).im)) →
        ∃ i, h ∈ B i ∧ (C i h).covers (g.first k h) (g.second k h) s t := by
    intro j
    obtain ⟨Q, T, Γ, Δ, E, W, α, s₀, t₀, a, hQ, hac, hT, hw, hae⟩ := hW j
    set μ := g.steps.law.restrict E with hμ
    have hμP : ∀ {p : HField → Prop}, (∀ᵐ h ∂g.steps.law, p h) → ∀ᵐ h ∂μ, p h := fun hp => ae_restrict_of_ae hp
    obtain ⟨ρ, hS⟩ := World.site (h := fun h => h) (f := g.first k) (g := g.second k) (Γ' := Γ') (Δ' := Δ') (τ := τ)
      (σ := σ) hw ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac)
      (ae_restrict_mem hw.mE) (op j) hT (hμP (hae.mono fun h h1 => h1.1.1)) (hμP (hae.mono fun h h1 => h1.2.1.1))
      (hμP (hae.mono fun h h1 => h1.2.1.2.2.2))
      (hμP (by
        filter_upwards [hτ, hae] with h h1 h2
        refine ⟨_, h1.1, fun S hS => ?_⟩
        obtain ⟨h3, h4⟩ := agree_upto (op j) (agree_symm h2.2.2.1) h2.1.1.continuousOn ENNReal.coe_lt_top hS
        exact ⟨h3, fun s hs => (h4 s hs).symm⟩))
      (hμP (by
        filter_upwards [hτ, hae] with h h1 h2
        refine ⟨_, h1.2, fun S hS => ?_⟩
        obtain ⟨h3, h4⟩ := agree_upto (op j) (agree_symm h2.2.2.2) h2.2.1.1.continuousOn ENNReal.coe_lt_top hS
        exact ⟨h3, fun s hs => (h4 s hs).symm⟩))
    obtain ⟨B, C, h1, h2⟩ := hS.family hk hm
    refine ⟨fun i => B i ∩ E, C, fun i => ?_, ?_⟩
    · obtain ⟨g1, g2, g3, g4⟩ := h1 i
      have e1 : g.steps.law.restrict (B i ∩ E) = μ.restrict (B i) := (Measure.restrict_restrict g1).symm
      refine ⟨g1.inter hw.mE, ?_⟩
      rw [e1]
      exact ⟨g2, g3, (ae_restrict_iff' g1).2 g4⟩
    · filter_upwards [(ae_restrict_iff' hw.mE).1 h2, hac.ae_le hw.hit, hae, hτ, n₁, n₂] with h h3 h4 h5 h6 h7 h8
        s hs t ht hst ⟨S, hS1, hS2, hS3⟩ ⟨S', hS1', hS2', hS3'⟩
      obtain ⟨-, q2⟩ := agree_upto (op j) h5.2.2.1 h7.reg.1 hS2 fun u hu => (hS3 u hu).1
      obtain ⟨-, q4⟩ := agree_upto (op j) h5.2.2.2 h8.reg.1 hS2' fun u hu => (hS3' u hu).1
      have hE : h ∈ E := h4 ⟨τ h s, σ h t, by
        rw [← q2 _ hS1.le, ← q4 _ hS1'.le, ← h6.1.pos s ⟨hs.1.le, hs.2⟩, ← h6.2.pos t ⟨ht.1.le, ht.2⟩, hst]⟩
      obtain ⟨i, h9, h10⟩ := h3 hE s hs t ht hst
        ⟨S, hS1, fun u hu => by rw [← q2 u hu]; exact hS3 u hu⟩
        ⟨S', hS1', fun u hu => by rw [← q4 u hu]; exact hS3' u hu⟩
      exact ⟨i, ⟨h9, hE⟩, h10⟩
  choose B C h1 h2 using key
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ × CapIx)
  refine ⟨recovers_reference hk.1 (N4_6.ready_one e.opp hm), fun n => B (φ n).1 (φ n).2,
    fun n => C (φ n).1 (φ n).2, fun n => h1 (φ n).1 (φ n).2, ?_⟩
  filter_upwards [ae_all_iff.2 h2, hτ, n₁, n₂] with h h3 h4 h5 h6 p hp
  obtain ⟨ps, pt', pe⟩ := hp
  obtain ⟨S, hS1, hS2, hS3⟩ := h4.1.arc_up ps
  obtain ⟨S', hS1', hS2', hS3'⟩ := h4.2.arc_up pt'
  have c1 : ContinuousOn (Γ' h) (Icc 0 S) := h5.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2.le
  have c2 : ContinuousOn (Δ' h) (Icc 0 S') := h6.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2'.le
  obtain ⟨j, hj⟩ := hcov _ ((isCompact_Icc.image_of_continuousOn c1).union (isCompact_Icc.image_of_continuousOn c2)) (by
    rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h5.zero]; exact Or.inr (Or.inl rfl)
      · exact Or.inl (hS3 u ⟨h0, hu.2⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h6.zero]; exact Or.inr (Or.inr rfl)
      · exact Or.inl (hS3' u ⟨h0, hu.2⟩))
  obtain ⟨i, h7, h8⟩ := h3 j p.1 ⟨ps.1, ps.2.1⟩ p.2 ⟨pt'.1, pt'.2.1⟩ pe
    ⟨S, hS1, hS2, fun u hu => ⟨hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩), fun h0 => hS3 u ⟨h0, hu⟩⟩⟩
    ⟨S', hS1', hS2', fun u hu => ⟨hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩), fun h0 => hS3' u ⟨h0, hu⟩⟩⟩
  obtain ⟨n, hn⟩ := hφ (j, i)
  refine ⟨n, ?_⟩
  show h ∈ B (φ n).1 (φ n).2 ∧ (C (φ n).1 (φ n).2 h).covers _ _ _ _
  rw [hn]
  exact ⟨h7, h8⟩

/-- **27.4, ordered openings and prescribed closed tests.** -/
theorem n27_4 (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K :=
  ⟨side_graph hk hg, gate_order hk hg⟩

end IGBlueprint.Lib.N27_4Fin
