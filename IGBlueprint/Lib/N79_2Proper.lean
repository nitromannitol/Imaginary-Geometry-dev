import IGBlueprint.Lib.N79_2OuterEdge

/-! Which end of a ring goes to the hole.

`g` maps the ring `exp (-m) < ‖z‖ < 1` homeomorphically onto the unit disk minus a compact set `K`, and
takes values near the unit circle somewhere near the outer circle of the ring. Then `g z` tends to `K` when
`z` tends to the inner circle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N79_2

/-- An open round annulus is preconnected: it is the image of a vertical strip under `exp`. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = exp '' {w : ℂ | w.re ∈ Ioo (Real.log a) (Real.log b)} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (ha.trans h1)
      refine ⟨log z, ?_, exp_log hz⟩
      show (log z).re ∈ Ioo (Real.log a) (Real.log b)
      rw [log_re]
      exact ⟨Real.log_lt_log ha h1, Real.log_lt_log (norm_pos_iff.2 hz) h2⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_setOf_eq, norm_exp]
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_log ha]; exact Real.exp_lt_exp.2 h1
      · rw [← Real.exp_log hb]; exact Real.exp_lt_exp.2 h2
  rw [h]
  exact (((convex_Ioo _ _).linear_preimage reLm).isPreconnected).image _
    continuous_exp.continuousOn

theorem ring_hole {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {g g' : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKD : K ⊆ ball 0 1) (hD : ¬ ball (0 : ℂ) 1 ⊆ K)
    (hg : ContinuousOn g {z | r < ‖z‖ ∧ ‖z‖ < 1})
    (hg' : ContinuousOn g' (ball 0 1 \ K))
    (hmap : MapsTo g {z | r < ‖z‖ ∧ ‖z‖ < 1} (ball 0 1 \ K))
    (hmap' : MapsTo g' (ball 0 1 \ K) {z | r < ‖z‖ ∧ ‖z‖ < 1})
    (hleft : ∀ z, r < ‖z‖ → ‖z‖ < 1 → g' (g z) = z)
    (hright : ∀ ζ ∈ ball (0 : ℂ) 1 \ K, g (g' ζ) = ζ)
    (houter : ∀ ε > 0, ∀ δ > 0, ∃ z : ℂ, r < ‖z‖ ∧ ‖z‖ < 1 ∧ 1 - δ < ‖z‖ ∧ 1 - ε < ‖g z‖) :
    ∀ η > 0, ∃ δ > 0, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → ‖z‖ < r + δ →
      infDist (g z) K < η ∧ ‖g z‖ < 1 := by
  set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1} with hA
  -- the compact set lies in a smaller disk
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ < 1, ∀ ζ ∈ K, ‖ζ‖ ≤ ρ := by
    obtain ⟨ζ, hζ, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖ζ‖, mem_ball_zero_iff.1 (hKD hζ), fun ξ hξ => hmax hξ⟩
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨ζ, hζ⟩ := hKne; exact (norm_nonneg ζ).trans (hρ ζ hζ)
  set ρ' := (ρ + 1) / 2 with hρ'
  have hρρ : ρ < ρ' := by rw [hρ']; linarith
  have hρ'1 : ρ' < 1 := by rw [hρ']; linarith
  -- the circle of radius `ρ'` is pulled back to a compact part of the ring
  have hC : sphere (0 : ℂ) ρ' ⊆ ball 0 1 \ K := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    refine ⟨mem_ball_zero_iff.2 (hζ ▸ hρ'1), fun h => ?_⟩
    have := hρ ζ h
    linarith
  have hCc : IsCompact (g' '' sphere (0 : ℂ) ρ') :=
    (isCompact_sphere _ _).image_of_continuousOn (hg'.mono hC)
  have hCne : (g' '' sphere (0 : ℂ) ρ').Nonempty :=
    (NormedSpace.sphere_nonempty.2 (hρ0.trans hρρ.le)).image _
  have hCA : g' '' sphere (0 : ℂ) ρ' ⊆ A := by
    rintro z ⟨ζ, hζ, rfl⟩; exact hmap' (hC hζ)
  obtain ⟨δ, hδ0, hδ, hδr⟩ : ∃ δ > 0, (∀ z ∈ g' '' sphere (0 : ℂ) ρ', r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ) ∧
      r + δ ≤ 1 := by
    obtain ⟨z1, hz1, hmin⟩ := hCc.exists_isMinOn hCne continuous_norm.continuousOn
    obtain ⟨z2, hz2, hmax⟩ := hCc.exists_isMaxOn hCne continuous_norm.continuousOn
    refine ⟨min (‖z1‖ - r) (1 - ‖z2‖), lt_min (by linarith [(hCA hz1).1]) (by linarith [(hCA hz2).2]),
      fun z hz => ?_, ?_⟩
    · have h1 : ‖z1‖ ≤ ‖z‖ := hmin hz
      have h2 : ‖z‖ ≤ ‖z2‖ := hmax hz
      exact ⟨by linarith [min_le_left (‖z1‖ - r) (1 - ‖z2‖)],
        by linarith [min_le_right (‖z1‖ - r) (1 - ‖z2‖)]⟩
    · linarith [min_le_left (‖z1‖ - r) (1 - ‖z2‖), (hCA hz1).2]
  -- a sub-annulus off that compact set stays on one side of the circle
  have hside (a b : ℝ) (ha : r ≤ a) (hb : b ≤ 1) (hab : b ≤ r + δ ∨ 1 - δ ≤ a) :
      (∀ z, a < ‖z‖ → ‖z‖ < b → ‖g z‖ < ρ') ∨ (∀ z, a < ‖z‖ → ‖z‖ < b → ρ' < ‖g z‖) := by
    set B : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b} with hB
    have hBA : B ⊆ A := fun z hz => ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
    have hne : ∀ z ∈ B, ‖g z‖ ≠ ρ' := fun z hz h => by
      have hz' : z ∈ g' '' sphere (0 : ℂ) ρ' :=
        ⟨g z, mem_sphere_zero_iff_norm.2 h, hleft z (hBA hz).1 (hBA hz).2⟩
      obtain ⟨h1, h2⟩ := hδ z hz'
      rcases hab with h3 | h3
      · linarith [hz.2]
      · linarith [hz.1]
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [not_forall, not_lt] at h1 h2
    obtain ⟨z1, hz1a, hz1b, hz1⟩ := h1
    obtain ⟨z2, hz2a, hz2b, hz2⟩ := h2
    have hBc : IsPreconnected B := isPreconnected_annulus (hr0.trans_le ha)
      ((hr0.trans_le ha).trans (hz1a.trans hz1b))
    obtain ⟨z, hz, hzρ⟩ := hBc.intermediate_value (show z2 ∈ B from ⟨hz2a, hz2b⟩)
      (show z1 ∈ B from ⟨hz1a, hz1b⟩) ((hg.mono hBA).norm) ⟨hz2, hz1⟩
    exact hne z hz hzρ
  have hout : ∀ z, 1 - δ < ‖z‖ → ‖z‖ < 1 → ρ' < ‖g z‖ := by
    rcases hside (1 - δ) 1 (by linarith) le_rfl (Or.inr le_rfl) with h | h
    · obtain ⟨z, -, hz1, hzd, hzg⟩ := houter (1 - ρ') (by linarith) δ hδ0
      have := h z hzd hz1
      linarith
    · exact h
  have hin : ∀ z, r < ‖z‖ → ‖z‖ < r + δ → ‖g z‖ < ρ' := by
    rcases hside r (r + δ) le_rfl hδr (Or.inl le_rfl) with h | h
    · exact h
    exfalso
    -- there are points off `K` which tend to `K`
    obtain ⟨ζ0, hζ0K, hζ0⟩ : ∃ ζ ∈ K, ζ ∈ closure (ball (0 : ℂ) 1 \ K) := by
      by_contra hcon
      push Not at hcon
      have hD' : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
      obtain ⟨ξ, hξD, hξK⟩ := not_subset.1 hD
      obtain ⟨κ, hκ⟩ := hKne
      have h := hD' (closure (ball (0 : ℂ) 1 \ K))ᶜ Kᶜ isClosed_closure.isOpen_compl
        hK.isClosed.isOpen_compl (fun z hz => by
          by_cases hzK : z ∈ K
          · exact Or.inl (hcon z hzK)
          · exact Or.inr hzK)
        ⟨κ, hKD hκ, hcon κ hκ⟩ ⟨ξ, hξD, hξK⟩
      obtain ⟨z, hzD, hz1, hz2⟩ := h
      exact hz1 (subset_closure ⟨hzD, hz2⟩)
    obtain ⟨ζ, hζ, hlim⟩ := mem_closure_iff_seq_limit.1 hζ0
    have hzA (n : ℕ) : g' (ζ n) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (hmap' (hζ n)).2.le
    obtain ⟨z0, -, φ, hφ, hz0⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzA
    have hζφ : Tendsto (fun n => ζ (φ n)) atTop (𝓝 ζ0) := hlim.comp hφ.tendsto_atTop
    have hgz : (fun n => g (g' (ζ (φ n)))) = fun n => ζ (φ n) :=
      funext fun n => hright _ (hζ _)
    have hnorm : Tendsto (fun n => ‖g' (ζ (φ n))‖) atTop (𝓝 ‖z0‖) := hz0.norm
    have hge : r ≤ ‖z0‖ := ge_of_tendsto' hnorm fun n => (hmap' (hζ _)).1.le
    have hle : ‖z0‖ ≤ 1 := le_of_tendsto' hnorm fun n => (hmap' (hζ _)).2.le
    have hζ0n : ‖ζ0‖ ≤ ρ := hρ ζ0 hζ0K
    have hsmall : ∀ᶠ n in atTop, ‖ζ (φ n)‖ < ρ' := hζφ.norm.eventually_lt_const (hζ0n.trans_lt hρρ)
    have hnotin : ¬ (r < ‖z0‖ ∧ ‖z0‖ < 1) := fun hz0A => by
      have hz0A' : z0 ∈ A := hz0A
      have hAo : IsOpen A :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have h := ((hg.continuousAt (hAo.mem_nhds hz0A')).tendsto).comp hz0
      rw [show (g ∘ (fun n => g' (ζ n)) ∘ φ) = fun n => ζ (φ n) from hgz] at h
      have := tendsto_nhds_unique h hζφ
      exact (hmap hz0A').2 (this ▸ hζ0K)
    have hends : ‖z0‖ = r ∨ ‖z0‖ = 1 := by
      rcases hge.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases hle.eq_or_lt with h2 | h2
      · exact Or.inr h2
      exact absurd ⟨h1, h2⟩ hnotin
    rcases hends with h1 | h1
    · have h2 : ∀ᶠ n in atTop, ‖g' (ζ (φ n))‖ < r + δ := hnorm.eventually_lt_const (by linarith)
      obtain ⟨n, hn, hn'⟩ := (h2.and hsmall).exists
      have := h _ (hmap' (hζ (φ n))).1 hn
      rw [hright _ (hζ _)] at this
      linarith
    · have h2 : ∀ᶠ n in atTop, 1 - δ < ‖g' (ζ (φ n))‖ := hnorm.eventually_const_lt (by linarith)
      obtain ⟨n, hn, hn'⟩ := (h2.and hsmall).exists
      have := hout _ hn (hmap' (hζ (φ n))).2
      rw [hright _ (hζ _)] at this
      linarith
  -- conclusion
  intro η hη
  by_contra hcon
  push Not at hcon
  have hseq (n : ℕ) : ∃ z : ℂ, r < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖z‖ < r + min δ (1 / (n + 1)) ∧
      (infDist (g z) K < η → 1 ≤ ‖g z‖) :=
    hcon _ (lt_min hδ0 (by positivity))
  choose z hz1 hz2 hz3 hz4 using hseq
  have hzin (n : ℕ) : ‖g (z n)‖ < ρ' :=
    hin _ (hz1 n) ((hz3 n).trans_le (by linarith [min_le_left δ (1 / ((n : ℝ) + 1))]))
  have hzb (n : ℕ) : g (z n) ∈ closedBall (0 : ℂ) ρ' := mem_closedBall_zero_iff.2 (hzin n).le
  obtain ⟨ζ1, hζ1, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) ρ').tendsto_subseq hzb
  have hfar (n : ℕ) : η ≤ infDist (g (z n)) K := by
    by_contra h
    have := hz4 n (not_le.1 h)
    linarith [hzin n]
  have hfar1 : η ≤ infDist ζ1 K :=
    ge_of_tendsto' ((continuous_infDist_pt K).continuousAt.tendsto.comp hlim) fun n => hfar _
  have hζ1D : ζ1 ∈ ball (0 : ℂ) 1 \ K := by
    refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hζ1).trans_lt hρ'1), fun h => ?_⟩
    rw [infDist_zero_of_mem h] at hfar1
    linarith
  have hDK : IsOpen (ball (0 : ℂ) 1 \ K) := isOpen_ball.sdiff hK.isClosed
  have hback := ((hg'.continuousAt (hDK.mem_nhds hζ1D)).tendsto).comp hlim
  have hback' : Tendsto (fun n => z (φ n)) atTop (𝓝 (g' ζ1)) :=
    hback.congr fun n => hleft _ (hz1 _) (hz2 _)
  have hto : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.comp hφ.tendsto_atTop)
      (fun n => (hz1 _).le) fun n => ?_
    exact (hz3 (φ n)).le.trans (by
      simp only [Function.comp_apply]
      linarith [min_le_right δ (1 / ((φ n : ℝ) + 1))])
  have h := tendsto_nhds_unique hback'.norm hto
  exact (hmap' hζ1D).1.ne' h

#print axioms ring_hole

end IGBlueprint.Lib.N79_2
