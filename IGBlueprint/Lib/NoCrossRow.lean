import IGBlueprint.Lib.NoCrossDefs
import IGBlueprint.Lib.N27_5BankMatch

/-!
# Rows: one strand moves, the other point is fixed
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

/-- The central value of a lift on a rectangle: the same number along the row and along the column. -/
theorem val_ex {a b : ℝ → ℂ} {Sa Sb F : ℝ → ℝ → ℝ} {s1 s2 t1 t2 s t Ta Tb σ : ℝ} (hs : s1 < s2) (ht : t1 < t2)
    (hsm : s ∈ Icc s1 s2) (htm : t ∈ Icc t1 t2) (_ha : Sec a Sa s) (_hb : Sec b Sb t)
    (hF : LiftOn (Icc s1 s2 ×ˢ Icc t1 t2) a b F)
    (hm : a s = b t → ∃ (e : Side) (D : ℤ), σ = e.sign ∧ Tb - Ta = fullTurn * D ∧
      ((t = t2 ∧ Meet a b Sa Sb s t e D) ∨ Touch a b Sa Sb s t e D)) :
    ∃ v, Val a Sa Ta (Icc s1 s2) (fun u => F u t) σ (b t) s v ∧ Val b Sb Tb (Icc t1 t2) (fun u => F s u) (-σ) (a s) t v := by
  by_cases h : a s = b t
  swap
  · exact ⟨F s t, Or.inl ⟨h, rfl⟩, Or.inl ⟨Ne.symm h, rfl⟩⟩
  obtain ⟨e, D, rfl, hT, hM⟩ := hm h
  obtain ⟨w, J, F0, hw, hG, hF0, hJ⟩ : ∃ (w : ℝ) (J : Set ℝ) (F0 : ℝ → ℝ → ℝ), 0 < w ∧ Grid a b s t w J ∧
      Form a b Sa Sb s t e D w J F0 ∧ (J = univ ∨ (J = Iic t ∧ t = t2)) := by
    rcases hM with ⟨h2, M⟩ | M
    · obtain ⟨w, hw, hG, F0, hF0⟩ := M.toF
      exact ⟨w, _, F0, hw, hG, hF0, Or.inr ⟨rfl, h2⟩⟩
    · obtain ⟨w, hw, hG, F0, hF0⟩ := M.tch
      exact ⟨w, _, F0, hw, hG, hF0, Or.inl rfl⟩
  -- the box around `(s, t)`
  obtain ⟨s1', hs1'⟩ : ∃ x, x = max s1 (s - w) := ⟨_, rfl⟩
  obtain ⟨s2', hs2'⟩ : ∃ x, x = min s2 (s + w) := ⟨_, rfl⟩
  obtain ⟨t1', ht1'⟩ : ∃ x, x = max t1 (t - w) := ⟨_, rfl⟩
  obtain ⟨t2', ht2'⟩ : ∃ x, x = min t2 (t + w) := ⟨_, rfl⟩
  have A1 : s - w ≤ s1' := hs1' ▸ le_max_right _ _
  have A2 : s1' ≤ s := hs1' ▸ max_le hsm.1 (by linarith)
  have A3 : s ≤ s2' := hs2' ▸ le_min hsm.2 (by linarith)
  have A4 : s2' ≤ s + w := hs2' ▸ min_le_right _ _
  have A5 : s1' < s2' := by
    rw [hs1', hs2']
    exact max_lt (lt_min hs (by linarith [hsm.1])) (lt_min (by linarith [hsm.2]) (by linarith))
  have B1 : t - w ≤ t1' := ht1' ▸ le_max_right _ _
  have B2 : t1' ≤ t := ht1' ▸ max_le htm.1 (by linarith)
  have B3 : t ≤ t2' := ht2' ▸ le_min htm.2 (by linarith)
  have B4 : t2' ≤ t + w := ht2' ▸ min_le_right _ _
  have B5 : t1' < t2' := by
    rw [ht1', ht2']
    exact max_lt (lt_min ht (by linarith [htm.1])) (lt_min (by linarith [htm.2]) (by linarith))
  have S1 : s1 ≤ s1' := hs1' ▸ le_max_left _ _
  have S2 : s2' ≤ s2 := hs2' ▸ min_le_left _ _
  have T1 : t1 ≤ t1' := ht1' ▸ le_max_left _ _
  have T2 : t2' ≤ t2 := ht2' ▸ min_le_left _ _
  have hbox : Icc t1' t2' ⊆ J := by
    rcases hJ with rfl | ⟨rfl, h2⟩
    · exact subset_univ _
    · exact fun v hv => mem_Iic.2 (hv.2.trans (T2.trans h2.ge))
  have hQ := hG s1' s2' t1' t2' A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 hbox
  set Q := {p : ℝ × ℝ | p ∈ Icc s1' s2' ×ˢ Icc t1' t2' ∧ a p.1 ≠ b p.2} with hQd
  have Q1 : Q ⊆ {p | p ∈ Icc s1 s2 ×ˢ Icc t1 t2 ∧ a p.1 ≠ b p.2} := fun p hp =>
    ⟨⟨Icc_subset_Icc S1 S2 hp.1.1, Icc_subset_Icc T1 T2 hp.1.2⟩, hp.2⟩
  have Q2 : Q ⊆ {p | p ∈ Icc (s - w) (s + w) ×ˢ (Icc (t - w) (t + w) ∩ J) ∧ a p.1 ≠ b p.2} := fun p hp =>
    ⟨⟨Icc_subset_Icc A1 A4 hp.1.1, Icc_subset_Icc B1 B4 hp.1.2, hbox hp.1.2⟩, hp.2⟩
  have hE : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 - F0 p.1 p.2) Q := (hF.1.mono Q1).sub (hF0.lift.1.mono Q2)
  have hint : ∀ p ∈ Q, ∀ q ∈ Q, ∃ n : ℤ, (F p.1 p.2 - F0 p.1 p.2) - (F q.1 q.2 - F0 q.1 q.2) = n * (2 * π) := by
    intro p hp q hq
    obtain ⟨n, hn⟩ := IGBlueprint.Lib.N27_5.argOf_sub_turns (hF.2 p.1 p.2 (Q1 hp).1 hp.2) (hF0.lift.2 p.1 p.2 (Q2 hp).1 hp.2)
    obtain ⟨m, hm⟩ := IGBlueprint.Lib.N27_5.argOf_sub_turns (hF.2 q.1 q.2 (Q1 hq).1 hq.2) (hF0.lift.2 q.1 q.2 (Q2 hq).1 hq.2)
    exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩
  have hconst := IGBlueprint.Lib.N27_5.const_of_turns hQ hE hint
  have tm : t ∈ Icc t1' t2' := ⟨B2, B3⟩
  have sm : s ∈ Icc s1' s2' := ⟨A2, A3⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∈ Q := by
    rcases A3.lt_or_eq with h1 | h1
    · exact ⟨(s2', t), ⟨⟨A5.le, le_rfl⟩, tm⟩, (hF0.right s2' ⟨h1, A4⟩).1⟩
    · exact ⟨(s1', t), ⟨⟨le_rfl, A5.le⟩, tm⟩, (hF0.left s1' ⟨A1, h1 ▸ A5⟩).1⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ p ∈ Q, F p.1 p.2 = F0 p.1 p.2 + K :=
    ⟨F q.1 q.2 - F0 q.1 q.2, fun p hp => by have := hconst p hp q hq; linarith⟩
  refine ⟨Ta + K + e.sign * π / 2, Or.inr ⟨h, w, K, hw, ?_, ?_, rfl⟩,
    Or.inr ⟨h.symm, w, e.sign * π - fullTurn * D + K, hw, ?_, ?_, ?_⟩⟩
  · intro u hu h1 h2
    have f := hF0.right u ⟨h1, h2.le⟩
    have hp : (u, t) ∈ Q := ⟨⟨⟨by linarith, hs2' ▸ le_min hu.2 h2.le⟩, tm⟩, f.1⟩
    refine ⟨f.1, ?_⟩
    have := hK _ hp
    simp only at this ⊢
    rw [this, f.2]
  · intro u hu h1 h2
    have f := hF0.left u ⟨h1.le, h2⟩
    have hp : (u, t) ∈ Q := ⟨⟨⟨hs1' ▸ max_le hu.1 h1.le, by linarith⟩, tm⟩, f.1⟩
    refine ⟨f.1, ?_⟩
    have := hK _ hp
    simp only at this ⊢
    rw [this, f.2]
  · intro u hu h1 h2
    rcases hJ with rfl | ⟨rfl, h3⟩
    swap
    · exact absurd hu.2 (not_le.2 (h3 ▸ h1))
    have f := hF0.after u ⟨h1, h2.le⟩ (mem_univ _)
    have hp : (s, u) ∈ Q := ⟨⟨sm, by linarith, ht2' ▸ le_min hu.2 h2.le⟩, f.1⟩
    refine ⟨Ne.symm f.1, ?_⟩
    have := hK _ hp
    simp only at this ⊢
    rw [this, f.2]
    ring
  · intro u hu h1 h2
    have f := hF0.before u ⟨h1.le, h2⟩
    have hp : (s, u) ∈ Q := ⟨⟨sm, ht1' ▸ max_le hu.1 h1.le, by linarith⟩, f.1⟩
    refine ⟨Ne.symm f.1, ?_⟩
    have := hK _ hp
    simp only at this ⊢
    rw [this, f.2]
    ring
  · linear_combination -hT

/-- Two lifts along the same strand, with the same jumps, differ by one constant, also in the central values. -/
theorem row_same {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nontrivial) {c : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {p : ℂ}
    {T σ ℓ ℓ' : ℝ → ℝ} (hc : ContinuousOn c I) (hl : ContinuousOn ℓ {u | u ∈ I ∧ c u ≠ p})
    (hl' : ContinuousOn ℓ' {u | u ∈ I ∧ c u ≠ p}) (hd : ∀ u ∈ I, c u ≠ p → ∃ n : ℤ, ℓ u - ℓ' u = n * π)
    (hv : ∀ u ∈ I, c u = p → (∃ v, Val c S (T u) I ℓ (σ u) p u v) ∧ ∃ v, Val c S (T u) I ℓ' (σ u) p u v) :
    ∃ K : ℝ, ∀ u ∈ I, ∀ v v', Val c S (T u) I ℓ (σ u) p u v → Val c S (T u) I ℓ' (σ u) p u v' → v - v' = K := by
  -- near `u0`, and off it, the difference of the two lifts is the difference of the central values
  have key : ∀ u0 ∈ I, ∀ v v', Val c S (T u0) I ℓ (σ u0) p u0 v → Val c S (T u0) I ℓ' (σ u0) p u0 v' →
      ∀ᶠ u in 𝓝[I \ {u0}] u0, c u ≠ p ∧ ℓ u - ℓ' u = v - v' := by
    intro u0 hu0 v v' h h'
    by_cases hz : c u0 = p
    · rcases h with ⟨hne, -⟩ | ⟨-, w, k, hw, hr, hlf, rfl⟩
      · exact absurd hz hne
      rcases h' with ⟨hne, -⟩ | ⟨-, w', k', hw', hr', hlf', rfl⟩
      · exact absurd hz hne
      have hm : 0 < min w w' := lt_min hw hw'
      have hU : Ioo (u0 - min w w') (u0 + min w w') ∈ 𝓝 u0 := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with u hu hu'
      obtain ⟨huI, hne⟩ := hu'
      have h1 := min_le_left w w'
      have h2 := min_le_right w w'
      rcases lt_or_gt_of_ne (show u ≠ u0 by simpa using hne) with hlt | hgt
      · obtain ⟨a1, a2⟩ := hlf u huI (by linarith [hu.1]) hlt
        obtain ⟨-, a3⟩ := hlf' u huI (by linarith [hu.1]) hlt
        exact ⟨a1, by rw [a2, a3]; ring⟩
      · obtain ⟨a1, a2⟩ := hr u huI hgt (by linarith [hu.2])
        obtain ⟨-, a3⟩ := hr' u huI hgt (by linarith [hu.2])
        exact ⟨a1, by rw [a2, a3]; ring⟩
    · rcases h with ⟨-, rfl⟩ | ⟨hz', -⟩
      swap
      · exact absurd hz' hz
      rcases h' with ⟨-, rfl⟩ | ⟨hz', -⟩
      swap
      · exact absurd hz' hz
      have hne : ∀ᶠ u in 𝓝[I] u0, c u ≠ p := (hc u0 hu0).eventually_ne hz
      have hZ : u0 ∈ {u | u ∈ I ∧ c u ≠ p} := ⟨hu0, hz⟩
      have hcont : ContinuousWithinAt (fun u => ℓ u - ℓ' u) I u0 := by
        refine ((hl u0 hZ).sub (hl' u0 hZ)).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, hne] with u h1 h2 using ⟨h1, h2⟩
      have hclose := hcont.tendsto (Metric.ball_mem_nhds _ Real.pi_pos)
      refine Filter.Eventually.filter_mono (nhdsWithin_mono u0 sdiff_subset) ?_
      filter_upwards [hclose, hne, self_mem_nhdsWithin] with u h1 h2 h3
      refine ⟨h2, ?_⟩
      obtain ⟨n, hn1⟩ := hd u h3 h2
      obtain ⟨n0, hn0⟩ := hd u0 hu0 hz
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hn1, hn0, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos] at h1
      have h4 : |(n : ℝ) - n0| < 1 := by
        by_contra h5
        exact absurd h1 (not_lt.2 (le_mul_of_one_le_left Real.pi_pos.le (not_lt.1 h5)))
      have h6 : |n - n0| < 1 := by exact_mod_cast h4
      have h7 : n = n0 := by
        have := Int.abs_lt_one_iff.1 h6
        omega
      rw [hn1, hn0, h7]
  have hNB : ∀ u0 ∈ I, (𝓝[I \ {u0}] u0).NeBot := by
    intro u0 hu0
    obtain ⟨y, hy, hne⟩ := hn.exists_ne u0
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rcases lt_or_gt_of_ne hne with h | h
    · refine closure_mono (s := Ioo y u0) (t := I \ {u0}) (fun z hz => ⟨hI.out hy hu0 ⟨hz.1.le, hz.2.le⟩, hz.2.ne⟩) ?_
      rw [closure_Ioo h.ne]
      exact right_mem_Icc.2 h.le
    · refine closure_mono (s := Ioo u0 y) (t := I \ {u0}) (fun z hz => ⟨hI.out hu0 hy ⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩) ?_
      rw [closure_Ioo h.ne]
      exact left_mem_Icc.2 h.le
  have ex : ∀ u0 ∈ I, ∃ v v', Val c S (T u0) I ℓ (σ u0) p u0 v ∧ Val c S (T u0) I ℓ' (σ u0) p u0 v' := by
    intro u0 hu0
    by_cases hz : c u0 = p
    · obtain ⟨⟨v, h⟩, ⟨v', h'⟩⟩ := hv u0 hu0 hz
      exact ⟨v, v', h, h'⟩
    · exact ⟨_, _, Or.inl ⟨hz, rfl⟩, Or.inl ⟨hz, rfl⟩⟩
  choose V V' hV hV' using ex
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → ℝ, ∀ x : I, Δ x = V x.1 x.2 - V' x.1 x.2 := ⟨_, fun _ => rfl⟩
  have hD : ∀ u0, ∀ hu0 : u0 ∈ I, ∀ v v', Val c S (T u0) I ℓ (σ u0) p u0 v →
      Val c S (T u0) I ℓ' (σ u0) p u0 v' → v - v' = Δ ⟨u0, hu0⟩ := by
    intro u0 hu0 v v' h h'
    have := hNB u0 hu0
    obtain ⟨u, h1, h2⟩ := ((key u0 hu0 v v' h h').and (key u0 hu0 _ _ (hV u0 hu0) (hV' u0 hu0))).exists
    rw [hΔ, ← h1.2]
    exact h2.2
  have hloc : IsLocallyConstant Δ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨u0, hu0⟩
    have h1 : ∀ᶠ u in 𝓝[I] u0, ∀ hu : u ∈ I, Δ ⟨u, hu⟩ = Δ ⟨u0, hu0⟩ := by
      have e : 𝓝[I] u0 = pure u0 ⊔ 𝓝[I \ {u0}] u0 := by
        rw [← nhdsWithin_insert, insert_sdiff_singleton, insert_eq_of_mem hu0]
      rw [e, eventually_sup]
      refine ⟨by simp, ?_⟩
      filter_upwards [key u0 hu0 _ _ (hV u0 hu0) (hV' u0 hu0)] with u h hu
      rw [← hD u hu (ℓ u) (ℓ' u) (Or.inl ⟨h.1, rfl⟩) (Or.inl ⟨h.1, rfl⟩), hΔ]
      exact h.2
    have h2 : Tendsto (fun x : I => (x : ℝ)) (𝓝 ⟨u0, hu0⟩) (𝓝[I] u0) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun x => x.2⟩
    filter_upwards [h2.eventually h1] with x hx using hx x.2
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI.isPreconnected
  obtain ⟨y, hy⟩ := hn.nonempty
  refine ⟨Δ ⟨y, hy⟩, fun u hu v v' h h' => ?_⟩
  rw [hD u hu v v' h h']
  exact hloc.apply_eq_of_preconnectedSpace _ _

end IGBlueprint.NoCross
