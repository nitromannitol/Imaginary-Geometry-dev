import IGBlueprint.Lib.N62_6FinRid
import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N43_1Fin

/-!
# `follows_edge` of node 79.1, `TailStep`: a simple curve which is a piece of a track

`germ_track`: if a piece of a simple curve `A` is a piece of the curve of a path `y`, and `y` does not stop, then near each inner time of the piece `A` has a
common arc with `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N61_4Fin (clock_all part_clock lin_mem lin_surj)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N79_1Pos (subarc_eq part_time)

/-- The clock of a track. -/
theorem trk_run {y : ℝ → ℂ} {z : ℂ} {T : ℝ} (h : Trk y z T) : ∃ χ : ℝ → ℝ, Monotone χ ∧ χ 0 = 0 ∧ χ 1 = 1 ∧ Continuous χ ∧
    ∀ τ ≤ T, h.crv.run (χ (Trk.ti T τ)) = pt (y τ) := by
  have h1 : h.crv = Curve.ofFun (N43_1Fin.ex h.raw) := (N17_2Chart.ofFun_eq fun u => (N43_1Fin.ex_coe _ u).symm).symm
  obtain ⟨χ, hχ⟩ := clock_all (γ := N43_1Fin.ex h.raw) (N43_1Fin.continuous_ex _).continuousOn
  exact ⟨χ, hχ.mono, hχ.zero, hχ.one, hχ.cont, fun τ hτ => by rw [h1, hχ.run _ (Trk.ti_mem hτ), h.at_ti hτ]⟩

/-- **A simple curve along a track.** -/
theorem germ_track {A : Curve} (hA : A.Simple) {y : ℝ → ℂ} {z : ℂ} {T : ℝ} (hy : Trk y z T) (hloc : ∀ τ < T, ∀ᶠ τ' in 𝓝[>] τ, y τ' ≠ y τ)
    {a b r₀ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hr : r₀ ∈ Ioo a b) (h : (A.part a b).subarc hy.crv) :
    ∃ τ ≤ T, Germ (fun x => value (A.run x)) y r₀ τ := by
  have hab : a < b := hr.1.trans hr.2
  have hQ := N4_5B.simple_part hA ha hab hb
  obtain ⟨p, q, hp, hpq, hq, e⟩ := subarc_eq hA ha hab hb h
  obtain ⟨χ, χm, χ0, χ1, χc, hχ⟩ := trk_run hy
  obtain ⟨φ, hφ⟩ := part_clock hy.crv hp hpq.le hq
  obtain ⟨k, k0, k1, -, km, hk, -⟩ := part_time hA ha hab hb
  rw [e] at hφ
  have hqp : 0 < q - p := by linarith
  -- each time of `A` is a time of the track
  have hs : ∀ x ∈ Ioo a b, ∃ τ ≤ T, ∃ w ∈ Icc (0:ℝ) 1, φ w = k x ∧ χ (Trk.ti T τ) = p + (q - p) * w ∧ pt (y τ) = A.run x := fun x hx => by
    have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have k2 : 0 < k x := k0 ▸ km ⟨le_rfl, hab.le⟩ hx' hx.1
    have k3 : k x < 1 := k1 ▸ km hx' ⟨hab.le, le_rfl⟩ hx.2
    obtain ⟨w, hw, e1⟩ := hφ.surj ⟨k2.le, k3.le⟩
    have hwm := lin_mem hpq.le hw
    obtain ⟨v, hv, e2⟩ := intermediate_value_Icc zero_le_one χc.continuousOn
      (show p + (q - p) * w ∈ Icc (χ 0) (χ 1) by rw [χ0, χ1]; exact ⟨hp.trans hwm.1, hwm.2.trans hq⟩)
    have hv0 : 0 < v := hv.1.lt_of_ne fun h0 => by
      rw [← h0, χ0] at e2
      have h1 : w = 0 := by
        rcases hw.1.eq_or_lt with h2 | h2
        · exact h2.symm
        · have := mul_pos hqp h2; linarith
      rw [h1, hφ.zero] at e1
      exact k2.ne e1
    obtain ⟨τ, hτ, rfl⟩ := Trk.exists_ti (T := T) hv hv0
    exact ⟨τ, hτ, w, hw, e1, e2, by rw [← hχ τ hτ, e2, ← hφ.run w hw, e1, hk x hx']⟩
  obtain ⟨ε, hε, hw⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ioo_mem_nhds hr.1 hr.2)
  rw [Real.closedBall_eq_Icc] at hw
  choose! τ τT w wI e1 e2 e3 using hs
  have hmo : ∀ x ∈ Ioo a b, ∀ x' ∈ Ioo a b, x < x' → τ x < τ x' := fun x hx x' hx' hxx => by
    have h1 := km (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx') hxx
    rw [← e1 x hx, ← e1 x' hx'] at h1
    have h2 : w x < w x' := not_le.1 fun h => (hφ.mono h).not_gt h1
    have h3 : χ (Trk.ti T (τ x)) < χ (Trk.ti T (τ x')) := by
      rw [e2 x hx, e2 x' hx']; linarith [mul_lt_mul_of_pos_left h2 hqp]
    exact Trk.ti_lt_iff.1 (not_le.1 fun h => (χm h).not_gt h3)
  have hl : r₀ - ε ∈ Icc (r₀ - ε) (r₀ + ε) := ⟨le_rfl, by linarith⟩
  have hu : r₀ + ε ∈ Icc (r₀ - ε) (r₀ + ε) := ⟨by linarith, le_rfl⟩
  -- the track is injective between these times
  have hinj : ∀ τ₁ τ₂ : ℝ, τ (r₀ - ε) ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ τ (r₀ + ε) → y τ₁ ≠ y τ₂ := by
    intro τ₁ τ₂ h1 h12 h2 he
    have hT := τT _ (hw hu)
    have hc : ∀ σ ∈ Icc τ₁ τ₂, ∃ w' ∈ Icc (0:ℝ) 1, p + (q - p) * w' = χ (Trk.ti T σ) ∧ (A.part a b).run (φ w') = pt (y σ) := fun σ hσ => by
      have m1 : χ (Trk.ti T σ) ∈ Icc p q := by
        refine ⟨le_trans ?_ (χm (Trk.ti_le (h1.trans hσ.1))), (χm (Trk.ti_le (hσ.2.trans h2))).trans ?_⟩
        · rw [e2 _ (hw hl)]; exact (lin_mem hpq.le (wI _ (hw hl))).1
        · rw [e2 _ (hw hu)]; exact (lin_mem hpq.le (wI _ (hw hu))).2
      obtain ⟨w', hw', e'⟩ := lin_surj hpq m1
      exact ⟨w', hw', e', by rw [hφ.run w' hw', e', hχ σ (hσ.2.trans (h2.trans hT))]⟩
    obtain ⟨w₁, hw₁, a1, a2⟩ := hc τ₁ ⟨le_rfl, h12.le⟩
    obtain ⟨w₂, hw₂, b1, b2⟩ := hc τ₂ ⟨h12.le, le_rfl⟩
    have h5 : φ w₁ = φ w₂ := hQ (hφ.mem hw₁) (hφ.mem hw₂) (by rw [a2, b2, he])
    obtain ⟨τ', h6, h7⟩ := ((hloc τ₁ (h12.trans_le (h2.trans hT))).and (Ioo_mem_nhdsGT h12)).exists
    obtain ⟨w', hw', d1, d2⟩ := hc τ' ⟨h7.1.le, h7.2.le⟩
    have l1 : w₁ ≤ w' := le_of_mul_le_mul_left (by linarith [χm (Trk.ti_le (T := T) h7.1.le)]) hqp
    have l2 : w' ≤ w₂ := le_of_mul_le_mul_left (by linarith [χm (Trk.ti_le (T := T) h7.2.le)]) hqp
    have h8 : φ w' = φ w₁ := le_antisymm ((hφ.mono l2).trans h5.ge) (hφ.mono l1)
    rw [h8, a2] at d2
    exact h6 (OnePoint.coe_injective d2.symm)
  have hval : ∀ x ∈ Icc (r₀ - ε) (r₀ + ε), value (A.run x) = y (τ x) := fun x hx => by rw [← e3 x (hw hx)]; rfl
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ : ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc (r₀ - ε) (r₀ + ε)) ∧ StrictMonoOn σ (Icc (r₀ - ε) (r₀ + ε)) ∧
      σ (r₀ - ε) = τ (r₀ - ε) ∧ σ (r₀ + ε) ≤ τ (r₀ + ε) ∧ ∀ x ∈ Icc (r₀ - ε) (r₀ + ε), y (σ x) = value (A.run x) := by
    refine N28_2Fin.follow_of_subset (α := fun x => value (A.run x)) (β := y) (by linarith) (hmo _ (hw hl) _ (hw hu) (by linarith)).le ?_ ?_ ?_ ?_
      (hval _ hl) ?_
    · intro x hx
      have h1 : A.run x ≠ pole := by rw [← e3 x (hw hx)]; exact OnePoint.coe_ne_infty _
      exact ((N4_5.continuousAt_value h1).comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
    · exact hy.cont.mono fun s hs => hs.2.trans (τT _ (hw hu))
    · intro x hx x' hx' h1
      have m : ∀ x ∈ Icc (r₀ - ε) (r₀ + ε), x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨ha.trans (hw hx).1.le, (hw hx).2.le.trans hb⟩
      simp only at h1
      rw [hval x hx, hval x' hx'] at h1
      exact hA (m x hx) (m x' hx') (by rw [← e3 x (hw hx), ← e3 x' (hw hx'), h1])
    · intro s hs s' hs' h1
      rcases lt_trichotomy s s' with h2 | h2 | h2
      · exact absurd h1 (hinj s s' hs.1 h2 hs'.2)
      · exact h2
      · exact absurd h1.symm (hinj s' s hs'.1 h2 hs.2)
    · intro x hx
      refine ⟨τ x, ⟨?_, ?_⟩, (hval x hx).symm⟩
      · rcases hx.1.eq_or_lt with h1 | h1
        · rw [h1]
        · exact (hmo _ (hw hl) _ (hw hx) h1).le
      · rcases hx.2.eq_or_lt with h1 | h1
        · rw [h1]
        · exact (hmo _ (hw hx) _ (hw hu) h1).le
  have hm : r₀ ∈ Icc (r₀ - ε) (r₀ + ε) := ⟨by linarith, by linarith⟩
  exact ⟨σ r₀, ((s2.monotoneOn hm hu hm.2).trans s4).trans (τT _ (hw hu)), ε, hε, σ, rfl, s1, s2, s5⟩

end IGBlueprint.Lib.N79_1Fed
