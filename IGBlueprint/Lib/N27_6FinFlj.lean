import IGBlueprint.Lib.N27_6FinFli

/-!
# Node 27.6: the index of the flank

`Flk.index`: at every point of the flank the index of the turning is minus the terminal index of the arm.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H
open IGBlueprint.Lib.N28_2Fin (isOpen_alive)

variable {p : Seed} {U : Window} {m : ℂ → ℝ} {W : WallCollar} {γ : Ray} {j : ℤ} {x R : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
  {ω : ℝ → ℝ} {f : ℂ → ℂ}

theorem fp_argval (e : Side) {w : ℝ} (hw : 0 < w) : (fp e w).arg = e.select π 0 := by
  unfold fp
  cases e
  · rw [Complex.arg_ofReal_of_neg (by simp only [Side.sign]; linarith)]; rfl
  · rw [Complex.arg_ofReal_of_nonneg (by simp only [Side.sign]; linarith)]; rfl

/-- Near a point of the flank the logarithm turns by less than `π`. -/
theorem Flk.local_osc (F : Flk W U γ j e R f ω) (hN : N28_2Fin.Fine U γ) {w₀ : ℝ} (hw : w₀ ∈ Ioo 0 R) :
    ∃ ε > 0, Ioo (w₀ - ε) (w₀ + ε) ⊆ Ioo 0 R ∧
      ∀ u ∈ Ioo (w₀ - ε) (w₀ + ε), ∀ v ∈ Ioo (w₀ - ε) (w₀ + ε), |(lg U γ (ω u) - lg U γ (ω v)).im| < π := by
  have hc : ContinuousAt (fun w => (lg U γ (ω w)).im) w₀ :=
    (Complex.continuous_im.comp_continuousOn ((lg_cont hN).comp F.cont F.alive)).continuousAt (isOpen_Ioo.mem_nhds hw)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_Ioo.mem_nhds hw)
    (hc.tendsto (ball_mem_nhds _ (show 0 < π / 2 by positivity))))
  rw [Real.ball_eq_Ioo] at h1
  refine ⟨ε, hε, fun w hw => (h1 hw).1, fun u hu v hv => ?_⟩
  have h2 : dist (lg U γ (ω u)).im (lg U γ (ω w₀)).im < π / 2 := (h1 hu).2
  have h3 : dist (lg U γ (ω v)).im (lg U γ (ω w₀)).im < π / 2 := (h1 hv).2
  rw [Real.dist_eq] at h2 h3
  rw [Complex.sub_im]
  have h4 := abs_sub_le (lg U γ (ω u)).im (lg U γ (ω w₀)).im (lg U γ (ω v)).im
  rw [abs_sub_comm (lg U γ (ω w₀)).im] at h4
  linarith

/-- **The index near the landing.** -/
theorem Flk.near_index (F : Flk W U γ j e S.r S.f ω) (hW : W.good p U m) (hN : Nice U γ) (hU : properData U m)
    (hl : W.lands U p γ j x) (hnp : ¬ Ray.lands U 0 γ pole) (hS : W.sector U p γ j x e S α) {j' : ℤ}
    (hj : (W.arm U p γ j).terminalIndex x j') :
    ∃ δ > 0, Ioo 0 δ ⊆ Ioo 0 S.r ∧ ∀ u ∈ Ioo 0 δ, ∀ v ∈ Ioo 0 δ, u < v →
      S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + (-j' : ℤ) * fullTurn := by
  have hF := hN.fine
  have hr0 : 0 < S.r := by have := hS.1; linarith
  obtain ⟨s, C, -, hosc⟩ := lands_cut hN hU hW hl hnp
  have hlate := F.late hr0 hF
  have h1 : ∀ᶠ w in 𝓝[>] (0 : ℝ), ω w ∈ Alive U γ ∩ Ioi (s : ℝ) := hlate (N25_6Fin.late_mem C.mem)
  obtain ⟨δ₁, hδ₁, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ₁' : (0 : ℝ) < δ₁ := hδ₁
  set δ := min δ₁ S.r with hδ
  have hδ0 : 0 < δ := lt_min hδ₁' hr0
  have hO : Ioo 0 δ ⊆ Ioo 0 S.r := Ioo_subset_Ioo_right (min_le_right _ _)
  have hO1 : Ioo 0 δ ⊆ Ioo 0 δ₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hosc' : ∀ u ∈ Ioo 0 δ, ∀ v ∈ Ioo 0 δ, |(lg U γ (ω u) - lg U γ (ω v)).im| < π := fun u hu v hv => by
    have h3 := h2 (hO1 hu)
    have h4 := h2 (hO1 hv)
    have h5 := hosc _ h4.1 _ h3.1 (le_of_lt h4.2) (le_of_lt h3.2)
    have h6 : lg U γ (ω u) - lg U γ (ω v) = Ray.logPath U γ (ω u) - Ray.logPath U γ (ω v) := by
      unfold lg; simp only [Function.comp_apply, deck]; ring
    rw [h6]; exact h5
  obtain ⟨n, hn⟩ := F.pairs hW hF hS hO hosc'
  refine ⟨δ, hδ0, hO, ?_⟩
  suffices h : n = -j' by rw [← h]; exact hn
  -- the limit at the landing
  obtain ⟨-, hj2⟩ := hj
  rw [arm_I] at hj2
  obtain ⟨v, ⟨hvH, hvl⟩, hv⟩ := ((hlate.eventually hj2).and (Ioo_mem_nhdsGT hδ0)).exists
  have hvS := hO hv
  have hpv : (W.arm U p γ j).pos (ω v) = S.f (fp e v) := by
    rw [arm_pos hF (F.alive v hvS)]; exact (F.pos v hvS).symm
  rw [hpv] at hvH hvl
  have hS' := hS
  obtain ⟨-, -, hT, hSi, hSc, hS0, -⟩ := hS'
  have h0K : (0 : ℂ) ∈ closure (halfDisk S.r) := by simpa using real_mem (r := S.r) (t := 0) (by simpa using hr0)
  have hvK := fp_mem e hvS
  have hv0 : fp e v ≠ 0 := fun h => by
    have h3 : fp e v = fp e 0 := by rw [h]; simp [fp]
    exact hv.1.ne' (fp_inj h3)
  have l1 : Tendsto (fun u => S.turn (fp e v) (fp e u)) (𝓝[>] (0 : ℝ)) (𝓝 (S.turn (fp e v) 0)) := by
    have h3 := hT.1 (fp e v, 0) ⟨hvK, h0K, hv0⟩
    have h4 : Tendsto (fun u : ℝ => (fp e v, fp e u)) (𝓝[>] (0 : ℝ))
        (𝓝[{z : ℂ × ℂ | z.1 ∈ closure (halfDisk S.r) ∧ z.2 ∈ closure (halfDisk S.r) ∧ z.1 ≠ z.2}] (fp e v, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h5 := (fp_cont e).tendsto 0
        rw [show fp e 0 = 0 by simp [fp]] at h5
        exact tendsto_const_nhds.prodMk_nhds (h5.mono_left nhdsWithin_le_nhds)
      · filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
        exact ⟨hvK, fp_mem e ⟨hu.1, hu.2.trans hvS.2⟩, fun h => hu.2.ne (fp_inj h).symm⟩
    exact h3.tendsto.comp h4
  have l2 := ((hvl.comp hlate).add_const (e.select 0 π)).add_const (n * fullTurn)
  have h7 := tendsto_nhds_unique l1 (l2.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
    exact (hn u ⟨hu.1, hu.2.trans hv.2⟩ v hv hu.2).symm))
  rw [(hT.2 _ hvK 0 h0K hv0).2, turn_zero hS hvK hv0, fp_argval e hv.1] at h7
  have h8 : 0 < (S.f (fp e v) - x).im := by
    have : 0 < (S.f (fp e v)).im := hvH
    simpa using this
  have h9 : ((x : ℂ) - S.f (fp e v)).arg = (S.f (fp e v) - x).arg - π := by
    rw [← Complex.arg_neg_eq_arg_sub_pi_of_im_pos h8, neg_sub]
  rw [h9] at h7
  refine turn_int ?_
  push_cast
  cases e
  · have h7 : _ - π = _ + (0 : ℝ) + _ := h7
    linarith
  · have h7 : _ - (0 : ℝ) = _ + π + _ := h7
    linarith

/-- **The index at every point of the flank.** -/
theorem Flk.index (F : Flk W U γ j e S.r S.f ω) (hW : W.good p U m) (hN : Nice U γ) (hU : properData U m)
    (hl : W.lands U p γ j x) (hnp : ¬ Ray.lands U 0 γ pole) (hS : W.sector U p γ j x e S α) {j' : ℤ}
    (hj : (W.arm U p γ j).terminalIndex x j') {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo 0 S.r) :
    ∃ ε > 0, Ioo (w₀ - ε) (w₀ + ε) ⊆ Ioo 0 S.r ∧ ∀ u ∈ Ioo (w₀ - ε) (w₀ + ε), ∀ v ∈ Ioo (w₀ - ε) (w₀ + ε), u < v →
      S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + (-j' : ℤ) * fullTurn := by
  have hF := hN.fine
  have hloc : ∀ w ∈ Ioo 0 S.r, ∃ ε > 0, ∃ n : ℤ, Ioo (w - ε) (w + ε) ⊆ Ioo 0 S.r ∧
      ∀ u ∈ Ioo (w - ε) (w + ε), ∀ v ∈ Ioo (w - ε) (w + ε), u < v →
        S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + n * fullTurn := fun w hw => by
    obtain ⟨ε, hε, h1, h2⟩ := F.local_osc hF hw
    obtain ⟨n, hn⟩ := F.pairs hW hF hS h1 h2
    exact ⟨ε, hε, n, h1, hn⟩
  choose! ε hε n hsub hn using hloc
  -- two pieces with a common point have the same index
  have hover : ∀ {a b a' b' c : ℝ} {k k' : ℤ}, c ∈ Ioo a b → c ∈ Ioo a' b' →
      (∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v →
        S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + k * fullTurn) →
      (∀ u ∈ Ioo a' b', ∀ v ∈ Ioo a' b', u < v →
        S.turn (fp e v) (fp e u) = (W.arm U p γ j).arg (ω v) (ω u) + e.select 0 π + k' * fullTurn) → k = k' := by
    intro a b a' b' c k k' hc hc' h1 h2
    have h3 : c < min b b' := lt_min hc.2 hc'.2
    have h4 : (c + min b b') / 2 ∈ Ioo a b := ⟨by linarith [hc.1], by linarith [min_le_left b b']⟩
    have h5 : (c + min b b') / 2 ∈ Ioo a' b' := ⟨by linarith [hc'.1], by linarith [min_le_right b b']⟩
    have h6 : c < (c + min b b') / 2 := by linarith
    refine turn_int ?_
    have a1 := h1 c hc _ h4 h6
    have a2 := h2 c hc' _ h5 h6
    linarith
  have hcont : ContinuousOn n (Ioo 0 S.r) := by
    intro w hw
    have h1 : ∀ᶠ w' in 𝓝 w, n w' = n w := by
      filter_upwards [isOpen_Ioo.mem_nhds hw, isOpen_Ioo.mem_nhds (show w ∈ Ioo (w - ε w) (w + ε w) from
        ⟨by linarith [hε w hw], by linarith [hε w hw]⟩)] with w' h2 h3
      exact hover (c := w') ⟨by linarith [hε w' h2], by linarith [hε w' h2]⟩ h3 (hn w' h2) (hn w hw)
    exact (continuousAt_const.congr (h1.mono fun w' h => h.symm)).continuousWithinAt
  obtain ⟨δ, hδ, hδs, h1⟩ := F.near_index hW hN hU hl hnp hS hj
  have h2 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have h3 : n (δ / 2) = -j' := hover (c := δ / 2) ⟨by linarith [hε _ (hδs h2)], by linarith [hε _ (hδs h2)]⟩ h2 (hn _ (hδs h2)) h1
  have h4 : n w₀ = -j' := (isPreconnected_Ioo.constant hcont hw₀ (hδs h2)).trans h3
  exact ⟨ε w₀, hε w₀ hw₀, hsub w₀ hw₀, by rw [← h4]; exact hn w₀ hw₀⟩

end IGBlueprint.Lib.N27_6Fin
