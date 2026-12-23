import IGBlueprint.Lib.N65_3FinOld
import IGBlueprint.Lib.N43_4FinSlt
import IGBlueprint.Lib.N63_2FinRul

/-!
# Node 65.3: two listed rays which meet with the height gap zero go on together

`merge_ae`: the contact rule of 62.8 for the listed rays of the half-plane. `inv_clock`: the inverse of a clock.
`goes_of`: a ray which merges with a ray along the old bank follows the old bank behind the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Co neg sameIn_iff)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1)

local notation "I" => unitInterval

/-- **The inverse of a clock.** -/
theorem inv_clock {χ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn χ (Icc a b)) (hm : StrictMonoOn χ (Icc a b)) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc (χ a) (χ b)) ∧ StrictMonoOn κ (Icc (χ a) (χ b)) ∧ κ (χ a) = a ∧ κ (χ b) = b ∧
      ∀ y ∈ Icc (χ a) (χ b), κ y ∈ Icc a b ∧ χ (κ y) = y := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hs : ∀ y ∈ Icc (χ a) (χ b), ∃ x ∈ Icc a b, χ x = y := fun y hy => intermediate_value_Icc hab hc hy
  choose! κ k1 k2 using hs
  have ma : χ a ∈ Icc (χ a) (χ b) := ⟨le_rfl, hm.monotoneOn ha hb hab⟩
  have mb : χ b ∈ Icc (χ a) (χ b) := ⟨hm.monotoneOn ha hb hab, le_rfl⟩
  refine ⟨κ, ?_, fun x hx y hy hxy => (hm.lt_iff_lt (k1 x hx) (k1 y hy)).1 (by rwa [k2 x hx, k2 y hy]),
    hm.injOn (k1 _ ma) ha (k2 _ ma), hm.injOn (k1 _ mb) hb (k2 _ mb), fun y hy => ⟨k1 y hy, k2 y hy⟩⟩
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨χ '' (Icc a b ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨κ y, ⟨k1 y h2, h1⟩, k2 y h2⟩, h2⟩
  · rintro ⟨⟨x, hx, e⟩, h2⟩
    refine ⟨?_, h2⟩
    have : x = κ y := hm.injOn hx.1 (k1 y h2) (by rw [e, k2 y h2])
    rw [mem_preimage, ← this]; exact hx.2

/-- **Two listed rays of one colour which meet with the height gap zero go on together.** -/
theorem merge_ae {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) : ∀ᵐ g ∂w.field K, ∀ (s : Side) (i j : ℕ),
    planeList i ∈ H → planeList j ∈ H → ∀ (τ β : ℝ) (e : Side), (lray (fusedAt K w g u) s i).signed (lray (fusedAt K w g u) s j) (dual K) τ β e 0 →
      ∃ v > τ, ∃ σ : ℝ → ℝ, σ τ = β ∧ ContinuousOn σ (Icc τ v) ∧ StrictMonoOn σ (Icc τ v) ∧
        ∀ r ∈ Icc τ v, (lray (fusedAt K w g u) s j).pos (σ r) = (lray (fusedAt K w g u) s i).pos r := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have key : ∀ s : Side, ∀ᵐ h ∂(w.outerSteps K).law, ∀ i j : ℕ,
      let a := Passage.ray hWin (planeList (n i)) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n i)) h) (dual K) s.θ
      let b := Passage.ray hWin (planeList (n j)) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n j)) h) (dual K) s.θ
      ∀ (τ β : ℝ) (e : Side), a.signed b (dual K) τ β e 0 → N28_2Fin.OutT a b (dual K) τ β := fun s => by
    have hS := N43_4Fin.same_field (θ := s.θ) hk (N47_2Fin.outerSteps_valid K w) hn
    filter_upwards [N62_8Fin.pairStepE hk _ _ _ _ _ _ hS (fun _ => univ) fun _ _ => ae_of_all _ fun _ => mem_univ _] with h h1 i j a b τ β e hsg
    obtain ⟨pa, pb, h2⟩ := h1 i j
    have hw := N63_2Fin.mem_time hsg.1.1
    have hv := N63_2Fin.mem_time hsg.1.2.1
    obtain ⟨A, C, s', t', O, -, -, T₀, T₁, -, hrule, -⟩ := h2 τ hw β hv hsg.1.2.2 (N63_2Fin.not_sameIn pa pb hw hv hsg)
    have hr := N28_2Fin.rule_tr T₀.symm T₁.symm hrule
    exact (N28_2Fin.matchedOut_iff pa pb hw hv).1 (((hr.2.1 e 0 hsg).2.2.2.1).1 (mul_zero _))
  have h2 : ∀ s : Side, ∀ᵐ g ∂w.field K, ∀ i j : ℕ,
      let a := Passage.ray hWin (planeList (n i)) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n i)) (centeredOut (dual K) g)) (dual K) s.θ
      let b := Passage.ray hWin (planeList (n j)) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g)) (dual K) s.θ
      ∀ (τ β : ℝ) (e : Side), a.signed b (dual K) τ β e 0 → N28_2Fin.OutT a b (dual K) τ β := fun s => by
    have h3 := key s
    rw [← N56_9Fin.out_law] at h3
    exact ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h3
  filter_upwards [h2 .left, h2 .right] with g g1 g2 s i j hi hj τ β e hsg
  have h3 : N28_2Fin.OutT (lray (fusedAt K w g u) s i) (lray (fusedAt K w g u) s j) (dual K) τ β := by
    have ei := hn' i hi
    have ej := hn' j hj
    cases s
    · have := g1 i j; rw [ei, ej] at this; exact this τ β e hsg
    · have := g2 i j; rw [ei, ej] at this; exact this τ β e hsg
  obtain ⟨v, hv, σ, h4, h5⟩ := h3
  exact ⟨v, hv, σ, h4, h5.cont, h5.mono, h5.pos⟩

/-- **A ray which merges with a ray along the old bank follows the old bank behind the point.** -/
theorem goes_of {O D : Curve} (hO : O.Simple) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hD : D = O.part x 1) {Φ : SphereMap} {R C : Passage} {τ β : ℝ}
    (hR : Runs R (Φ ∘ O.run) x τ) {v : ℝ} (hv : v > τ) {σ : ℝ → ℝ} (h0 : σ τ = β) (h1 : ContinuousOn σ (Icc τ v)) (h2 : StrictMonoOn σ (Icc τ v))
    (h3 : ∀ r ∈ Icc τ v, C.pos (σ r) = R.pos r) : Goes C (Φ ∘ D.run) β := by
  obtain ⟨ε, hε, μ, m1, m2, m3, m4⟩ := hR
  obtain ⟨χ, hχ⟩ := N64_5Fin.Trk.of_part hO ⟨hx.1, hx.2.le⟩ mem1 hx.2
  rw [← hD] at hχ
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := inv_clock hx.2.le hχ.cont hχ.mono
  rw [hχ.left, hχ.right] at k1 k2 k5
  rw [hχ.left] at k3
  have hxm : x ∈ Icc (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, hy1, hy2⟩ : ∃ y ∈ Ioo x 1, y ≤ x + ε ∧ μ y ≤ v := by
    have h := (m1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually (gt_mem_nhds (show μ x < v by rw [m3]; exact hv))
    obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 h
    have hh : 0 < min (1 - x) (min ε δ) := lt_min (by linarith [hx.2]) (lt_min hε hδ)
    have a1 := min_le_left (1 - x) (min ε δ)
    have a2 := (min_le_right (1 - x) (min ε δ)).trans (min_le_left _ _)
    have a3 := (min_le_right (1 - x) (min ε δ)).trans (min_le_right _ _)
    refine ⟨x + min (1 - x) (min ε δ) / 2, ⟨by linarith, by linarith⟩, by linarith, (h' ?_).le⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hx1 : x ∈ Icc x 1 := ⟨le_rfl, hx.2.le⟩
  have hyI : y ∈ Icc x 1 := ⟨hy.1.le, hy.2.le⟩
  have hr0 : 0 < χ y := by rw [← hχ.left]; exact hχ.mono hx1 hyI hy.1
  have hr1 : χ y ≤ 1 := by rw [← hχ.right]; exact hχ.mono.monotoneOn hyI ⟨hx.2.le, le_rfl⟩ hy.2.le
  have hsub : Icc 0 (χ y) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr1
  have hk : ∀ z ∈ Icc 0 (χ y), κ z ∈ Icc x y := fun z hz => ⟨(k5 z (hsub hz)).1.1, by
    refine (hχ.mono.le_iff_le (k5 z (hsub hz)).1 hyI).1 ?_
    rw [(k5 z (hsub hz)).2]; exact hz.2⟩
  have hk' : ∀ z ∈ Icc 0 (χ y), κ z ∈ Icc (x - ε) (x + ε) := fun z hz => ⟨by linarith [(hk z hz).1], (hk z hz).2.trans hy1⟩
  have hym : y ∈ Icc (x - ε) (x + ε) := ⟨by linarith [hy.1], hy1⟩
  have hm : ∀ z ∈ Icc 0 (χ y), μ (κ z) ∈ Icc τ v := fun z hz => ⟨m3 ▸ m2.monotoneOn hxm (hk' z hz) (hk z hz).1,
    (m2.monotoneOn (hk' z hz) hym (hk z hz).2).trans hy2⟩
  refine ⟨χ y, ⟨hr0, hr1⟩, fun z => σ (μ (κ z)), h1.comp (m1.comp (k1.mono hsub) hk') hm, fun a ha b hb hab =>
    h2 (hm a ha) (hm b hb) (m2 (hk' a ha) (hk' b hb) (k2 (hsub ha) (hsub hb) hab)), ?_, fun z hz => ?_⟩
  · show σ (μ (κ 0)) = β
    rw [k3, m3, h0]
  · rw [h3 _ (hm z hz), m4 _ (hk' z hz)]
    show Φ (O.run (κ z)) = Φ (D.run z)
    have h5 := hχ.run (κ z) (k5 z (hsub hz)).1
    rw [(k5 z (hsub hz)).2] at h5
    rw [h5]; rfl

end IGBlueprint.Lib.N65_3Fin
