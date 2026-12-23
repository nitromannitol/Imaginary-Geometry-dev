import IGBlueprint.Lib.N11_4Discs

/-!
# Node 11.4: the tube round a model arc

A model arc runs from the end to the box. The tube which belongs to it has the box patch first, then small
discs along the arc with the exterior part of the box removed, then a neighbourhood of the end. Every curve
which is close to the model on the same clock runs through these patches in reverse order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tu
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4D
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The box patch `U`, the discs at the first `M` points of the chain with `X` removed, the end patch `N`. -/
def tube (U N X : Set Sph) (d : ℝ → Sph) (p : ℕ → ℝ) (ρ : ℝ) (M : ℕ) : Tube :=
  ⟨M + 2, fun k => if k = 0 then U else if k ≤ M then N11_4D.disc (d (p (k - 1))) ρ \ X else N⟩

variable {U N X : Set Sph} {d : ℝ → Sph} {p : ℕ → ℝ} {ρ : ℝ} {M : ℕ}

@[simp] theorem tube_n : (tube U N X d p ρ M).n = M + 2 := rfl

theorem patch_first : (tube U N X d p ρ M).patch 0 = U := by simp [tube]

theorem patch_disc {k : ℕ} (h0 : k ≠ 0) (h : k ≤ M) :
    (tube U N X d p ρ M).patch k = N11_4D.disc (d (p (k - 1))) ρ \ X :=
  (ite_eq_right h0).trans (ite_eq_left h)

theorem patch_end {k : ℕ} (h : M < k) : (tube U N X d p ρ M).patch k = N :=
  (ite_eq_right (by omega : k ≠ 0)).trans (ite_eq_right (by omega : ¬ k ≤ M))

theorem tube_valid (hU : IsOpen U) (hN : IsOpen N) (hX : IsClosed X) :
    (tube U N X d p ρ M).valid := by
  refine ⟨Nat.succ_pos _, fun k _ => ?_⟩
  by_cases h0 : k = 0
  · rw [h0, patch_first]; exact hU
  by_cases h : k ≤ M
  · rw [patch_disc h0 h]; exact (N11_4D.disc_open _ _).sdiff hX
  · rw [patch_end (not_le.1 h)]; exact hN

/-- **The chain round a model arc**, with the margin within which other curves follow it. -/
theorem exists_chainTube (hd : ContinuousOn d I) {s t1 t2 : ℝ} (hs : 0 ≤ s) (h1 : s ≤ t1)
    (h2 : t1 ≤ t2) (h3 : t2 ≤ 1) {G : Set Sph} (hU : IsOpen U) (hG : IsOpen G)
    (hsub : d '' Icc s t1 ⊆ G) (hbox : d '' Icc t1 t2 ⊆ U) {r : ℝ} (hr : 0 < r) :
    ∃ (K : ℕ) (p : ℕ → ℝ) (ρ : ℝ), 0 < K ∧ 0 < ρ ∧ ρ ≤ r ∧ p 0 = t1 ∧ p K = s ∧
      (∀ i < K, p (i + 1) ≤ p i) ∧ (∀ i ≤ K, p i ∈ Icc s t1) ∧
      (∀ i < K, N11_4D.disc (d (p i)) ρ ⊆ G) ∧
      ∃ η > 0, ∀ u : ℝ → Sph, (∀ x ∈ I, sdist (u x) (d x) < η) →
        u '' Icc t1 t2 ⊆ U ∧ ∀ i < K, u '' Icc (p (i + 1)) (p i) ⊆ N11_4D.disc (d (p i)) ρ := by
  obtain ⟨K, p, ρ, hK, hρ, hρr, p0, pK, hanti, hmem, hdisc, hsm⟩ :=
    exists_chain hd hs h1 (h2.trans h3) hG hsub hr
  have hI : Icc t1 t2 ⊆ I := Icc_subset_Icc (hs.trans h1) h3
  have hM : IsCompact (d '' Icc t1 t2) := isCompact_Icc.image_of_continuousOn (hd.mono hI)
  obtain ⟨c, hc, hcol⟩ := collar hM hU hbox
  refine ⟨K, p, ρ, hK, hρ, hρr, p0, pK, hanti, hmem, hdisc, min c (ρ / 3),
    lt_min hc (by linarith), fun u hu => ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine hcol _ (mem_image_of_mem _ hx) _ ?_
    rw [CurveBorel.sdist_comm]
    exact (hu x (hI hx)).trans_le (min_le_left _ _)
  · exact chain_near hs (h2.trans h3) hmem hsm
      fun x hx => (hu x hx).trans_le (min_le_right _ _)

/-- A curve close to a compact piece of the model stays in an open set which holds that piece. -/
theorem exists_stay (hd : ContinuousOn d I) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {G : Set Sph}
    (hG : IsOpen G) (hsub : d '' Icc a b ⊆ G) :
    ∃ η > 0, ∀ u : ℝ → Sph, (∀ x ∈ I, sdist (u x) (d x) < η) → u '' Icc a b ⊆ G := by
  have hI : Icc a b ⊆ I := Icc_subset_Icc ha hb
  obtain ⟨c, hc, hcol⟩ :=
    collar (isCompact_Icc.image_of_continuousOn (hd.mono hI)) hG hsub
  refine ⟨c, hc, fun u hu => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine hcol _ (mem_image_of_mem _ hx) _ ?_
  rw [CurveBorel.sdist_comm]
  exact hu x (hI hx)

/-- **The parameters at which a curve is cut.** A curve which runs through the chain, avoids `X` up to the
time `σ` and ends its first `p M` time units in `N` lies in the patches in reverse order. -/
theorem tube_cuts {t1 t2 : ℝ} {K : ℕ} (hMK : M ≤ K) (p0 : p 0 = t1) (hp0 : ∀ i ≤ K, 0 ≤ p i)
    (hle : ∀ i ≤ K, p i ≤ t1) (hanti : ∀ i < K, p (i + 1) ≤ p i) {u : ℝ → Sph}
    (hbox : u '' Icc t1 t2 ⊆ U) (hchain : ∀ i < K, u '' Icc (p (i + 1)) (p i) ⊆ N11_4D.disc (d (p i)) ρ)
    (hend : u '' Icc 0 (p M) ⊆ N) {σ : ℝ} (hσ : σ ∈ Icc t1 t2)
    (hX : Disjoint (u '' Icc 0 σ) X) :
    ∃ t : ℕ → ℝ, t 0 = σ ∧ t 1 = t1 ∧ t (M + 2) = 0 ∧ (∀ i < M + 2, t (i + 1) ≤ t i) ∧
      ∀ i < M + 2, u '' Icc (t (i + 1)) (t i) ⊆ (tube U N X d p ρ M).patch i := by
  set t : ℕ → ℝ := fun k => if k = 0 then σ else if k ≤ M + 1 then p (k - 1) else 0 with ht
  have t0 : t 0 = σ := ite_eq_left rfl
  have tm : ∀ k, k ≠ 0 → k ≤ M + 1 → t k = p (k - 1) := fun k h h' =>
    (ite_eq_right h).trans (ite_eq_left h')
  have tl : t (M + 2) = 0 :=
    (ite_eq_right (by omega : M + 2 ≠ 0)).trans (ite_eq_right (by omega : ¬ M + 2 ≤ M + 1))
  have t1' : t 1 = t1 := by
    rw [tm 1 one_ne_zero (by omega)]; exact p0
  refine ⟨t, t0, t1', tl, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h0 : i = 0
    · rw [h0, t0, zero_add, t1']; exact hσ.1
    by_cases h : i ≤ M
    · rw [tm (i + 1) (Nat.succ_ne_zero _) (by omega), tm i h0 (by omega)]
      have := hanti (i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    · have : i = M + 1 := by omega
      rw [this, tl, tm (M + 1) (Nat.succ_ne_zero _) le_rfl]
      exact hp0 _ hMK
  · by_cases h0 : i = 0
    · rw [h0, patch_first, t0, zero_add, t1']
      exact (image_mono (Icc_subset_Icc le_rfl hσ.2)).trans hbox
    by_cases h : i ≤ M
    · rw [patch_disc h0 h, tm (i + 1) (Nat.succ_ne_zero _) (by omega), tm i h0 (by omega),
        Nat.add_sub_cancel]
      have h1 := hchain (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1
      refine subset_sdiff.2 ⟨h1, hX.mono_left (image_mono (Icc_subset_Icc (hp0 _ (by omega)) ?_))⟩
      exact (hle _ (by omega)).trans hσ.1
    · have : i = M + 1 := by omega
      rw [patch_end (by omega : M < i), this, tl, tm (M + 1) (Nat.succ_ne_zero _) le_rfl]
      exact hend

end IGBlueprint.Lib.N11_4Tu
