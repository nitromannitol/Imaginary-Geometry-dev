import IGBlueprint.Lib.N18_1FinScn
import IGBlueprint.Lib.N18_1FinArc

/-!
# Node 18.1: the stage means converge off the critical path

`Evt.core`: near every point off the path, the stage means before the closing time stay close to a fixed function.
By compactness they are uniformly Cauchy on a closed ball (`Evt.cauchy`). This is `MeanLimit` (`meanLimit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open QuantumZipper (H fwdHull fwdMap logDerivFwd)

variable {K : ℝ} {a : Stage}

/-- A scene at a point off the path, for shifted big chords. -/
theorem Evt.scene (hE : Evt K a) (hS : SwallowAll) {z : ℂ} (hz : z ∈ offTr a.path) :
    ∃ b p ζ, Setup K a z (closing a z).toReal b p ζ (sideOf a.path z) := by
  obtain ⟨g, hg, hd⟩ := exists_approx hE.good
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev_side hE.good hg hd hz)
  have hM := fun n => (bigFlip _ (hg (n + N))).1
  have hside : ∀ n, sideOf (gPath (g (n + N))) z = sideOf a.path z := fun n => by
    unfold sideOf; rw [(hN (n + N) (Nat.le_add_left _ _)).2]
  choose ζ hζ hc using fun n => exists_coord (hM n) hz.1 (hN (n + N) (Nat.le_add_left _ _)).1
  have hsp := fun n => (fine_middle (hM n)).spec (sideOf a.path z)
  simp only [hside] at hc
  obtain ⟨b, hb⟩ := hE.setup hS hz (g := fun n => g (n + N)) (fun n => hg _)
    (hd.comp (tendsto_add_atTop_nat N)) (fun n => (hsp n).1) (fun n => N15_5Fin.spec_side (hsp n)) hζ hc
  exact ⟨b, _, ζ, hb⟩

/-- **The means settle near every point off the path.** -/
theorem Evt.core (hE : Evt K a) (hS : SwallowAll) (hM : MarkNear) {z : ℂ} (hz : z ∈ offTr a.path) {ε : ℝ}
    (hε : 0 < ε) : ∃ q, 0 ≤ q ∧ q < (closing a z).toReal ∧ ∃ r₀, 0 < r₀ ∧ ∃ m : ℂ → ℝ,
      ∀ t, q ≤ t → t < (closing a z).toReal → ∀ y, dist y z < r₀ →
        |N4_5W.stageMean K (cw K) a t.toNNReal y - m y| ≤ ε := by
  obtain ⟨b, p, ζ, S⟩ := hE.scene hS hz
  have hC : 0 ≤ cst K + |chi K| := add_nonneg (mul_nonneg (lam_nonneg K) (by positivity)) (abs_nonneg _)
  have hδ : 0 < ε / (cst K + |chi K| + 1) := by positivity
  have hle : (cst K + |chi K|) * (ε / (cst K + |chi K| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  cases hs : sideOf a.path z with
  | left =>
    rw [hs] at S
    obtain ⟨q, h0, hT, r₀, hr, h, -⟩ := S.near_left arcLeft hM hδ
    exact ⟨q, h0, hT, r₀, hr, _, fun t ht htT y hy => (h t ht htT y hy).trans hle⟩
  | right =>
    rw [hs] at S
    obtain ⟨q, h0, hT, r₀, hr, h, -⟩ := S.near_right arcRight hδ
    exact ⟨q, h0, hT, r₀, hr, _, fun t ht htT y hy => (h t ht htT y hy).trans hle⟩

/-- **The means are uniformly Cauchy** on compact connected sets off the path. -/
theorem Evt.cauchy (hE : Evt K a) (hS : SwallowAll) (hM : MarkNear) {z : ℂ} {A : Set ℂ} (hA : IsCompact A)
    (hAp : IsPreconnected A) (hAo : A ⊆ offTr a.path) (hz : z ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ q < (closing a z).toReal, ∀ t t', q ≤ t → t < (closing a z).toReal → q ≤ t' → t' < (closing a z).toReal →
      ∀ y ∈ A, |N4_5W.stageMean K (cw K) a t.toNNReal y - N4_5W.stageMean K (cw K) a t'.toNNReal y| ≤ ε := by
  have hT0 := (hE.pkt hS (hAo hz)).2.hT
  refine hA.induction_on (p := fun s => ∃ q < (closing a z).toReal, ∀ t t', q ≤ t → t < (closing a z).toReal →
    q ≤ t' → t' < (closing a z).toReal → ∀ y ∈ s,
      |N4_5W.stageMean K (cw K) a t.toNNReal y - N4_5W.stageMean K (cw K) a t'.toNNReal y| ≤ ε) ?_ ?_ ?_ ?_
  · exact ⟨0, hT0, fun _ _ _ _ _ _ y hy => absurd hy (notMem_empty y)⟩
  · rintro s t hst ⟨q, hq, h⟩
    exact ⟨q, hq, fun t t' h1 h2 h3 h4 y hy => h t t' h1 h2 h3 h4 y (hst hy)⟩
  · rintro s t ⟨q, hq, h⟩ ⟨q', hq', h'⟩
    refine ⟨max q q', max_lt hq hq', fun t t' h1 h2 h3 h4 y hy => ?_⟩
    rcases hy with hy | hy
    · exact h t t' ((le_max_left _ _).trans h1) h2 ((le_max_left _ _).trans h3) h4 y hy
    · exact h' t t' ((le_max_right _ _).trans h1) h2 ((le_max_right _ _).trans h3) h4 y hy
  · intro x hx
    obtain ⟨q, -, hq, r₀, hr, m, h⟩ := hE.core hS hM (hAo hx) (half_pos hε)
    rw [closing_const hE.fine.gen hAp hAo hx hz] at hq h
    refine ⟨Metric.ball x r₀, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), q, hq,
      fun t t' h1 h2 h3 h4 y hy => ?_⟩
    have h5 := h t h1 h2 y hy
    have h6 := h t' h3 h4 y hy
    rw [abs_sub_comm] at h6
    exact (abs_sub_le _ (m y) _).trans (by linarith)

/-- Late times, before the closing time. -/
theorem Evt.late (hE : Evt K a) (hS : SwallowAll) {z : ℂ} (hz : z ∈ offTr a.path) {q : ℝ}
    (hq : q < (closing a z).toReal) :
    ∀ᶠ s : ℝ≥0 in toClose a z, q ≤ s ∧ (s : ℝ) < (closing a z).toReal := by
  obtain ⟨he, P⟩ := hE.pkt hS hz
  have h1 : ENNReal.ofReal q < closing a z := by
    rw [he]; exact (ENNReal.ofReal_lt_ofReal_iff P.hT).2 hq
  have h2 : ∀ᶠ s : ℝ≥0 in toClose a z, ENNReal.ofReal q < (s : ℝ≥0∞) :=
    tendsto_comap.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h1))
  filter_upwards [h2, eventually_lt_close z] with s hs hs'
  constructor
  · rw [← ENNReal.ofReal_coe_nnreal] at hs
    exact (le_of_lt (lt_of_not_ge fun h => absurd (ENNReal.ofReal_le_ofReal h) (not_le.2 hs)))
  · rw [he, ← ENNReal.ofReal_coe_nnreal] at hs'
    exact (ENNReal.ofReal_lt_ofReal_iff P.hT).1 hs'

/-- **The stage means converge locally uniformly off the critical path.** -/
theorem meanLimit (hS : SwallowAll) (hM : MarkNear) {K : ℝ} (hK : narrow K) : MeanLimit K := by
  filter_upwards [ae_evt hK] with a hE z hz
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((offTr a.path).isOpen.mem_nhds hz)
  have hzr : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have : (toClose a z).NeBot := toClose_neBot hE.fine hz
  have hC : UniformCauchySeqOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean K (cw K) a s y) (toClose a z)
      (Metric.closedBall z r) := by
    intro u hu
    obtain ⟨ε, hε, he⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨q, hq, h⟩ := hE.cauchy hS hM (isCompact_closedBall z r) (convex_closedBall z r).isPreconnected hrs hzr
      (half_pos hε)
    have hl := hE.late hS hz hq
    filter_upwards [hl.prod_mk hl] with p ⟨h1, h2⟩ y hy
    have h3 := h p.1 p.2 h1.1 h1.2 h2.1 h2.2 y hy
    rw [Real.toNNReal_coe, Real.toNNReal_coe] at h3
    exact he (by rw [Real.dist_eq]; linarith)
  have hlim : ∀ y ∈ Metric.closedBall z r, Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s y) (toClose a z)
      (𝓝 (lim (map (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s y) (toClose a z)))) :=
    fun y hy => (hC.cauchy_map hy).le_nhds_lim
  exact ⟨r, _, hr, (hC.tendstoUniformlyOn_of_tendsto hlim).mono Metric.ball_subset_closedBall⟩

end IGBlueprint.Lib.N18_1Fin
