import IGBlueprint.Lib.N72_7FinFlkTrn
import IGBlueprint.Lib.N72_3FinRooFoo

/-!
# Node 72.7, `FlankStep`: the assembly

`root_real`: above the critical weight the real points of the path are in `[q, 0]` and in the intervals `(j - 1, j + q)`; so no two of them differ by a whole number (`root_apart`).
`nic_ae`: the path of one mark at the driver satisfies `Nic`. `fla_of`: `Fla` for one path. `flankStep_of`: `FlankStep` from the four parts, from 42.2 (used in `DenseStep`)
and from `RootStep` of 72.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole run_mem)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv root_cv)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

/-- **The real points of the path** (ADAPTED COPY of a part of `rf_of_root` of 72.3). -/
theorem root_real (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : ¬ e) {t : ℝ≥0} {y : ℝ} (hy : cv r t = y) :
    y ∈ Icc q 0 ∨ ∃ j : ℕ, 1 ≤ j ∧ y ∈ Ioo ((j : ℝ) - 1) (j + q) := by
  obtain ⟨v, hv, h1⟩ := (root_cv hw hA h).2 t
  rw [hy] at h1
  have hq := h.foot
  have hr : ∀ {a b : ℝ}, realPt a = pt (b : ℂ) → a = b := fun h => by have := OnePoint.coe_injective h; exact_mod_cast this
  have hc : realPt y ∈ (filled Z q).closed := h.cover ⟨v, ⟨hv.1, hv.2.le⟩, h1⟩
  have key : ∀ s, realPt y ∈ (Z s).trace → y ∈ Icc q 0 ∨ ∃ j : ℕ, 1 ≤ j ∧ y ∈ Ioo ((j : ℝ) - 1) (j + q) := fun s ⟨u, hu, hue⟩ => by
    rcases hu.1.eq_or_lt with h3 | h3
    · rw [← h3, show (Z s).run 0 = pole from (h.walls s).1] at hue
      exact absurd hue (OnePoint.infty_ne_coe _)
    rcases hu.2.eq_or_lt with h4 | h4
    · rw [h4] at hue
      cases s
      · rw [← hr (h.endL.symm.trans hue)]; exact Or.inl ⟨hq.2.le, le_rfl⟩
      · rw [← hr (h.endR.symm.trans hue)]; exact Or.inl ⟨le_rfl, hq.2.le⟩
    · rcases h.real s u ⟨h3, h4⟩ ⟨y, hue.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨h5, -, -⟩
      · rw [← hr (hze.trans hue)]; exact Or.inr ⟨j, hj, hz⟩
      · exact absurd h5 he
  rcases hc with hc | hc | hc
  · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 hc
    exact absurd (h.disks C hC h3) (N7_3Fin.realPt_not_half y)
  · exact key .left hc
  · have hl := N43_3Fin.line_facts hq.2
    rw [filled_right, N7_3Fin.trace_join (h.endR.trans hl.2.1.symm), hl.2.2.2] at hc
    rcases hc with hc | ⟨z, hz, hze⟩
    · exact key .right hc
    · rw [← hr hze]; exact Or.inl hz

theorem root_low (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : ¬ e) {t : ℝ≥0} {y : ℝ} (hy : cv r t = y) : -1 < y := by
  have hq := h.foot
  rcases root_real hw hA h he hy with h1 | ⟨j, hj, h1⟩
  · exact hq.1.trans_le h1.1
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [h1.1]

/-- **Two real points of the path do not differ by a whole number**, if one of them is negative. -/
theorem root_apart (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) (he : ¬ e) {t t' : ℝ≥0} {y : ℝ} {n : ℤ} (hy0 : y < 0) (hy : cv r t = y)
    (hy' : cv r t' = y + n) : n = 0 := by
  have hq := h.foot
  have h1 : y ∈ Icc q 0 := by
    rcases root_real hw hA h he hy with h1 | ⟨j, hj, h1⟩
    · exact h1
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [h1.1]
  rcases root_real hw hA h he (y := y + n) (by rw [hy']; push_cast; ring) with h2 | ⟨j, hj, h2⟩
  · have a : (n : ℝ) < 1 := by linarith [h2.2, h1.1, hq.1]
    have b : (-1 : ℝ) < n := by linarith [h2.1, hq.1]
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  · have a : (n : ℝ) < j := by linarith [h2.2, h1.1]
    have b : (j : ℝ) - 1 < n := by linarith [h2.1]
    have a' : n < (j : ℤ) := by exact_mod_cast a
    have b' : (j : ℤ) - 1 < n := by exact_mod_cast b
    omega

/-- **What is used of the path holds almost surely.** -/
theorem nic_ae (hR : RootStep) {K c μ : ℝ} (hK : 4 < K) (h1 : crit K < c) (h2 : c < avoid K) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Nic r := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hl : (CircleWord.one 0 0 c).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) h0 hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have hS : ∀ᵐ r ∂radial K μ (.one 0 0 c), r ∈ IGBlueprint.Lib.N21_3.Cset ∧ ∃ B : Angle, r.solves K μ (.one 0 0 c) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hK0 hcl.ord (hcl.not_killed he)
    rw [← hL]
    exact ae_radial_of_experiment hX.2.1 hXc (hX.2.2.2.2.mono fun a ha => ⟨hXc a, _, ha⟩)
  have hW : ∀ᵐ r ∂radial K μ (.one 0 0 c), Whole r ∧ AllGen r.W := by
    have := Roo.ae_whole (μ := μ) (w := 0) hK0 hc h0
    have e1 : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by
      show radial K μ (.one 0 (0 + 0) c) = _
      rw [add_zero]
    rwa [e1] at this
  obtain ⟨Q, -, -, hQ⟩ := hR K c μ hK h1.le h2
  filter_upwards [hS, hW, hQ, one_start (μ := μ) hK0 hc] with r ⟨a1, B, a2⟩ ⟨a3, a4⟩ ⟨Y, Z, V, a5⟩ ⟨_, a6, _⟩
  have hg : r.gap (.one 0 0 c) (0 : Fin 1) = r.oneGap := by
    funext t
    show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 0 t - r.W t
    simp
  have a7 := fun t : ℝ≥0 => a2.2 t (by rw [a3.life]; exact le_top)
  refine ⟨a3, a4, a1, fun t => ?_, fun t => ?_, fun t y hy => root_low a3 a4 a5 h1.ne' hy, fun t t' y n h0 hy hy' => root_apart a3 a4 a5 h1.ne' h0 hy hy'⟩
  · have h := (a7 t).1.2 ((finCongr (N33_1Fin.cut_len r (.one 0 0 c) t)).symm (0 : Fin 1))
    rw [N33_1Fin.cut_gap] at h
    rw [← hg]; exact h
  · have h := (a7 t).2.2.1 (0 : Fin 1)
    rw [hg] at h
    exact ⟨h.1, by rw [a6]; exact h.2⟩

/-- **The conclusion for one path.** -/
theorem fla_of (s2 : InjStep) (s3 : MarkStep) {r : Radial} (h : Nic r) (hD : Dense r) (hO : ∀ (t : ℝ≥0) (y : ℝ), y < 0 → cv r t = y →
    (∀ (t' : ℝ≥0) (y' : ℝ), cv r t' = y' → y ≤ y') → ∀ t' > t, cv r t' ≠ y) : Fla r := by
  have hft : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; push_cast; simp [Real.pi_ne_zero]
  refine ⟨(h.cset.2 0).sub h.cset.1, fun s hs t ⟨⟨y, hy, ht⟩, hb⟩ => ?_⟩
  have hN : New r t y := ⟨hy.trans_lt hs.2, ht, fun t' h1 y' h2 => hy.trans_lt (hb t' h1 y' h2)⟩
  have hI := s2 r h hD t y hN
  obtain ⟨hx, ν, hν, hl⟩ := s3 r h t y hN hI
  have hE : ∀ ζ : ℂ, Fnr.Et r t (pt ζ) = pt ((Lap.em r.W t ζ - r.W 0) / fullTurn) := fun ζ => by
    unfold Fnr.Et; rw [ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), N59_2Fin.value_pt]
  have hEi : ∀ ζ ξ : ℂ, 0 ≤ ζ.im → 0 ≤ ξ.im → Fnr.Et r t (pt ζ) = Fnr.Et r t (pt ξ) → ζ = ξ := fun ζ ξ h1 h2 h3 => by
    rw [hE, hE] at h3
    exact hI h1 h2 (sub_left_inj.1 ((div_left_inj' hft).1 (OnePoint.coe_injective h3)))
  refine ⟨hx, ?_, fun ζ hζ h1 => hEi ζ 0 hζ (by simp) h1, fun h1 t' ht' h2 => ?_, ν, hν, fun θ hθ => ⟨?_, (hl θ hθ).2⟩⟩
  · rintro _ ⟨ζ, rfl, h1, -⟩ _ ⟨ξ, rfl, h2, -⟩ h3
    rw [hEi ζ ξ h1 h2 h3]
  · rw [ht] at h2 h1
    exact hO t y hN.1 ht (fun t' y' h3 => by simpa using h1 t' y' h3) t' ht' h2
  · show Fnr.Et r t (pt (θ : ℂ)) = pt ((ν θ : ℝ) : ℂ)
    rw [hE, (hl θ hθ).1]
    congr 1
    rw [div_eq_iff hft]; unfold fullTurn; push_cast; ring

/-- **`FlankStep` from its parts.** `h42`: 42.2 for legal words, `hR`: the band of the path from the root (72.3). -/
theorem flankStep_of (h42 : N72_2Fin.Open42_2L) (hR : RootStep) (s1 : DenseStep) (s2 : InjStep) (s3 : MarkStep) (s4 : OnceStep) : Fnr.FlankStep := by
  intro p hp hc
  refine pairStep p hp _ (fla_fut hp ?_)
  filter_upwards [nic_ae hR (μ := -p.b / √p.K) hp.1.1 hc hp.2.2, s1 h42 p.K p.c (-p.b / √p.K) hp.1.1 hc.le hp.2.2, s4 p.K p.c (-p.b / √p.K) hp.1.1 hc hp.2.2] with r h1 h2 h3
  exact fla_of s2 s3 h1 h2 h3

end IGBlueprint.Lib.N72_7Fin.Flk
