import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.S03A1BJ
import MoT.S03A1BL

/-!
# A1b, part R: the bulk and the edge as base points

`geo_mk`: from a compact neighbourhood of `K` in the set where `g` is Lipschitz. `edge_near`, `bulk_near`: these neighbourhoods.
`es_even`, `es_zero`: the constant of `nd` is that of the text, the log energy of (the even part of) the average.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem LipOn2.mono {g : ℂ → ℂ → ℝ} {A A' : Set ℂ} (h : LipOn2 g A) (hA : A' ⊆ A) : LipOn2 g A' :=
  fun K hK hc => h K (hK.trans hA) hc

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ : ℝ}
  {ι : X → ℂ} {K : Set X}

/-- Below the scale `s₀` the averages around `K` stay in a compact set `Kc` on which `g` is Lipschitz. -/
theorem geo_mk (hι : Isometry ι) (hr : σ = 0 ∨ ∀ t, star (ι t) = ι t) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hK : IsCompact K) {A Kc : Set ℂ}
    (hg : LipOn2 g A) (hUA : points U ⊆ A) (hKc : IsCompact Kc) (hcA : Kc ⊆ A) (hKK : ∀ t ∈ K, ι t ∈ Kc) {ρ : ℝ}
    (hρ : ∀ t ∈ K, ∀ z ∈ points U, ‖z - ι t‖ ≤ ρ → z ∈ Kc) :
    ∃ Λ, ∀ s₀, 1 ≤ s₀ → 10 * Real.exp (-s₀) ≤ ρ → Geo σ U g ι K Λ s₀ := by
  obtain ⟨L, hL⟩ := hg Kc hcA hKc
  obtain ⟨M, hM0, hM⟩ := hg.bdd hKc hcA
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  set Λ := max |L| (max M (2 * |R|)) with hΛ
  have l1 : |L| ≤ Λ := le_max_left _ _
  have l2 : M ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : 2 * |R| ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans l1
  have hL' : ∀ z ∈ Kc, ∀ z' ∈ Kc, ∀ w ∈ Kc, ∀ w' ∈ Kc, |g z w - g z' w'| ≤ Λ * (‖z - z'‖ + ‖w - w'‖) := fun z hz z' hz' w hw w' hw' =>
    (hL z hz z' hz' w hw w' hw').trans (mul_le_mul_of_nonneg_right ((le_abs_self L).trans l1) (by positivity))
  refine ⟨Λ, fun s₀ h2 h3 => ⟨hι, hr, h0, h1, hK, (hg.mono hUA).cont, hΛ0, h2, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht u hu
    have k1 := mem_closedBall_zero_iff.1 (hR (hKK t ht))
    have k2 := mem_closedBall_zero_iff.1 (hR (hKK u hu))
    have k3 : ‖ι t - ι u‖ ≤ 2 * |R| := (norm_sub_le _ _).trans (by linarith [le_abs_self R])
    exact (Real.log_le_self (norm_nonneg _)).trans (k3.trans l3)
  · have e : ∀ t, Rb g ι t t = g (ι t) (ι t) := fun t => by unfold Rb; ring
    simp only [e]
    have hl : LipschitzOnWith (2 * Λ).toNNReal (fun t => g (ι t) (ι t)) K := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      refine (hL' _ (hKK t ht) _ (hKK u hu) _ (hKK t ht) _ (hKK u hu)).trans (le_of_eq ?_)
      rw [← dist_eq_norm, hι.dist_eq]; ring
    exact hl.continuousOn
  · intro t ht u hu
    have k1 := abs_le.1 (hM _ (hKK t ht) _ (hKK u hu))
    have k2 := abs_le.1 (hM _ (hKK u hu) _ (hKK t ht))
    unfold Rb; rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · intro t ht u hu z hz w hw hz' hw'
    have cz := hρ t ht z hz (hz'.trans h3)
    have cw := hρ u hu w hw (hw'.trans h3)
    have k1 := abs_le.1 (hL' z cz _ (hKK t ht) w cw _ (hKK u hu))
    have k2 := abs_le.1 (hL' w cw _ (hKK u hu) z cz _ (hKK t ht))
    unfold sy Rb; rw [ite_eq_left ⟨hz, hw⟩, abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem exists_scale {ρ : ℝ} (hρ : 0 < ρ) : ∃ s₀, 1 ≤ s₀ ∧ 10 * Real.exp (-s₀) < ρ := by
  refine ⟨max 1 (Real.log (20 / ρ)), le_max_left _ _, ?_⟩
  have h1 : Real.exp (-max 1 (Real.log (20 / ρ))) ≤ ρ / 20 := by
    have : Real.exp (-Real.log (20 / ρ)) = ρ / 20 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← this]; exact Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
  linarith

theorem smul_lt {s₀ s ρ : ℝ} (h : 10 * Real.exp (-s₀) < ρ) (hs : s₀ ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 10) : ‖Real.exp (-s) • z‖ < ρ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-s) ≤ Real.exp (-s₀) := Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-s) * ‖z‖ ≤ Real.exp (-s₀) * 10 := mul_le_mul h1 hz (norm_nonneg _) (Real.exp_pos _).le
    _ < ρ := by linarith

theorem tsupport_le {φ : ℂ → ℝ} {R : ℝ} (h : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) {z : ℂ} (hz : z ∈ tsupport φ) : ‖z‖ ≤ R :=
  closure_minimal (s := Function.support φ) (t := {z | ‖z‖ ≤ R}) h (isClosed_le continuous_norm continuous_const) hz

theorem comp_of_le {φ : ℂ → ℝ} {R : ℝ} (h : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
    by_contra hn; exact hz (mem_closedBall_zero_iff.2 (h z hn))
end

/-! ## The edge -/

theorem edge_near {U : Window} {J K : Set ℝ} (hJ : FlatEdge U J) (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ ρ > 0, ∃ Kc, IsCompact Kc ∧ Kc ⊆ points U ∪ onLine J ∧ (∀ t ∈ K, (t : ℂ) ∈ Kc) ∧
      (∀ t ∈ K, ∀ z : ℂ, ‖z - t‖ ≤ ρ → 0 ≤ z.im → z ∈ Kc) ∧ (∀ t ∈ K, ∀ z : ℂ, ‖z - t‖ ≤ ρ → 0 < z.im → z ∈ points U) ∧
      ∀ t ∈ K, ∀ z ∈ points U, ‖z - t‖ ≤ ρ → 0 < z.im := by
  set W : Set ℂ := {z | ∃ t ∈ J, ∃ r > 0, z ∈ Metric.ball (t : ℂ) r ∧ (∀ x : ℝ, (x : ℂ) ∈ Metric.ball (t : ℂ) r → x ∈ J) ∧
    points U ∩ Metric.ball (t : ℂ) r = Metric.ball (t : ℂ) r ∩ {z | 0 < z.im}} with hW
  have hWo : IsOpen W := by
    refine Metric.isOpen_iff.2 fun z ⟨t, ht, r, hr, hz, h1, h2⟩ => ?_
    obtain ⟨e, he, h3⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z hz
    exact ⟨e, he, fun w hw => ⟨t, ht, r, hr, h3 hw, h1, h2⟩⟩
  set K' : Set ℂ := (fun x : ℝ => (x : ℂ)) '' K with hK'
  have hKc' : IsCompact K' := hK.image Complex.continuous_ofReal
  have hKW : K' ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, h1⟩ := hJ.2 t (hKJ ht)
    obtain ⟨r', hr', h2⟩ := Metric.isOpen_iff.1 hJ.1 t (hKJ ht)
    have hm : 0 < min r r' := lt_min hr hr'
    refine ⟨t, hKJ ht, min r r', hm, Metric.mem_ball_self hm, fun x hx => h2 ?_, ?_⟩
    · have : dist (x : ℂ) t < r' := (Metric.mem_ball.1 hx).trans_le (min_le_right _ _)
      rwa [Complex.isometry_ofReal.dist_eq] at this
    · have hs := Metric.ball_subset_ball (x := (t : ℂ)) (min_le_left r r')
      ext z; constructor
      · rintro ⟨a, b⟩; exact ⟨b, (h1.subset ⟨a, hs b⟩).2⟩
      · rintro ⟨a, b⟩; exact ⟨(h1.superset ⟨hs a, b⟩).1, a⟩
  obtain ⟨ρ, hρ, hs⟩ := hKc'.exists_cthickening_subset_open hWo hKW
  have hn : ∀ t ∈ K, ∀ z : ℂ, ‖z - t‖ ≤ ρ → z ∈ Metric.cthickening ρ K' := fun t ht z hz =>
    Metric.mem_cthickening_of_dist_le z t ρ K' ⟨t, ht, rfl⟩ (by rwa [dist_eq_norm])
  refine ⟨ρ, hρ, Metric.cthickening ρ K' ∩ {z | 0 ≤ z.im}, hKc'.cthickening.inter_right
    (isClosed_le continuous_const Complex.continuous_im), ?_, fun t ht => ⟨hn t ht t (by simp [hρ.le]), by simp⟩,
    fun t ht z hz h0 => ⟨hn t ht z hz, h0⟩, fun t ht z hz h0 => ?_, fun t ht z hz hz' => ?_⟩
  · rintro z ⟨hz, h0⟩
    obtain ⟨t, ht, r, hr, h1, h2, h3⟩ := hs hz
    rcases (show 0 ≤ z.im from h0).eq_or_lt with h | h
    · right
      have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h])
      exact ⟨z.re, h2 _ (by rwa [e]), e⟩
    · left; exact (h3.superset ⟨h1, h⟩).1
  · obtain ⟨t', ht', r, hr, h1, h2, h3⟩ := hs (hn t ht z hz)
    exact (h3.superset ⟨h1, h0⟩).1
  · obtain ⟨t', ht', r, hr, h1, h2, h3⟩ := hs (hn t ht z hz')
    exact (h3.subset ⟨hz, h1⟩).2

/-- **The edge.** -/
theorem edge_geo {U : Window} {J K : Set ℝ} {g : ℂ → ℂ → ℝ} (hJ : FlatEdge U J) (hg : LipOn2 g (points U ∪ onLine J)) (hK : IsCompact K)
    (hKJ : K ⊆ J) : ∃ Λ s₀ B, Geo 1 U g (fun x : ℝ => (x : ℂ)) K Λ s₀ ∧ RingEx 1 U (fun x : ℝ => (x : ℂ)) K s₀ B ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∃ δ > 0, ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ 10) →
        Adm U (fun x : ℝ => (x : ℂ)) K s₀ φ := by
  obtain ⟨ρ, hρ, Kc, h1, h2, h3, h4, h5, h6⟩ := edge_near hJ hK hKJ
  obtain ⟨Λ, hΛ⟩ := geo_mk (σ := 1) (U := U) (g := g) (ι := fun x : ℝ => (x : ℂ)) Complex.isometry_ofReal (Or.inr fun t => Complex.conj_ofReal t)
    zero_le_one le_rfl hK hg subset_union_left h1 h2 h3 (ρ := ρ) fun t ht z hz hz' => h4 t ht z hz' (h6 t ht z hz hz').le
  obtain ⟨s₀, hs1, hs2⟩ := exists_scale hρ
  have adm : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∃ δ > 0, ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ 10) →
      Adm U (fun x : ℝ => (x : ℂ)) K s₀ φ := fun φ hφ ⟨δ, hδ, hs⟩ => by
    refine ⟨hφ, comp_of_le fun z hz => (hs z hz).2, fun t ht s hs' z hz => h5 t ht _ ?_ ?_⟩
    · rw [add_sub_cancel_left]; exact (smul_lt hs2 hs' (tsupport_le (fun z hz => (hs z hz).2) hz)).le
    · have : δ ≤ z.im := closure_minimal (s := Function.support φ) (t := {z | δ ≤ z.im}) (fun z hz => (hs z hz).1)
        (isClosed_le continuous_const Complex.continuous_im) hz
      have h7 : 0 < Real.exp (-s) * z.im := mul_pos (Real.exp_pos _) (hδ.trans_le this)
      rw [Complex.add_im, Complex.ofReal_im, Complex.smul_im, zero_add, smul_eq_mul]; exact h7
  obtain ⟨B, -, hB⟩ := ring_edge
  refine ⟨Λ, s₀, B, hΛ s₀ hs1 hs2.le, fun s _ => ?_, adm⟩
  obtain ⟨χ, ζ, hζ, c1, c2, c3, c4⟩ := hB s
  exact ⟨χ, adm χ c1 ⟨ζ, hζ, fun z hz => ⟨(c3 z hz).1, (c3 z hz).2.trans (by norm_num)⟩⟩, c2, c4⟩

/-! ## The bulk, and the points of a line inside the domain -/

theorem bulk_near {X : Type} [MetricSpace X] {U : Window} {ι : X → ℂ} (hι : Continuous ι) {K : Set X} (hK : IsCompact K)
    (hKU : ∀ t ∈ K, ι t ∈ points U) :
    ∃ ρ > 0, ∃ Kc, IsCompact Kc ∧ Kc ⊆ points U ∧ (∀ t ∈ K, ι t ∈ Kc) ∧ ∀ t ∈ K, ∀ z : ℂ, ‖z - ι t‖ ≤ ρ → z ∈ Kc := by
  have hK' : IsCompact (ι '' K) := hK.image hι
  obtain ⟨ρ, hρ, hs⟩ := hK'.exists_cthickening_subset_open (isOpen_points U) (by rintro _ ⟨t, ht, rfl⟩; exact hKU t ht)
  have hn : ∀ t ∈ K, ∀ z : ℂ, ‖z - ι t‖ ≤ ρ → z ∈ Metric.cthickening ρ (ι '' K) := fun t ht z hz =>
    Metric.mem_cthickening_of_dist_le z (ι t) ρ _ ⟨t, ht, rfl⟩ (by rwa [dist_eq_norm])
  exact ⟨ρ, hρ, _, hK'.cthickening, hs, fun t ht => hn t ht _ (by simp [hρ.le]), hn⟩

/-- **The bulk** (`σ = 0`), and the points of the edge inside the domain of the even field (`σ = 1`). -/
theorem bulk_geo {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {ι : X → ℂ} {K : Set X} {g : ℂ → ℂ → ℝ} {σ : ℝ}
    (hι : Isometry ι) (hr : σ = 0 ∨ ∀ t, star (ι t) = ι t) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hg : LipOn2 g (points U)) (hK : IsCompact K) (hKU : ∀ t ∈ K, ι t ∈ points U) : ∃ Λ s₀ B, Geo σ U g ι K Λ s₀ ∧ RingEx σ U ι K s₀ B ∧
      (∀ t ∈ K, ∀ s ≥ s₀, Metric.closedBall (ι t) (10 * Real.exp (-s)) ⊆ points U) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 10) → Adm U ι K s₀ φ := by
  obtain ⟨ρ, hρ, Kc, k1, k2, k3, k4⟩ := bulk_near hι.continuous hK hKU
  obtain ⟨Λ, hΛ⟩ := geo_mk hι hr h0 h1 hK hg Subset.rfl k1 k2 k3 fun t ht z _ hz => k4 t ht z hz
  obtain ⟨s₀, hs1, hs2⟩ := exists_scale hρ
  have adm : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 10) → Adm U ι K s₀ φ := fun φ hφ hs =>
    ⟨hφ, comp_of_le hs, fun t ht s hs' z hz => k2 (k4 t ht _ (by
      rw [add_sub_cancel_left]; exact (smul_lt hs2 hs' (tsupport_le hs hz)).le))⟩
  obtain ⟨B, -, hB⟩ := rg_dns.prof
  refine ⟨Λ, s₀, B, hΛ s₀ hs1 hs2.le, fun s hs => ⟨rg, adm rg rg_smooth fun z hz => (rg_le hz).trans (by norm_num), hB, ?_⟩, ?_, adm⟩
  · refine ⟨(1 + σ) * Real.log 6, fun x hx => ?_⟩
    have e : (fun z => rg (star z)) = rg := funext rg_star
    rw [e, rg_lp hx]
    have : Real.log 6 + σ * Real.log 6 - (1 + σ) * Real.log 6 = 0 := by ring
    rw [this, abs_zero]; exact (Real.exp_pos _).le
  · intro t ht s hs z hz
    refine k2 (k4 t ht z ?_)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have : Real.exp (-s) ≤ Real.exp (-s₀) := Real.exp_le_exp.2 (by linarith)
    linarith

end MoT.S03A1B
