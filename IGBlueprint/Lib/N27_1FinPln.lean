import IGBlueprint.Lib.N27_1FinSeg
import IGBlueprint.Lib.N27_1FinMatch
import IGBlueprint.Lib.N27_1FinPair
import IGBlueprint.Lib.N27_1FinRegion
import IGBlueprint.Lib.N27_1FinBdv
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.InteriorTests

/-!
# Node 27.1: the nested caps for one record

`exists_plan`: inside a thin enough corridor there is a chart of a two-ended region whose nested caps
are usable for the opening at the tip, match the reference word, and are seen in compact windows of
the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem harm_const (S : Set ℂ) (c : ℝ) : Harmonic S fun _ => c := fun _ _ =>
  InnerProductSpace.harmonicAt_const c

/-- The data of the wall trial, seen from the seed. -/
theorem prop_V₀ (c : ℝ) : properData (around hWin Complex.I) fun _ => c := by
  have h1 : hWin ≠ ⊤ := fun h => by
    have h2 : (-Complex.I) ∈ points hWin := by rw [h]; trivial
    have h3 : 0 < (-Complex.I).im := h2
    simp at h3; linarith
  have h2 : IsConnected (points hWin) :=
    ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_H).isPreconnected⟩
  have := N30_2Around.properData_around (U := hWin) (m := fun _ => 0) (z := Complex.I) c
    N6_4Fin.greenian_hWin h1 h2 (harm_const _ 0) (by show 0 < Complex.I.im; simp)
  simpa using this

theorem exh_V₀ : Exhausts (around hWin Complex.I) (exhauster (around hWin Complex.I)) :=
  Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper (prop_V₀ 0))

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem Corr.closure_disc (C : Corr K o s G k₀ Q δ) {v : ℂ} (hv : v ∈ S0 δ) (hi : 0 ≤ v.im) :
    0 ≤ (hat G k₀ v).im ∧ hat G k₀ v ≠ o.z ∧ o.f (hat G k₀ v) ∈ closedBall (0 : ℂ) 1 \ {0} ∧
      (F K (o.f (hat G k₀ v)) ∈ K ∨ F K (o.f (hat G k₀ v)) ∈ physB) := by
  have hz := C.hz
  rcases eq_or_lt_of_le hi with h1 | h1
  · have hvb : v ∈ ball (0 : ℂ) δ := hv.resolve_left fun h => by
      rw [mem_H, ← h1] at h; exact lt_irrefl _ h
    have h0 : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have hre : v.re ∈ Ioo (-δ) δ := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hvb))
    have h2 := C.chart.hat_real hre
    rw [← h0] at h2
    have hn : ‖o.f (hat G k₀ v)‖ = 1 := by rw [h2]; exact N24_1Fin.norm_f_real hz _
    refine ⟨by rw [h2]; simp, fun h => ?_, ⟨mem_closedBall_zero_iff.2 hn.le, fun h => ?_⟩, Or.inl ?_⟩
    · rw [h2] at h; have := congrArg Complex.im h; simp at this; exact hz.ne this
    · rw [mem_singleton_iff] at h; rw [h, norm_zero] at hn; norm_num at hn
    · exact C.hull.F_circle hn
  · have hu : v ∈ H := h1
    have h2 := mem_punc.1 (C.punc_mem hu)
    rw [hat_up h1]
    have h3 : 0 < (G v).im := C.chart.maps hu
    exact ⟨h3.le, fun h => C.ne v hu (by rw [h, N24_1Fin.f_center]),
      ⟨mem_closedBall_zero_iff.2 h2.1.le, h2.2⟩, Or.inr (C.conf v hu)⟩

theorem exists_window (C : Corr K o s G k₀ Q δ) (hK : K ⊆ closedBall 0 (1 / 2)) {e : PlaneRay} {τ : ℝ}
    (hinv : ∀ ζ, localCoord (e.inv τ) ζ = F K ζ) {S : Set ℂ} (hS : IsCompact S)
    (hSv : ∀ p ∈ S, ∃ v ∈ S0 δ, 0 ≤ v.im ∧ p = hat G k₀ v) :
    ∃ i, MapsTo (localCoord (e.inv τ) ∘ o.f) S (points (exhauster (around hWin Complex.I) i)) := by
  have hz := C.hz
  have hmaps : ∀ p ∈ S, (localCoord (e.inv τ) ∘ o.f) p ∈ points (around hWin Complex.I) := by
    intro p hp
    obtain ⟨v, hv, hi, rfl⟩ := hSv p hp
    show localCoord (e.inv τ) _ ∈ _
    rw [hinv, mem_V₀]
    rcases (C.closure_disc hv hi).2.2.2 with h1 | h1
    · have h2 := mem_closedBall_zero_iff.1 (hK h1)
      have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h2)).1
      linarith
    · exact h1.1
  have hcont : ContinuousOn (localCoord (e.inv τ) ∘ o.f) S := by
    have h1 : ContinuousOn (F K) (closedBall (0 : ℂ) 1 \ {0}) := fun ζ hζ => C.hull.F_cont ζ hζ
    refine (h1.comp ((N24_1Fin.continuousOn_f hz).mono fun p hp => ?_) fun p hp => ?_).congr fun p _ => hinv _
    · obtain ⟨v, hv, hi, rfl⟩ := hSv p hp; exact (C.closure_disc hv hi).1
    · obtain ⟨v, hv, hi, rfl⟩ := hSv p hp; exact (C.closure_disc hv hi).2.2.1
  obtain ⟨i, hi⟩ := N26_3Fin.exists_cover exh_V₀ (hS.image_of_continuousOn hcont)
    (by rintro _ ⟨p, hp, rfl⟩; exact hmaps p hp)
  exact ⟨i, fun p hp => hi ⟨p, hp, rfl⟩⟩

/-- **The nested caps for one record.** -/
theorem exists_plan (C : Corr K o s G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {k : ℝ} {d : Side}
    (hs : s = d.sign) (hK : K ⊆ closedBall 0 (1 / 2)) {e : PlaneRay} {τ : ℝ}
    (hinv : ∀ ζ, localCoord (e.inv τ) ζ = F K ζ) (hv : o.valid) {c : ℝ} (hc : 0 < c)
    (hclear : Clear o.word c) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (r : ℝ) (G₂ k₂ : ℂ → ℂ) (δ₂ dd : ℝ), 0 < r ∧ r < r₀ ∧ BijOn G₂ H (Rg s r) ∧
      Rig K o s G k₀ Q δ G₂ k₂ δ₂ dd ∧
      (∀ v ∈ S0 δ₂, ∀ x : ℝ, 1 / 2 ≤ |x| → hat G₂ k₂ v ≠ x) ∧
      (∀ n, o.usable (nst G k₀ G₂ k₂ dd n)) ∧
      (∀ n, (lch (w0 d k) G k₀ δ ℓ₃).valid (nst G k₀ G₂ k₂ dd n)) ∧
      (∀ n q, o.model.matchesOn (nst G k₀ G₂ k₂ dd n) q (lch (w0 d k) G k₀ δ ℓ₃)) ∧
      ∀ n, ∃ i, MapsTo (localCoord (e.inv τ) ∘ o.f) (closure (points (nst G k₀ G₂ k₂ dd n).outer.inside))
        (points (exhauster (around hWin Complex.I) i)) := by
  have hδ := C.chart.pos
  have hs' : s = 1 ∨ s = -1 := hs ▸ sign_cases d
  -- the size of the corridor
  obtain ⟨ρ, hρ, hρc⟩ : ∃ ρ > 0, ∀ u ∈ ball (0 : ℂ) ρ, ‖k₀ u‖ < c := by
    have h1 : ContinuousAt k₀ 0 := by
      have h2 := C.chart.flat.diff.continuousOn
      rw [Complex.ofReal_zero] at h2
      exact h2.continuousAt (ball_mem_nhds _ hδ)
    have h3 := h1.norm
    rw [ContinuousAt, C.chart.zero, norm_zero] at h3
    exact Metric.eventually_nhds_iff_ball.1 (h3.eventually (gt_mem_nhds hc))
  set r := min (r₀ / 2) (min δ (min ρ (1 / 2))) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₀) (lt_min hδ (lt_min hρ (by norm_num)))
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrh : r ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨G₂, k₂, -, δ₂, hδ₂, hd₂, hb₂, ⟨hf₂, hz₂, hm₂, he₂⟩, -⟩ := exists_region_map hs' hr0
  have hchart : CapChart G₂ δ₂ k₂ := ⟨hδ₂, hd₂, hb₂.injOn, fun z hz => Rg_sub (hb₂.mapsTo hz), hf₂, hz₂, he₂⟩
  have hm₃ : MapsTo k₂ (ball 0 δ₂) (ball 0 r) := fun z hz =>
    ball_subset_ball (min_le_left _ _) (hm₂ hz)
  have hm₄ : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := fun z hz => ball_subset_ball hrδ (hm₃ hz)
  have R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ (δ₂ / 2) := ⟨C, hchart, hm₄, half_pos hδ₂, half_lt_self hδ₂⟩
  have hd := R.d0
  -- points of the closed outer caps
  have hout : ∀ (n : ℕ), ∀ p ∈ closure (points (nst G k₀ G₂ k₂ (δ₂ / 2) n).outer.inside),
      ∃ v ∈ S0 δ, 0 ≤ v.im ∧ p = hat G k₀ v := by
    intro n p hp
    obtain ⟨v, hv, hv', hv'', he⟩ := outer_closure C hchart hm₄ (by positivity) hd R.dδ hp
    refine ⟨_, hv'', ?_, he⟩
    have hv0 : 0 ≤ v.im := by
      rw [closure_kcap (by positivity) (by linarith)] at hv; exact hv.1
    rcases eq_or_lt_of_le hv0 with h1 | h1
    · have hvb : v ∈ ball (0 : ℂ) δ₂ := hv'.resolve_left fun h => by
        rw [mem_H, ← h1] at h; exact lt_irrefl _ h
      have h0 : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
      have hre : v.re ∈ Ioo (-δ₂) δ₂ := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hvb))
      have h2 := hchart.hat_real hre
      rw [← h0] at h2; rw [h2]; simp
    · exact ((hchart.im_pos hv').2 h1).le
  refine ⟨r, G₂, k₂, δ₂, δ₂ / 2, hr0, (min_le_left _ _).trans_lt (half_lt_self hr₀), hb₂, R,
    fun v hv x hx h => ?_, fun n => ?_, fun n => ?_, fun n q => ?_, fun n => ?_⟩
  · by_cases h1 : 0 < v.im
    · rw [hat_up h1] at h
      have h2 : 0 < (G₂ v).im := hchart.maps h1
      rw [h] at h2; simp at h2
    · have h2 := hv.resolve_left h1
      rw [hchart.hat_ball h2] at h
      have h3 := mem_ball_zero_iff.1 (hm₃ h2)
      rw [h, Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
  · refine ⟨hv, (C.chart.comp hchart hm₄).inest_valid (by positivity) hd R.dδ, fun h => ?_⟩
    obtain ⟨v, hv, hi, he⟩ := hout n _ h
    exact (C.closure_disc hv hi).2.1 he.symm
  · exact launch_valid C L hchart hm₄ (by positivity) hd R.dδ (w0_ready d k)
  · exact launch_matches C L hchart hrδ hm₃ (by positivity) hd R.dδ ((w0_clear d k).mono hrh) hclear
      (fun z hz => hρc _ (ball_subset_ball hrρ (hm₃ hz))) q
  · refine exists_window C hK hinv ?_ (hout n)
    have hri := (C.chart.comp hchart hm₄).icap_region (a := (n : ℝ) + 1 + 2) (d := δ₂ / 2 / 2) (by positivity)
      (by positivity) (by linarith [R.dδ])
    have h1 : points (nst G k₀ G₂ k₂ (δ₂ / 2) n).outer.inside = (G ∘ G₂) '' kcap ((n : ℝ) + 1 + 2) (δ₂ / 2 / 2) :=
      points_win hri.op
    rw [h1]; exact hri.cpt

end IGBlueprint.Lib.N27_1Fin
