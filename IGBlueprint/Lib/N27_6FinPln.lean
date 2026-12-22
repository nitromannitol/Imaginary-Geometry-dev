import IGBlueprint.Lib.N27_6FinFld
import IGBlueprint.Lib.N27_6FinLch
import IGBlueprint.Lib.N25_6LandRigB
import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.InteriorTests

/-!
# Node 27.6: the nested caps in an observation region

`exists_planW`: over a region with a small bottom there are nested caps which are usable for the opening at the tip, match the
word with one force point, and are seen in the windows of the exhaustion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N25_6Land
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N27_3Fin (Tip)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

theorem exh_proper {U : Window} {m : ℂ → ℝ} (hU : properData U m) : Exhausts U (exhauster U) :=
  Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hU)

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

/-- The closed disc at a point of the tip chart. -/
theorem closure_disc (C : Tip K o G k₀ δ) {v : ℂ} (hv : v ∈ S0 δ) (hi : 0 ≤ v.im) :
    0 ≤ (hat G k₀ v).im ∧ hat G k₀ v ≠ o.z ∧ o.f (hat G k₀ v) ∈ closedBall (0 : ℂ) 1 \ {0} ∧
      (F K (o.f (hat G k₀ v)) ∈ K ∨ ∃ u ∈ H, F K (o.f (hat G k₀ v)) = phys K o (G u)) := by
  have hz := C.hz
  rcases eq_or_lt_of_le hi with h1 | h1
  · have hvb : v ∈ ball (0 : ℂ) δ := hv.resolve_left fun h => by
      rw [N27_1Fin.mem_H, ← h1] at h; exact lt_irrefl _ h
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
      ⟨mem_closedBall_zero_iff.2 h2.1.le, h2.2⟩, Or.inr ⟨v, hu, rfl⟩⟩

theorem exists_windowW (C : Tip K o G k₀ δ) {U : Window} {m : ℂ → ℝ} (hU : properData U m) (hKU : K ⊆ points U)
    (hm : MapsTo (fun u => phys K o (G u)) H (points U)) {e : PlaneRay} {τ : ℝ}
    (hinv : ∀ ζ, localCoord (e.inv τ) ζ = F K ζ) {S : Set ℂ} (hS : IsCompact S)
    (hSv : ∀ p ∈ S, ∃ v ∈ S0 δ, 0 ≤ v.im ∧ p = hat G k₀ v) :
    ∃ i, MapsTo (localCoord (e.inv τ) ∘ o.f) S (points (exhauster U i)) := by
  have hz := C.hz
  have hmaps : ∀ p ∈ S, (localCoord (e.inv τ) ∘ o.f) p ∈ points U := by
    intro p hp
    obtain ⟨v, hv, hi, rfl⟩ := hSv p hp
    show localCoord (e.inv τ) _ ∈ _
    rw [hinv]
    rcases (closure_disc C hv hi).2.2.2 with h1 | ⟨u, hu, h1⟩
    · exact hKU h1
    · rw [h1]; exact hm hu
  have hcont : ContinuousOn (localCoord (e.inv τ) ∘ o.f) S := by
    have h1 : ContinuousOn (F K) (closedBall (0 : ℂ) 1 \ {0}) := fun ζ hζ => C.hull.F_cont ζ hζ
    refine (h1.comp ((N24_1Fin.continuousOn_f hz).mono fun p hp => ?_) fun p hp => ?_).congr fun p _ => hinv _
    · obtain ⟨v, hv, hi, rfl⟩ := hSv p hp; exact (closure_disc C hv hi).1
    · obtain ⟨v, hv, hi, rfl⟩ := hSv p hp; exact (closure_disc C hv hi).2.2.1
  obtain ⟨i, hi⟩ := N26_3Fin.exists_cover (exh_proper hU) (hS.image_of_continuousOn hcont)
    (by rintro _ ⟨p, hp, rfl⟩; exact hmaps p hp)
  exact ⟨i, fun p hp => hi ⟨p, hp, rfl⟩⟩

/-- **The nested caps for one record.** The bound `r₀` depends on the opening and the chart only. -/
theorem exists_planW (C : Tip K o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {U : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hKU : K ⊆ points U) (hmU : MapsTo (fun u => phys K o (G u)) H (points U)) {e : PlaneRay} {τ : ℝ}
    (hinv : ∀ ζ, localCoord (e.inv τ) ζ = F K ζ) (hv : o.valid) {c : ℝ} (hc : 0 < c)
    (hclear : Clear o.word c) : ∃ r₀ > 0, ∀ Ω r, Obs Ω r → 0 < r → r < r₀ → ∀ b ρ : ℝ, r ≤ b →
    ∃ (G₂ k₂ : ℂ → ℂ) (δ₂ dd : ℝ), BijOn G₂ H Ω ∧ Rig K o G k₀ δ G₂ k₂ δ₂ dd ∧
      (∀ n, o.usable (nst G k₀ G₂ k₂ dd n)) ∧
      (∀ n, (lch (Word.one .right b ρ) G k₀ δ ℓ₃).valid (nst G k₀ G₂ k₂ dd n)) ∧
      (∀ n q, o.model.matchesOn (nst G k₀ G₂ k₂ dd n) q (lch (Word.one .right b ρ) G k₀ δ ℓ₃)) ∧
      ∀ n, ∃ i, MapsTo (localCoord (e.inv τ) ∘ o.f) (closure (points (nst G k₀ G₂ k₂ dd n).outer.inside))
        (points (exhauster U i)) := by
  have hδ := C.chart.pos
  obtain ⟨ρ₁, hρ, hρc⟩ : ∃ ρ > 0, ∀ u ∈ ball (0 : ℂ) ρ, ‖k₀ u‖ < c := by
    have h1 : ContinuousAt k₀ 0 := by
      have h2 := C.chart.flat.diff.continuousOn
      rw [Complex.ofReal_zero] at h2
      exact h2.continuousAt (ball_mem_nhds _ hδ)
    have h3 := h1.norm
    rw [ContinuousAt, C.chart.zero, norm_zero] at h3
    exact Metric.eventually_nhds_iff_ball.1 (h3.eventually (gt_mem_nhds hc))
  refine ⟨min δ ρ₁, lt_min hδ hρ, fun Ω r hΩ hr hrr b ρ hrb => ?_⟩
  have hrδ : r ≤ δ := hrr.le.trans (min_le_left _ _)
  have hrρ : r ≤ ρ₁ := hrr.le.trans (min_le_right _ _)
  obtain ⟨G₂, k₂, δ₂, hchart, hb₂, hm₃⟩ := hΩ.region_map hr
  have hδ₂ := hchart.pos
  have hm₄ : MapsTo k₂ (ball 0 δ₂) (ball 0 δ) := fun z hz => ball_subset_ball hrδ (hm₃ hz)
  have R : Rig K o G k₀ δ G₂ k₂ δ₂ (δ₂ / 2) := ⟨C, hchart, hm₄, half_pos hδ₂, half_lt_self hδ₂⟩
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
        rw [N27_1Fin.mem_H, ← h1] at h; exact lt_irrefl _ h
      have h0 : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
      have hre : v.re ∈ Ioo (-δ₂) δ₂ := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hvb))
      have h2 := hchart.hat_real hre
      rw [← h0] at h2; rw [h2]; simp
    · exact ((hchart.im_pos hv').2 h1).le
  have hb : 0 < b := hr.trans_le hrb
  refine ⟨G₂, k₂, δ₂, δ₂ / 2, hb₂, R, fun n => ?_, fun n => ?_, fun n q => ?_, fun n => ?_⟩
  · refine ⟨hv, (C.chart.comp hchart hm₄).inest_valid (by positivity) hd R.dδ, fun h => ?_⟩
    obtain ⟨v, hv, hi, he⟩ := hout n _ h
    exact (closure_disc C hv hi).2.1 he.symm
  · exact launch_valid C L hchart hm₄ (by positivity) hd R.dδ (one_ready hb)
  · exact launch_matches C L hchart hrδ hm₃ (by positivity) hd R.dδ ((one_clear b ρ).mono hrb) hclear
      (fun z hz => hρc _ (ball_subset_ball hrρ (hm₃ hz))) q
  · refine exists_windowW C hU hKU hmU hinv ?_ (hout n)
    have hri := (C.chart.comp hchart hm₄).icap_region (a := (n : ℝ) + 1 + 2) (d := δ₂ / 2 / 2) (by positivity)
      (by positivity) (by linarith [R.dδ])
    have h1 : points (nst G k₀ G₂ k₂ (δ₂ / 2) n).outer.inside = (G ∘ G₂) '' kcap ((n : ℝ) + 1 + 2) (δ₂ / 2 / 2) :=
      points_win hri.op
    rw [h1]; exact hri.cpt

end IGBlueprint.Lib.N27_6Fin
