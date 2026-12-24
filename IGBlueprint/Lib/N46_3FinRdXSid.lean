import IGBlueprint.Lib.N27_3FinRule
import IGBlueprint.Lib.N36_1FinGate

/-!
# Node 46.3, `ReadStep`: the side of an open set along a boundary arc

`Edge b O s`: near the time `s` the frontier of `O` is on the path `b`. Then each side of the path is in `O` or outside (`Edge.two`). `upp_all`: if `O`
contains the upper side of `b` at one time, then at all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib.N27_3Fin

structure Edge (b : Passage) (O : Set ℂ) (s : ℝ) : Prop where
  arc : b.localArc s
  near : ∀ ε > 0, ∀ᶠ z in 𝓝 (b.pos s), z ∈ frontier O → z ∈ b.pos '' Ioo (s - ε) (s + ε)

/-- The set `O` contains the side `τ` of the path near the time `s`. -/
def Upp (b : Passage) (O : Set ℂ) (s τ : ℝ) : Prop :=
  ∃ F : Flattening, F.straight b s ∧ ∀ᶠ z in 𝓝 (b.pos s), 0 < τ * (F.F z).im → z ∈ O

variable {b : Passage} {O : Set ℂ} {s τ : ℝ}

theorem Upp.any (h : Upp b O s τ) (ha : b.localArc s) {F : Flattening} (hF : F.straight b s) : ∀ᶠ z in 𝓝 (b.pos s), 0 < τ * (F.F z).im → z ∈ O := by
  obtain ⟨F', h1, h2⟩ := h
  filter_upwards [h2, flattening_sides hF h1 ha] with z z1 z2 z3
  refine z1 ?_
  rcases lt_trichotomy τ 0 with h | h | h
  · have : (F.F z).im < 0 := by by_contra hn; nlinarith [not_lt.1 hn]
    exact mul_pos_of_neg_of_neg h (z2.2.1 this)
  · rw [h, zero_mul] at z3; exact absurd z3 (lt_irrefl _)
  · have : 0 < (F.F z).im := by by_contra hn; nlinarith [not_lt.1 hn]
    exact mul_pos h (z2.1.1 this)

/-- **Each side is in the set or outside.** -/
theorem Edge.two (h : Edge b O s) (hO : IsOpen O) : Upp b O s τ ∨ Upp b Oᶜ s τ := by
  obtain ⟨F, hF⟩ := exists_straight h.arc
  obtain ⟨hP, h0, N, hN, -, him⟩ := id hF
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have h1 : ∀ᶠ z in 𝓝 (b.pos s), z ∈ frontier O → (F.F z).im = 0 := (h.near ε hε).mono fun z hz hf => by
    obtain ⟨t, ht, rfl⟩ := hz hf
    exact him t (hεN (by rw [Real.ball_eq_Ioo]; exact ht))
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), F.F.symm w ∈ frontier O → w.im = 0 := by
    have h3 : Tendsto F.F.symm (𝓝 0) (𝓝 (b.pos s)) := by
      have := F.F.symm.continuous.tendsto (0 : ℂ)
      rwa [← h0, F.F.symm_apply_apply, h0] at this
    refine (h3.eventually h1).mono fun w hw hf => ?_
    have := hw hf
    rwa [F.F.apply_symm_apply] at this
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have half : (∀ w ∈ ball (0 : ℂ) δ, 0 < τ * w.im → F.F.symm w ∈ O) ∨ ∀ w ∈ ball (0 : ℂ) δ, 0 < τ * w.im → F.F.symm w ∈ (closure O)ᶜ := by
    set B : Set ℂ := ball 0 δ ∩ {w | 0 < τ * w.im} with hB
    have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_iff_forall_pos.2 fun x hx y hy p q hp hq _ => by
      show 0 < τ * (p • x + q • y).im
      have hx' : 0 < τ * x.im := hx
      have hy' : 0 < τ * y.im := hy
      have e : τ * (p • x + q • y).im = p * (τ * x.im) + q * (τ * y.im) := by simp; ring
      rw [e]; positivity)
    have h4 : F.F.symm '' B ⊆ O ∪ (closure O)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases h5 : F.F.symm w ∈ closure O
      · left
        by_contra h6
        have := hδ2 w hw.1 ⟨h5, by rwa [hO.interior_eq]⟩
        have h7 : 0 < τ * w.im := hw.2
        rw [this, mul_zero] at h7; exact lt_irrefl _ h7
      · exact .inr h5
    exact ((hBc.isPreconnected.image _ F.F.symm.continuous.continuousOn).subset_or_subset hO isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) h4).imp (fun h w hw hw' => h ⟨w, ⟨hw, hw'⟩, rfl⟩) fun h w hw hw' => h ⟨w, ⟨hw, hw'⟩, rfl⟩
  have up : ∀ {P : Set ℂ} {τ : ℝ}, (∀ w ∈ ball (0 : ℂ) δ, 0 < τ * w.im → F.F.symm w ∈ P) → Upp b P s τ := fun {P τ} hh => ⟨F, hF, by
    have h3 : F.F ⁻¹' ball 0 δ ∈ 𝓝 (b.pos s) := F.F.continuous.continuousAt (by rw [h0]; exact ball_mem_nhds _ hδ)
    filter_upwards [h3] with z hz h5
    have := hh _ hz h5
    rwa [F.F.symm_apply_apply] at this⟩
  exact half.imp up fun h => up fun w h1 h2 h3 => h w h1 h2 (subset_closure h3)

/-- A side is not in the set and outside. -/
theorem Upp.excl (h : Upp b O s τ) (h' : Upp b Oᶜ s τ) (ha : b.localArc s) (hτ : τ = 1 ∨ τ = -1) : False := by
  obtain ⟨F, hF⟩ := exists_straight ha
  have h0 := hF.2.1
  have h3 : Tendsto (fun x : ℝ => F.F.symm (((τ * x : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (b.pos s)) := by
    have h4 : Continuous fun x : ℝ => F.F.symm (((τ * x : ℝ) : ℂ) * Complex.I) := F.F.symm.continuous.comp (by fun_prop)
    have := h4.tendsto 0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul] at this
    rw [← h0, F.F.symm_apply_apply] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨h4, h5⟩, h6⟩ := (((h3.eventually (h.any ha hF)).and (h3.eventually (h'.any ha hF))).and self_mem_nhdsWithin).exists
  have hx : 0 < x := h6
  have h7 : 0 < τ * (F.F (F.F.symm (((τ * x : ℝ) : ℂ) * Complex.I))).im := by
    rw [F.F.apply_symm_apply]
    have : (((τ * x : ℝ) : ℂ) * Complex.I).im = τ * x := by simp
    rw [this]; rcases hτ with rfl | rfl <;> linarith
  exact h5 h7 (h4 h7)

theorem Upp.near (h : Upp b O s τ) (hc : ContinuousAt b.pos s) : ∀ᶠ r in 𝓝 s, Upp b O r τ := by
  obtain ⟨F, hF, h1⟩ := h
  filter_upwards [N36_1Fin.straight_near hF, hc.eventually h1.eventually_nhds] with r ⟨F', h2, h3⟩ h4
  refine ⟨F', h2, h4.mono fun z hz h5 => hz ?_⟩
  have := h3 .left ⟨univ, fun _ => z, fun _ _ => 0, 0⟩ 0
  simp only [Flattening.height, Side.sign] at this
  have e : (F'.F z).im = (F.F z).im := by linarith
  rwa [← e]

/-- **The side is the same at all times.** -/
theorem upp_all (hO : IsOpen O) (h : ∀ s > 0, Edge b O s) {t₀ : ℝ} (ht : 0 < t₀) (h0 : Upp b O t₀ 1) : ∀ s > 0, Upp b O s 1 := by
  have hc : ∀ s > 0, ContinuousAt b.pos s := fun s hs => by
    obtain ⟨d, hd, -, c, -⟩ := (h s hs).arc
    exact c.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 := isPreconnected_Ioi (a := (0 : ℝ))
  by_contra hn
  push Not at hn
  obtain ⟨s, hs, hs'⟩ := hn
  obtain ⟨r, hr, h2, h3⟩ := h1 (interior {s | Upp b O s 1}) (interior {s | Upp b Oᶜ s 1}) isOpen_interior isOpen_interior
    (fun r hr => ((h r hr).two hO (τ := 1)).imp (fun h => mem_interior_iff_mem_nhds.2 (h.near (hc r hr))) fun h => mem_interior_iff_mem_nhds.2 (h.near (hc r hr)))
    ⟨t₀, ht, mem_interior_iff_mem_nhds.2 (h0.near (hc _ ht))⟩
    ⟨s, hs, mem_interior_iff_mem_nhds.2 ((((h s hs).two hO (τ := 1)).resolve_left hs').near (hc _ hs))⟩
  have h4 : r ∈ {s | Upp b O s 1} := interior_subset h2
  have h5 : r ∈ {s | Upp b Oᶜ s 1} := interior_subset h3
  exact h4.excl h5 (h r hr).arc (.inl rfl)

end IGBlueprint.Lib.N46_3Fin.RdX
