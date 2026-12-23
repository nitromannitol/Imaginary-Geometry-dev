import IGBlueprint.Lib.N72_8FinTla2Geo
import IGBlueprint.Lib.N72_8FinTtl

/-!
# Node 72.8, `LapStep`: the word of the partner fits, and the two laps stand in a common chart

`exists_matched`: if the tube goes to good real points only, a word of the countable list matches. `match_tube`: `Match` for the partner and the lap in the tube. `lap_follow`: the path of the
partner follows the lap through the inverse of the tube chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS Match Matched LocalGo)

variable {k : ℝ} {ℋ : Set ℝ} {w₁ v : Word} {X₁ XL : Stage} {h h' : HField} {τ : Tsn.Tube}

/-- The real points of the tube with a half ball in the window. -/
def inn (τ : Tsn.Tube) : Set ℝ := {x | x ∈ τ.J ∧ ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ points τ.V}

/-- The good part of the tube. -/
def dom (τ : Tsn.Tube) : Set ℂ := points τ.V ∪ Complex.ofReal '' inn τ

theorem dom_up (hτ : τ.Good) : dom τ ⊆ {z | 0 ≤ z.im} := by
  rintro z (hz | ⟨x, -, rfl⟩)
  · exact le_of_lt (show 0 < z.im from hτ.up hz)
  · simp

theorem inn_nhd (hτ : τ.Good) {x : ℝ} (hx : x ∈ inn τ) : ∃ r > 0, H ∩ ball (x : ℂ) r ⊆ points τ.V ∧ Ioo (x - r) (x + r) ⊆ inn τ := by
  obtain ⟨hJ, r, hr, hV⟩ := hx
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hτ.opn x hJ
  rw [Real.ball_eq_Ioo] at h1
  have hm : 0 < min r ε := lt_min hr hε
  refine ⟨min r ε / 2, by linarith, fun z hz => hV ⟨hz.1, ball_subset_ball (by linarith [min_le_left r ε]) hz.2⟩, fun y hy => ⟨h1 ⟨?_, ?_⟩, min r ε / 2, by linarith, fun z hz => hV ⟨hz.1, ?_⟩⟩⟩
  · linarith [hy.1, min_le_right r ε]
  · linarith [hy.2, min_le_right r ε]
  · have h2 : dist (y : ℂ) x < min r ε / 2 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mem_ball.2 (by linarith [dist_triangle z (y : ℂ) x, mem_ball.1 hz.2, min_le_left r ε])

theorem inn_zero (hτ : τ.Good) : (0 : ℝ) ∈ inn τ := by
  obtain ⟨r, hr, h1⟩ := hτ.root
  exact ⟨hτ.mem, r, hr, by simpa [halfDisk] using h1⟩

/-- A real point with a half ball in the window is in the closure of the window. -/
theorem inn_closure {x : ℝ} (hx : x ∈ inn τ) : (x : ℂ) ∈ closure (points τ.V) := by
  obtain ⟨-, r, hr, hV⟩ := hx
  refine closure_mono hV (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hm : 0 < min r ε := lt_min hr hε
  have h3 : ‖(((min r ε / 2 : ℝ) : ℂ) * Complex.I)‖ = min r ε / 2 := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨x + ((min r ε / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, mem_ball_iff_norm.2 ?_⟩, ?_⟩
  · show 0 < ((x : ℂ) + ((min r ε / 2 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; linarith
  · rw [add_sub_cancel_left, h3]; linarith [min_le_left r ε]
  · rw [dist_eq_norm, show (x : ℂ) - (x + ((min r ε / 2 : ℝ) : ℂ) * Complex.I) = -(((min r ε / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, h3]; linarith [min_le_right r ε]

theorem psi_real (hτ : τ.Good) {x : ℝ} (hx : x ∈ τ.J) : τ.ψ x = ((τ.ψ x).re : ℂ) := Complex.ext (by simp) (by simp [(hτ.real x hx).1])

theorem psi_sign (hτ : τ.Good) {x : ℝ} (hx : x ∈ τ.J) : (0 < x ↔ 0 < (τ.ψ x).re) ∧ (x < 0 ↔ (τ.ψ x).re < 0) := by
  have h0 : ((τ.ψ (0 : ℝ)).re) = 0 := by rw [Complex.ofReal_zero, hτ.zero]; simp
  have h1 := hτ.mono.lt_iff_lt hτ.mem hx
  have h2 := hτ.mono.lt_iff_lt hx hτ.mem
  simp only [h0] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **A word of the list matches.** -/
theorem exists_matched (hk : 0 < k) (hτ : τ.Good) (hOk : ∀ x ∈ τ.J, Ok k ℋ w₁ (τ.ψ x).re) :
    ∃ c : List (ℚ × lst k ℋ), Neg c ∧ Matched k τ (wrd k c) w₁ := by
  set K : Set ℝ := {x | (x : ℂ) ∈ closure (points τ.V)} with hK
  have hKc : IsCompact K := Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hτ.bdd
  set f : ℝ → ℝ := fun t => w₁.heights k (τ.ψ t).re with hf
  have hcont : ∀ x ∈ τ.J, ContinuousAt (fun t : ℝ => (τ.ψ t).re) x := fun x _ => by
    have h1 : Continuous fun t : ℝ => (τ.ψ t).re := Complex.continuous_re.comp ((tube_cont hτ).1.comp_continuous Complex.continuous_ofReal fun t => by simp)
    exact h1.continuousAt
  -- near each point of `K`
  have near : ∀ x ∈ K, ∃ s > 0, ∃ η ∈ lst k ℋ, (x = 0 → η = -lam k) ∧ ∀ t ∈ Ioo (x - s) (x + s), t ∈ τ.J ∧
      (t ≠ 0 → (τ.ψ t).re ∉ w₁.marks) ∧ (0 < t → f t = lam k) ∧ (t < 0 → f t = η) := fun x hx => by
    have hxJ := hτ.flat x hx
    obtain ⟨δ, hδ, η, hη, h1, h2⟩ := hOk x hxJ
    have h3 : ∀ᶠ t in 𝓝 x, t ∈ τ.J ∧ (τ.ψ t).re ∈ Ioo ((τ.ψ x).re - δ) ((τ.ψ x).re + δ) :=
      Filter.Eventually.and (show ∀ᶠ t in 𝓝 x, t ∈ τ.J from hτ.opn.mem_nhds hxJ) ((hcont x hxJ).eventually (Ioo_mem_nhds (by linarith) (by linarith)))
    obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    rw [Real.ball_eq_Ioo] at h4
    refine ⟨s, hs, η, hη, fun h => h1 ?_, fun t ht => ?_⟩
    · rw [h, Complex.ofReal_zero, hτ.zero]; simp [hδ]
    · obtain ⟨a1, a2⟩ := h4 t ht
      obtain ⟨b1, b2, b3⟩ := h2 _ a2
      obtain ⟨c1, c2⟩ := psi_sign hτ a1
      refine ⟨a1, fun h => b1 fun h' => ?_, fun h => b2 (c1.1 h), fun h => b3 (c2.1 h)⟩
      rcases lt_or_gt_of_ne h with h | h
      · exact (c2.1 h).ne h'
      · exact (c1.1 h).ne' h'
  have h0K : (0 : ℝ) ∈ K := inn_closure (inn_zero hτ)
  obtain ⟨s₀, hs₀, η₀, -, he₀, h0⟩ := near 0 h0K
  obtain ⟨c, hc, hfit⟩ := exists_code (k := k) (ℋ := lst k ℋ) hKc (f := f) (fun x hx hx0 => by
      obtain ⟨s, hs, η, hη, -, h1⟩ := near x hx
      refine ⟨min s (-x), lt_min hs (by linarith), η, hη, fun t ht => (h1 t ⟨?_, ?_⟩).2.2.2 ?_⟩
      · linarith [ht.1, min_le_left s (-x)]
      · linarith [ht.2, min_le_left s (-x)]
      · linarith [ht.2, min_le_right s (-x)])
    ⟨s₀, hs₀, fun t ht => by rw [(h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2 ht.2, he₀ rfl]⟩
  refine ⟨c, hc, fun x hx => ?_⟩
  have hpos : ∀ t : ℝ, 0 < t → t ∉ cms c := fun t ht h => by
    rcases mem_cms.1 h with h | ⟨p, hp, h⟩
    · exact ht.ne' h
    · linarith [hc p hp]
  have fin : ∀ {t : ℝ}, t ∉ cms c → stp k c t = f t → (τ.ψ t).re ∉ w₁.marks → t ∉ (wrd k c).marks ∧ (τ.ψ t).re ∉ w₁.marks ∧ (wrd k c).heights k t = w₁.heights k (τ.ψ t).re :=
    fun h1 h2 h3 => ⟨wrd_marks h1, h3, by rw [wrd_heights hk h1, h2]⟩
  obtain ⟨s, hs, η, -, -, h1⟩ := near x hx
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
  · obtain ⟨s', hs', h2⟩ := hfit x hx hx0
    refine ⟨min s s', lt_min hs hs', fun t ht ht0 => ?_⟩
    have a1 := h1 t ⟨by linarith [ht.1, min_le_left s s'], by linarith [ht.2, min_le_left s s']⟩
    have a2 := h2 t ⟨by linarith [ht.1, min_le_right s s'], by linarith [ht.2, min_le_right s s']⟩
    exact fin a2.1 a2.2 (a1.2.1 ht0)
  · subst hx0
    obtain ⟨r, hr, -, hin⟩ := inn_nhd hτ (inn_zero hτ)
    refine ⟨min s r, lt_min hs hr, fun t ht ht0 => ?_⟩
    have a1 := h1 t ⟨by linarith [ht.1, min_le_left s r], by linarith [ht.2, min_le_left s r]⟩
    rcases lt_or_gt_of_ne ht0 with h | h
    · obtain ⟨s', hs', h2⟩ := hfit t (inn_closure (hin ⟨by linarith [ht.1, min_le_right s r], by linarith [ht.2, min_le_right s r]⟩)) h
      have a2 := h2 t ⟨by linarith, by linarith⟩
      exact fin a2.1 a2.2 (a1.2.1 ht0)
    · exact fin (hpos t h) (by rw [stp_pos hc h.le, a1.2.2.1 h]) (a1.2.1 ht0)
  · refine ⟨min s x, lt_min hs hx0, fun t ht ht0 => ?_⟩
    have a1 := h1 t ⟨by linarith [ht.1, min_le_left s x], by linarith [ht.2, min_le_left s x]⟩
    have h : 0 < t := by linarith [ht.1, min_le_right s x]
    exact fin (hpos t h) (by rw [stp_pos hc h.le, a1.2.2.1 h]) (a1.2.1 ht0)

/-- **The partner and the lap in the tube.** -/
theorem match_tube (hτ : τ.Good) (hM : Matched k τ v w₁) (hf : restrictField τ.V h' = coordField τ.V τ.ψ τ.β (chi k) h) :
    Match k v w₁ h' h τ.ψ τ.β (points τ.V) (inn τ) := by
  have hwin : win (points τ.V) = τ.V := TopologicalSpace.Opens.ext (IsOpen.interior_eq τ.V.isOpen)
  obtain ⟨hc, hi⟩ := tube_cont hτ
  refine ⟨τ.V.isOpen, hτ.up, hτ.diff.mono hτ.up, hi.mono (dom_up hτ), fun z hz => hτ.maps (hτ.up hz), lift_sub hτ.lift hτ.up, by rw [hwin]; exact hf,
    fun x hx => inn_nhd hτ hx, hc.mono (dom_up hτ), fun x hx => ⟨(hτ.real x hx.1).1, (hτ.real x hx.1).2, psi_sign hτ hx.1⟩, fun x hx hx0 => ?_⟩
  obtain ⟨r, hr, h1⟩ := hM x (inn_closure hx)
  obtain ⟨h2, h3, -⟩ := h1 x ⟨by linarith, by linarith⟩ hx0
  exact ⟨h2, h3⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
