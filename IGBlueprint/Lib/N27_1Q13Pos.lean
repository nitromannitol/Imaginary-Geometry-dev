import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinHelp

/-!
# Node 27.1, piece Q13: the end of a helper ray which follows a model ray

`exists_end`: a strictly increasing change of time `ω` from an open lower set `J`, bounded above, maps `J` onto
an open half line `Iio τ`, and the late times of `J` correspond to the times shortly before `τ`.
`exists_bound`: if the helper ray is late in a compact subset of its window along `ω`, then `ω` stays below one
of the exit times, so `τ` is a live time of the helper ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N25_6Fin (Alive posAt late_mem)

variable {J : Set ℝ} {ω : ℝ → ℝ}

/-- The late times have the basis `J ∩ Ioi s`. -/
theorem late_basis (hn : J.Nonempty) : (late J).HasBasis (fun s => s ∈ J) (fun s => J ∩ Ioi s) := by
  refine hasBasis_biInf_principal (fun s hs t ht => ?_) hn
  rcases le_total s t with h | h
  · exact ⟨t, ht, fun x hx => ⟨hx.1, lt_of_le_of_lt h hx.2⟩, subset_rfl⟩
  · exact ⟨s, hs, subset_rfl, fun x hx => ⟨hx.1, lt_of_le_of_lt h hx.2⟩⟩

theorem above (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) : ∃ u ∈ J, t < u := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hJ t ht
  refine ⟨t + ε / 2, h ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

theorem late_neBot (hJ : IsOpen J) (hn : J.Nonempty) : (late J).NeBot :=
  (late_basis hn).neBot_iff.2 fun hs => (above hJ hs).imp fun _ h => h

/-- The image of the change of time is a lower set. -/
theorem image_low (hl : ∀ t ∈ J, Iic t ⊆ J) (hc : ContinuousOn ω J) (hb : Tendsto ω atBot atBot) {t v : ℝ}
    (ht : t ∈ J) (hv : v ≤ ω t) : ∃ u ∈ J, ω u = v := by
  obtain ⟨t₀, h1, h2⟩ := ((hb.eventually_le_atBot v).and (eventually_le_atBot t)).exists
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc h2 (hc.mono fun x hx => hl t ht hx.2) ⟨h1, hv⟩
  exact ⟨u, hl t ht hu.2, he⟩

/-- **The end of a bounded change of time.** -/
theorem exists_end (hJ : IsOpen J) (hl : ∀ t ∈ J, Iic t ⊆ J) (hn : J.Nonempty) (hm : StrictMonoOn ω J)
    (hc : ContinuousOn ω J) (hb : Tendsto ω atBot atBot) {M : ℝ} (hM : ∀ t ∈ J, ω t ≤ M) :
    ∃ τ ≤ M, ω '' J = Iio τ ∧ Tendsto ω (late J) (𝓝[<] τ) := by
  have hne : (ω '' J).Nonempty := hn.image ω
  have hbd : BddAbove (ω '' J) := ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM t ht⟩
  have him : ω '' J = Iio (sSup (ω '' J)) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu, htu⟩ := above hJ ht
      exact lt_of_lt_of_le (hm ht hu htu) (le_csSup hbd ⟨u, hu, rfl⟩)
    · intro hv
      obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne hv
      exact image_low hl hc hb ht h1.le
  refine ⟨_, csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hM t ht), him, ?_⟩
  rw [tendsto_nhdsWithin_iff]
  constructor
  · refine tendsto_order.2 ⟨fun l hl' => ?_, fun l hl' => ?_⟩
    · have h1 : l ∈ ω '' J := by rw [him]; exact hl'
      obtain ⟨t, ht, rfl⟩ := h1
      filter_upwards [late_mem ht] with u hu using hm ht hu.1 hu.2
    · obtain ⟨t, ht⟩ := hn
      filter_upwards [late_mem ht] with u hu
      have h1 : ω u ∈ ω '' J := ⟨u, hu.1, rfl⟩
      rw [him] at h1
      exact lt_trans h1 hl'
  · obtain ⟨t, ht⟩ := hn
    filter_upwards [late_mem ht] with u hu
    have h1 : ω u ∈ ω '' J := ⟨u, hu.1, rfl⟩
    rwa [him] at h1

/-- What holds late in `J` holds shortly before the end. -/
theorem eventually_left (hn : J.Nonempty) (hm : StrictMonoOn ω J) {τ : ℝ} (him : ω '' J = Iio τ)
    {P : ℝ → Prop} (h : ∀ᶠ u in late J, P (ω u)) : ∀ᶠ v in 𝓝[<] τ, P v := by
  obtain ⟨s, hs, h1⟩ := (late_basis hn).mem_iff.1 h
  have h2 : ω s < τ := by
    have : ω s ∈ ω '' J := ⟨s, hs, rfl⟩
    rwa [him] at this
  filter_upwards [Ioo_mem_nhdsLT h2] with v hv
  have h3 : v ∈ ω '' J := by rw [him]; exact hv.2
  obtain ⟨u, hu, rfl⟩ := h3
  exact h1 ⟨hu, (hm.lt_iff_lt hs hu).1 hv.1⟩

/-- **The helper ray does not leave the window.** -/
theorem exists_bound {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ) (hn : J.Nonempty)
    (hl : ∀ t ∈ J, Iic t ⊆ J) (hm : StrictMonoOn ω J) (hc : ContinuousOn ω J) (hb : Tendsto ω atBot atBot)
    (hA : ∀ t ∈ J, ω t ∈ Alive (around U z) γ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U)
    (hω : ∀ᶠ t in late J, posAt (around U z) γ (ω t) + z ∈ K) :
    ∃ n, ∀ t ∈ J, ω t ≤ Ray.endTime (around U z) γ n := by
  have hmono : Monotone fun n => points (exhauster (around U z) n) := monotone_nat_of_le_succ h.walks.nested
  have hsub : (fun w => w - z) '' K ⊆ ⋃ n, points (exhauster (around U z) n) := by
    rw [h.cover]
    rintro _ ⟨w, hw, rfl⟩
    exact (N28_2Fin.points_around' U z).2 (by simpa using hKU hw)
  obtain ⟨n₁, h1⟩ := (hK.image (by fun_prop : Continuous fun w : ℂ => w - z)).elim_directed_cover _
    (fun n => (exhauster (around U z) n).isOpen) hsub hmono.directed_le
  obtain ⟨t₀, ht₀, h2⟩ := (late_basis hn).mem_iff.1 hω
  obtain ⟨n₂, h3⟩ := h.walks.level (hA t₀ ht₀)
  refine ⟨max n₁ n₂, fun t ht => ?_⟩
  by_contra hlt
  obtain ⟨u, hu, he⟩ := image_low hl hc hb ht (not_le.1 hlt).le
  have h4 : ω t₀ < ω u := by rw [he]; exact h3.trans_le (h.walks.past (le_max_right _ _)).1
  have h5 : posAt (around U z) γ (ω u) + z ∈ K := h2 ⟨hu, (hm.lt_iff_lt ht₀ hu).1 h4⟩
  rw [he, (h.walks.read le_rfl).2] at h5
  exact (h.walks.cons _).1.1 (hmono (le_max_left n₁ n₂) (h1 ⟨_, h5, add_sub_cancel_right _ _⟩))

end IGBlueprint.Lib.N27_1Q13
