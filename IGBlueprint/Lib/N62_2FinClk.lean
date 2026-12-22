import IGBlueprint.Lib.N62_2FinTl

/-!
# Node 62.2: the clock at the right corner

`Crn F z γ x l r`: the chart `F` of the complement of the ray which lands at `x`, with `(l, r)` on the ray and `F r = x`.
`exists_clock`: near `r` the point `F t` is `X (τ t)` with a unique time, `τ` is continuous and late at `r`.
`last_min`: there is a point `t₀`, near `r`, after which the clock is larger.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {x : ℝ} {F : ℂ → ℂ} {l r : ℝ}

/-- The chart of the complement of the ray, near the right corner. -/
structure Crn (F : ℂ → ℂ) (z : ℂ) (γ : Ray) (x l r : ℝ) : Prop where
  near : NearId F
  up : MapsTo F QH QH
  off : ∀ y ∈ QH, F y ≠ z ∧ ∀ t ∈ Alive (around hWin z) γ, F y ≠ N43_1Fin.pos hWin z γ t
  lt : l < r
  atR : F r = x
  onT : ∀ t ∈ Ioo l r, F t = z ∨ ∃ s ∈ Alive (around hWin z) γ, F t = N43_1Fin.pos hWin z γ s

theorem Crn.cont (h : Crn F z γ x l r) : Continuous fun t : ℝ => F t :=
  h.near.cont.comp_continuous Complex.continuous_ofReal fun t => by simp

/-- The clock on `(a, r)`, after the time `s₁`. -/
structure Clock (F : ℂ → ℂ) (z : ℂ) (γ : Ray) (r a s₁ : ℝ) (τ : ℝ → ℝ) : Prop where
  lt : a < r
  mem : ∀ t ∈ Ioo a r, τ t ∈ Alive (around hWin z) γ ∧ s₁ < τ t
  val : ∀ t ∈ Ioo a r, F t = N43_1Fin.pos hWin z γ (τ t)
  uni : ∀ t ∈ Ioo a r, ∀ s ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ s = F t → s = τ t
  cont : ContinuousOn τ (Ioo a r)
  late : Tendsto τ (𝓝[<] r) (late (Alive (around hWin z) γ))

theorem exists_clock (hr : Lnd z γ x) (hpl : Pl z γ) (h : Crn F z γ x l r) {a₀ s₀ : ℝ} (ha₀ : a₀ < r)
    (hs₀ : s₀ ∈ Alive (around hWin z) γ) : ∃ a τ, a₀ ≤ a ∧ l ≤ a ∧ Clock F z γ r a s₀ τ := by
  obtain ⟨s₂, hs₂, hi⟩ := hr.tail hpl
  -- late times near the corner
  have key : ∀ s ∈ Alive (around hWin z) γ, ∀ᶠ t : ℝ in 𝓝 r, F t ∉ {w | w = z ∨ ∃ t ≤ s, w = N43_1Fin.pos hWin z γ t} := fun s hs => by
    have h1 : Tendsto (fun t : ℝ => F t) (𝓝 r) (𝓝 (x : ℂ)) := by rw [← h.atR]; exact h.cont.tendsto r
    exact h1 ((hr.closed_past hpl hs).isOpen_compl.mem_nhds (hr.x_past hs))
  obtain ⟨a₁, b₁, hab, h1⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((key s₀ hs₀).and (key s₂ hs₂))
  set a := max (max a₀ l) a₁ with ha
  have hal : a < r := max_lt (max_lt ha₀ h.lt) hab.1
  have hsub : ∀ t ∈ Ioo a r, t ∈ Ioo l r ∧ t ∈ Ioo a₁ b₁ := fun t ht =>
    ⟨⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht.1, ht.2⟩, (le_max_right _ _).trans_lt ht.1, ht.2.trans hab.2⟩
  have hex : ∀ t ∈ Ioo a r, ∃ s ∈ Alive (around hWin z) γ, s₀ < s ∧ s₂ < s ∧ F t = N43_1Fin.pos hWin z γ s := fun t ht => by
    obtain ⟨b1, b2⟩ := h1 (hsub t ht).2
    rcases h.onT t (hsub t ht).1 with h2 | ⟨s, hs, h2⟩
    · exact absurd (Or.inl h2) b1
    · exact ⟨s, hs, not_le.1 fun h3 => b1 (Or.inr ⟨s, h3, h2⟩), not_le.1 fun h3 => b2 (Or.inr ⟨s, h3, h2⟩), h2⟩
  choose! τ t1 t2 t3 t4 using hex
  refine ⟨a, τ, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), hal, fun t ht => ⟨t1 t ht, t2 t ht⟩, t4,
    fun t ht s hs hst => hi (τ t) (t1 t ht) (t3 t ht) s hs (hst.trans (t4 t ht)), fun t ht => ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have h2 := hr.near_time hpl (t1 t ht) (hi (τ t) (t1 t ht) (t3 t ht)) hε
    rw [← t4 t ht] at h2
    filter_upwards [h.cont.continuousAt.eventually h2, isOpen_Ioo.mem_nhds ht] with u hu hu'
    have h3 := hu (τ u) (t1 u hu') (t4 u hu')
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h3.1, h3.2]
  · intro S hS
    obtain ⟨s, hs, hsS⟩ := (mem_late hr.path.ne).1 hS
    show ∀ᶠ t in 𝓝[<] r, τ t ∈ S
    filter_upwards [(key s hs).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hal] with t ht ht'
    exact hsS ⟨t1 t ht', not_le.1 fun h3 => ht (Or.inr ⟨τ t, h3, t4 t ht'⟩)⟩

variable {a s₁ : ℝ} {τ : ℝ → ℝ}

theorem Clock.big (hr : Lnd z γ x) (h : Clock F z γ r a s₁ τ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    ∃ ρ ∈ Ioo a r, ∀ t ∈ Ioo ρ r, s < τ t := by
  have h1 : ∀ᶠ t in 𝓝[<] r, s < τ t :=
    h.late ((mem_late hr.path.ne).2 ⟨s, hs, fun u hu => hu.2⟩)
  obtain ⟨ρ, h2, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h.lt).1 (h1.and (Ioo_mem_nhdsLT h.lt))
  obtain ⟨ρ', h4, h5⟩ := exists_between (show max ρ a < r from max_lt h2 h.lt)
  exact ⟨ρ', ⟨(le_max_right _ _).trans_lt h4, h5⟩, fun t ht => (h3 ⟨((le_max_left _ _).trans_lt h4).trans ht.1, ht.2⟩).1⟩

/-- **The last point where the clock has a given value.** -/
theorem Clock.last (hr : Lnd z γ x) (h : Clock F z γ r a s₁ τ) {c : ℝ} (hc : c ∈ Ioo a r) :
    ∃ t₀ ∈ Ico c r, ∀ t ∈ Ioo t₀ r, τ t₀ < τ t := by
  obtain ⟨ρ, hρ, h1⟩ := h.big hr (h.mem c hc).1
  set ρ' := max c ρ with hρ'
  have h2 : ρ' ∈ Ioo a r := ⟨hc.1.trans_le (le_max_left _ _), max_lt hc.2 hρ.2⟩
  have hsub : Icc c ρ' ⊆ Ioo a r := fun t ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt h2.2⟩
  have hK : IsCompact {t ∈ Icc c ρ' | τ t ≤ τ c} := by
    have h3 := (h.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := τ c))
    exact isCompact_Icc.of_isClosed_subset h3 inter_subset_left
  obtain ⟨t₀, ⟨h3, h4⟩, h5⟩ := hK.exists_isGreatest ⟨c, ⟨le_rfl, le_max_left _ _⟩, le_rfl⟩
  refine ⟨t₀, ⟨h3.1, (hsub h3).2⟩, fun t ht => h4.trans_lt ?_⟩
  rcases le_or_gt t ρ' with h6 | h6
  · exact not_le.1 fun h7 => absurd (h5 ⟨⟨h3.1.trans ht.1.le, h6⟩, h7⟩) (not_le.2 ht.1)
  · exact h1 t ⟨(le_max_right _ _).trans_lt h6, ht.2⟩

/-- Away from such a point the clock is larger by a fixed amount. -/
theorem Clock.gap (hr : Lnd z γ x) (h : Clock F z γ r a s₁ τ) {t₀ b : ℝ} (h0 : t₀ ∈ Ioo a r) (hm : ∀ t ∈ Ioo t₀ r, τ t₀ < τ t)
    (hb : b ∈ Ioo t₀ r) : ∃ v > τ t₀, ∀ t ∈ Ico b r, v < τ t := by
  have hba : b ∈ Ioo a r := ⟨h0.1.trans hb.1, hb.2⟩
  obtain ⟨ρ, hρ, h1⟩ := h.big hr (h.mem b hba).1
  set ρ' := max b ρ with hρ'
  have h2 : ρ' < r := max_lt hb.2 hρ.2
  obtain ⟨t₁, h3, h4⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left b ρ))
    (h.cont.mono fun t ht => ⟨hba.1.trans_le ht.1, ht.2.trans_lt h2⟩)
  have h5 := hm t₁ ⟨hb.1.trans_le h3.1, h3.2.trans_lt h2⟩
  obtain ⟨v, h6, h7⟩ := exists_between h5
  refine ⟨v, h6, fun t ht => h7.trans_le ?_⟩
  rcases le_or_gt t ρ' with h8 | h8
  · exact h4 ⟨ht.1, h8⟩
  · exact (h4 ⟨le_rfl, le_max_left _ _⟩).trans (h1 t ⟨(le_max_right _ _).trans_lt h8, ht.2⟩).le

end IGBlueprint.Lib.N62_2Fin
