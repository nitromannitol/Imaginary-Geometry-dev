import IGBlueprint.Lib.N37_4FinBnkTwB

/-!
# Node 37.4, `LensFit`: the logarithm of the chart is in the gap of the two lines

`free_near`: near the last contact there is no other contact on the bank. `Bnk F k J u₀ b`: the map `F` of the half-plane tends at the points of
`J` to points of the line `k`, which come arbitrarily near to the place `u₀` and do not have a last one. `gap_of_banks`: if the exponential of `F`
is off the first line, and `F` has such boundary values on both sides, then `F` maps into the gap of the two lines (without a turn).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {f g k : ℝ → ℂ}

/-- **Near the last contact there is no contact on the bank.** -/
theorem free_near (hf : ProperLine f) (hg : ProperLine g) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (h0 : s₀ ∈ Ico 0 c) (h1 : t₀ ∈ Ico 0 c)
    (hit : lineArc f s₀ = lineArc g t₀)
    (hmax : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ c → t ≤ c → lineArc f s = lineArc g t → s ≤ s₀) :
    ∃ s' ∈ Ioo s₀ 1, ∀ s ∈ Ioo s₀ s', ∀ t ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g t := by
  have hI : Icc c 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hc.1.le
  have hK : IsCompact (lineArc g '' Icc c 1) := isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hg).mono hI)
  have hs0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0.1, (h0.2.trans hc.2).le⟩
  have hn : lineArc f s₀ ∈ (lineArc g '' Icc c 1)ᶜ := by
    rintro ⟨t, ht, he⟩
    have := lineArc_injOn hg (hI ht) ⟨h1.1, (h1.2.trans hc.2).le⟩ (he.trans hit)
    linarith [ht.1, h1.2]
  have h2 : ∀ᶠ s in 𝓝[Icc 0 1] s₀, lineArc f s ∈ (lineArc g '' Icc c 1)ᶜ :=
    (lineArc_continuousOn hf s₀ hs0).eventually (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  refine ⟨min c (s₀ + δ), ⟨lt_min h0.2 (by linarith), (min_le_left _ _).trans_lt hc.2⟩, fun s hs t ht he => ?_⟩
  have a1 : s < c := hs.2.trans_le (min_le_left _ _)
  have a2 : s < s₀ + δ := hs.2.trans_le (min_le_right _ _)
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans_lt hs.1, a1.trans hc.2⟩
  rcases le_or_gt c t with h4 | h4
  · refine h3 (y := s) ?_ (Ioo_subset_Icc_self hsI) ⟨t, ⟨h4, ht.2⟩, he.symm⟩
    rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (he ▸ lineArc_mem hsI)
    exact absurd (hmax s hsI t ht' a1.le h4.le he) (not_le.2 hs.1)

/-- **The boundary values of a map on one bank.** -/
structure Bnk (F : ℂ → ℂ) (k : ℝ → ℂ) (J : Set ℝ) (u₀ : ℝ) (b : ℝ → ℝ) : Prop where
  mem : ∀ x ∈ J, b x ∈ Ioo u₀ 1
  lim : ∀ x ∈ J, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (k (lt (b x))))
  low : ∀ u > u₀, ∃ x ∈ J, b x < u
  top : ∀ x ∈ J, ∃ y ∈ J, b x < b y

theorem off_down (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (upSet f)) : z ∉ downSet f := fun h1 =>
  disjoint_left.1 (hf.sides'.2.2.1.closure_left hf.sides'.2.1) h h1

theorem off_up (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (downSet f)) : z ∉ upSet f := fun h1 =>
  disjoint_left.1 (hf.sides'.2.2.1.symm.closure_left hf.sides'.1) h h1

theorem deck_add (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by unfold deck; push_cast; ring

theorem deck_cont (n : ℤ) : Continuous (deck n) := by unfold deck; fun_prop

/-- **No turn.** The exponential of `F` is off the first line; the boundary values of `F` on the right are on `f`, those on the left on `deck 1 ∘ f`,
and near the last contact there are no contacts. Then `F` maps into the gap. -/
theorem gap_of_banks (h : Ln e) {F : ℂ → ℂ} (hF : ContinuousOn F H) (hs : ∀ z ∈ H, cexp (F z) ∈ Slit e.tipLog)
    {J J' : Set ℝ} {b b' : ℝ → ℝ} (h0 : 0 ≤ s₀) (h0' : 0 ≤ t₀) (B : Bnk F e.tipLog J s₀ b) (B' : Bnk F (deck 1 ∘ e.tipLog) J' t₀ b')
    (hr : ∃ s' ∈ Ioo s₀ 1, ∀ s ∈ Ioo s₀ s', ∀ t ∈ Icc (0 : ℝ) 1, lineArc e.tipLog s ≠ lineArc (deck 1 ∘ e.tipLog) t)
    (hl : ∃ t' ∈ Ioo t₀ 1, ∀ t ∈ Ioo t₀ t', ∀ s ∈ Icc (0 : ℝ) 1, lineArc (deck 1 ∘ e.tipLog) t ≠ lineArc e.tipLog s) :
    ∀ z ∈ H, F z ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  have hf := h.fine.line
  have hg := h.line'
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨w, hw, he⟩ := (bijOn_gap hf h.below).surjOn (hs _ hI)
  obtain ⟨n, rfl⟩ := exp_eq_deck he
  have hP : IsPreconnected ((fun z => deck n (F z)) '' H) :=
    (N27_1Fin.convex_H.isPreconnected).image _ ((deck_cont n).comp_continuousOn hF)
  have hoff : ∀ (m : ℤ), ∀ z ∈ H, F z ∉ range (deck m ∘ e.tipLog) := by
    rintro m z hz ⟨t, ht⟩
    have h1 := hs z hz
    rw [← ht, Function.comp_apply, N29_5Fin.exp_deck, ← N29_7Fin.slit_eq h.fine, h.fine.exp] at h1
    exact h1 (Or.inr ⟨t, rfl⟩)
  have hoff' : ∀ (m : ℤ), ∀ z ∈ H, deck n (F z) ∉ range (deck m ∘ e.tipLog) := by
    rintro m z hz ⟨t, ht⟩
    refine hoff (m - n) z hz ⟨t, deck_cancel (n := n) ?_⟩
    rw [Function.comp_apply, deck_add, add_sub_cancel]; exact ht
  have hgap : ∀ z ∈ H, deck n (F z) ∈ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    intro z hz
    constructor
    · refine hP.subset_left_of_subset_union hf.sides'.1 hf.sides'.2.1 hf.sides'.2.2.1 ?_ ⟨_, mem_image_of_mem _ hI, hw.1⟩ (mem_image_of_mem _ hz)
      rw [hf.sides'.2.2.2.1]
      rintro _ ⟨y, hy, rfl⟩ h2
      exact hoff' 0 y hy (by rw [deck_zero_comp]; exact h2)
    · refine hP.subset_right_of_subset_union hg.sides'.1 hg.sides'.2.1 hg.sides'.2.2.1 ?_ ⟨_, mem_image_of_mem _ hI, hw.2⟩ (mem_image_of_mem _ hz)
      rw [hg.sides'.2.2.2.1]
      rintro _ ⟨y, hy, rfl⟩ h2
      exact hoff' 1 y hy h2
  have hcl : ∀ {x : ℝ} {y : ℂ}, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 y) →
      deck n y ∈ closure (upSet e.tipLog) ∧ deck n y ∈ closure (downSet (deck 1 ∘ e.tipLog)) := by
    intro x y hy
    have := Lfa.neBot_real x
    have h1 := ((deck_cont n).tendsto y).comp hy
    exact ⟨mem_closure_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with z hz using (hgap z hz).1),
      mem_closure_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with z hz using (hgap z hz).2)⟩
  have hbel : ∀ {m m' : ℤ}, m ≤ m' → Below (deck m ∘ e.tipLog) (deck m' ∘ e.tipLog) := fun hm => below_deck hf h.below hm
  have hbel0' : ∀ {m : ℤ}, m ≤ 0 → Below (deck m ∘ e.tipLog) e.tipLog := fun hm => by have := hbel hm; rwa [deck_zero_comp] at this
  have harc : ∀ {v v' : ℝ} {a : ℝ → ℂ} {a' : ℝ → ℂ}, v ∈ Ioo (0 : ℝ) 1 → a (lt v) = a' v' → ∃ t ∈ Icc (0 : ℝ) 1, lineArc a v = lineArc a' t := by
    intro v v' a a' hv h1
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt v'
    exact ⟨t, Ioo_subset_Icc_self ht, by rw [lineArc_mid hv, lineArc_mid ht, h1]⟩
  have hn : n = 0 := by
    rcases lt_trichotomy n 0 with h1 | h1 | h1
    · exfalso
      obtain ⟨s', hs', h2⟩ := hr
      obtain ⟨x, hx, h3⟩ := B.low s' hs'.1
      have h4 := off_down hf (hcl (B.lim x hx)).1
      have h5 : deck n (e.tipLog (lt (b x))) ∉ upSet e.tipLog := fun h6 =>
        (range_notMem_sides (h.lineN n) (lt (b x))).1 ((hbel0' h1.le).2 h6)
      have h6 := mem_range_of_notMem hf h5 h4
      obtain ⟨u, hu⟩ := mem_mid (h.lineN n) (h.lineN (n + 1)) hf (hbel (by omega)) (hbel0' (by omega)) ⟨lt (b x), rfl⟩ h6
      have h7 : e.tipLog (lt (b x)) = (deck 1 ∘ e.tipLog) u := deck_cancel (n := n) (by
        rw [Function.comp_apply, deck_add]; exact hu.symm)
      have h8 := B.mem x hx
      obtain ⟨t, ht, h9⟩ := harc ⟨h0.trans_lt h8.1, h8.2⟩ h7
      exact h2 _ ⟨h8.1, h3⟩ t ht h9
    · exact h1
    · exfalso
      obtain ⟨t', ht', h2⟩ := hl
      obtain ⟨x, hx, h3⟩ := B'.low t' ht'.1
      have h4 := off_up hg (hcl (B'.lim x hx)).2
      have e1 : deck n ((deck 1 ∘ e.tipLog) (lt (b' x))) = (deck (n + 1) ∘ e.tipLog) (lt (b' x)) := by
        rw [Function.comp_apply, deck_add]; rfl
      rw [e1] at h4
      have h5 : (deck (n + 1) ∘ e.tipLog) (lt (b' x)) ∉ downSet (deck 1 ∘ e.tipLog) := fun h6 =>
        (range_notMem_sides (h.lineN (n + 1)) (lt (b' x))).2 ((hbel (by omega)).1 h6)
      have h6 := mem_range_of_notMem hg h4 h5
      obtain ⟨u, hu⟩ := mem_mid hg (h.lineN n) (h.lineN (n + 1)) (hbel (by omega)) (hbel (by omega)) h6 ⟨lt (b' x), rfl⟩
      have h7 : (deck 1 ∘ e.tipLog) (lt (b' x)) = e.tipLog u := deck_cancel (n := n) (by
        rw [e1]; exact hu.symm)
      have h8 := B'.mem x hx
      obtain ⟨t, ht, h9⟩ := harc ⟨h0'.trans_lt h8.1, h8.2⟩ h7
      exact h2 _ ⟨h8.1, h3⟩ t ht h9
  subst hn
  have e0 : ∀ z, deck 0 z = z := fun z => by simp [deck]
  exact fun z hz => by have := hgap z hz; rwa [e0] at this

end IGBlueprint.Lib.N37_4Fin
