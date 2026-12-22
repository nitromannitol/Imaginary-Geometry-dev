import IGBlueprint.Lib.N29_8GeoRun
import IGBlueprint.Lib.N29_5FinProb

/-!
# Node 29.8, part A: the lens of the first ray and the line of the second ray

`Pair.trip`: the second line has one stretch in each lens of the first line. `Pair.sep`: no other sheet of
the second line meets the lens. `Pair.dense`: the stretch does not run along the walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Fin

theorem fine_line {e : PlaneRay} (hf : Fine e) (p : Seed) (θ : ℝ) (i : ℤ) : IsLine (sheets p θ e.sequence i) := by
  obtain ⟨h1, h2, -⟩ := sheet_line hf p θ i
  have h3 := N29_2.properLine_deck hf.line i
  rw [← h2] at h3
  exact ⟨h1, h3.cont, h3.inj, h3.lo, h3.hi⟩

variable {p : Seed} {θ φ : ℝ} {e₁ e₂ : PlaneRay} {l : Lens}

namespace Pair
variable (hP : Pair p θ φ e₁ e₂)
include hP

/-- The second line is between the first line and its next sheet. -/
theorem below : Below e₁.tipLog e₂.tipLog ∧ Below e₂.tipLog (deck 1 ∘ e₁.tipLog) := by
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  have b2 := sheet_zero hP.new p φ
  have h1 := below_of_up (a2 ▸ hP.old.line) (b2 ▸ hP.new.line) fun z hz => (hP.btw hz).1
  have h2 := below_of_down (b2 ▸ hP.new.line) (c2 ▸ N29_2.properLine_deck hP.old.line 1) fun z hz => (hP.btw hz).2
  rw [a2, b2] at h1
  rw [b2, c2] at h2
  exact ⟨h1, h2⟩

theorem noarc (i : ℤ) {s t : ℝ} (hst : s < t) : ¬ e₂.tipLog '' Icc s t ⊆ range (deck i ∘ e₁.tipLog) := by
  have h := (lines_of (fine_line hP.old p θ) (fine_line hP.new p φ) hP.share i 0 hst).2
  rwa [sheet_zero hP.new p φ, (sheet_line hP.old p θ i).2.1] at h

theorem part : logPartition (sheets p θ e₁.sequence 0) (sheets p φ e₂.sequence 0) (sheets p θ e₁.sequence 1) := by
  refine logPartition_of_lines (p := p) (θ := ![θ, φ]) (γ := ![e₁.sequence, e₂.sequence])
    ⟨fine_line hP.old p θ, fine_line hP.new p φ, fun i j s t hst => ?_⟩ hP.btw
  exact (lines_of (fine_line hP.old p θ) (fine_line hP.new p φ) hP.share i j hst).1

/-- **The stretch of the second line in a lens.** -/
theorem trip (hl : l.incident (sheets p θ e₁.sequence 0) (sheets p θ e₁.sequence 1)) : ∃ t₀ t₁ χ,
    Trip e₂ l (sheets p φ e₂.sequence 0) t₀ t₁ χ
      (value ∘ (l.traversal (sheets p φ e₂.sequence 0).packedLine).run) := by
  have hpart := hP.part
  obtain ⟨hL, -⟩ := exists_cellmap hP.old p θ hl
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  have b2 := sheet_zero hP.new p φ
  have hac : Below (sheets p θ e₁.sequence 0).pos (sheets p θ e₁.sequence 1).pos := by
    rw [a2, c2]; exact hP.below.1.trans hP.below.2
  have ha : ProperLine (sheets p θ e₁.sequence 0).pos := a2 ▸ hP.old.line
  have hb : ProperLine (sheets p φ e₂.sequence 0).pos := b2 ▸ hP.new.line
  have hca : (sheets p θ e₁.sequence 1).pos = deck 1 ∘ (sheets p θ e₁.sequence 0).pos := by rw [a2, c2]
  obtain ⟨s₀, s₁, t₀', t₁', hcell, hen, hex, hroom⟩ := cell_of_incident ha hca hac hl
  obtain ⟨t₀, ht₀, t₁, ht₁, ht, -, -, hen', hex', hback⟩ := middle_times hb hpart hl hen hex (entry_ne_exit hl.1)
  have hcr := (hpart.2.2.2.2.2.1 l hl).2.1
  have hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc (sheets p φ e₂.sequence 0).pos t) ∈ closure l.room := by
    intro t ht'
    have h1 : pt (lineArc (sheets p φ e₂.sequence 0).pos t) ∈
        ((sheets p φ e₂.sequence 0).packedLine.between l.entry l.exit).trace := by
      rw [hen', hex', (between_eq hb ht₀ ht₁ ht).1]; exact ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [hcr] at h1; exact h1.2
  obtain ⟨χ, hχ⟩ := exists_trav hl.1 hb ht₀ ht₁ ht hen' hex' hin
  exact ⟨t₀, t₁, χ, hb, b2, hL, hl.1, ht₀.1, ht₁.2, hen', hex', hback, hχ⟩

/-- **No other sheet of the second line meets the lens.** -/
theorem sep (hl : l.incident (sheets p θ e₁.sequence 0) (sheets p θ e₁.sequence 1)) {z : ℂ} (hz : z ∈ H) (c : ℝ)
    {k : ℤ} (hk : k ≠ 0) : l.liftMap z ≠ e₂.tipLog c + 2 * π * k * I := by
  intro he
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  have hf := hP.old.line
  have hw : l.liftMap z ∈ upSet e₁.tipLog ∧ l.liftMap z ∈ downSet (deck 1 ∘ e₁.tipLog) := by
    obtain ⟨x, hx, hU⟩ := hl.2.1
    have h1 := (lift_open hl.1 hz).1
    rw [hU] at h1
    have h2 := connectedComponentIn_subset _ _ h1
    rw [← c2, ← a2]; exact h2
  have he : l.liftMap z = deck k (e₂.tipLog c) := by rw [he]; simp only [deck, fullTurn]; push_cast; ring
  rw [he] at hw
  have hd : Below e₁.tipLog (deck 1 ∘ e₁.tipLog) := hP.below.1.trans hP.below.2
  rcases lt_or_gt_of_ne hk with h | h
  · have h1 : e₂.tipLog c ∉ upSet (deck 1 ∘ e₁.tipLog) := hP.below.2.down hP.new.line c
    have h2 := (below_deck hf hd (show 1 + k ≤ 0 by omega)).2
    rw [deck_zero_fun] at h2
    exact h1 ((side_deck hf 1 k _).1.1 (h2 hw.1))
  · have h1 : e₂.tipLog c ∉ downSet e₁.tipLog := hP.below.1.up hP.new.line c
    have h2 := (below_deck hf hd (show (1 : ℤ) ≤ 0 + k by omega)).1
    have h3 := (side_deck hf 0 k _).2.1 (h2 hw.2)
    rw [deck_zero_fun] at h3
    exact h1 h3

/-- **The stretch does not run along the walls.** -/
theorem dense (hl : l.incident (sheets p θ e₁.sequence 0) (sheets p θ e₁.sequence 1)) {t₀ t₁ : ℝ} {χ : ℝ → ℝ}
    {ρ : ℝ → ℂ} {b : Passage} (h : Trip e₂ l b t₀ t₁ χ ρ) (s t : ℝ) (hst : s < t) (hsub : Icc s t ⊆ timesIn l e₂) :
    ∃ r ∈ Ioo s t, posIn l e₂ r ∈ H := by
  by_contra hcon
  push Not at hcon
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  obtain ⟨-, τ, σ, hW⟩ := exists_walls (a2 ▸ hP.old.line) (c2 ▸ N29_2.properLine_deck hP.old.line 1) hl.1 hl.2.2
  rw [a2, c2] at hW
  obtain ⟨s', hs, hs'⟩ := exists_between hst
  obtain ⟨t', ht, ht'⟩ := exists_between hs'
  have hIo : ∀ r ∈ Icc s' t', r ∈ Ioo s t := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht'⟩
  have hI : Icc s' t' ⊆ timesIn l e₂ := fun r hr => hsub (Ioo_subset_Icc_self (hIo r hr))
  have hre : ∀ r ∈ Icc s' t', ∃ x : ℝ, posIn l e₂ r = x ∧ (0 < x ∨ x < 0) := fun r hr =>
    (real_cases (Trip.pos_spec (hI hr)).1).resolve_left (hcon r (hIo r hr))
  have hc : ContinuousOn (fun r => (posIn l e₂ r).re) (Icc s' t') :=
    Complex.continuous_re.comp_continuousOn (h.pos_cont.mono hI)
  have hpre := isPreconnected_Icc.image _ hc
  have hsides : (fun r => (posIn l e₂ r).re) '' Icc s' t' ⊆ Ioi 0 ∪ Iio 0 := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, h1⟩ := hre r hr
    show (posIn l e₂ r).re ∈ _
    rw [hx, Complex.ofReal_re]; exact h1
  have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show (0 : ℝ) < x from h1) h2
  have hr₀ : s' ∈ Icc s' t' := ⟨le_rfl, ht.le⟩
  rcases hsides (mem_image_of_mem _ hr₀) with h0 | h0
  · have h1 := hpre.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hdis hsides ⟨_, mem_image_of_mem _ hr₀, h0⟩
    refine hP.noarc 0 ht ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, -⟩ := hre r hr
    have h2 : (0 : ℝ) < x := by
      have := h1 (mem_image_of_mem _ hr)
      simp only [hx, Complex.ofReal_re] at this; exact this
    refine ⟨τ x, ?_⟩
    rw [deck_zero_fun, ← hW.right x h2, ← hx, (Trip.pos_spec (hI hr)).2]
  · have h1 := hpre.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hdis hsides ⟨_, mem_image_of_mem _ hr₀, h0⟩
    refine hP.noarc 1 ht ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx, -⟩ := hre r hr
    have h2 : x < (0 : ℝ) := by
      have := h1 (mem_image_of_mem _ hr)
      simp only [hx, Complex.ofReal_re] at this; exact this
    exact ⟨σ x, by rw [← hW.left x h2, ← hx, (Trip.pos_spec (hI hr)).2]⟩

end Pair

end IGBlueprint.Lib.N29_8Geo
