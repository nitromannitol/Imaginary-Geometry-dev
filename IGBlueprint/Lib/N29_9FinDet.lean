import IGBlueprint.Lib.N29_9FinSame
import IGBlueprint.Lib.N29_8Geo
import IGBlueprint.Lib.N29_7FinStd

/-!
# Node 29.9: the crossings of all lenses determine the second ray

`exists_lens_at`: every point of the gap between the first line and its next sheet is in a based and scaled lens.
`det`: if two rays cross every lens of the first ray along the same curve, then they are equal. The second line is off
the walls at a dense set of times, so that its range is the closure of the parts in the lenses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin

variable {p : Seed} {θ φ : ℝ} {e₁ e₂ e₂' : PlaneRay}

/-- **Every point of the gap is in a based and scaled lens.** -/
theorem exists_lens_at (hP : Pair p θ φ e₁ e₂) {z : ℂ} (hz : z ∈ Gap e₁.tipLog (deck 1 ∘ e₁.tipLog)) :
    ∃ l : Lens, l.based p θ e₁.sequence ∧ l.scaled ∧ z ∈ points l.dom := by
  have hpart := hP.part
  rw [← gap_sheets hP.old p θ] at hz
  obtain ⟨-, l, hl, hU⟩ := hpart.2.2.2.2.1 _ ⟨z, hz, rfl⟩
  obtain ⟨n, hn⟩ := exists_based hP.old p θ hpart hl
  obtain ⟨j, hj, hd, hs⟩ := exists_scaled (exists_cellmap hP.old p θ hn.1).1 hn
  refine ⟨j, hj, hs, ?_⟩
  have h1 : points j.dom = points l.dom := by rw [hd]; rfl
  rw [h1, hU]
  exact mem_connectedComponentIn hz

/-- The second line is in the open gap at a dense set of times. -/
theorem dense_gap (hP : Pair p θ φ e₁ e₂) {s t : ℝ} (hst : s < t) :
    ∃ r ∈ Ioo s t, e₂.tipLog r ∈ Gap e₁.tipLog (deck 1 ∘ e₁.tipLog) := by
  have hf := hP.old.line
  have hg := properLine_deck hP.old
  have step : ∀ (i : ℤ), ProperLine (deck i ∘ e₁.tipLog) → ∀ s t : ℝ, s < t → ∃ s' t', s < s' ∧ s' < t' ∧ t' < t ∧
      ∀ r ∈ Icc s' t', e₂.tipLog r ∉ range (deck i ∘ e₁.tipLog) := by
    intro i hi s t hst
    obtain ⟨a, ha, ha'⟩ := exists_between hst
    obtain ⟨b, hb, hb'⟩ := exists_between ha'
    obtain ⟨_, ⟨r, hr, rfl⟩, hn⟩ := not_subset.1 (hP.noarc i hb)
    have ho : IsOpen (e₂.tipLog ⁻¹' (range (deck i ∘ e₁.tipLog))ᶜ ∩ Ioo s t) :=
      ((line_embedding hi).isClosed_range.isOpen_compl.preimage hP.new.line.cont).inter isOpen_Ioo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho r ⟨hn, ha.trans_le hr.1, hr.2.trans_lt hb'⟩
    have hin : ∀ x ∈ Icc (r - ε / 2) (r + ε / 2), x ∈ e₂.tipLog ⁻¹' (range (deck i ∘ e₁.tipLog))ᶜ ∩ Ioo s t := by
      intro x hx
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith [hx.1]; linarith [hx.2]]
    exact ⟨r - ε / 2, r + ε / 2, (hin _ ⟨le_rfl, by linarith⟩).2.1, by linarith, (hin _ ⟨by linarith, le_rfl⟩).2.2,
      fun x hx => (hin x hx).1⟩
  obtain ⟨a, b, ha, hab, hb, h1⟩ := step 0 (by rw [deck_zero_fun]; exact hf) s t hst
  obtain ⟨c, d, hc, hcd, hd, h2⟩ := step 1 hg a b hab
  refine ⟨c, ⟨ha.trans hc, (hcd.trans hd).trans hb⟩, ?_, ?_⟩
  · have h3 := h1 c ⟨hc.le, (hcd.trans hd).le⟩
    rw [deck_zero_fun] at h3
    have h4 := hP.below.1.up hP.new.line c
    have h5 : e₂.tipLog c ∈ upSet e₁.tipLog ∪ downSet e₁.tipLog := by rw [hf.sides'.2.2.2.1]; exact h3
    exact h5.resolve_right h4
  · have h3 := h2 c ⟨le_rfl, hcd.le⟩
    have h4 := hP.below.2.down hP.new.line c
    have h5 : e₂.tipLog c ∈ upSet (deck 1 ∘ e₁.tipLog) ∪ downSet (deck 1 ∘ e₁.tipLog) := by
      rw [hg.sides'.2.2.2.1]; exact h3
    exact h5.resolve_left h4

theorem range_sub (hP : Pair p θ φ e₁ e₂) (hP' : Pair p θ φ e₁ e₂')
    (h : ∀ l : Lens, l.based p θ e₁.sequence → l.scaled → ∃ l' : Lens, l'.based p θ e₁.sequence ∧ l'.dom = l.dom ∧
      l'.transit p φ e₂.sequence = l'.transit p φ e₂'.sequence) : range e₂.tipLog ⊆ range e₂'.tipLog := by
  have hcl := (line_embedding hP'.new.line).isClosed_range
  have hd : Dense {r : ℝ | e₂.tipLog r ∈ range e₂'.tipLog} := by
    refine dense_iff_exists_between.2 fun s t hst => ?_
    obtain ⟨r, hr, hg⟩ := dense_gap hP hst
    refine ⟨r, ?_, hr⟩
    obtain ⟨l, hl, hs, hz⟩ := exists_lens_at hP hg
    obtain ⟨l', hl', hdom, hT⟩ := h l hl hs
    have hL := (exists_cellmap hP.old p θ hl'.1).1
    obtain ⟨w, hw, hwz⟩ := hL.surj (show e₂.tipLog r ∈ points l'.dom by rw [hdom]; exact hz)
    have hrt : r ∈ timesIn l' e₂ := ⟨w, ⟨subset_closure hw, fun h0 => by
      rw [mem_singleton_iff.1 h0] at hw; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)⟩, hwz⟩
    obtain ⟨t₀, t₁, χ, tr⟩ := hP.trip hl'.1
    obtain ⟨t₀', t₁', χ', tr'⟩ := hP'.trip hl'.1
    obtain ⟨u, hu, hur⟩ := tr.ex_time hrt
    have h1 := (Trip.pos_spec hrt).2
    have h2 := (Trip.pos_spec (tr'.time_mem hu)).2
    rw [← hur, tr.pos_eq hu] at h1
    rw [tr'.pos_eq hu] at h2
    refine ⟨N29_5Fin.lt (χ' u), ?_⟩
    rw [← h2, ← hur, ← h1]
    show l'.liftMap (value ((l'.transit p φ e₂'.sequence).run u)) = l'.liftMap (value ((l'.transit p φ e₂.sequence).run u))
    rw [hT]
  rintro _ ⟨r, rfl⟩
  have h2 : closure {r : ℝ | e₂.tipLog r ∈ range e₂'.tipLog} ⊆ {r : ℝ | e₂.tipLog r ∈ range e₂'.tipLog} :=
    (hcl.preimage hP.new.line.cont).closure_subset
  exact h2 (hd r)

/-- **The crossings of all lenses determine the second ray.** -/
theorem det {E E' : PlaneRay} {i j : ℤ} (hn : Nice E) (hn' : Nice E') (hf : Fine E) (hf' : Fine E')
    (hP : Pair p θ φ e₁ (E.addIndex i)) (hP' : Pair p θ φ e₁ (E'.addIndex j))
    (h : ∀ l : Lens, l.based p θ e₁.sequence → l.scaled → ∃ l' : Lens, l'.based p θ e₁.sequence ∧ l'.dom = l.dom ∧
      l'.transit p φ (E.addIndex i).sequence = l'.transit p φ (E'.addIndex j).sequence) :
    E.addIndex i = E'.addIndex j := by
  obtain ⟨rfl, rfl⟩ := ray_eq hn hn' hf hf' (Subset.antisymm (range_sub hP hP' h) (range_sub hP' hP fun l hl hs => by
    obtain ⟨l', h1, h2, h3⟩ := h l hl hs; exact ⟨l', h1, h2, h3.symm⟩))
  rfl

theorem deck_comp (i j : ℤ) (f : ℝ → ℂ) : deck i ∘ (deck j ∘ f) = deck (j + i) ∘ f :=
  funext fun t => N29_1.deck_deck j i (f t)

theorem below_shift {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) :
    Below (deck n ∘ f) (deck n ∘ g) := by
  have e : ∀ z, deck n (deck (-n) z) = z := fun z => by simp only [deck]; push_cast; ring
  constructor
  · intro z hz
    have h1 := (side_deck hf 0 n (deck (-n) z)).2
    have h2 := (side_deck hg 0 n (deck (-n) z)).2
    rw [e, zero_add, deck_zero_fun] at h1 h2
    exact h2.2 (h.1 (h1.1 hz))
  · intro z hz
    have h1 := (side_deck hf 0 n (deck (-n) z)).1
    have h2 := (side_deck hg 0 n (deck (-n) z)).1
    rw [e, zero_add, deck_zero_fun] at h1 h2
    exact h1.2 (h.2 (h2.1 hz))

/-- **The number of turns of the second ray is fixed by the first ray**, as the second line is between the first line and
its next sheet. -/
theorem turn_unique {E : PlaneRay} {i j : ℤ} (hf : Fine E) (hP : Pair p θ φ e₁ (E.addIndex i))
    (hP' : Pair p θ φ e₁ (E.addIndex j)) : i = j := by
  have key : ∀ {i j : ℤ}, Pair p θ φ e₁ (E.addIndex i) → Pair p θ φ e₁ (E.addIndex j) → ¬ i < j := by
    intro i j hP hP' hij
    have hl := hf.line
    have ha := hP.old.line
    have ht : ∀ m : ℤ, (E.addIndex m).tipLog = deck m ∘ E.tipLog := fun m => funext (N29_1.tipLog_addIndex m)
    have b1 := hP.below
    have b2 := hP'.below
    rw [ht] at b1 b2
    have hi := N29_2.properLine_deck hl i
    have hi1 := N29_2.properLine_deck hl (i + 1)
    have hD := below_shift ha hi b1.1 1
    rw [deck_comp] at hD
    have hb : Below E.tipLog (deck 1 ∘ E.tipLog) := by
      have h1 := below_shift hi hi1 (b1.2.trans hD) (-i)
      rwa [deck_comp, deck_comp, add_neg_cancel, deck_zero_fun, show i + 1 + -i = 1 by ring] at h1
    have h2 := below_shift hi1 (properLine_deck hP.old) ((below_deck hl hb (show i + 1 ≤ j by omega)).trans b2.2) (-1)
    rw [deck_comp, deck_comp, show i + 1 + -1 = i by ring, show (1 : ℤ) + -1 = 0 by ring, deck_zero_fun] at h2
    refine hP.noarc 0 zero_lt_one ?_
    rintro _ ⟨t, -, rfl⟩
    rw [deck_zero_fun, ht]
    exact mem_range_of_notMem ha (h2.down hi t) (b1.1.up hi t)
  exact le_antisymm (not_lt.1 (key hP' hP)) (not_lt.1 (key hP hP'))

end IGBlueprint.Lib.N29_9Fin
