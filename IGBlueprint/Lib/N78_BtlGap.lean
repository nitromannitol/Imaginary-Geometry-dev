import IGBlueprint.Lib.N29_5FinDisk
import IGBlueprint.Lib.N78_TrlFinLft
import IGBlueprint.Lib.N78_SexDblLft

/-!
# Node 78.1, `TailReads`: the gap of two consecutive ordered lifts

`Pair f g`: `f ≤ g ≤ deck 1 ∘ f`. `gap_off`: the exponential of a point of the gap is on neither path. `exists_gap`: every point whose
exponential is on neither path has a translate in one of the two gaps. `trace_iff`: the finite points of a path, read from its lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint N29_1 N29_2 N29_5Fin

variable {f g : ℝ → ℂ}

structure Pair (f g : ℝ → ℂ) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  lo : Below f g
  hi : Below g (deck 1 ∘ f)

theorem Pair.next (h : Pair f g) : Pair g (deck 1 ∘ f) :=
  ⟨h.lg, properLine_deck h.lf 1, h.hi, SeedM.below_trans h.lf h.lg h.lo 1⟩

theorem mem_range_deck {k : ℝ → ℂ} {z : ℂ} (h : Complex.exp z ∈ Complex.exp '' range k) : ∃ (n : ℤ) (t : ℝ), z = (deck n ∘ k) t := by
  obtain ⟨_, ⟨t, rfl⟩, he⟩ := h
  obtain ⟨n, hn⟩ := N78_SexDbl.exp_eq_deck he.symm
  exact ⟨n, t, hn⟩

theorem Pair.gap_off (h : Pair f g) {z : ℂ} (hz : z ∈ Gap f g) :
    Complex.exp z ∉ Complex.exp '' range f ∧ Complex.exp z ∉ Complex.exp '' range g := by
  have hb := h.lo.trans h.hi
  have hb' := h.hi.trans h.next.hi
  constructor
  · intro hc
    obtain ⟨n, t, rfl⟩ := mem_range_deck hc
    rcases le_or_gt n 0 with hn | hn
    · have h1 := below_deck h.lf hb hn
      rw [deck_zero_comp] at h1
      exact h1.down (properLine_deck h.lf n) t hz.1
    · exact (h.hi.trans (below_deck h.lf hb (show (1 : ℤ) ≤ n by omega))).up (properLine_deck h.lf n) t hz.2
  · intro hc
    obtain ⟨n, t, rfl⟩ := mem_range_deck hc
    rcases le_or_gt 0 n with hn | hn
    · have h1 := below_deck h.lg hb' hn
      rw [deck_zero_comp] at h1
      exact h1.up (properLine_deck h.lg n) t hz.2
    · have h1 := SeedM.below_trans h.lg (properLine_deck h.lf 1) h.hi n
      rw [SeedM.deck_comp] at h1
      have h2 := h1.trans (below_deck h.lf hb (show n + 1 ≤ 0 by omega))
      rw [deck_zero_comp] at h2
      exact h2.down (properLine_deck h.lg n) t hz.1

theorem pair_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Pair a.pos b.pos :=
  have h1 := SeedM.core_of_ordered h
  ⟨h1.lf, h1.lg, h1.lo, h1.hi⟩

theorem exists_gap {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) {u : ℂ} (ha : Complex.exp u ∉ Complex.exp '' range a.pos)
    (hb : Complex.exp u ∉ Complex.exp '' range b.pos) : ∃ n : ℤ, deck n u ∈ Gap a.pos b.pos ∨ deck n u ∈ Gap b.pos (deck 1 ∘ a.pos) := by
  have hP := pair_of_ordered h
  obtain ⟨-, -, -, -, -, -, -, hbij, -⟩ := h.2.2 0
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  obtain ⟨w, hw, he⟩ := hbij.surjOn (show Complex.exp u ∈ (a.translate 0).slitRegion by
    show Complex.exp u ∉ insert 0 (Complex.exp '' range (a.translate 0).pos)
    rw [ea]
    exact fun h1 => h1.elim (Complex.exp_ne_zero u) ha)
  obtain ⟨n, rfl⟩ := N78_SexDbl.exp_eq_deck he
  have h1 : deck n u ∈ upSet a.pos := by have := hw.1; rwa [← ea]
  have h2 : deck n u ∈ downSet (deck 1 ∘ a.pos) := hw.2
  refine ⟨n, ?_⟩
  by_cases hu : deck n u ∈ upSet b.pos
  · exact Or.inr ⟨hu, h2⟩
  · by_cases hd : deck n u ∈ downSet b.pos
    · exact Or.inl ⟨h1, hd⟩
    · refine absurd ?_ hb
      rw [← N29_5Fin.exp_deck n u]
      exact mem_image_of_mem _ (mem_range_of_notMem hP.lg hu hd)

theorem line_proper {c : Passage} (h : c.line) : N34_3.ProperLine c := ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem trace_iff {c : Passage} {A : Curve} (h : c.lifts A) {z : ℂ} (hz : z ≠ 0) : pt z ∈ A.trace ↔ z ∈ Complex.exp '' range c.pos := by
  obtain ⟨τ, -, h2⟩ := N78_SexDbl.clock_lift (line_proper h.1) h.2
  have h3 : pt z ∈ A.trace ↔ (A.times (pt z)).Nonempty := ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he⟩⟩
  rw [h3, h2 z hz, image_nonempty]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨_, mem_range_self s, hs⟩
  · rintro ⟨_, ⟨s, rfl⟩, hs⟩; exact ⟨s, hs⟩

/-- The clock from the lift to the path. -/
theorem lift_time {c : Passage} {A : Curve} (h : c.lifts A) : ∃ κ : ℝ → ℝ, MonotoneOn κ (Ioo 0 1) ∧ ContinuousOn κ (Ioo 0 1) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, κ u ∈ Icc (0 : ℝ) 1 ∧ A.run (κ u) = pt (Complex.exp (c.pos (lt u))) := by
  obtain ⟨g, hg, hgv⟩ := N77_5Tips.lift_raw (line_proper h.1) h.2
  set F : ℝ → Sph := fun u => expPacked (N34_3.lineFun c u) with hF
  have hAF : Curve.ofFun F = A := by rw [hg]; exact N1_2.ofFun_eq_ofRaw (q := g) hgv
  have hFc : ContinuousOn F (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0:ℝ) 1).domRestrict F = g := funext fun u => (hgv u).symm
    rw [this]; exact g.continuous
  obtain ⟨φ, h1, h2, h3, -, -, -, h7⟩ := N11_1FinFin.clock_exists (F := F) hFc
  refine ⟨φ, h1.mono Ioo_subset_Icc_self, h2.mono Ioo_subset_Icc_self, fun u hu => ⟨h3 (Ioo_subset_Icc_self hu), ?_⟩⟩
  rw [← hAF, h7 u (Ioo_subset_Icc_self hu)]
  show expPacked (N34_3.lineFun c u) = _
  rw [N34_3.lineFun_mid c hu, N34_3.expPacked_packed_gap]; rfl

end IGBlueprint.Lib.N78_Btl
