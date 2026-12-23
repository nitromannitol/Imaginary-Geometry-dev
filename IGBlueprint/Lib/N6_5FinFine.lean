import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N5_3FinPair

/-!
# Node 6.5: typical chords

`Fine w x`: the chord `x` misses the marks of `w` and the nonzero rationals. Chordal laws and their
reversals give typical chords (`ae_fine`, `ae_fine_rev`). A typical chord is a holder
(`Fine.holder`) and enters the half-plane at once (`Fine.up`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

local notation "I" => unitInterval

structure Fine (w : Word) (x : Curve) : Prop where
  good : Good x
  rat : ∀ q : ℚ, q ≠ 0 → realPt q ∉ x.trace
  marks : ∀ s : Side, ∀ m ∈ w.sites s, m ≠ 0 → realPt m ∉ x.trace

theorem sites_countable (w : Word) (s : Side) : (w.sites s).Countable := by
  have : w.sites s ⊆ Prod.fst '' {m | m ∈ w.atSide s} := by
    rintro x ⟨b, hb⟩
    exact ⟨(x, b), hb, rfl⟩
  exact ((List.finite_toSet _).image _).countable.mono this

theorem ae_fine {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (w : Word) :
    ∀ᵐ x ∂chordal k v, Fine w x := by
  have h1 : ∀ᵐ x ∂chordal k v, ∀ q : ℚ, q ≠ 0 → realPt q ∉ x.trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q = 0
    · exact Eventually.of_forall fun x h => absurd hq h
    · exact (N14_2.ordinary_polar hk hv (by exact_mod_cast hq)).mono fun x hx _ => hx
  have h2 : ∀ᵐ x ∂chordal k v, ∀ s : Side, ∀ m ∈ w.sites s, m ≠ 0 → realPt m ∉ x.trace := by
    have : ∀ s : Side, ∀ᵐ x ∂chordal k v, ∀ m ∈ w.sites s, m ≠ 0 → realPt m ∉ x.trace := by
      intro s
      refine (ae_ball_iff (sites_countable w s)).2 fun m _ => ?_
      by_cases hm : m = 0
      · exact Eventually.of_forall fun x h => absurd hm h
      · exact (N14_2.ordinary_polar hk hv hm).mono fun x hx _ => hx
    filter_upwards [this .left, this .right] with x h3 h4 s
    cases s
    · exact h3
    · exact h4
  filter_upwards [legal_good hk hv, h1, h2] with x a b c using ⟨a, b, c⟩

theorem good_changeEnds {c : Curve} (hc : Good c) : Good (changeEnds c) := by
  refine ⟨N6_6Pocket.simple_changeEnds hc.1, ?_, ?_, ?_⟩
  · rw [N17_2Ends.start_changeEnds, hc.2.2.1, N17_2Ends.exchange_pole]
  · rw [N17_2Ends.finish_changeEnds, hc.2.1, N17_2Ends.exchange_pt_zero]
  · exact N17_2Ends.trace_changeEnds_subset hc.2.2.2

theorem mem_changeEnds {c : Curve} {x : ℝ} (hx : x ≠ 0) :
    realPt x ∈ (changeEnds c).trace ↔ realPt (-x⁻¹) ∈ c.trace := by
  have e : exchange (realPt x) = realPt (-x⁻¹) := by
    show exchange (pt (x : ℂ)) = pt _
    rw [N6_3.exchange_pt (by exact_mod_cast hx)]
    push_cast; rfl
  rw [N6_6Pocket.trace_changeEnds, ← e]
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← he, N3_2.exchange_exchange]; exact hz
  · intro h
    exact ⟨_, h, N3_2.exchange_exchange _⟩

/-- The word with the exchanged marks, used only for its marks. -/
def flipMarks (w : Word) : Word := ⟨w.right.map fun m => (-(m.1)⁻¹, m.2),
  w.left.map fun m => (-(m.1)⁻¹, m.2)⟩

theorem Fine.changeEnds {w : Word} {c : Curve} (h : Fine (flipMarks w) c) :
    Fine w (changeEnds c) := by
  refine ⟨good_changeEnds h.good, fun q hq => ?_, fun s m hm hm0 => ?_⟩
  · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [mem_changeEnds hq']
    have := h.rat (-q⁻¹) (neg_ne_zero.2 (inv_ne_zero hq))
    push_cast at this
    exact this
  · rw [mem_changeEnds hm0]
    obtain ⟨b, hb⟩ := hm
    refine h.marks s.opp (-m⁻¹) ⟨b, ?_⟩ (neg_ne_zero.2 (inv_ne_zero hm0))
    cases s
    · exact List.mem_map.2 ⟨(m, b), hb, rfl⟩
    · exact List.mem_map.2 ⟨(m, b), hb, rfl⟩

theorem ae_fine_rev {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (w : Word) :
    ∀ᵐ x ∂reverseLaw (chordal k v), Fine w x :=
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  AeFactor.ae_map_of_ae N17_2Rev.measurable_changeEnds
    ((ae_fine hk hv (flipMarks w)).mono fun _ h => h.changeEnds)

theorem Fine.thin {w : Word} {x : Curve} (h : Fine w x) (σ : Side) : Thin σ ∅ x := by
  intro q hq _
  have hq0 : q ≠ 0 := fun h => by rw [h] at hq; simp at hq
  cases σ
  · have := h.rat (-q) (neg_ne_zero.2 hq0)
    push_cast at this
    simpa [Side.sign] using this
  · have := h.rat q hq0
    simpa [Side.sign] using this

theorem Fine.holder {w : Word} {x : Curve} (h : Fine w x) (σ : Side) : Holder x σ w := by
  refine ⟨h.good.1, h.good.2, ?_, ?_⟩
  · show interior (x.realTrace ∩ σ.ray) = ∅
    by_contra hne
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨q, hq⟩ := Rat.isDenseEmbedding_coe_real.dense.exists_mem_open isOpen_interior ⟨u, hu⟩
    have h1 := interior_subset hq
    have h0 : q ≠ 0 := fun h0 => by
      have : 0 < σ.sign * (q : ℝ) := h1.2
      rw [h0] at this; simp at this
    exact h.rat q h0 h1.1
  · rw [disjoint_left]
    rintro m ⟨hm, hm0⟩ hmt
    exact h.marks σ m hm hm0 hmt

theorem closure_cases {z : Sph} (hz : z ∈ closure half) :
    z ∈ half ∨ z = pole ∨ ∃ r : ℝ, z = realPt r := by
  induction z using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe u =>
    have h : 0 ≤ u.im := N1_1.mem_closure_half (z := u) hz
    rcases h.lt_or_eq with h | h
    · exact Or.inl ⟨u, h, rfl⟩
    · refine Or.inr (Or.inr ⟨u.re, congrArg pt (Complex.ext ?_ ?_)⟩)
      · exact (Complex.ofReal_re _).symm
      · rw [Complex.ofReal_im]; exact h.symm

theorem Fine.up {w : Word} {x : Curve} (h : Fine w x) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 ε, x.run a ∈ half := by
  by_contra! hno
  have hg := h.good
  obtain ⟨b, hb0, hb⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨a, ha0, hab⟩ := exists_between hb0
  have hbε := hb.trans_le (min_le_left _ _)
  have hb1 := hb.trans_le (min_le_right _ _)
  have hI : ∀ t ∈ Icc a b, t ∈ I := fun t ht => ⟨ha0.le.trans ht.1, ht.2.trans hb1.le⟩
  have hcov : Icc a b ⊆ x.run ⁻¹' shore .right ∪ x.run ⁻¹' shore .left := by
    intro t ht
    have h1 := hno t ⟨ha0.trans_le ht.1, ht.2.trans_lt hbε⟩
    have h2 : x.run t ∈ closure half := hg.2.2.2 (mem_trace_of (hI t ht))
    rcases closure_cases h2 with h3 | h3 | ⟨r, h3⟩
    · exact absurd h3 h1
    · refine Or.inl ?_
      show x.run t ∈ shore .right
      rw [h3]
      have := (end_contacts (σ := .right) hg.2).2.2
      have h4 : x.run 1 ∈ shore .right := this
      rwa [show x.run 1 = pole from hg.2.2.1] at h4
    · rcases lt_trichotomy r 0 with h4 | h4 | h4
      · exact Or.inr (subset_closure ⟨r, by show 0 < Side.left.sign * r; simp [Side.sign, h4], h3.symm⟩)
      · refine Or.inl ?_
        show x.run t ∈ shore .right
        have := (end_contacts (σ := .right) hg.2).1.2
        have h5 : x.run 0 ∈ shore .right := this
        rw [show x.run 0 = pt 0 from hg.2.1] at h5
        rw [h3, h4]
        simpa [realPt] using h5
      · exact Or.inl (subset_closure ⟨r, by show 0 < Side.right.sign * r; simp [Side.sign, h4], h3.symm⟩)
  have cl : ∀ σ : Side, IsClosed (x.run ⁻¹' shore σ) := fun σ =>
    isClosed_closure.preimage (N17_2Window.continuous_run x)
  have hempty : ¬ (Icc a b ∩ (x.run ⁻¹' shore .right ∩ x.run ⁻¹' shore .left)).Nonempty := by
    rintro ⟨t, ht, h1, h2⟩
    exact contact_far (σ := .right) hg ⟨hI t ht, h1⟩ (ha0.trans_le ht.1) (ht.2.trans_lt hb1) h2
  have hne : ¬ ((Icc a b ∩ x.run ⁻¹' shore .right).Nonempty ∧
      (Icc a b ∩ x.run ⁻¹' shore .left).Nonempty) := fun h2 =>
    hempty (isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (cl _) (cl _) hcov h2.1 h2.2)
  by_cases h3 : (Icc a b ∩ x.run ⁻¹' shore .right).Nonempty
  · refine not_all_contacts (σ := .right) finite_empty hg (h.thin _) hab hb1 fun t ht => ⟨hI t ht, ?_⟩
    exact (hcov ht).resolve_right fun h4 => hne ⟨h3, ⟨t, ht, h4⟩⟩
  · refine not_all_contacts (σ := .left) finite_empty hg (h.thin _) hab hb1 fun t ht => ⟨hI t ht, ?_⟩
    exact (hcov ht).resolve_left fun h4 => h3 ⟨t, ht, h4⟩

end IGBlueprint.Lib.N6_5Fin
