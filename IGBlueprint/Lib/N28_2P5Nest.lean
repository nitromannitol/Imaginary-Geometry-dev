import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N27_1FinCapB

/-!
# Node 28.2, the landing chart: a countable family of nests

`kn (h, a, b, c)`: the nest of the three circle caps with the height `h` and the bases `[-a, a]`, `[-b, b]`,
`[-c, c]`. `Kn` is the countable family with rational indices. `exists_height`: a compact set in the closed
half-plane which meets the real line in `(-a, a)` lies in the inner cap when `h` is large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_1Fin (kcap karc capW kcap_region kcap_mono capW_valid capW_within closure_kcap
  karc_normSq points_win isOpen_kcap edge_trace contDiff_karc)

/-- The two arcs at a contact: the arc of the loop and the arc of the passage before the landing. -/
def arms (a : Passage) (y s δ τ : ℝ) : Set ℂ := a.pos '' Icc (y - δ) (y + δ) ∪ a.pos '' Icc (s - δ) τ

/-- A circle cap. -/
def kc (h d : ℝ) : Cap := capW (-d) d (karc h d) (kcap h d)

/-- The nest of three circle caps. -/
def kn (h a b c : ℝ) : Nest := ⟨kc h a, kc h b, kc h c⟩

theorem kc_valid {h d : ℝ} (hh : 0 < h) (hd : 0 < d) : (kc h d).valid := capW_valid (kcap_region hh hd)

theorem kc_within {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) : (kc h a).within (kc h b) :=
  capW_within (kcap_region hh ha) (kcap_region hh (ha.trans hab)) (neg_lt_neg hab) hab
    (kcap_mono hh le_rfl ha hab)

theorem kn_valid {h a b c : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) (hbc : b < c) : (kn h a b c).valid :=
  ⟨kc_valid hh ha, kc_valid hh (ha.trans hab), kc_valid hh ((ha.trans hab).trans hbc), kc_within hh ha hab,
    kc_within hh (ha.trans hab) hbc⟩

theorem points_kc (h d : ℝ) : points (kc h d).inside = kcap h d := points_win (isOpen_kcap h d)

/-- The family of nests. -/
def Kn : Set Nest := (fun j : ℚ × ℚ × ℚ × ℚ => kn j.1 j.2.1 j.2.2.1 j.2.2.2) ''
  {j | 0 < j.1 ∧ 0 < j.2.1 ∧ j.2.1 < j.2.2.1 ∧ j.2.2.1 < j.2.2.2}

theorem Kn_countable : Kn.Countable := (Set.to_countable _).image _

theorem Kn_valid : ∀ N ∈ Kn, N.valid := by
  rintro _ ⟨⟨h, a, b, c⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact kn_valid (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)

/-- The inner cap at a large height contains a given compact set. -/
theorem exists_height {Q : Set ℂ} (hQ : IsCompact Q) (h0 : ∀ z ∈ Q, 0 ≤ z.im) {a : ℝ} (ha : 0 < a)
    (hr : ∀ z ∈ Q, z.im = 0 → |z.re| < a) :
    ∃ h : ℚ, 0 < h ∧ ∀ z ∈ Q, z ∈ closure (kcap h a) ∧ z ∉ karc h a '' unitInterval := by
  let U : ℕ → Set ℂ := fun n => {z | z.re ^ 2 + z.im ^ 2 - 2 * (n + 1) * z.im < a ^ 2}
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_lt (by fun_prop) continuous_const
  have hsub : Q ⊆ ⋃ n, U n := fun z hz => by
    rw [mem_iUnion]
    rcases (h0 z hz).eq_or_lt with h1 | h1
    · refine ⟨0, ?_⟩
      have h2 := hr z hz h1.symm
      change z.re ^ 2 + z.im ^ 2 - 2 * ((0 : ℕ) + 1) * z.im < a ^ 2
      rw [← h1, ← sq_abs z.re]
      nlinarith [abs_nonneg z.re]
    · obtain ⟨n, hn⟩ := exists_nat_ge ((z.re ^ 2 + z.im ^ 2) / z.im)
      refine ⟨n, ?_⟩
      rw [div_le_iff₀ h1] at hn
      change z.re ^ 2 + z.im ^ 2 - 2 * (n + 1) * z.im < a ^ 2
      have : (0 : ℝ) ≤ n * z.im := by positivity
      nlinarith [sq_pos_of_pos ha]
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover U hUo hsub
  obtain ⟨n, hn⟩ := t.exists_le
  refine ⟨n + 1, by positivity, fun z hz => ?_⟩
  obtain ⟨m, hm, hz1⟩ := mem_iUnion₂.1 (ht hz)
  have h2 : z.re ^ 2 + z.im ^ 2 - 2 * (((n + 1 : ℚ)) : ℝ) * z.im < a ^ 2 := by
    have h3 : (m : ℝ) ≤ n := by exact_mod_cast hn m hm
    have h4 : z.re ^ 2 + z.im ^ 2 - 2 * (m + 1) * z.im < a ^ 2 := hz1
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h3 (h0 z hz)]
  have hh : (0 : ℝ) < ((n + 1 : ℚ) : ℝ) := by push_cast; positivity
  refine ⟨?_, ?_⟩
  · rw [closure_kcap hh ha]
    exact ⟨h0 z hz, h2.le⟩
  · rintro ⟨s, -, rfl⟩
    exact absurd (karc_normSq hh ha s) h2.ne

theorem edge_kc {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    value '' (kc h d).edge.trace = karc h d '' unitInterval := by
  rw [show (kc h d).edge.trace = pt '' (karc h d '' unitInterval) from
    edge_trace (kcap_region hh hd).arc.cont, image_image]
  exact image_id _

/-- **The nest around a compact set.** -/
theorem exists_nest {Q : Set ℂ} (hQ : IsCompact Q) (h0 : ∀ z ∈ Q, 0 ≤ z.im) {a b c : ℚ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hr : ∀ z ∈ Q, z.im = 0 → |z.re| < a) :
    ∃ N ∈ Kn, (∀ z ∈ Q, z ∈ closure (points N.inner.inside) ∧ z ∉ value '' N.inner.edge.trace) ∧
      closure (points N.outer.inside) ⊆ {z | 0 < z.im ∨ (z.im = 0 ∧ z.re ∈ Icc (-(c : ℝ)) c)} ∧
      N.outer.flat = Icc (-(c : ℝ)) c := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast (ha.trans hab).trans hbc
  obtain ⟨h, hh, h1⟩ := exists_height hQ h0 ha' hr
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  refine ⟨kn h a b c, ⟨(h, a, b, c), ⟨hh, ha, hab, hbc⟩, rfl⟩, fun z hz => ?_, ?_, rfl⟩
  · change z ∈ closure (points (kc h a).inside) ∧ z ∉ value '' (kc h a).edge.trace
    rw [points_kc, edge_kc hh' ha']
    exact h1 z hz
  · change closure (points (kc h c).inside) ⊆ _
    rw [points_kc, closure_kcap hh' hc']
    rintro z ⟨h2, h3⟩
    rcases h2.eq_or_lt with h4 | h4
    · refine Or.inr ⟨h4.symm, ?_⟩
      rw [← h4] at h3
      exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) hc'.le)
    · exact Or.inl h4

end IGBlueprint.Lib.N28_2P5
