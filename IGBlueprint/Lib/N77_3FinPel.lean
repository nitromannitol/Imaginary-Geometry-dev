import IGBlueprint.Lib.N77_3FinRel

/-!
# Node 77.3: a map with several missing intervals, cut between two of them

`peel`: an embedding `h` of the half-plane which is real at a point `x₀ ≥ 0` is a composition `q ∘ g`, where `g` is real to
the left of `x₀` and `q` is real to the right of the image of `x₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj realPt_not_half closed_cases aff_realPt)
open IGBlueprint.Lib.N17_2Chart (pole_mem pt_zero_mem aff)
open IGBlueprint.Lib.N6_4Fin (rl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {h q g : SphereMap} {x₀ : ℝ}

theorem rl_of {h : SphereMap} {x y : ℝ} (e : h (realPt x) = realPt y) : rl h x = y := by unfold rl; rw [e]; rfl

theorem real_rl {h : SphereMap} {x : ℝ} (e : ∃ y, h (realPt x) = realPt y) : h (realPt x) = realPt (rl h x) := by
  obtain ⟨y, hy⟩ := e; rw [rl_of hy, hy]

/-- A point whose image under the outer map is real is real. -/
theorem Emb.real_back (hq : Emb q) {p : Sph} (hp : p ∈ closure half) {t : ℝ} (e : q p = realPt t) :
    ∃ y, p = realPt y := by
  rcases closed_cases hp with h1 | h1 | h1
  · exact absurd (hq.up h1) (by rw [e]; exact realPt_not_half t)
  · rw [h1, hq.inf] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · exact h1

/-- An embedding is increasing on each interval on which it is real. -/
theorem Emb.incr (hh : Emb h) {l r x y : ℝ} (hr : ∀ t ∈ Ioo l r, ∃ z, h (realPt t) = realPt z) (hx : x ∈ Ioo l r)
    (hy : y ∈ Ioo l r) (hxy : x < y) : rl h x < rl h y := N13_2Fin.emb_mono hh hr hx hy hxy

theorem Emb.lt_of (hh : Emb h) {l r x y : ℝ} (hr : ∀ t ∈ Ioo l r, ∃ z, h (realPt t) = realPt z) (hx : x ∈ Ioo l r)
    (hy : y ∈ Ioo l r) (hxy : rl h x < rl h y) : x < y := by
  by_contra h1
  rcases (not_lt.1 h1).lt_or_eq with h2 | h2
  · exact lt_asymm hxy (Emb.incr hh hr hy hx h2)
  · rw [h2] at hxy; exact lt_irrefl _ hxy

/-- **The cut of an embedding at a real point.** -/
theorem peel (hh : Emb h) (h0 : h (pt 0) = pt 0) (hx₀ : 0 ≤ x₀) (hr : ∃ c, h (realPt x₀) = realPt c) :
    ∃ (q g : SphereMap) (T : ℝ → ℝ), Emb q ∧ Emb g ∧ q (pt 0) = pt 0 ∧ g (pt 0) = pt 0 ∧
      (∀ z ∈ closure half, q (g z) = h z) ∧ StrictMono T ∧ T 0 = 0 ∧ (∀ x ≤ x₀, g (realPt x) = realPt (T x)) ∧
      (∀ y ≤ T x₀, ∃ x ≤ x₀, T x = y) ∧ Function.Surjective T ∧ ∀ y, T x₀ ≤ y → ∃ t, q (realPt y) = realPt t := by
  obtain ⟨c, hc⟩ := hr
  have a1 := Emb.aff one_pos (-c)
  have a2 := Emb.aff one_pos x₀
  set h₁ : SphereMap := aff 1 (-c) ∘ h ∘ aff 1 x₀ with hh₁
  have e₁ : Emb h₁ := a1.comp (hh.comp a2)
  have aZ : ∀ s x : ℝ, aff 1 s (realPt x) = realPt (x + s) := fun s x => by rw [aff_realPt, one_mul]
  have aA : ∀ (s t : ℝ) (p : Sph), aff 1 s (aff 1 t p) = aff 1 (t + s) p := fun s t p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt _ = pt _
      congr 1; push_cast; ring
  have aO : ∀ p : Sph, aff 1 0 p = p := fun p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt _ = pt _
      congr 1; push_cast; ring
  have h₁0 : h₁ (pt 0) = pt 0 := by
    show aff 1 (-c) (h (aff 1 x₀ (pt 0))) = pt 0
    rw [← N7_3Fin.realPt_zero, aZ, zero_add, hc, aZ, add_neg_cancel]
  obtain ⟨q₁, g₁, hq₁, hg₁, q0, g0, hqg, qr, gl, surj⟩ := N13_2Fin.split e₁ h₁0
  -- the point which goes to the origin
  obtain ⟨t₀, ht₀, et₀⟩ : ∃ t₀ ≤ 0, g₁ (realPt (-x₀)) = realPt t₀ := by
    rcases hx₀.eq_or_lt with h1 | h1
    · exact ⟨0, le_rfl, by rw [← h1, neg_zero, N7_3Fin.realPt_zero]; exact g0⟩
    · obtain ⟨t, h2, h3⟩ := gl (-x₀) (by linarith)
      exact ⟨t, h2.le, h3⟩
  have hgr : ∀ x ≤ 0, g₁ (realPt x) = realPt (rl g₁ x) := fun x hx => real_rl (by
    rcases hx.lt_or_eq with h1 | h1
    · obtain ⟨t, -, h3⟩ := gl x h1; exact ⟨t, h3⟩
    · exact ⟨0, by rw [h1, N7_3Fin.realPt_zero]; exact g0⟩)
  have hg00 : rl g₁ 0 = 0 := rl_of (by rw [N7_3Fin.realPt_zero]; exact g0)
  have hgm : ∀ {x y : ℝ}, x < y → y ≤ 0 → rl g₁ x < rl g₁ y := fun {x y} h1 h2 => by
    rcases h2.lt_or_eq with h3 | h3
    · exact Emb.incr hg₁ (l := x - 1) (r := 0) (fun t ht => ⟨_, hgr t ht.2.le⟩) ⟨by linarith, h1.trans h3⟩ ⟨by linarith, h3⟩ h1
    · obtain ⟨t, h4, h5⟩ := gl x (by linarith)
      rw [h3, hg00, rl_of h5]; exact h4
  refine ⟨aff 1 c ∘ q₁ ∘ aff 1 t₀, aff 1 (-t₀) ∘ g₁ ∘ aff 1 (-x₀),
    fun x => if x ≤ x₀ then rl g₁ (x - x₀) - t₀ else x - x₀ - t₀, (Emb.aff one_pos c).comp (hq₁.comp (Emb.aff one_pos t₀)),
    (Emb.aff one_pos _).comp (hg₁.comp (Emb.aff one_pos _)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show aff 1 c (q₁ (aff 1 t₀ (pt 0))) = pt 0
    rw [← N7_3Fin.realPt_zero, aZ, zero_add, ← et₀, hqg _ (realPt_mem _)]
    show aff 1 c (aff 1 (-c) (h (aff 1 x₀ (realPt (-x₀))))) = realPt 0
    rw [aA, neg_add_cancel, aO, aZ, neg_add_cancel, N7_3Fin.realPt_zero, h0]
  · show aff 1 (-t₀) (g₁ (aff 1 (-x₀) (pt 0))) = pt 0
    rw [← N7_3Fin.realPt_zero, aZ, zero_add, et₀, aZ, add_neg_cancel]
  · intro z hz
    show aff 1 c (q₁ (aff 1 t₀ (aff 1 (-t₀) (g₁ (aff 1 (-x₀) z))))) = h z
    rw [aA, neg_add_cancel, aO, hqg _ ((Emb.aff one_pos (-x₀)).maps hz)]
    show aff 1 c (aff 1 (-c) (h (aff 1 x₀ (aff 1 (-x₀) z)))) = h z
    rw [aA, neg_add_cancel, aO, aA, neg_add_cancel, aO]
  · intro x y hxy
    show (if x ≤ x₀ then _ else _) < if y ≤ x₀ then _ else _
    by_cases h2 : y ≤ x₀
    · rw [ite_eq_left (hxy.le.trans h2), ite_eq_left h2]
      have := hgm (x := x - x₀) (y := y - x₀) (by linarith) (by linarith)
      linarith
    · by_cases h1 : x ≤ x₀
      · rw [ite_eq_left h1, ite_eq_right h2]
        have : rl g₁ (x - x₀) ≤ 0 := by
          rcases h1.lt_or_eq with h3 | h3
          · rw [← hg00]; exact (hgm (by linarith) le_rfl).le
          · rw [h3, sub_self, hg00]
        linarith [not_le.1 h2]
      · rw [ite_eq_right h1, ite_eq_right h2]; linarith
  · show (if (0 : ℝ) ≤ x₀ then _ else _) = (0 : ℝ)
    rw [ite_eq_left hx₀, zero_sub, rl_of et₀, sub_self]
  · intro x hx
    show aff 1 (-t₀) (g₁ (aff 1 (-x₀) (realPt x))) = realPt (if x ≤ x₀ then _ else _)
    rw [ite_eq_left hx, aZ, hgr _ (by linarith), aZ]
    simp only [sub_eq_add_neg]
  · intro y hy
    simp only [le_refl, ite_true, sub_self, hg00, zero_sub] at hy
    rcases hy.lt_or_eq with h1 | h1
    · obtain ⟨z, hz, h3⟩ := surj (y + t₀) (by linarith)
      refine ⟨z + x₀, by linarith, ?_⟩
      show (if z + x₀ ≤ x₀ then _ else _) = y
      rw [ite_eq_left (by linarith), add_sub_cancel_right, rl_of h3, add_sub_cancel_right]
    · refine ⟨x₀, le_rfl, ?_⟩
      show (if x₀ ≤ x₀ then _ else _) = y
      rw [ite_eq_left le_rfl, sub_self, hg00, h1, zero_sub]
  · intro y
    rcases lt_or_ge (-t₀) y with h1 | h1
    · refine ⟨y + x₀ + t₀, ?_⟩
      show (if y + x₀ + t₀ ≤ x₀ then _ else _) = y
      rw [ite_eq_right (by linarith)]; ring
    · rcases h1.lt_or_eq with h1 | h1
      · obtain ⟨z, hz, h3⟩ := surj (y + t₀) (by linarith)
        refine ⟨z + x₀, ?_⟩
        show (if z + x₀ ≤ x₀ then _ else _) = y
        rw [ite_eq_left (by linarith), add_sub_cancel_right, rl_of h3, add_sub_cancel_right]
      · refine ⟨x₀, ?_⟩
        show (if x₀ ≤ x₀ then _ else _) = y
        rw [ite_eq_left le_rfl, sub_self, hg00, h1, zero_sub]
  · intro y hy
    simp only [le_refl, ite_true, sub_self, hg00, zero_sub] at hy
    have h1 : ∃ t, q₁ (realPt (y + t₀)) = realPt t := by
      rcases (show 0 ≤ y + t₀ by linarith).eq_or_lt with h2 | h2
      · exact ⟨0, by rw [← h2, N7_3Fin.realPt_zero]; exact q0⟩
      · exact qr _ h2
    obtain ⟨t, ht⟩ := h1
    refine ⟨t + c, ?_⟩
    show aff 1 c (q₁ (aff 1 t₀ (realPt y))) = _
    rw [aZ, ht, aZ]

end IGBlueprint.Lib.N77_3Fin.Sup
