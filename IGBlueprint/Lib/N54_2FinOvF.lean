import IGBlueprint.Lib.N54_2FinHitL
import IGBlueprint.Lib.N54_2FinDist
import IGBlueprint.Lib.N54_2FinFib
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N7_4FinLMA

/-!
# Node 54.2: the step `Over` in one fibre

`touch_line`: a point of the crossing on the real axis is a point of the second ray. `lens_right`: the lens at a point of
the first ray which is not on the next sheet. `over_fibre`: if the first ray meets its translate by `m` turns, then the
translates of the second ray by `m` turns meet the first ray with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay} {l : Lens}

/-- **A point of the crossing on the real axis is a point of the second ray.** -/
theorem touch_line (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {x t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : (l.transit p φ b.sequence).run t = realPt x) :
    ∃ v, b.tipLog v = l.liftMap x := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have h1 := T.trav.lift t ht
  have h2 : (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) t = (x : ℂ) := by
    rw [Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from h]; rfl
  rw [h2, T.pos] at h1
  exact ⟨_, h1.symm⟩

/-- A real point of a chord which is not the origin is at an inner time. -/
theorem inner_time {c : Curve} (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) {t x : ℝ} (ht : t ∈ unitInterval) (hx : 0 < x)
    (h : c.run t = realPt x) : t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · rintro rfl
    rw [h0] at h
    exact hx.ne (Complex.ofReal_injective (by simpa using OnePoint.coe_injective h))
  · rintro rfl
    rw [h1] at h
    exact OnePoint.coe_ne_infty _ h.symm

/-- The chord of a lens starts at `0` and ends at the pole. -/
theorem ae_ends (hp : p.good) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r) :
    ∀ᵐ c ∂chordal p.q (coneWord p d), c.run 0 = pt 0 ∧ c.run 1 = pole :=
  ((N7_4Fin.ae_start hp.1 (cone_legal' hp h0 h1).1).mono fun _ h => h.2).and (N6_3.ae_finish_legal hp.1 (cone_legal' hp h0 h1))

/-- **The lens at a point of the first ray.** -/
theorem lens_right (hP : Pair p θ φ a b) {x : ℝ} (hx : a.tipLog x ∉ range (deck 1 ∘ a.tipLog)) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ ∀ l' : Lens, l'.based p θ a.sequence → l'.dom = l.dom →
      ∀ s₀ s₁ t₀ t₁, Cell a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁ →
        (∀ z ∈ points l'.dom, pk z ∈ InteractingSLE.WangWu.jordanIn (loop a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁)) →
          il x ∈ Ioo s₀ s₁ := by
  obtain ⟨z, hz, h⟩ := right_point hP.old.line (N29_2.properLine_deck hP.old.line 1) (hP.below.1.trans hP.below.2) hx
  obtain ⟨l, h1, h2, h3⟩ := exists_lens_at hP hz
  exact ⟨l, h1, h2, fun l' _ he s₀ s₁ t₀ t₁ C hC => h _ _ _ _ C (hC z (he ▸ h3))⟩

/-- **The lens at a point of the next sheet.** -/
theorem lens_left (hP : Pair p θ φ a b) {x : ℝ} (hx : deck 1 (a.tipLog x) ∉ range a.tipLog) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ ∀ l' : Lens, l'.based p θ a.sequence → l'.dom = l.dom →
      ∀ s₀ s₁ t₀ t₁, Cell a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁ →
        (∀ z ∈ points l'.dom, pk z ∈ InteractingSLE.WangWu.jordanIn (loop a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁)) →
          il x ∈ Ioo t₀ t₁ := by
  obtain ⟨z, hz, h⟩ := left_point hP.old.line (N29_2.properLine_deck hP.old.line 1) (hP.below.1.trans hP.below.2) hx
  obtain ⟨l, h1, h2, h3⟩ := exists_lens_at hP hz
  exact ⟨l, h1, h2, fun l' _ he s₀ s₁ t₀ t₁ C hC => h _ _ _ _ C (hC z (he ▸ h3))⟩

/-- No arc of the first ray is on the second ray. -/
theorem noarc' (hP : Pair p θ φ a b) (i : ℤ) {s t : ℝ} (hst : s < t) :
    ¬ a.tipLog '' Icc s t ⊆ range (deck i ∘ b.tipLog) := by
  have h := (lines_of (fine_line hP.old p θ) (fine_line hP.new p φ) hP.share 0 i hst).1
  rwa [sheet_zero hP.old p θ, (sheet_line hP.new p φ i).2.1] at h

/-- No arc of the first ray is on its translates. -/
theorem noarc_self (hP : Pair p θ φ a b) {m : ℤ} (hm : 1 ≤ m) {s t : ℝ} (hst : s < t) :
    ¬ a.tipLog '' Icc s t ⊆ range (deck m ∘ a.tipLog) := by
  intro h
  refine noarc' hP 0 hst ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv⟩ := h ⟨u, hu, rfl⟩
  have hb := hP.below.1.trans hP.below.2
  rw [deck_zero_fun]
  exact middle_real hP.old.line hP.new.line (N29_2.properLine_deck hP.old.line m) hP.below.1
    (hP.below.2.trans (below_deck hP.old.line hb hm)) hv.symm

/-- **The step `Over` in one fibre.** -/
theorem over_fibre {ρ : Measure (RayPath × PlaneField)} [IsProbabilityMeasure ρ] (hp : p.good) (hk : p.q < 4)
    (h0 : 0 < (φ - θ) * p.σ) (h1 : (φ - θ) * p.σ < p.r) (h2 : (φ - θ) * p.σ < 2 * lam p.q) (F : Fibre p θ φ a ρ) {m : ℤ}
    (hm : 1 ≤ m) (hF : Folds a m) (hn : ¬ Folds a (m + 1)) (hR : Reach p.q ((φ - θ) * p.σ) a.tipLog (deck m ∘ a.tipLog)) :
    ¬ ∀ᵐ y ∂ρ, ¬ Meet a.tipLog (deck m ∘ (rayDecode y.1).tipLog) := by
  intro hall
  obtain ⟨y₀, hP⟩ := F.pair.exists
  have ha := hP.old
  have hb := hP.below.1.trans hP.below.2
  obtain ⟨q, x₁, x₂, hq, hx, hqf⟩ := exists_isolated ha.line (N29_2.properLine_deck ha.line m)
    (fun s t hst => noarc_self hP hm hst) hF
  have hx' : a.tipLog x₁ = deck m (a.tipLog x₂) := hx
  have hoff : a.tipLog x₂ ∉ range (deck 1 ∘ a.tipLog) := by
    rintro ⟨v, hv⟩
    refine hn ⟨x₁, v, ?_⟩
    rw [hx', ← hv, Function.comp_apply, Function.comp_apply, deck_two, add_comm]
  obtain ⟨l, hl, hs, hloc⟩ := lens_right hP hoff
  obtain ⟨s₀, s₁, t₀, t₁, C, hC, hC1, -⟩ := cell_lens ha hb hl.1
  obtain ⟨y, hy, hly⟩ := hC1 x₂ (hloc l hl rfl _ _ _ _ C hC)
  have hpos := hit_lens hp hk h0 h1 h2 ha hl.1 ha.line
    (by have := below_deck ha.line hb (show (0 : ℤ) ≤ m by omega); rwa [deck_zero_fun] at this) hR hy hly hx' hq hqf one_pos
  have hlaw := law_one hp F hl hs (q := fun c => c.run 0 = pt 0 ∧ c.run 1 = pole → ¬ ∃ t ∈ unitInterval, ∃ x : ℝ, 0 < x ∧
      c.run t = realPt x ∧ ∃ u ∈ Ioo x₁ (x₁ + 1), a.tipLog u = deck m (l.liftMap x)) (by
    filter_upwards [hall, F.pair] with w hw hPw
    rintro ⟨e0, e1⟩ ⟨t, ht, x, hx0, hc, u, -, hu⟩
    obtain ⟨v, hv⟩ := touch_line hPw hl.1 (inner_time e0 e1 ht hx0 hc) hc
    exact hw ⟨u, v, by rw [hu, ← hv]; rfl⟩)
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hlaw, ae_ends hp h0 h1] with c a1 a2
  exact a1 a2

end IGBlueprint.Lib.N54_2Fin
