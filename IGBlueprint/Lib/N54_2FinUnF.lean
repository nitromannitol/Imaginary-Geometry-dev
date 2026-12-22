import IGBlueprint.Lib.N54_2FinOvF

/-!
# Node 54.2: the step `Under` in one fibre

`Miss`: the crossing of one lens does not see the crossing of another lens through the translates. `ae_miss`: as the
crossings of different lenses are independent, this holds almost surely for a new chord in the first lens. `under_fibre`: then
the translate of the second ray by `-1` turn does not meet the translate of the first ray by `m` turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay}

/-- The chord `c` in the lens `l` has no point on the right wall whose translate by `m + 1` turns is on the crossing `c'`
of the lens `l'`. -/
def Miss (m : ℤ) (l' l : Lens) (c' c : Curve) : Prop := c.run 0 = pt 0 ∧ c.run 1 = pole →
  ¬ ∃ t ∈ unitInterval, ∃ x : ℝ, 0 < x ∧ c.run t = realPt x ∧ ∃ u ∈ Ioo (0 : ℝ) 1,
    deck (-1) (l'.liftMap (value (c'.run u))) = deck m (l.liftMap x)

/-- The point of the crossing at an inner time is a point of the second ray. -/
theorem run_line (hP : Pair p θ φ a b) {l : Lens} (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ v, b.tipLog v = l.liftMap (value ((l.transit p φ b.sequence).run t)) := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have h1 := T.trav.lift t ht
  rw [T.pos] at h1
  exact ⟨_, h1.symm⟩

/-- The points of the second ray in a lens are points of its crossing. -/
theorem line_run (hP : Pair p θ φ a b) {l : Lens} (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {v : ℝ} (hv : v ∈ timesIn l b) : ∃ δ > 0, ∀ w ∈ Ioo v (v + δ), ∃ t ∈ Ioo (0 : ℝ) 1,
      b.tipLog w = l.liftMap (value ((l.transit p φ b.sequence).run t)) := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have ho : IsOpen (timesIn l b) := by
    have e : timesIn l b = il ⁻¹' Ioo t₀ t₁ := by ext t; exact T.mem_iff
    rw [e]; exact isOpen_Ioo.preimage il_cont
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 ho v hv
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨t, ht, he⟩ := T.ex_time (hs (show dist w v < δ by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hw.1)]; linarith [hw.2]))
  refine ⟨t, ht, ?_⟩
  have h1 := T.trav.lift t ht
  rw [T.pos, he] at h1
  exact h1.symm

theorem folds_of {e : PlaneRay} {m : ℤ} {u v : ℝ} (h : deck (-1) (e.tipLog u) = deck m (e.tipLog v)) : Folds e (m + 1) := by
  refine ⟨u, v, deck_inj (i := -1) ?_⟩
  rw [h, Function.comp_apply, deck_two]
  congr 1; ring

/-- **The crossing of one lens and a new chord in the other lens.** -/
theorem ae_miss {ρ : Measure (RayPath × PlaneField)} [IsProbabilityMeasure ρ] (hp : p.good) (F : Fibre p θ φ a ρ) {m : ℤ}
    (hn : ∀ᵐ y ∂ρ, ¬ Folds (rayDecode y.1) (m + 1)) {l l' : Lens} (hl : l.based p θ a.sequence) (hs : l.scaled)
    (hl' : l'.based p θ a.sequence) (hs' : l'.scaled) (hne : l'.dom ≠ l.dom) :
    ∀ᵐ y ∂ρ, ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)), Miss m l' l (l'.transit p φ (rayDecode y.1).sequence) c := by
  refine law_two hp F hl hs hl' hs' hne (q := Miss m l' l) ?_
  filter_upwards [hn, F.pair] with y hy hP
  rintro ⟨e0, e1⟩ ⟨t, ht, x, hx, hc, u, hu, he⟩
  obtain ⟨v, hv⟩ := touch_line hP hl.1 (inner_time e0 e1 ht hx hc) hc
  obtain ⟨w, hw⟩ := run_line hP hl'.1 hu
  rw [← hv, ← hw] at he
  exact hy (folds_of he)

/-- **The step `Under` in one fibre.** -/
theorem under_fibre {ρ : Measure (RayPath × PlaneField)} [IsProbabilityMeasure ρ] (hp : p.good) (hk : p.q < 4)
    (h0 : 0 < (φ - θ) * p.σ) (h1 : (φ - θ) * p.σ < p.r) (h2 : (φ - θ) * p.σ < 2 * lam p.q) (F : Fibre p θ φ a ρ) {m : ℤ}
    (hm : 1 ≤ m) (hna : ¬ Folds a (m + 1)) (hn : ∀ᵐ y ∂ρ, ¬ Folds (rayDecode y.1) (m + 1))
    (hR : ∀ᵐ y ∂ρ, Reach p.q ((φ - θ) * p.σ) (deck (-1) ∘ (rayDecode y.1).tipLog) (deck m ∘ a.tipLog)) :
    ∀ᵐ y ∂ρ, ¬ Meet (deck (-1) ∘ (rayDecode y.1).tipLog) (deck m ∘ a.tipLog) := by
  have hc := countable_doms (p := p) (θ := θ) F.clean
  have hD : ∀ D : Doms p θ a, ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ l.dom = D.1 := fun D => D.2
  choose L hL hLs hLd using hD
  have hall : ∀ᵐ y ∂ρ, ∀ D D' : Doms p θ a, D ≠ D' → ∀ᵐ c ∂chordal p.q (coneWord p ((φ - θ) * p.σ)),
      Miss m (L D') (L D) ((L D').transit p φ (rayDecode y.1).sequence) c := by
    refine ae_all_iff.2 fun D => ae_all_iff.2 fun D' => ?_
    by_cases hDD : D = D'
    · exact ae_of_all _ fun _ h => absurd hDD h
    · filter_upwards [ae_miss hp F hn (hL D) (hLs D) (hL D') (hLs D') fun h => hDD (Subtype.ext (by
        rw [← hLd D, ← hLd D', h]))] with y hy _ using hy
  filter_upwards [hall, F.pair, hR] with y hy hP hRy hMeet
  set b := rayDecode y.1 with hb
  have ha := hP.old
  have hA := ha.line
  have hC := hP.new.line
  have hb1 := hP.below.1.trans hP.below.2
  have hb2 : Below (deck (-1) ∘ b.tipLog) (deck m ∘ a.tipLog) := by
    have h3 := below_shift hC (N29_2.properLine_deck hA 1) hP.below.2 (-1)
    rw [deck_comp, show (1 : ℤ) + -1 = 0 by norm_num] at h3
    exact h3.trans (below_deck hA hb1 (by omega))
  -- a first contact
  obtain ⟨q, x₁, x₂, hq, hx, hqf⟩ := exists_isolated (N29_2.properLine_deck hC (-1)) (N29_2.properLine_deck hA m)
    (fun s t hst h => hP.noarc (m + 1) hst (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := h ⟨u, hu, rfl⟩
      refine ⟨v, deck_inj (i := -1) (Eq.trans ?_ hv)⟩
      rw [Function.comp_apply, Function.comp_apply, deck_two]
      congr 1; ring)) hMeet
  have hx' : deck (-1) (b.tipLog x₁) = deck m (a.tipLog x₂) := hx
  have hx3 : b.tipLog x₁ = deck (m + 1) (a.tipLog x₂) := deck_inj (i := -1) (by
    rw [hx', deck_two]; congr 1; ring)
  obtain ⟨τ, hτ⟩ := middle_real hC (N29_2.properLine_deck hA 1) (N29_2.properLine_deck hA (m + 1)) hP.below.2
    (below_deck hA hb1 (show (1 : ℤ) ≤ m + 1 by omega)) (t := x₂) hx3
  have hτ' : deck 1 (a.tipLog τ) = b.tipLog x₁ := hτ
  have hτ2 : a.tipLog τ = deck m (a.tipLog x₂) := deck_inj (i := 1) (by rw [hτ', hx3, deck_two])
  have o1 : a.tipLog x₂ ∉ range (deck 1 ∘ a.tipLog) := by
    rintro ⟨v, hv⟩
    refine hna ⟨τ, v, ?_⟩
    rw [hτ2, ← hv, Function.comp_apply, Function.comp_apply, deck_two, add_comm]
  have o2 : deck 1 (a.tipLog τ) ∉ range a.tipLog := by
    rintro ⟨v, hv⟩
    exact hna ⟨v, x₂, by rw [hv, hτ', hx3]; rfl⟩
  -- the two lenses
  obtain ⟨l₁, hl₁, hs₁, hloc₁⟩ := lens_right hP o1
  obtain ⟨l₂, hl₂, hs₂, hloc₂⟩ := lens_left hP o2
  let D : Doms p θ a := ⟨l₁.dom, l₁, hl₁, hs₁, rfl⟩
  let D' : Doms p θ a := ⟨l₂.dom, l₂, hl₂, hs₂, rfl⟩
  obtain ⟨s₀, s₁, t₀, t₁, K, hK, hK1, -⟩ := cell_lens ha hb1 (hL D).1
  obtain ⟨s₀', s₁', t₀', t₁', K', hK', -, hK2⟩ := cell_lens ha hb1 (hL D').1
  have i1 := hloc₁ (L D) (hL D) (hLd D) _ _ _ _ K hK
  have i2 := hloc₂ (L D') (hL D') (hLd D') _ _ _ _ K' hK'
  have hne : D ≠ D' := fun h => by
    have i3 := hloc₂ (L D) (hL D) (by rw [h]; exact hLd D') _ _ _ _ K hK
    exact not_same hA hb1 hm hτ2 K i1 i3
  obtain ⟨x, hx0, hlx⟩ := hK1 x₂ i1
  obtain ⟨x', hx0', hlx'⟩ := hK2 τ i2
  have hin : x₁ ∈ timesIn (L D') b := ⟨(x' : ℂ), ⟨ofReal_clH x', fun h => hx0'.ne (by simpa using h)⟩, by rw [hlx', hτ']⟩
  obtain ⟨δ, hδ, hδ2⟩ := line_run hP (hL D').1 hin
  have hpos := hit_lens hp hk h0 h1 h2 ha (hL D).1 (N29_2.properLine_deck hC (-1)) hb2 hRy hx0 hlx hx' hq hqf hδ
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hy D D' hne, ae_ends hp h0 h1] with c a1 a2
  rintro ⟨t, ht, z, hz, hcz, u, hu, he⟩
  obtain ⟨w, hw, hwe⟩ := hδ2 u hu
  exact a1 a2 ⟨t, ht, z, hz, hcz, w, hw, by rw [← hwe]; exact he⟩

end IGBlueprint.Lib.N54_2Fin
