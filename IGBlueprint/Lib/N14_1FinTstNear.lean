import IGBlueprint.Lib.N14_1FinTstGen
import IGBlueprint.Lib.N10_9FinGeo
import IGBlueprint.Lib.N10_9CtFinArc

/-!
# Node 14.1, uniqueness: a shore curve does not come close to the other wall

`near_curve`: in a chart between the wall of the side `s` and the curve `z`, a point close to the other wall is close to
`z` and far from the wall of the side `s`. `near_win`: the chord comes close to the other wall in a window with small
probability. `near_gen`: the same for the shore laws, at all levels far from zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

theorem ray_ne (s : Side) : (closure s.physicalRay).Nonempty := ⟨pt 0, by rw [closure_ray]; exact Or.inl rfl⟩

theorem side_cases (σ s : Side) : σ = s ∨ σ = s.opp := by cases σ <;> cases s <;> simp [Side.opp]

/-- **Close to the other wall means close to the curve.** -/
theorem near_curve (A : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ {δ : ℝ}, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ {s : Side} {z : Curve} {h : ℝ}
    {Ψ : SphereMap}, Nb s z (h - (A + 1)) Ψ → ∀ {q : Sph}, q ∈ closure half → dl h (Ψ q) ∈ Wd A →
      (∃ y ∈ closure s.opp.physicalRay, dist (dl h (Ψ q)) y < η) →
      (∃ y ∈ dl h '' z.trace, dist (dl h (Ψ q)) y < δ) ∧ d < infDist (dl h (Ψ q)) (closure s.physicalRay) := by
  obtain ⟨d, hd, H⟩ := wall_gap A
  refine ⟨d, hd, fun {δ} hδ => ?_⟩
  obtain ⟨η, hη, H1⟩ := short_arc A (show 0 < min δ d by positivity)
  refine ⟨min η d, by positivity, fun {s z h Ψ} hN {q} hq hA hy => ?_⟩
  obtain ⟨y, hy, hdy⟩ := hy
  have hp : Ψ q ∈ closure half := (MapsTo.closure_of_continuousOn hN.zp.up hN.zp.cont) hq
  have h0 : 2 * d < infDist (dl h (Ψ q)) (closure s.physicalRay) := by
    by_contra hn
    have h1 : infDist (dl h (Ψ q)) (closure s.opp.physicalRay) ≤ 2 * d := by
      have := infDist_le_dist_of_mem (x := dl h (Ψ q)) hy
      linarith [hdy.trans_le (min_le_right η d)]
    refine H _ (dl_half hp) hA ?_
    cases s
    · exact ⟨not_lt.1 hn, h1⟩
    · exact ⟨h1, not_lt.1 hn⟩
  refine ⟨?_, by linarith⟩
  rw [← dl_rays h s.opp] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := H1 hp (N5_2Fin.ray_closure_half s.opp hy) hA (hdy.trans_le (min_le_left _ _))
  by_cases hF : ∃ x ∈ F, x ∈ z.trace
  · obtain ⟨x, hx, hxz⟩ := hF
    exact ⟨_, ⟨x, hxz, rfl⟩, (f5 x hx).2.1.trans_le (min_le_left _ _)⟩
  exfalso
  have hb : ∀ q' ∈ closure half \ half, Ψ q' ∉ F := by
    rintro q' ⟨h1, h2⟩ h3
    obtain ⟨σ, hσ⟩ := bdry_ray h1 h2
    have h4 := (hN.bk σ (Ψ q') (mem_wd_dl.1 (f5 _ h3).1).1).1 ⟨q', hσ, rfl⟩
    rcases side_cases σ s with rfl | rfl
    · rw [KK_self] at h4
      have h5 := infDist_le_dist_of_mem (x := dl h (Ψ q)) (dl_ray.2 h4 : dl h (Ψ q') ∈ _)
      linarith [(f5 _ h3).2.1.trans_le (min_le_right δ d)]
    · rw [KK_opp] at h4
      exact hF ⟨_, h3, h4⟩
  have hq' : q ∈ half := by_contra fun h => hb q ⟨hq, h⟩ f3
  obtain ⟨q', h1, h2⟩ := absorb hN.zp f1 hb ⟨_, f3, q, hq', rfl⟩ f4
  exact disjoint_left.1 (ChartChoice.disjoint_half_ray s.opp) (h2 ▸ hN.zp.up h1) hy

theorem opp_protects {l r x y : ℝ} (hk : ordinary k) {s : Side} (h : s.select l r = 0) :
    (Word.two l r x y).protects k s := two_protects' hk (by rw [h]; exact N9_3Fin.avoid_nonpos hk)

theorem good_two (hk : ordinary k) {l r ε x y : ℝ} (hl : -2 < l) (hr : -2 < r) (h : Pos ε x y) :
    ∀ᵐ c ∂chordal k (.two l r x y), c.trace ⊆ closure half :=
  ((show N10_8Fin.Two k l r x y (chordal k (.two l r x y)) from Or.inl rfl).good hk hl hr
    h.nonneg.1 h.nonneg.2).mono fun _ hc => hc.2.2.2.1

/-- The pattern: close to the other wall in the window. -/
def Nw (s : Side) (A η : ℝ) : Set Tr := OnP (NrP A η (closure s.opp.physicalRay))

theorem isOpen_Nw (s : Side) (A η : ℝ) : IsOpen (Nw s A η) := isOpen_OnP (isOpen_NrP _ _ _)

/-- **The other wall is not approached in a window.** -/
theorem near_win (hk : ordinary k) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {A : ℝ}, 0 < A → ∃ η : ℝ, 0 < η ∧ ∀ {s : Side}, s.opp.select l r = 0 → ∀ {z : Curve} {h : ℝ}
      {Ψ : SphereMap}, halfChord z → Disjoint z.openTrace s.physicalRay → Nb s z (h - (A + 3 * G + 7)) Ψ →
      ∀ {x y : ℝ}, Pos ε x y → chordal k (.two l r x y) {c | Occ (Ψ ∘ c.rep) (sh h (Nw s A η))} ≤ ENNReal.ofReal τ := by
  obtain ⟨G, hG, H⟩ := chart_clear hk hl hr ε hτ
  refine ⟨G, hG, fun {A} hA => ?_⟩
  obtain ⟨d, hd, H1⟩ := near_curve A
  obtain ⟨δ, hδ, H2⟩ := H hA hd
  obtain ⟨η, hη, H3⟩ := H1 hδ
  refine ⟨η, hη, fun {s} hs {z h Ψ} hz hoff hN {x y} hxy => ?_⟩
  have h1 := H2 hxy (s := s.opp) (opp_protects hk hs) (K := KK s z) hN.zp (β := 0) (g := G) le_rfl (by linarith) {()}
    (h := fun _ => h) (fun _ _ => hN.scn hz (by linarith)) (fun _ _ κ => hN.cut hz hoff (by
      fin_cases κ <;> simp [lv] <;> linarith)) (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
  rw [Finset.card_singleton, pow_one] at h1
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [good_two hk hl hr hxy] with c hc hcc i _
  obtain ⟨t, ht⟩ := occ_onP (f := fun t => dl h (Ψ (c.rep t))).1 hcc
  refine occ_onP (f := fun t => dl h (Ψ (c.rep t))).2 ⟨t, ht.1, ?_⟩
  rw [opp_op, KK_self, KK_opp, dl_rays]
  exact H3 (hN.mono (by linarith)) (hc (N17_2Chart.rep_mem_trace c t)) ht.1 ht.2

/-- The same for the two pairs of weights of a shore law. -/
theorem near_gen (hk : ordinary k) {w : Word} (hw : w.legal) (s : Side) {τ : ℝ} (hτ : 0 < τ) {A : ℝ} (hA : 0 < A) :
    ∃ η : ℝ, 0 < η ∧ ∀ {z : Curve} {Φ : SphereMap}, Cfg s z Φ → ∃ H₀ : ℝ, ∀ h : ℝ, H₀ ≤ |h| →
      chordal k (sw s w Φ) {c | Occ (Φ ∘ c.rep) (sh h (Nw s A η))} ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := by
  obtain ⟨ε, -, H⟩ := gen_pat hk hw s
  have p1 : WP s w _ _ := Or.inl ⟨rfl, rfl⟩
  have p2 : WP s w _ _ := Or.inr ⟨rfl, rfl⟩
  obtain ⟨G₁, hG₁, H₁⟩ := near_win hk (p1.gt hw).1 (p1.gt hw).2 ε hτ
  obtain ⟨G₂, hG₂, H₂⟩ := near_win hk (p2.gt hw).1 (p2.gt hw).2 ε hτ
  obtain ⟨η₁, hη₁, H₁⟩ := H₁ hA
  obtain ⟨η₂, hη₂, H₂⟩ := H₂ hA
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun {z Φ} hC => ?_⟩
  obtain ⟨H₀, H⟩ := H hC (A + 3 * max G₁ G₂ + 7) hτ
  have hm : ∀ η, min η₁ η₂ ≤ η → Nw s A (min η₁ η₂) ⊆ Nw s A η := fun η h x hx =>
    ⟨⟨hx.1.1, hx.1.2.imp fun y hy => ⟨hy.1, hy.2.trans_le h⟩⟩, ⟨hx.2.1.1, hx.2.1.2.imp fun y hy => ⟨hy.1, hy.2.trans_le h⟩⟩,
      ⟨hx.2.2.1, hx.2.2.2.imp fun y hy => ⟨hy.1, hy.2.trans_le h⟩⟩⟩
  have hsub : ∀ η, min η₁ η₂ ≤ η → ∀ (h : ℝ) (Ψ : SphereMap), {c : Curve | Occ (Ψ ∘ c.rep) (sh h (Nw s A (min η₁ η₂)))} ⊆
      {c | Occ (Ψ ∘ c.rep) (sh h (Nw s A η))} := fun η h1 h Ψ c hc =>
    N10_9Fin.Ts.occ_mono (fun x hx => hm η h1 hx) hc
  have g1 := le_max_left G₁ G₂
  have g2 := le_max_right G₁ G₂
  refine ⟨H₀, fun h hh => H h hh (isOpen_Nw _ _ _) (fun x hx => ⟨N10_8Fin.high_mono (by linarith) hx.1.1.1,
    N10_8Fin.low_mono (by linarith) hx.2.2.1.2⟩) fun Ψ hN l r hlr x y hxy => ?_⟩
  rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (measure_mono (hsub _ (min_le_left _ _) h Ψ)).trans
      (H₁ p1.opp hC.chord hC.off (hN.mono (by linarith)) hxy)
  · exact (measure_mono (hsub _ (min_le_right _ _) h Ψ)).trans
      (H₂ p2.opp hC.chord hC.off (hN.mono (by linarith)) hxy)

end IGBlueprint.Lib.N14_1FinTst
