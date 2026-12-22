import IGBlueprint.S29ThreeData
import IGBlueprint.Lib.N29_8FinLens
import IGBlueprint.Lib.N29_8PlaneFib
import IGBlueprint.Lib.N5_3Closed
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 29.9: the conditional law in one lens

`traversal_of_holder`: the law of node 5.3 on the right side of a chord is the law `RightTraversal`. `exists_kernel`: the
conditional law `Q` of the field of a lens, seen with the angle of the third ray, given the path of the third ray; the
path of the second ray in this field then has the law `RightTraversal`. The input is the sealed node 5.3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_8Fin

/-- **The law of 5.3 on the right side of a chord is the law of a right traversal.** -/
theorem traversal_of_holder {k l r : ℝ} (hk : 0 < k) {w : Word} (hw : ∀ x, 0 ≤ x → w.cum .right x = r) {c : Curve}
    {ν : Measure Curve} (h : HolderLaw k w .right l c ν) : RightTraversal k l r c ν := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2.mono fun y hy => ⟨hy, fun v hv hs => ?_⟩, fun v hv hs => ?_, h4⟩
  · have h5 := N5_3Fin.other_side hy hv hs
    rw [disjoint_left]
    intro z hz hz'
    exact disjoint_left.1 h5 ⟨z, hz', rfl⟩ hz
  · obtain ⟨u, ⟨hu, hul, hur⟩, hlaw⟩ := h3 v hv hs
    have h5 : chordal k u = adjLaw k l r := by
      refine N14_1.chordal_eq_of_cum hk hu (N3_2.ordered_adj l r) fun s x hx => ?_
      have hs' : ∀ x ∈ Side.ray .right, u.cum .right |x| = r := by
        intro x hx
        have := hur x (hs ▸ hx)
        rw [hs] at this
        rw [this, Pocket.read, hs]
        exact hw _ (abs_nonneg _)
      have hp : ∀ x, 0 < x → u.cum .right x = r := fun x hx => by
        have := hs' x (by simpa [Side.ray, Side.sign] using hx)
        rwa [abs_of_pos hx] at this
      cases s with
      | left =>
        rw [N7_1.cum_adj_left l r hx]
        have := hul x hx
        rwa [hs] at this
      | right =>
        rw [N7_1.cum_adj_right l r hx]
        rcases hx.eq_or_lt with rfl | hx
        · exact N5_3Fin.cum_right_limit u .right (P := fun y => y = r) hp
        · exact hp x hx
    rw [← h5]; exact hlaw

variable {p : Seed} {d₂ d₃ : ℝ}

theorem cone_legal (hp : p.good) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r) : (coneWord p d).legal := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  refine N7_1.legal_adj ?_ ?_
  · have : 0 < (p.r - d) / lam p.q := div_pos (by linarith) hl
    linarith
  · have : 0 < d / lam p.q := div_pos h0 hl
    linarith

theorem cone_off (hp : p.good) (d₂ d₃ : ℝ) :
    N5_3Fin.Off p.q (-(d₃ - d₂)) (coneWord p d₃) (coneWord p d₂) := fun x _ => by
  rw [cone_heights hp, cone_heights hp]
  show (if x < 0 then _ else _) = (if x < 0 then _ else _) + _
  split_ifs <;> ring

/-- The shift of a cone field. -/
theorem cone_shift (hp : p.good) (d₂ d₃ : ℝ) :
    (coneHeights p d₃).law.map (fun g => shift g (-(d₃ - d₂))) = (coneHeights p d₂).law := by
  rw [← cone_field hp, ← cone_field hp]
  exact N5_3Fin.field_shift (cone_off hp d₂ d₃)

theorem cone_prob (hp : p.good) (d : ℝ) : IsProbabilityMeasure (coneHeights p d).law := by
  rw [← cone_field hp]
  exact N7_1F.isProb_word _ _

/-- The path map of the second ray, read from the field seen with the angle of the third ray. -/
def path₂ (p : Seed) (d₂ d₃ : ℝ) (g : HField) : Curve :=
  graphPath p.q (coneWord p d₂) (shift g (-(d₃ - d₂)))

/-- The path map of the third ray. -/
def path₃ (p : Seed) (d₃ : ℝ) (g : HField) : Curve := graphPath p.q (coneWord p d₃) g

theorem measurable_path₃ (hp : p.good) (d₃ : ℝ) : Measurable (path₃ p d₃) :=
  (N15_6.fieldGraph_graphPath hp.1 (cone_ordered p _)).1

theorem measurable_path₂ (hp : p.good) (d₂ d₃ : ℝ) : Measurable (path₂ p d₂ d₃) :=
  (N15_6.fieldGraph_graphPath hp.1 (cone_ordered p _)).1.comp (N5_3Fin.measurable_shift _)

/-- **The conditional law of the cone field given its path of the third ray**: almost surely the path of the second
ray has the conditional law of 5.3. -/
theorem exists_kernel (hp : p.good) (hk : p.q < 4) (h0 : 0 < d₂) (h1 : d₂ < d₃) (h2 : d₃ < p.r) :
    ∃ Q : Kernel Curve HField, IsMarkovKernel Q ∧
      (coneHeights p d₃).law.map (fun g => (path₃ p d₃ g, g)) =
        (coneHeights p d₃).law.map (path₃ p d₃) ⊗ₘ Q ∧
      ∀ᵐ c ∂(coneHeights p d₃).law.map (path₃ p d₃),
        RightTraversal p.q ((d₃ - d₂) / lam p.q - 2) (d₂ / lam p.q - 2) c ((Q c).map (path₂ p d₂ d₃)) := by
  have hP := cone_prob hp d₃
  set H := (coneHeights p d₃).law with hH
  have hm3 := measurable_path₃ hp d₃
  have hm2 := measurable_path₂ hp d₂ d₃
  have hsh : Measurable fun g : HField => shift g (-(d₃ - d₂)) := N5_3Fin.measurable_shift _
  have hZ : Measurable fun g : HField => (path₃ p d₃ g, g) := hm3.prodMk measurable_id
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hZp : IsProbabilityMeasure (H.map fun g : HField => (path₃ p d₃ g, g)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have : Nonempty HField := ⟨0⟩
  obtain ⟨ν, Q, hν, hQ, hdis⟩ := N29_8Plane.exists_disint (H.map fun g : HField => (path₃ p d₃ g, g))
  have hν' : H.map (path₃ p d₃) = ν := by
    have h3 : (H.map fun g : HField => (path₃ p d₃ g, g)).map Prod.fst = H.map (path₃ p d₃) :=
      Measure.map_map measurable_fst hZ
    rw [← h3, hdis]; exact Measure.fst_compProd ν Q
  refine ⟨Q, hQ, by rw [hν']; exact hdis, ?_⟩
  -- the two paths of one field
  have hl : PathOf p.q (coneWord p d₃) H id (path₃ p d₃) := by
    refine ⟨hZ.aemeasurable, ?_⟩
    rw [paired_eq hp.1 (cone_ordered p _), cone_field hp]; rfl
  have hr : PathOf p.q (coneWord p d₂) H (fun g => shift (id g) (-(d₃ - d₂))) (path₂ p d₂ d₃) := by
    refine ⟨(hm2.prodMk hsh).aemeasurable, ?_⟩
    have h3 : Measurable fun f : HField => (graphPath p.q (coneWord p d₂) f, f) :=
      (N15_6.fieldGraph_graphPath hp.1 (cone_ordered p _)).1.prodMk measurable_id
    rw [paired_eq hp.1 (cone_ordered p _), cone_field hp, ← cone_shift hp d₂ d₃]
    exact (Measure.map_map h3 hsh).symm
  obtain ⟨⟨K, hK, hKr⟩, -⟩ := N5_3Fin.n5_3 H hP p.q (d₃ - d₂) ⟨hp.1, hk.le⟩ (by linarith) (coneWord p d₃) (coneWord p d₂)
    (cone_legal hp (h0.trans h1) h2) (cone_legal hp h0 (h1.trans h2)) (fun x hx => by
      rw [cone_off hp d₂ d₃ x hx]; ring) (fun h4 => absurd h4 hk.ne) id (path₃ p d₃) (path₂ p d₂ d₃) hl hr
  have g1 := N73_1Fin.given_map_right hK measurable_fst
  have g2 := N73_1Fin.given_map_right (N29_8Plane.given_of_disint hZ hdis) hm2
  have g3 := N27_1Fin.given_unique g1 g2 (N24_2Fin.stdAe_std _)
  have g4 := N22_1Fin.ae_map_of_ae' (p := fun c => (K c).map Prod.fst = (Q c).map (path₂ p d₂ d₃)) hm3
    (N24_2Fin.stdAe_std H) (N24_2Fin.stdAe_std _) g3
  filter_upwards [g4, hKr] with c h5 h6
  rw [← h5]
  exact traversal_of_holder hp.1 (fun x hx => N7_1.cum_adj_right _ _ hx) h6.1

end IGBlueprint.Lib.N29_9Fin
