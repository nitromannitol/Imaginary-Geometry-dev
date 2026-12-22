import IGBlueprint.Lib.N54_2FinDefs
import IGBlueprint.Lib.N15_4Fin
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N49_3FinSpl
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N29_8FinLens
import IGBlueprint.Lib.N29_8FibCone
import IGBlueprint.Lib.N54_1FinMatch

/-!
# Node 54.2: a set of contacts is hit by the chord of a lens

`hit_core`: a compact set of contacts near a point `y` of the right half line, which is hit with positive probability by
the added chord of 54.1 in the coordinate at `y`, is hit with positive probability by the chord of the whole lens (15.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib

theorem cone_legal' {p : Seed} (hp : p.good) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r) : (coneWord p d).legal :=
  N29_8Fib.cone_legal hp ⟨h0, h1⟩

/-- **From the added chord at `y` to the chord of the lens.** -/
theorem hit_core {p : Seed} (hp : p.good) (hk : p.q < 4) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r) (h2 : d < 2 * lam p.q)
    {F : ℂ → ℂ} {y r R : ℝ} (hr : r ∈ Ioo 0 R) (hRy : R < y)
    (hc : ContinuousOn (fun z => F (y + z)) (closure (halfDisk R))) (hi : InjOn (fun z => F (y + z)) (closure (halfDisk R)))
    {C : Set ℂ} (hC : IsCompact C) (hCr : C ⊆ (fun z => F (y + z)) '' (Complex.ofReal '' Ioo (-r) r))
    (hCp : ∀ z ∈ Ioo (-r) r, F (y + (z : ℂ)) ∈ C → 0 < z)
    (hit : 0 < adjLaw p.q (-(d / lam p.q)) (d / lam p.q - 2) {X | ∃ t ∈ Ioo (0 : ℝ) 1,
      (X.part 0 t).trace ⊆ pt '' ball 0 r ∧ F (y + value (X.run t)) ∈ C}) :
    0 < chordal p.q (coneWord p d) {c | ∃ t ∈ unitInterval, ∃ x : ℝ, 0 < x ∧ c.run t = realPt x ∧ F x ∈ C} := by
  have hR : 0 < R := hr.1.trans hr.2
  have hy : 0 < y := hR.trans hRy
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have hrd : ∀ z : ℝ, z ∈ Icc (-r) r → (z : ℂ) ∈ closure (halfDisk R) := fun z hz =>
    N54_1Fin.real_mem_halfDisk hR ((abs_le.2 hz).trans hr.2.le)
  -- the set of the positions
  set E : Set ℝ := (fun z : ℝ => y + z) '' (Icc (-r) r ∩ (fun z : ℝ => F (y + (z : ℂ))) ⁻¹' C) with hE
  have hcr : ContinuousOn (fun z : ℝ => F (y + (z : ℂ))) (Icc (-r) r) :=
    hc.comp Complex.continuous_ofReal.continuousOn hrd
  have hEc : IsCompact E := by
    refine (IsCompact.of_isClosed_subset isCompact_Icc (hcr.preimage_isClosed_of_isClosed isClosed_Icc hC.isClosed)
      inter_subset_left).image (by fun_prop)
  have hin : ∀ z ∈ Icc (-r) r, F (y + (z : ℂ)) ∈ C → z ∈ Ioo 0 r := fun z hz hzC => by
    obtain ⟨_, ⟨z', hz', rfl⟩, he⟩ := hCr hzC
    have h3 : z' = z := Complex.ofReal_injective (hi (hrd z' (Ioo_subset_Icc_self hz')) (hrd z hz) he)
    subst h3
    exact ⟨hCp z' hz' hzC, hz'.2⟩
  have hEs : E ⊆ Ioo y (y + r) := by
    rintro _ ⟨z, ⟨hz, hzC⟩, rfl⟩
    have := hin z hz hzC
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hhit : 0 < inChart (translate y) (adjLaw p.q (-d / lam p.q) (d / lam p.q - 2)) {c | hitsWithin E (closedBall (y : ℂ) r) c} := by
    rw [neg_div]
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply (N61_1.measurable_cmap (N5_2.continuous_translate (y : ℂ))).aemeasurable _)
    have htr : ∀ᵐ X ∂adjLaw p.q (-(d / lam p.q)) (d / lam p.q - 2), X.trace ⊆ closure half :=
      N3_2.ae_trace hp.1 (N3_2.ordered_adj _ _)
    refine hit.trans_le (measure_mono_ae ?_)
    filter_upwards [htr] with X hX hXt
    obtain ⟨t, ht, h3, h4⟩ := hXt
    have ht' := Ioo_subset_Icc_self ht
    rw [N49_3Fin.trace_part X ht'] at h3
    have hcc : ContinuousOn (translate (y : ℂ) ∘ X.run) unitInterval :=
      (N5_2.continuous_translate _).comp_continuousOn (N5_2Fin.continuousOn_run X)
    obtain ⟨s, hs, hse, hsu⟩ := (N5_2Fin.fol_run hcc).1 t ht'
    obtain ⟨z, hz, hze⟩ := h3 ⟨t, ⟨ht'.1, le_rfl⟩, rfl⟩
    have hzH : 0 ≤ z.im := N1_1.mem_closure_half (by rw [show pt z = X.run t from hze]; exact hX ⟨t, ht', rfl⟩)
    rw [← hze] at h4
    have h4' : F (y + z) ∈ C := h4
    have hzc : z ∈ closure (halfDisk R) :=
      N54_1Fin.cdisk_sub hr.1 hr.2.le ⟨hzH, (mem_ball_zero_iff.1 hz).le⟩
    obtain ⟨_, ⟨z', hz', rfl⟩, he⟩ := hCr h4'
    have h5 : (z' : ℂ) = z := hi (hrd z' (Ioo_subset_Icc_self hz')) hzc he
    subst h5
    refine ⟨s, hs, ⟨y + z', ⟨z', ⟨Ioo_subset_Icc_self hz', h4'⟩, rfl⟩, ?_⟩, ?_⟩
    · show realPt (y + z') = (Curve.ofFun (translate (y : ℂ) ∘ X.run)).run s
      rw [hse, Function.comp_apply, ← hze]
      show pt ((y + z' : ℝ) : ℂ) = pt ((z' : ℂ) + y)
      congr 1; push_cast; ring
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨u', hu', hue⟩ := hsu u hu
      obtain ⟨w, hw, hwe⟩ := h3 ⟨u', hu', rfl⟩
      refine ⟨w + y, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact (mem_ball_zero_iff.1 hw).le
      · show pt (w + y) = (Curve.ofFun (translate (y : ℂ) ∘ X.run)).run u
        rw [hue, Function.comp_apply, ← hwe]; rfl
  have hpos : ∀ z ∈ Icc (y - r) (y + r), 0 < z := fun z hz => by linarith [hz.1, hr.2]
  have hmk : (coneWord p d).marks ⊆ {0} := (N6_3Nest.adj_marks _ _).subset
  have key := N15_4Fin.n15_4_of N4_1Final.n4_1 p.q d y r ⟨hp.1, hk⟩ hy hr.1 (coneWord p d) (cone_legal' hp h0 h1)
    ⟨h0, h2⟩ (by
      rw [Set.disjoint_right]
      rintro z hz hz'
      have h3 := hpos z hz'
      rcases hz with rfl | hz
      · exact lt_irrefl _ h3
      · exact h3.ne' (hmk hz)) (fun z hz => by
      rw [N29_8Fin.cone_heights hp]
      show (if z < 0 then _ else _) = _
      rw [ite_eq_right (not_lt.2 (hpos z hz).le)]; ring) E hEc hEs hhit (r + 1) (by linarith)
  refine key.trans_le (measure_mono ?_)
  rintro c ⟨t, ht, ⟨e, he, hte⟩, -⟩
  have h3 := hEs he
  obtain ⟨z, ⟨hz, hzC⟩, rfl⟩ := he
  refine ⟨t, ht, y + z, hy.trans h3.1, hte.symm, ?_⟩
  push_cast
  exact hzC

end IGBlueprint.Lib.N54_2Fin
