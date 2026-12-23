import IGBlueprint.Lib.N40_4FinGch
import IGBlueprint.Lib.N40_4FinWrd
import IGBlueprint.Lib.N29_9FinKer
import IGBlueprint.Lib.ExtMillerWuGr
import IGBlueprint.Lib.N14_1

/-!
# Node 40.4: independent blocks, and the law in a pocket on the right

`indep_blocks`: independence in two levels. `pocket_gap_law`: the field in a right pocket of the crossing of the upper wall has
the law `gapHeights` after the shift by `-(3π/2) σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_9Fin IGBlueprint.Lib.N29_8Fin

/-- **Independence in two levels.** -/
theorem indep_blocks {Ω A B ι κ : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [Fintype ι] [Fintype κ]
    [DecidableEq ι] {J : Measure Ω} [IsProbabilityMeasure J] {X : ι → Ω → A} (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X J)
    {g : κ → A → B} (hg : ∀ k, Measurable (g k)) (s : κ → ι)
    (h : ∀ i, iIndepFun (fun k : {k // s k = i} => g k.1) (J.map (X i))) :
    iIndepFun (fun k => g k ∘ X (s k)) J := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hs
  -- one set for each index
  let S : κ → Set B := fun k => if k ∈ T then sets k else univ
  have hS : ∀ k, MeasurableSet (S k) := fun k => by
    by_cases hk : k ∈ T
    · simp only [S, ite_eq_left hk]; exact hs k hk
    · simp only [S, ite_eq_right hk]; exact MeasurableSet.univ
  have e1 : (⋂ k ∈ T, (g k ∘ X (s k)) ⁻¹' sets k) = ⋂ i ∈ (Finset.univ : Finset ι), X i ⁻¹' (⋂ k : {k // s k = i}, g k.1 ⁻¹' S k.1) := by
    ext x
    simp only [mem_iInter, mem_preimage, Function.comp_apply, Finset.mem_univ, forall_true_left, Subtype.forall]
    constructor
    · rintro hx i k rfl
      by_cases hk : k ∈ T
      · simp only [S, ite_eq_left hk]; exact hx k hk
      · simp only [S, ite_eq_right hk]; exact mem_univ _
    · intro hx k hk
      have := hx _ k rfl
      simpa only [S, ite_eq_left hk] using this
  have hm : ∀ i, MeasurableSet (⋂ k : {k // s k = i}, g k.1 ⁻¹' S k.1) := fun i => MeasurableSet.iInter fun k => hg _ (hS _)
  rw [e1, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI) Finset.univ fun i _ => hm i]
  have e2 : ∀ i, J (X i ⁻¹' ⋂ k : {k // s k = i}, g k.1 ⁻¹' S k.1) = ∏ k : {k // s k = i}, J ((g k.1 ∘ X (s k.1)) ⁻¹' S k.1) := fun i => by
    rw [← Measure.map_apply (hX i) (hm i)]
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h i)) Finset.univ (sets := fun k => S k.1) fun k _ => hS _
    simp only [Finset.mem_univ, iInter_true] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Measure.map_apply (hX i) (hg _ (hS _)), k.2]; rfl
  simp_rw [e2]
  have e3 := Fintype.prod_fiberwise s fun k => J ((g k ∘ X (s k)) ⁻¹' S k)
  have e4 : ∏ k, J ((g k ∘ X (s k)) ⁻¹' S k) = ∏ k ∈ T, J ((g k ∘ X (s k)) ⁻¹' sets k) := by
    rw [← Finset.prod_subset (Finset.subset_univ T) fun k _ hk => by
      simp only [S, ite_eq_right hk, preimage_univ, measure_univ]]
    exact Finset.prod_congr rfl fun k hk => by simp only [S, ite_eq_left hk]
  rw [← e4, ← e3]

variable {p : Seed} {c : Curve} {v : Pocket}

theorem cone_marks (d : ℝ) : (coneWord p d).marks = {0} := by
  show insert (0 : ℝ) (range (coneWord p d).xL ∪ range (coneWord p d).xR) = {0}
  refine subset_antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
  rintro x (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact h
  · fin_cases i; rfl
  · fin_cases i; rfl

theorem lp_eq (hq : 0 < p.q) : lam p.q - lp p.q = π * chi p.q / 2 := by
  have hs : 0 < √p.q := Real.sqrt_pos.2 hq
  have hs2 : √p.q * √p.q = p.q := Real.mul_self_sqrt hq.le
  have e : √(16 / p.q) = 4 / √p.q := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show π / √p.q - π / √(16 / p.q) = π * (2 / √p.q - √p.q / 2) / 2
  rw [e]
  field_simp
  nlinarith

open scoped Classical in
/-- **The law in a pocket.** -/
theorem pocket_gap_law (hp : p.good) (hk : p.q < 4) (h0 : 0 < π * p.σ) (h1 : π * p.σ < p.r) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hF : PocketFields p.q (coneWord p (π * p.σ)) c μ) (hG : N5_3Fin.Good c) (hv : v.ofChord c) (hs : v.side = .right) :
    HasLawOn μ (fun f => shift (v.inPocket p.q f) (-(3 * π / 2 * p.σ))) (gapHeights p.q).law := by
  have hl := cone_legal hp h0 h1
  have B := pocket_maps hG hv hs
  have g1 := N14_1.gff_boundary_shift (hF.1 v ⟨hv, .inr (.inl hl)⟩) (-(3 * π / 2 * p.σ))
  have hch : v.changes (coneWord p (π * p.σ)) = (((gapHeights p.q).changes : Finset ℝ) : Set ℝ) := by
    show insert (0 : ℝ) {x | x ∈ v.side.ray ∧ v.atReal x ∈ (coneWord p (π * p.σ)).marks} = ((({0} : Finset ℝ)) : Set ℝ)
    rw [Finset.coe_singleton, cone_marks]
    refine subset_antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
    rintro x (h | ⟨h, h'⟩)
    · exact h
    · rw [hs] at h
      exact absurd h' (B.right x (N29_7Fin.mem_ray.1.1 h)).2.1.ne'
  rw [hch] at g1
  have g2 : InteractingSLE.IsGFFWithBoundaryData μ (fun f => shift (v.inPocket p.q f) (-(3 * π / 2 * p.σ)))
      (gapHeights p.q).value (((gapHeights p.q).changes : Finset ℝ) : Set ℝ) := by
    refine InteractingSLE.WangWu.isGFFWithBoundaryData_congr (fun x hx => ?_) g1
    have hx0 : x ≠ 0 := fun h => hx (by rw [h]; show (0 : ℝ) ∈ ((({0} : Finset ℝ)) : Set ℝ); simp)
    have e := lp_eq hp.1
    have hσ : p.σ = chi p.q := rfl
    show (if x ∈ v.side.ray then (coneWord p (π * p.σ)).heights p.q (v.atReal x) else v.side.sign * lam p.q) + _ =
      (if x < 0 then lp p.q else -lp p.q) - π * chi p.q
    rw [hs, N29_8Fin.cone_heights hp]
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_right fun hr => (N29_7Fin.mem_ray.1.1 hr).not_gt h, ite_eq_left h, hσ]
      show 1 * lam p.q + _ = _
      linarith
    · rw [ite_eq_left (N29_7Fin.mem_ray.1.2 h), ite_eq_right h.not_gt, hσ]
      show (if v.atReal x < 0 then _ else -lam p.q + π * chi p.q) + _ = _
      rw [ite_eq_right (B.right x h).2.1.not_gt]
      linarith
  exact ⟨g2.1.aemeasurable, ExtMillerWu.map_field ⟨hp.1, hk⟩ (heights_valid p.q) g2⟩

end IGBlueprint.Lib.N40_4Fin
