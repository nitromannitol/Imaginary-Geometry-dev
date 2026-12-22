import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_3_AnnularLimit
import IGBlueprint.Lib.N27_3_SideComponent
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem seed_list {X : Type} [MeasurableSpace X] {K : X → Set ℂ}
    (hk : ∀ x, IsClosed (K x))
    (hu : ∀ A : Set ℂ, IsCompact A → MeasurableSet {x | A ⊆ (K x)ᶜ})
    {p : X → ℂ} (hp : Measurable p) {U : Window} {z : ℕ → ℂ}
    (hd : denseList U (fun j : ℕ => z (j+1))) :
    ∃ i : ℕ × ℕ → X → ℕ → ℕ, (∀ j, Measurable (i j)) ∧
      ∀ x a s T, K x = Passage.earlier a T → p x = a.pos s →
        a.isolatedIn (a.I ∩ Iic T) s → s < T → a.pos s ∈ points U →
        (∃ F : Flattening, F.straight a s) →
        ∃ j, Function.Injective (z ∘ i j x) ∧ (∀ n, i j x n ≠ 0) ∧
          a.approaching s .left (z ∘ i j x) := by
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis ℂ
  have hBo : ∀ n, IsOpen (B n) := fun n => hB.isOpen ⟨n, rfl⟩
  have ho : ∀ n x, IsOpen (B n ∩ (K x)ᶜ) := fun n x => (hBo n).inter (hk x).isOpen_compl
  have hm : ∀ n (A : Set ℂ), IsCompact A → MeasurableSet {x | A ⊆ B n ∩ (K x)ᶜ} := by
    intro n A hA
    by_cases h : A ⊆ B n
    · have he : {x | A ⊆ B n ∩ (K x)ᶜ} = {x | A ⊆ (K x)ᶜ} := by
        ext x
        exact ⟨fun hx => hx.trans inter_subset_right, fun hx => subset_inter h hx⟩
      rw [he]
      exact hu A hA
    · have he : {x | A ⊆ B n ∩ (K x)ᶜ} = (∅ : Set X) := by
        ext x
        exact ⟨fun hx => (h (hx.trans inter_subset_left)).elim, fun hx => hx.elim⟩
      rw [he]
      exact MeasurableSet.empty
  have H : ∀ j : ℕ × ℕ, ∃ i : X → ℕ → ℕ, Measurable i ∧ ∀ x,
      let C := connectedComponentIn (B j.1 ∩ (K x)ᶜ) (z (j.2+1))
      z (j.2+1) ∈ B j.1 ∩ (K x)ᶜ → p x ∉ B j.1 ∩ (K x)ᶜ → p x ∈ closure C →
      C ⊆ closure (range fun j : ℕ => z (j+1)) →
      Function.Injective (z ∘ i x) ∧ (∀ n, i x n ≠ 0) ∧
      (∀ n, z (i x n) ∈ C) ∧ Tendsto (z ∘ i x) atTop (𝓝 (p x)) :=
    fun j => annular_limit (ho j.1) (hm j.1) hp (z (j.2+1)) z
  choose f hf hspec using H
  refine ⟨f, hf, fun x a s T hK hpx hiso hsT hmem hF => ?_⟩
  obtain ⟨F, hF⟩ := hF
  obtain ⟨V, hV, hVo, hsV⟩ := _root_.eventually_nhds_iff.1 (real_window hiso hsT hF)
  have hUo : IsOpen (points U) := U.isOpen
  obtain ⟨W, ⟨n, rfl⟩, hsB, hBV⟩ :=
    hB.mem_nhds_iff.1 ((hVo.inter hUo).mem_nhds ⟨hsV, hmem⟩)
  have hBd : B n ⊆ closure (range fun j : ℕ => z (j+1)) :=
    (hBV.trans inter_subset_right).trans hd.2
  have hr : ∀ w ∈ B n, w ∈ K x ↔ (F.F w).im = 0 := by
    intro w hw
    rw [hK]
    exact hV w (hBV hw).1
  obtain ⟨b, ⟨m, rfl⟩, hbV, hcl, hpos⟩ := side_component hF (hBo n) hsB (hk x) hr hBd
  have hsK : p x ∈ K x := by
    rw [hpx, hK]
    exact subset_closure (mem_image_of_mem a.pos hiso.2.1)
  obtain ⟨hinj, hne, hC, hlim⟩ := hspec (n,m) x hbV (fun h => h.2 hsK) (by rw [hpx]; exact hcl)
    ((connectedComponentIn_subset _ _).trans (inter_subset_left.trans hBd))
  refine ⟨(n,m), hinj, hne, ?_, F, hF, Eventually.of_forall fun k => ?_⟩
  · rw [← hpx]
    exact hlim
  · have h := hpos _ (hC k)
    show Side.sign .left * (F.F (z (f (n,m) x k))).im < 0
    simp only [Side.sign]
    linarith

end IGBlueprint.Lib.N27_3

