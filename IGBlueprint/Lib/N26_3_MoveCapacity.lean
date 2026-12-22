import IGBlueprint.Lib.N26_3_ProperSample

/-! 26.3: translating the set and the domain preserves capacity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

private theorem capacity_move {V W : Window} {a : ℂ} {A B : Set ℂ}
    (hV : points V = (fun w => w + a) ⁻¹' points W) (hB : B = (fun w => w + a) '' A)
    {c : ℝ} :
    (∃ g, plateau B W g 1 ∧ c = energy (points W) g) →
      ∃ g, plateau A V g 1 ∧ c = energy (points V) g := by
  rintro ⟨f, ⟨hsm, hcs, hts, O, hO, hBO, h1⟩, hc⟩
  have hts' : tsupport (fun w => f (w + a)) ⊆ points V := by
    rw [N30_2Around.tsupport_translate, hV]
    exact preimage_mono hts
  refine ⟨fun w => f (w + a), ⟨?_, ?_, hts', (fun w => w + a) ⁻¹' O,
    hO.preimage (by fun_prop), ?_, fun w hw => h1 hw⟩, ?_⟩
  · have hadd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => w + a) :=
      contDiff_id.add contDiff_const
    exact hsm.comp hadd
  · exact hcs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding
  · intro w hw
    exact hBO (hB ▸ mem_image_of_mem _ hw)
  · rw [hc]
    unfold energy
    rw [N30_2Around.energy_of_tsupport hts, N30_2Around.energy_of_tsupport hts',
      N30_2Around.E0_translate]

theorem move_capacity {U : Window} (hu : U ≠ ⊤) (z : ℂ) (K : Set ℂ) :
    capacity U ((fun w : ℂ => w + z) '' K) = capacity (around U z) K := by
  have h1 : points (around U z) = (fun w => w + z) ⁻¹' points U := N30_2Around.points_around hu z
  have h2 : points U = (fun w => w + -z) ⁻¹' points (around U z) := by
    rw [h1]
    ext w
    simp
  have h3 : K = (fun w => w + -z) '' ((fun w => w + z) '' K) := by
    rw [image_image]
    simp
  unfold capacity
  congr 1
  ext c
  exact ⟨capacity_move h1 rfl, capacity_move h2 h3⟩

end IGBlueprint.Lib.N26_3
