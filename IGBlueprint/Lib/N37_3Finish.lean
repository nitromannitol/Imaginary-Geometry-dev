import IGBlueprint.Lib.N37_3SelectedCore
import IGBlueprint.Lib.N37_3Collar
import IGBlueprint.Lib.N37_3CorrectedEnergy

/-! The mean on the selected cap satisfies the three deterministic requirements
of the inherited kernel. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Laplacian

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.N37_3Ed IGBlueprint.Lib.N37_3Kl
open IGBlueprint.Lib.N37_3Gr IGBlueprint.Lib.N37_3K0 IGBlueprint.Lib.N37_3Gm
open QuantumZipper LQGMetric

theorem carries (d : RootData) (v : ℂ → ℝ) (hd : d.valid v)
    (E : Exhaust d.I) (w : ℕ → ℂ → ℝ) (hw : ∀ j, Cutoff (w j))
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) :
    Carries d v E w := by
  intro j b hc hb s he hs g hg
  let a := stopped b s
  have ha : AllCont a := allCont_stopped hc s
  have h0 : a.W 0 = 0 := by simp [a, hb.2.2.1]
  have ht : lifeT a = s := lifeT_stopped b s
  have hU : Harmonic H (v - d.word.mean d.k) := fun z hz =>
    (hd.2.2.2.2.2.2.1 z hz).sub (N37_3A.harmonic_mean d.word d.k z hz)
  have hUi : Harmonic H ((v - d.word.mean d.k) ∘ (chartS a).2.1) :=
    harmonicOnNhd_comp_holo isOpen_H isOpen_H hU (isConformal_chartS a).1 (isConformal_chartS a).2.1
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · exact ((harmonic_meanK d.k d.word a z hz).add (hUi z hz)).add (hg.1 z hz)
  · intro x hx
    obtain ⟨δ, hδ, hi⟩ := inverse_collar (E.valid j) (E.flat j) hc hb he hs hx
    have hc' : ∀ z ∈ H, ‖z - x‖ < δ →
        w j ((chartS a).2.1 z) = (v - d.word.mean d.k) ((chartS a).2.1 z) ∧
        lapDen (w j) ((chartS a).2.1 z) = 0 := by
      intro z hz hzx
      have hmem := hi z hz hzx
      refine ⟨hwK j _ (E.mem_K le_rfl hmem) (points_subset_H (E.valid j).2.1 hmem), ?_⟩
      rw [lapDen, N37_3Co.laplacian_cutoff_eq_zero hd E hwK j hmem, mul_zero]
    obtain ⟨r, hr, f, hf, hfe, hfo⟩ := hg.reflect (hw j) hU hδ hc'
    refine ⟨r, hr, f, hf, ?_, hfo⟩
    intro z hz
    have hzx : z + x ∈ H := show 0 < (z + x).im by
      simpa using (show 0 < z.im from hz.1)
    have hm := eqOn_meanK_reword (k := d.k) (w := d.word) ha.1.1 ha.1.2 hzx
    rw [ht] at hm
    change f z = corrected d v a g (z + x) - (a.reword d.word s).mean d.k (z + x)
    rw [hfe hz, corrected, hm]
    ring
  · have h := corrected_energy hd ha.1 h0 (hw j) hg
    rw [ht] at h
    exact h

theorem inherited_core (d : RootData) (v : ℂ → ℝ) (hd : d.valid v) : N37_3.Core d v :=
  core_of_deterministic carries d v hd

end IGBlueprint.Lib.N37_3Cy
