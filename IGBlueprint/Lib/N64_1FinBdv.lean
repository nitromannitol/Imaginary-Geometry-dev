import IGBlueprint.Lib.N64_1FinDefs
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N28_3BoundaryCutoffs
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N76_1FinAreaEnd

/-!
# Node 64.1: the boundary value of the unsigned field (`HeightStep`)

`bv_root` is an ADAPTED COPY of `N63_1Fin.bv_ae` for a constant mean. The law of the unsigned field given the past is the law of
its side (`N51_1Fin.lawStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib

theorem bv_const (c : ℝ) : ∀ᵐ h ∂gffLaw hWin (fun _ => c), boundaryValue h univ c := by
  have h1 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => c) (points hWin) := InnerProductSpace.harmonicOnNhd_const c
  have hL : LocallyIntegrableOn (fun _ : ℂ => c) (points hWin) := continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet
  have h3 := (N25_2.gff_iff hL).1 (N25_2.gff_gffLaw N7_1F.hWin_adm hL)
  obtain ⟨E, -, hE1, hE2⟩ := N28_3.exists_boundary_good_set
  have hrep : Represents (regular hWin (fun _ => c)) (points hWin) (fun _ => c) := fun φ hφ => N25_2.regular_apply hL φ
  have hM : HarmonicDist (regular hWin (fun _ => c)) (points hWin) := ⟨_, h1, hrep⟩
  have hP' : IsProbabilityMeasure (gffLaw hWin (fun _ => c)) := h3.1
  filter_upwards [show ∀ᵐ h ∂gffLaw hWin (fun _ => c), h - regular hWin (fun _ => c) ∈ E from hE1 h3.2.2] with h hh
  have h5 := N62_1Fin.bv_of_lim (F := id) (g := fun _ => 0) (A := hWin) (h := h) (M := regular hWin (fun _ => c)) (v := c) (I := univ) le_rfl
    differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const hM (fun t ht => ?_) ?_
  · rwa [N76_1Fin.pullAdd_id fun _ => rfl] at h5
  · refine (tendsto_const_nhds (x := c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [add_zero]
    exact (N26_2.hvalue_eq hWin.isOpen subset_rfl h1 hrep hw).symm
  · rw [N76_1Fin.pullAdd_id fun _ => rfl]
    exact hE2 _ hh

theorem heightStep : HeightStep := by
  intro h35 K w u hK hw hu
  obtain ⟨Z, _, _, ζ, σ, D, hσ, hG, hD, hDσ⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  let B : Side → Set HField := fun s => (toMeasurable (s.rootLaw K) {h | ¬ boundaryValue h univ (s.rootHeight K)})ᶜ
  have hB : ∀ s, MeasurableSet (B s) := fun s => (measurableSet_toMeasurable _ _).compl
  have hB0 : ∀ s : Side, ∀ᵐ h ∂s.rootLaw K, h ∈ B s := fun s =>
    measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact ae_iff.1 (bv_const _))
  have hB1 : ∀ s, ∀ h ∈ B s, boundaryValue h univ (s.rootHeight K) := fun s h hh => by
    by_contra hn; exact hh (subset_toMeasurable _ _ hn)
  have hE : MeasurableSet {p : Z × HField | p.2 ∈ B (σ p.1)} := by
    have : {p : Z × HField | p.2 ∈ B (σ p.1)} = ⋃ s : Side, (σ ⁻¹' {s}) ×ˢ B s := by
      ext p; simp
    rw [this]
    have : Countable Side := Countable.of_equiv Bool ⟨fun b => cond b .left .right, fun s => s.select true false,
      fun b => by cases b <;> rfl, fun s => by cases s <;> rfl⟩
    exact MeasurableSet.iUnion fun s => (hσ (measurableSet_singleton s)).prod (hB s)
  have h1 := N1_1.ae_of_given hG hE (Eventually.of_forall fun z => hB0 (σ z))
  filter_upwards [h1, hD] with g h2 h3
  have h4 := hB1 _ _ h2
  rw [(hDσ g h3).1] at h4
  exact h4

end IGBlueprint.Lib.N64_1Fin
