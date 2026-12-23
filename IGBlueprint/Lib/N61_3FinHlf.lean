import IGBlueprint.Lib.N61_3FinCmp
import IGBlueprint.Lib.N61_3FinLoc
import IGBlueprint.Lib.N51_2FinLoc
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N27_6FinFbI
import IGBlueprint.Lib.N37_3Cap

/-!
# Node 61.3, `LocStep` in the half-plane

`loc_half`: for almost every field of the first word, the radial path of the first word and the radial path of the second word for the comparison
field have the same driver as long as the first path stays in the cap and does not cut off the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N37_3Mu
open IGBlueprint.Lib.N51_1Fin.Tre (Av)
export IGBlueprint (radialTarget)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (targetBranch)

variable {g m M K : ℝ} {p : Prm} {w w' : Word} {u : ℂ}

/-- The change of the mean, cut off outside the cap. -/
def cutD (p : Prm) (w w' : Word) (K : ℝ) (z : ℂ) : ℝ := (1 - psi p z) * (w.mean K z - w'.mean K z)

theorem mean_cont (w : Word) (K : ℝ) : ContinuousOn (w.mean K) H :=
  fun z hz => (N37_3A.harmonic_mean w K z hz).1.continuousAt.continuousWithinAt

theorem locInt_cutD (hp : Ok g m M p) : LocallyIntegrableOn (cutD p w w' K) (points hWin) :=
  ContinuousOn.locallyIntegrableOn (((continuous_const.sub (psi_smooth hp).continuous).continuousOn).mul
    ((mean_cont w K).sub (mean_cont w' K))) QuantumZipper.isOpen_H.measurableSet

/-- The two fields agree in the cap of the radius `R + 1`. -/
theorem agree_cap (hp : Ok g m M p) (h : HField) :
    restrictField (pNest p).middle.inside h = restrictField (pNest p).middle.inside (h - regular hWin (cutD p w w' K)) := by
  have hle := N37_3.inside_le_hWin (pNest_valid hp).1.2.1
  have h0 := N37_3Ed.restrict_sub_regular_eq hle (g₁ := fun _ => 0) locallyIntegrableOn_zero (locInt_cutD (w := w) (w' := w') (K := K) hp)
    (fun z hz => by
      have h1 : pt z ∈ onSphere (tCap p.1 (eps p) p.2.2.2 ((p.2.2.1 : ℝ) + 1)).inside := ⟨z, hz, rfl⟩
      rw [tCap_inside (eps_pos hp).ne', N6_3Nest.onSphere_hCap] at h1
      obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h1
      rw [shS_pt] at he
      have h2 : gF p y = z := OnePoint.coe_injective he
      have h3 : ‖gG p z‖ < p.2.2.1 + 1 := by rw [← h2, gG_gF hp]; exact mem_ball_zero_iff.1 hy.2
      unfold cutD
      rw [psi_one h3.le, sub_self, zero_mul]) h
  rwa [N25_2.regular_zero, sub_zero] at h0

theorem branch_int' {K : ℝ} {w : Word} {u : ℂ} (hu : u ∈ H) (g : HField) :
    targetBranch K w (pt u) g = (radialTarget K w u g).path.map (diskToHalf u) := by
  have h1 : pt u ≠ pt 0 := fun h => ne_of_gt (show 0 < u.im from hu) (by rw [OnePoint.coe_injective h]; rfl)
  have h2 : pt u ≠ pole := OnePoint.coe_ne_infty u
  unfold targetBranch
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
  rfl

/-- **The comparison in the half-plane.** -/
theorem loc_half (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hw' : w'.branching K) (hb : Bw g m M w) (hb' : Bw g m M w')
    (hp : Ok g m M p) (hu : u ∈ H) :
    ∀ᵐ h ∂w.field K, ∀ T : ℝ≥0, (∀ t < T, Av pole (pt u) (((radialTarget K w u h).arc t).map (diskToHalf u))) →
      (∀ t < T, Disjoint (((radialTarget K w u h).arc t).map (diskToHalf u)).trace (pNest p).inner.edge.trace) →
      ∀ t ≤ T, (radialTarget K w u h).W t = (radialTarget K w' u (h - regular hWin (cutD p w w' K))).W t := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hmeas : Measurable fun h : HField => h - regular hWin (cutD p w w' K) := N27_6Fin.measurable_sub_reg _
  have hpr : Measurable fun h : HField => (h, h - regular hWin (cutD p w w' K)) := measurable_id.prodMk hmeas
  have hle := N37_3.inside_le_hWin (pNest_valid hp).1.2.1
  have : StandardBorelSpace (Fld (pNest p).middle.inside) := LQGMetric.standardBorelSpace_distOn _
  have hlaw := cmp_law hb hb' hp K
  have hJ2 : (w.field K).map (fun h => h - regular hWin (cutD p w w' K)) ≪ w'.field K := hlaw.1
  have hseg := same_segment (pNest_valid hp).1 hK0 (N5_2.ready_of_legal hw.1) (N5_2.ready_of_legal hw'.1)
    (match_words hb hb' K (pNest p) (Ioo_subset_Icc_self.trans (pNest_valid hp).2)) ((w.field K).map fun h => (h, h - regular hWin (cutD p w w' K)))
    (by rw [Measure.map_map measurable_fst (hpr)]; exact (Measure.map_id (μ := w.field K)).le.absolutelyContinuous)
    (by rw [Measure.map_map measurable_snd (hpr)]; exact hJ2)
    ((ae_map_iff (hpr).aemeasurable (measurableSet_eq_fun
      ((N37_3.measurable_restrictField hle).comp measurable_fst) ((N37_3.measurable_restrictField hle).comp measurable_snd))).2
      (Eventually.of_forall fun h => agree_cap hp h))
  have hseg' := ae_of_ae_map (hpr).aemeasurable hseg
  have huS : pt u ∈ closure half := subset_closure ⟨u, hu, rfl⟩
  have hup : pole ≠ pt u := OnePoint.infty_ne_coe u
  have hs1 := N51_1Fin.Tre.split_ae h35 hK hw N1_1.pole_mem_closure_half huS hup
  have hs2 := ae_of_ae_map hmeas.aemeasurable (hJ2.ae_le (N51_1Fin.Tre.split_ae h35 hK hw' N1_1.pole_mem_closure_half huS hup))
  have hr1 := N51_1Fin.Tre.start_ae h35 hK hw hu
  have hr2 := ae_of_ae_map hmeas.aemeasurable (hJ2.ae_le (N51_1Fin.Tre.start_ae h35 hK hw' hu))
  filter_upwards [hseg', hs1, hs2, hr1, hr2] with h a1 a2 a3 a4 a5 T hav hd
  rw [N51_2Fin.branch_pole, branch_int' hu] at a2 a3
  exact arcs_same hu a4.1 a5.1 (by rw [a4.2, a5.2]; rfl) a2.symm a3.symm a1 hav hd

end IGBlueprint.Lib.N61_3Fin
