import IGBlueprint.Lib.N50_2FinRad
import IGBlueprint.Lib.N50_2FinLev
import IGBlueprint.Lib.N36_2FinRad
import IGBlueprint.Lib.N34_5FinTop

/-!
# Node 50.2: the filling of the upper disk projects to the path to the target

`mrk_ae`: for each clean host the filling of the upper disk projects to the branch to the target `d.q`. The branch is complete by `rad_ae`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw geo_ae)
open IGBlueprint.Lib.N49_1Fin (RT)

/-- **The projection of the filling of the upper disk to its target.** -/
theorem mrk_ae (I : Inp) : Every fun d => (upF d).projectsTo half (pt d.q) ((RT d.K d.q d.g).path.map (diskToHalf d.q)) := by
  intro K z L R hK hR
  have hk := flw hK.1
  have h5 : N36_2Fin.Open34_5 := IGBlueprint.Lib.N34_5Fin.n34_5_top I.h342 I.h343 I.h344
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, e3, e4⟩ := exists_pair hk hzw (hR.two i) (hR.two j)
  obtain ⟨e, X, he⟩ := N36_2Fin.radStep I.h343 I.h344 h5 K hK.1 (z j) q L' R' hq hT
  filter_upwards [geo_ae I.h343 I.h344 hk hq hT, he, siteStep I K z L R hK hR, rad_ae I K z L R hK hR] with h G ⟨C, M⟩ hS hr hc
  have S := hS i j hc
  have r := hr i j hc
  have hl : N36_2Fin.Fit (dual K) (L' a h) (R' a h) (hst K z L R h i j).C := by
    rw [e1, e2]; exact ⟨hc.2.1, hc.2.2.1⟩
  have hy : N36_2Fin.At (hst K z L R h i j).C (q a) (z j) (hst K z L R h i j).q := ⟨S.q_mem, by rw [ha]; exact S.q_eq⟩
  have hlt : (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (z j) := by rw [ha]; exact hc.1
  have h6 := M a _ _ hlt hl hy
  have h7 := N36_2Fin.markStep' K _ (z j) q _ _ _ _ _ hK.1 rfl hq G C a _ _ _ hlt hl hy h6
  rw [N49_1Fin.branch_pt S.q_mem, ha, e1] at h7
  exact h7 ⟨r.whole.life, r.whole.valid, r.whole.lim⟩

end IGBlueprint.Lib.N50_2Fin
