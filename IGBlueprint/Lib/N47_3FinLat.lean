import IGBlueprint.Lib.N47_3FinDefs
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N47_2FinAsm
import IGBlueprint.Lib.N47_2FinFuse
import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N43_1FinHalf

/-!
# Node 47.3: late tips exist

`tip_facts`: the tip of an available candidate is the end of its cut and lies in the disc, away from the target. `lateStep`: for `8 ≤ K` the
radial path runs to `0` without a full fusion, so the tips of a comparison family come arbitrarily close to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ}

theorem exists_seeds : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨Complex.I, by
  show (0 : ℝ) < Complex.I.im; simp⟩

/-- **The cut of an available candidate ends at its tip.** -/
theorem cut_finish {d : Candidate} {g : HField} (hu : u ∈ H) (hd : d.valid K w) (hs : N47_2Fin.Slit (d.slit K w g) (d.walks K w g))
    (hc : comparison d K w u g) : (cut d K w u g).finish = d.tip K w u g := by
  have htip : ((d.slit K w g).state.past.map (d.place u)).finish = d.tip K w u g :=
    (N59_2Fin.map_facts' N47_2Fin.compact_chalf hs.geo.sub (N47_2Fin.placeStep d u hu hd.1 hd.2.1).1).2.1
  have h1 : d.tip K w u g ∈ (boundary d K w u g).trace := htip ▸ hc.1.2.2.1
  obtain ⟨t, ht, h2⟩ := h1
  have h3 := N19_3Fin.run_first (c := boundary d K w u g) (F := {d.tip K w u g}) isClosed_singleton ht (mem_singleton_iff.2 h2)
  exact (run_part_one _ _ _).trans h3

theorem lateStep : LateStep := by
  intro h35 h47 K w u B hK hw hu hB
  have hK4 : 4 < K := by linarith
  obtain ⟨z, hz⟩ := exists_seeds
  obtain ⟨-, B', -, -, h2⟩ := h47 K w u z B hK4 hw hu hz hB.1 hB.2.1
  have h3 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → N47_2Fin.Slit (d.slit K w g) (d.walks K w g) :=
    (ae_ball_iff hB.1).2 fun d hd => N47_2Fin.slitStep K w d hK4 hw (hB.2.1 d hd)
  filter_upwards [hB.2.2, h2, h3, N47_2Fin.radial_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK4 hw hu] with g a1 a2 a3 a4 N hN
  have hl : Tendsto (fun t => pt ((radialTarget K w u g).tip t)) atTop (𝓝 (pt 0)) :=
    (OnePoint.continuous_coe.tendsto _).comp a4.1.lim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually_mem hN)
  obtain ⟨v, hv, d, hd, hr⟩ := a1 T (T + 1) (by simp) fun s _ => a4.2.1 hK s
  refine ⟨d, hd, hr.1, ?_⟩
  have h4 := cut_finish hu (hB.2.1 d hd) (a3 d hd hr.1) (a2 d (Or.inl hd) hr.1).1
  rw [← h4, ← hr.2, a4.1.arc_finish]
  exact hT v hv.1.le

end IGBlueprint.Lib.N47_3Fin
