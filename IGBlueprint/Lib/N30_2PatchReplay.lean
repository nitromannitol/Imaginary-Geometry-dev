import IGBlueprint.Lib.N30_2GridMeas
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N25_2Cut

/-! Absolute-gauge replay of the actual grid observation from its
labelled record and the fixed restricted field, when the grid lies
inside that fixed window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open IGBlueprint

namespace IGBlueprint.Lib.N30_2PatchReplay

/-- Forming a patch with a fixed domain and variable field is measurable. -/
theorem measurable_patch_mk (V : Window) : Measurable fun T : Fld V => (⟨V,T⟩ : Patch) := by
  refine N2_3.measurable_patch_iff.2 ⟨measurable_const,fun φ => ?_⟩
  by_cases h : tsupport φ ⊆ points V
  · simpa only [Patch.read,if_pos h] using (LQGMetric.measurable_distOn_apply (asTest V φ))
  · simp only [Patch.read,if_neg h]; exact measurable_const

/-- Replay the nth grid patch from the known complement and fixed
localized absolute field. -/
def replay (b : Background) (V : Window) (n : ℕ) (p : Window × Fld V) : Patch :=
  N2_3.resP ⟨V,p.2⟩ (grid b.U (b.wall p.1) n)

theorem measurable_replay (b : Background) (V : Window) (n : ℕ) : Measurable (replay b V n) :=
  N2_3.measurable_resP.comp (((measurable_patch_mk V).comp measurable_snd).prodMk
    ((N30_2GridMeas.measurable_grid b.U n).comp measurable_fst))

/-- On the compact containment event the grid patch exactly agrees
with replay of its restriction from the larger fixed window. -/
theorem replay_eq_germPatch {b : Background} (hb : b.gauge = .absolute) {V : Window} (hVU : V ≤ b.U)
    (n : ℕ) (T : Fld b.U) (A : Window) (hgrid : grid b.U (b.wall A) n ≤ V) :
    replay b V n (A,restrictField V T) = germPatch b T A n := by
  let O := grid b.U (b.wall A) n
  change (⟨V ⊓ O,restrictField (V ⊓ O) (restrictField V T)⟩ : Patch) = ⟨O,b.gauge.localize O T⟩
  rw [inf_eq_right.2 hgrid,hb,Gauge.localize,Gauge.pin]
  congr 1
  rw [N25_2.restrictField_eq hgrid,N25_2.restrictField_eq hVU,N25_2.restrictDist_restrictDist hgrid hVU,
    ← N25_2.restrictField_eq (hgrid.trans hVU)]

end IGBlueprint.Lib.N30_2PatchReplay
