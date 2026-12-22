import IGBlueprint.Lib.N43_3FinMirCod
import IGBlueprint.Lib.N43_3FinExc

/-!
# Node 43.3: the ray in the mirrored field

`mirrorStep`: the step `MirrorStep`. The codes of the mirrored field at the levels are the mirrored codes (`cod_half`), so the limit
path is the mirrored limit path (`limit_map`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N28_4Fin (sd good)

/-- **The ray in the mirrored field.** -/
theorem mirrorStep : MirrorStep := by
  intro k θ b b' z hk hb hb' hz _ hv
  have hz' : -star z ∈ H := sigma_H hz
  have hT : AEMeasurable flip b.law := meas_flip.aemeasurable
  have hlaw : b.law.map flip = b'.law := law_flip hb hb' hv
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂b'.law, p g) → ∀ᵐ h ∂b.law, p (flip h) := fun hp => by
    rw [← hlaw] at hp
    exact ae_of_ae_map hT hp
  obtain ⟨j, hD, hcov, -⟩ := exists_levels hz
  have hD' : Levels (fun n => lev (n + j)) (-star z) :=
    ⟨fun n => (Mir.mw_lev (n + j) z).2 (hD.mem n), hD.conn, hD.step, hD.inH⟩
  filter_upwards [ae_reads (θ := θ) hk hb hz lev_conn lev_step lev_in, Mir.cod_half hk hb z (θ * (sd k).σ),
    ae_fine_half (θ := θ) hk hb hz, land k θ b z hk hb hz,
    pull (ae_reads (θ := -θ) hk hb' hz' lev_conn lev_step lev_in), pull (ae_fine_half (θ := -θ) hk hb' hz'),
    pull (land k (-θ) b' (-star z) hk hb' hz')] with h a1 a2 a3 ⟨q, hq, a4⟩ b1 b3 ⟨q', hq', b4⟩
  refine limit_map N1_1.iso_mirror hz hz' a3 b3 hq hq' a4 b4 hD hD' hcov hcov (fun n => a1 (n + j) (hD.mem n))
    (fun n => b1 (n + j) (hD'.mem n)) fun n => ?_
  have e1 := a2 (n + j) (hD.mem n)
  rw [← neg_mul] at e1
  exact e1.symm

end IGBlueprint.Lib.N43_3Fin
