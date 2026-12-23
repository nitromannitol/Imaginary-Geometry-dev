import IGBlueprint.Lib.N72_6FinGraE
import IGBlueprint.Lib.N72_6FinGraH

/-!
# Node 72.6, `GraphStep`: a cell on one fibre

`cell_of`: on a fibre of the banks the piece in a disk is the graph path of the field of its cell, from `MeanStep`. It holds for every good profile with `a₀ ≤ r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC)

theorem cell_of (hM : MeanStep) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {r : Ω → Radial}
    {g : Ω → DiskField} {T₀ : Ω → HField} {N : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0} {ℋ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → HField} {Z : BankPair}
    {J : Measure Ω} (hs : Function.Injective s) (hd : DenseRange s) (f : CFib p r g T₀ N s ℋ M Z J) {C : Chamber} (hC : C ∈ Z.disks) {d : RoundCell}
    (hv : Cell p Z C d) (hL : HasLawOn J (fun ω => cellField p d ((r ω), g ω)) ((d.b.innerWord p.K).field p.K)) :
    ∀ᵐ ω ∂J, C.piece (liftC (tr (r ω))) = (graphPath p.K (d.b.innerWord p.K) (cellField p d ((r ω), g ω))).map (d.f ∘ exchange) := by
  have hJ := f.prob
  have hK : 4 < p.K := hp.1
  obtain ⟨x₀, hx₀⟩ := f.shp
  have hF := N15_7Fin.chart_exchange hv.fits.1
  obtain ⟨G, W, n, 𝒦, M', D, hG, hGr, k, j⟩ := hM p hp hr Ω r g T₀ N s ℋ M Z J hs hd f C hC d hv hL
  have hO := (oba_of (r := fun ω => tr (r ω)) f.path (hG.mono fun ω hω => hGr hω) hF hs hd).mono hGr hG
  have hmeas : Measurable fun ω => cellField p d ((r ω), g ω) := by
    have h1 := (meas_cell hx₀ hC hv.fits hv.ground).comp ((measurable_const (a := (default : Radial))).prodMk f.fld)
    exact h1
  have hloc := N7_1F.locInt_mean p.K (d.b.innerWord p.K)
  have hgff : GFF J (fun ω => cellField p d ((r ω), g ω)) ((d.b.innerWord p.K).mean p.K) := by
    refine N22_1Fin.gff_map (h := id) (P := gffLaw hWin ((d.b.innerWord p.K).mean p.K)) hloc (N25_2.gff_gffLaw N7_1F.hWin_adm hloc) hJ hmeas ?_
    rw [Measure.map_id]; exact hL.2
  have hgr := hO.graph k j (by linarith) (fun e => ?_) hgff
  · filter_upwards [hgr, hG] with ω ⟨Y, g1, g2, g3⟩ g4
    rw [g3]
    exact pieceStep (hGr g4).1 hF g1 g2
  · have h1 : -2 < (d.b.innerWord p.K).cum e 0 := hv.legal.2 e 0 le_rfl
    have h2 : (d.b.innerWord p.K).cum e 0 ≤ p.K / 2 - 4 := hv.cum e 0 le_rfl
    exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N72_6Fin.Gra
