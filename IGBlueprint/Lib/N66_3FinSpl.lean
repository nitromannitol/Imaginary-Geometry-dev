import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.N66_3FinTcd
import IGBlueprint.Lib.N66_3FinTim
import IGBlueprint.Lib.N66_1FinMain
import IGBlueprint.Lib.N64_8Fin
import IGBlueprint.Lib.N49_5FinPrR
import IGBlueprint.Lib.N50_2FinBck
import IGBlueprint.Lib.N50_1FinDefs
import IGBlueprint.Lib.N65_4Fin
import IGBlueprint.Lib.N47_4FinLawAsm

/-!
# Node 66.3: the steps and the assembly

The target is `N50_1Fin.Open66_3`, 66.3 in the wording of the shared main. `Fib`: what is used of the law of the field on one fibre of the banks.
* `FibreStep` (random): almost every fibre has these properties.
* `CellStep`: on such a fibre the path in a disk, in the clock of its capacity, collapses onto the graph path of the field of the cell.
* `PieceStep` (not random): then the piece of the lift in the disk is the image of this graph path.
`open66_3_of`: 66.3 from the three steps. The laws and the independence are `N49_5Fin.graphs_gen`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Grows)
open IGBlueprint.Lib.N66_1Fin (Around Arm)
open IGBlueprint.Lib.N64_8Fin (Tra)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

/-- The traversal of the disk `C` in the field `g`. -/
def tra (K : ℝ) (w : Word) (u : ℂ) (C : Chamber) (F : SphereMap) (g : HField) : Tra := Tra.mk (fusedAt K w g u) C F

/-- **What is used of the law `J` of the field on the fibre of the banks `Z`.** `q`: a measurable form of the outward chart on the banks. `T₀`: the
outward mean given the banks. `Mr`: the means given the radial past. `s`: the observed times. -/
structure Fib (K : ℝ) (w : Word) {u : ℂ} (hu : u ∈ H) (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0)
    (Z : BankPair) (J : Measure HField) : Prop where
  prob : IsProbabilityMeasure J
  arm : ∀ Y, Arm u Y → q Y = Y.map (coverOut u)
  tame : N66_1Fin.Tame u Z
  occ : ∃ X, Z.occupiedAt u X
  same : ∀ᵐ g ∂J, geometricBanks K w u g = Z
  path : AEMeasurable (radialTarget K w u) J
  trv : ∀ᵐ g ∂J, ∀ C ∈ Z.disks, ∀ F, StripChart F C.U C.enter C.leave → Trv (radialTarget K w u g) (tra K w u C F g)
  rad : ∀ᵐ g ∂J, let r := radialTarget K w u g
    N51_1Fin.Tame r ∧ Run (w.circular K u) r ∧ r.sealedMeans (w.circular K u) K 0 (w.diskConstant K u) (Mr r) ∧
      ∀ k : (w.circular K u).Idx, ForceEq r.W (r.gap (w.circular K u) k)
  gap : ∀ i, ∀ᵐ g ∂J, ∀ k : (w.circular K u).Idx, (radialTarget K w u g).gap (w.circular K u) k (s i) ∈ Ioo 0 (2 * π)
  ban : AEMeasurable (Bh K w u q T₀) J ∧
    (∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J (Bh K w u q T₀)) J (fun x : HField => cis (x φ)) g =
      charGaussian (signedIn (dual K) (T₀ g) φ) (greenCov (H \ Sb (Bh K w u q T₀ g)) φ φ)) ∧
    ∀ᵐ g ∂J, IsOpen (H \ Sb (Bh K w u q T₀ g)) ∧ HarmonicDist (signedIn (dual K) (T₀ g)) (H \ Sb (Bh K w u q T₀ g))
  ker : ∀ i, ∃ M : HField → HField, Measurable M ∧ AEMeasurable (Jh K w hu q T₀ Mr (s i) M) J ∧
    (∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J (Jh K w hu q T₀ Mr (s i) M)) J (fun x : HField => cis (x φ)) g =
      charGaussian (M g φ) (greenCov (H \ Sj (Jh K w hu q T₀ Mr (s i) M g)) φ φ)) ∧
    ∀ᵐ g ∂J, let y := Jh K w hu q T₀ Mr (s i) M g
      IsOpen (H \ Sj y) ∧ HarmonicDist (M g) (H \ Sj y) ∧
        inheritsOn (H \ Sb y.1.1) (H \ Sj y) (signedIn (dual K) (T₀ g)) (M g) ∧
        inheritsOn (H \ Sr y.1.2) (H \ Sj y) (Ed K hu (Mr (radialTarget K w u g) (s i))) (M g) ∧ Grows (Sj y) (M g)

/-- **Almost every fibre has the properties `Fib`.** -/
def FibreStep : Prop := Inp → N66_1Fin.Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ) (hu : u ∈ H), narrow K → w.branching K → AEMeasurable (geometricBanks K w u) (w.field K) →
  (∃ T, Around K w u T) → ∀ κ, Given (w.field K) (geometricBanks K w u) id κ →
    ∃ (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0), Function.Injective s ∧ DenseRange s ∧
      ∀ᵐ g ∂w.field K, Fib K w hu q T₀ Mr s (geometricBanks K w u g) (κ (geometricBanks K w u g))

/-- **In every disk the path is the graph path of the field of the cell**, in the clock of the capacity. -/
def CellStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (hu : u ∈ H), narrow K → w.branching K →
  ∀ (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0) (Z : BankPair) (J : Measure HField),
    Function.Injective s → DenseRange s → Fib K w hu q T₀ Mr s Z J → ∀ C ∈ Z.disks, ∀ d : RoundCell, d.coverValid K w u Z C →
      HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K) →
        ∀ᵐ g ∂J, ∃ Y : Stage, (hatX (tra K w u C (d.f ∘ exchange) g)).collapse Y ∧ Y.generated ∧
          graphPath K (d.b.innerWord K) (d.coverField K u g) = Y.path

/-- **From the clock of the capacity to the piece** (not random). -/
def PieceStep : Prop := ∀ (r : Radial) (j : Tra), Trv r j → StripChart j.F j.C.U j.C.enter j.C.leave → ∀ Y : Stage,
  (hatX j).collapse Y → Y.generated → j.C.piece j.X = Y.path.map j.F

/-- The two choices of the graph path agree for almost every field. -/
theorem graph_joint {K : ℝ} (hK : 0 < K) {v : Word} (hv : v.legal) : ∀ᵐ g ∂v.field K, graphPath K v g = N47_2Fin.jointGraph ((K, v), g) := by
  have h1 := (N15_6.fieldGraph_graphPath hK hv.1).2
  have h2 := (N47_2Fin.Wal.jointGraph_spec.2 K v hK hv.1).2
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp : IsProbabilityMeasure (paired K v) := N4_1.isProbabilityMeasure_paired hK hv.1
  rw [← N37_3.paired_snd hK hv.1]
  refine AeFactor.ae_map_of_ae measurable_snd ?_
  filter_upwards [h1, h2] with p a1 a2 using a1.trans a2.symm

/-- **66.3 from the steps.** -/
theorem open66_3_of (h1 : FibreStep) (h2 : CellStep) (h3 : PieceStep) (h35 : N51_1Fin.Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2)
    (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) (h661 : N66_1Fin.Statement) : N50_1Fin.Open66_3 := by
  intro K w u hK hw hu
  have hi : Inp := ⟨h35, h47, h50, h63⟩
  have hK0 : 0 < K := by linarith [hK.1]
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hi1 := N66_1Fin.inputs hi h651 h653
  have h654 := N65_4Fin.statement_of_inp hi h651 h653
  have hZ := hi.lifted (N65_4Fin.measStep_of hi) hK hw hu
  have hZs := hi.banks_ae hK hw hu
  have h648 := N64_8Fin.n64_8_of h35 h47 h50 h63 K w u hK hw hu
  refine ⟨hZ, ?_, ?_⟩
  · -- the product law
    have hT : ∃ T, Around K w u T := N66_1Fin.localStep hi1 K w u hK hw hu hZ.1 (hZs.mono fun g hg => hg.1)
    obtain ⟨κ, hκ, hc⟩ := h661 K w u hK hw hu
    obtain ⟨q, T₀, Mr, s, hs, hsd, hF⟩ := h1 hi hi1 K w u hu hK hw hZ.1 hT κ hκ
    refine ⟨κ, hκ, ?_⟩
    have hF' : ∀ᵐ z ∂(w.field K).map (geometricBanks K w u), Fib K w hu q T₀ Mr s z (κ z) := by
      rw [Measure.map_congr hZ.1.ae_eq_mk]
      refine AeFactor.ae_map_of_ae hZ.1.measurable_mk ?_
      filter_upwards [hF, hZ.1.ae_eq_mk] with g g1 g2
      rw [← g2]; exact g1
    have ho : ∀ᵐ z ∂(w.field K).map (geometricBanks K w u), ∃ X, z.ordered X := by
      rw [Measure.map_congr hZ.1.ae_eq_mk]
      refine AeFactor.ae_map_of_ae hZ.1.measurable_mk ?_
      filter_upwards [hZs, h648, hZ.1.ae_eq_mk] with g g1 g2 g3
      rw [← g3, g1.2]; exact ⟨_, g2.2.2.1⟩
    filter_upwards [hc, hF', ho] with z ⟨d, hd⟩ f ⟨X, hX⟩
    refine ⟨d, N49_5Fin.graphs_gen hK.1 (N47_4Fin.ordered_countable hX) (fun C hC => (hd.1 C hC).1) (fun C hC => ⟨(hd.1 C hC).2, ?_⟩) hd.2⟩
    have hv := (hd.1 C hC).1
    have hl : ((d C).b.innerWord K).legal := hv.2.2.2.1.2.1
    have hch : StripChart ((d C).f ∘ exchange) C.U C.enter C.leave := N15_7Fin.chart_exchange hv.1.1
    have hj := graph_joint hK0 hl
    rw [← (hd.1 C hC).2.2] at hj
    filter_upwards [h2 K w u hu hK hw q T₀ Mr s z (κ z) hs hsd f C hC (d C) hv (hd.1 C hC).2, f.trv, ae_of_ae_map (hd.1 C hC).2.1 hj] with g ⟨Y, g1, g2, g3⟩ g4 g5
    have g6 := h3 _ _ (g4 C hC _ hch) hch Y g1 g2
    rw [← g3, g5] at g6
    exact g6
  · -- the clauses on the banks
    obtain ⟨⟨G, hG, hGa, -⟩, -⟩ := h654 K w u hK hw hu
    filter_upwards [hG, hZs, h648, bankMatch_of h35 h47 h50 h63 K w u hK hw hu] with g g1 g2 g3 g4
    have ho : (geometricBanks K w u g).ordered (fullLift K w u g) := by rw [g2.2]; exact g3.2.2.1
    exact ⟨⟨hGa g g1, g4⟩, ho, N50_2Fin.backStep _ _ ho⟩

end IGBlueprint.Lib.N66_3Fin
