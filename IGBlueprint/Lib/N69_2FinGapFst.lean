import IGBlueprint.Lib.N69_2FinGapGeo
import IGBlueprint.Lib.N66_3FinFst

/-!
# Node 69.2, `GapStep`: the fibres of the banks, with the kernel

`fib_with`: `N66_3Fin.fibreStep` with the conditional law given the banks (`Kern`) for the original law in the conclusion. The proof is that of `fibreStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N66_1Fin (Around Arm)
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- **Almost every fibre has the properties `Fib`**, with the kernel. -/
theorem fib_with (I : N68_1Fin.Inps) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hZ : AEMeasurable (geometricBanks K w u) (w.field K))
    {κ : BankPair → Measure HField} (hκ : Given (w.field K) (geometricBanks K w u) id κ) :
    ∃ (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0) (b : (Side → Curve) × HField → BankPair),
      Function.Injective s ∧ DenseRange s ∧ (∀ Y, Arm u Y → q Y = Y.map (coverOut u)) ∧ Measurable b ∧
      (∀ᵐ g ∂w.field K, b (Bh K w u q T₀ g) = geometricBanks K w u g) ∧ Kern (w.field K) (Bh K w u q T₀) Sb (fun g => signedIn (dual K) (T₀ g)) ∧
      ∀ᵐ g ∂w.field K, N66_1Fin.Tame u (geometricBanks K w u g) ∧ Fib K w hu q T₀ Mr s (geometricBanks K w u g) (κ (geometricBanks K w u g)) := by
  have hi := I.inp
  have hi1 := N66_1Fin.inputs hi I.h651 I.h653
  obtain ⟨T₀, hT⟩ : ∃ T, Around K w u T := N66_1Fin.localStep hi1 K w u hK hw hu hZ ((hi.banks_ae hK hw hu).mono fun g hg => hg.1)
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hb := hi.banks_ae hK hw hu
  have htame : ∀ᵐ g ∂w.field K, N66_1Fin.Tame u (geometricBanks K w u g) := by
    filter_upwards [hb, N66_1Fin.tame_ae hi1 hK hw hu] with g g1 g2
    rw [g1.2]; exact g2
  have ho : ∀ᵐ g ∂w.field K, IsOpen (H \ N66_1Fin.trc u (geometricBanks K w u g)) := hb.mono fun g hg => N66_1Fin.off_open hu hg.1.2.2.2.2
  obtain ⟨q, Mr, hqm, hq, hgood, kb, kj⟩ := pack hi.h35 hK hw hu hZ htame ho hT
  obtain ⟨s, hs, hsd, hgap⟩ := good_times hi.h35 hK hw hu
  choose M hM hMk hMi using fun i => kj (s i)
  -- the banks are read from the records
  obtain ⟨p, hp, hp'⟩ := N66_1Fin.exists_inv hu
  let b : (Side → Curve) × HField → BankPair := fun y σ => p (y.1 σ)
  have hbm : Measurable b := measurable_pi_iff.2 fun σ => hp.comp ((measurable_pi_apply σ).comp measurable_fst)
  have hbZ : ∀ᵐ g ∂w.field K, b (Bh K w u q T₀ g) = geometricBanks K w u g := htame.mono fun g hg => funext fun σ => by
    show p (q _) = _
    rw [hq _ (hg.arm σ), hp' _ (hg.arm σ)]
  refine ⟨q, T₀, Mr, s, b, hs, hsd, hq, hbm, hbZ, kb, ?_⟩
  have k1 := fib_kern hκ kb hbm hbZ
  have k2 := fun i => fib_kern hκ (hMk i) (p := fun y => b y.1.1) (hbm.comp (measurable_fst.comp measurable_fst)) hbZ
  have hr : AEMeasurable (radialTarget K w u) (w.field K) := (N51_1Fin.Tre.pth_of hi.h35 hK hw hu).mR
  filter_upwards [fib_prob hκ, htame, hb, fib_same hκ, fib_ae hκ hr.ae_eq_mk, fib_ae hκ (trv_ae hi hK hw hu), fib_ae hκ hgood, fib_ae hκ (N66_2Fin.radStep K w u hK hw hu),
    ae_all_iff.2 fun i => fib_ae hκ (hgap i), k1, fib_ae hκ kb.isOpen, fib_ae hκ kb.harm, ae_all_iff.2 k2, ae_all_iff.2 fun i => fib_ae hκ (hMk i).isOpen,
    ae_all_iff.2 fun i => fib_ae hκ (hMk i).harm, ae_all_iff.2 fun i => fib_ae hκ (hMi i)] with g a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  refine ⟨a2, a1, hq, a2, ⟨_, a3.1.2.2.2.2⟩, a4, ⟨_, hr.measurable_mk, a5⟩, ?_, ?_, a9, ⟨a10.1, a10.2, ?_⟩, fun i => ⟨M i, hM i, (a13 i).1, (a13 i).2, ?_⟩⟩
  · filter_upwards [a4, a6] with g' b1 b2
    rwa [b1] at b2
  · filter_upwards [a7, a8] with g' b1 b2 using ⟨b1.1, b1.2.1, b1.2.2, b2.2⟩
  · filter_upwards [a11, a12] with g' b1 b2 using ⟨b1, b2⟩
  · filter_upwards [a14 i, a15 i, a16 i] with g' b1 b2 b3 using ⟨b1, b2, b3⟩

end IGBlueprint.Lib.N69_2Fin
