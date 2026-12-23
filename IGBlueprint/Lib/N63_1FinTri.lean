import IGBlueprint.Lib.N63_1FinArc
import IGBlueprint.Lib.N47_2FinWalFix

/-!
# Node 63.1: the conditions for the frontier order at the opening of the common disk

`tri_walks`: the two sides of the chord of step data with a legal inner word satisfy the conditions `Tri`. `bands_tri`: for the outward data of
the closing chord these sides are the two boundary paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ} {b : Steps}

/-- **The conditions for the two walks of step data with a legal inner word.** -/
theorem _root_.IGBlueprint.Lib.N63_1Fin.tri_walks (hK : 4 < K) (hb : b.valid) [IsProbabilityMeasure b.law] (hl : (b.innerWord K).legal)
    {X : HField → Stage} {E : History HField} (F : N17_1Fin.Frame K b (b.innerWord K) b.law (fun ω => ω) X E) :
    ∀ᵐ ω ∂b.law, ∃ L R : Curve, Tri L R (X ω).path ∧ L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω := by
  have hk := dual_flowing hK
  have hE := F.hist
  have hζ : ∀ᵐ ω ∂b.law, (X ω).life = ⊤ := F.live.mono fun _ h => h.2.1
  have h12 : InteractingSLE.Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : InteractingSLE.Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hPP := InteractingSLE.Wire.walkProperRegStatements_of_thm12_thm13 h12 h13 h12 h13
  have hNR := InteractingSLE.Theorem14.WalkPiece.rightWalkNegRealRegStatement_of_theorem13 hPP.1 h13
  have hr := (n15_1 K hK).1 (b.innerWord K) (N5_2.ready_of_legal hl)
  rw [← F.law] at hr
  filter_upwards [F.live,
    (n15_1 K hK).2 b.law b _ X E hb F.gff F.flow F.live' hE, N15_1.walks_in_range hK b.law b _ X E hb F.gff F.flow F.live' hE,
    hNR (dual K) hk.1 hk.2 b.value b.changes hb b.law _ F.gff _ _ F.flow hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    ae_of_ae_map F.meas hr] with ω e2 e6 e7 e8 e9
  obtain ⟨L, R, hL, hR, o1, o2, o3, o4, o5, o6, -, -, o7, o8, -, o9, -⟩ := e6
  obtain ⟨⟨-, r1⟩, -, r2⟩ := e7
  have hR0 := hR
  rw [← hR, ← e2.completed] at r1
  rw [← hL, ← e2.completed] at r2
  refine ⟨L, R, ⟨⟨X ω, e2, rfl⟩, o1, o2, o3, o4, o5, o6, fun x y hxy hy => ?_, o7, o8, e9.1, o9, r1, r2⟩, hL, hR0⟩
  by_contra hn
  push Not at hn
  rw [N15_1.walk_right] at hR
  have h1 : ((↑) : ℝ → ℂ) '' Icc x y ⊆ ExplState.physSet (dual K) b.value b.changes
      (boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true)
      (fun i => E (boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true) i ω) ∩ ((↑) : ℝ → ℂ) '' Iio 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hR ▸ hn z hz, z, hz.2.trans_lt hy, rfl⟩
  have h2 := e8 _ h1 (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
  exact hxy.ne (Complex.ofReal_injective (h2 ⟨x, ⟨le_rfl, hxy.le⟩, rfl⟩ ⟨y, ⟨hxy.le, le_rfl⟩, rfl⟩))

end IGBlueprint.Lib.N47_2Fin.Wal

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

variable {K : ℝ} {e : Side → ℝ}

/-- **The bands with their conditions.** -/
theorem bands_tri (hK : narrow K) (he : Dep e) : ∀ᵐ h ∂(outS K (wd K e)).law,
    Tri ((olS e .left).join (arcO K e h .left)) ((olS e .right).join (arcO K e h .right))
      (jointGraph ((K, (outS K (wd K e)).innerWord K), signedIn (dual K) h)) := by
  have hb : (outS K (wd K e)).valid := outS_valid
  have hP : IsProbabilityMeasure (outS K (wd K e)).law := (N47_2Fin.gff_of_law hb).1
  obtain ⟨X, E, F⟩ := N47_2Fin.Wal.frame_law hK.1 hb (inner_legal' hK he)
  filter_upwards [side_walk hK he .left F.hist, side_walk hK he .right F.hist, tri_walks hK.1 hb (inner_legal' hK he) F,
    N47_2Fin.Wal.frame_path hK.1 (inner_legal' hK he) F] with h h1 h2 ⟨L, R, h3, h4, h5⟩ h6
  have o := h3.order
  rw [h1.1 L ⟨o.1, o.2.2.1⟩ h4, h2.1 R ⟨o.2.1, o.2.2.2.1⟩ h5, h6]
  exact h3

end IGBlueprint.Lib.N63_1Fin
