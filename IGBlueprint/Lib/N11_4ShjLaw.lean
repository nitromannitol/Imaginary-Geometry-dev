import IGBlueprint.Lib.N11_4ShjCrv
import IGBlueprint.Lib.N11_4SglLaw
import IGBlueprint.Lib.N11_4SgeLaw
import IGBlueprint.Lib.N11_4StrokesDown
import IGBlueprint.Lib.N11_4ShdRun

/-! # Node 11.4, the walk stroke by stroke: almost every walk follows the flank while the wall is not positive

`Along t w φ c`: from every point of the flank on, the walk `c` runs along the flank as long as the wall is not positive. `ae_along`: so do almost all walks. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem map_facts)
open IGBlueprint.Lib.N12_2Fin (bp)
open IGBlueprint.Lib.N11_4Sch (fp leg)
open IGBlueprint.Lib.N11_4Sgl (Nice ae_nice)
open IGBlueprint.Lib.N11_4Shd (line_facts)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

variable {k : ℝ} {t : Side} {w : Wall} {φ : SphereMap} {h : HField}

/-- **The walk follows the flank as long as the wall is not positive.** -/
structure Along (t : Side) (w : Wall) (φ : SphereMap) (c : Curve) : Prop where
  start : c.start = φ (pt 0)
  go : ∀ (P : Curve) (r₀ r₁ : ℝ), P.Prefix c → P.finish = fp t φ r₀ → 0 ≤ r₀ → r₀ ≤ r₁ → (∀ q, r₀ ≤ q → q < r₁ → w.val q ≤ 0) →
    (P.join (leg t φ r₀ r₁)).Prefix c

theorem along_of (hk : ordinary k) (hw : w.valid) (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) (hN : Nice k t w h)
    (hg : (upPass k t w h).good) : Along t w φ ((upPass k t w h).arc.map φ) := by
  set p := upPass k t w h with hp
  obtain ⟨-, hc, hs, -⟩ := hg
  have sub : p.arc.trace ⊆ closure half := hc.2.2
  refine ⟨(map_facts sub cφ).1.trans (congrArg φ hc.1), fun P r₀ r₁ hP e h0 h1 hv => ?_⟩
  obtain ⟨b, hb, rfl⟩ := pull (cφ.mono sub) hP
  have bs : b.trace ⊆ closure half := by
    obtain ⟨T, hT, rfl⟩ := hb
    rintro _ ⟨u, hu, rfl⟩
    rw [N17_1Fin.part_run p.arc hT hu]
    exact sub ⟨_, ⟨mul_nonneg hT.1 hu.1, mul_le_one₀ hT.2 hu.1 hu.2⟩, rfl⟩
  have e1 : b.finish = bp t r₀ := iφ (bs (N7_3Fin.finish_mem b)) (realPt_mem _) ((map_facts bs cφ).2.1.symm.trans e)
  have hm : bp t r₀ ∈ p.arc.trace := by
    rw [← e1]
    obtain ⟨T, hT, rfl⟩ := hb
    rw [N1_1J.part_finish]; exact ⟨T, hT, rfl⟩
  have h2 := along (s := t) hs hc h0 h1 hb e1 (follow (p := p) hk hw hN.fit hN.dead h1 hv hm)
  have h3 := N11_1Rep.prefix_map h2 (cφ.mono sub)
  obtain ⟨l1, -, l3⟩ := line_facts t r₀ r₁
  have ls : (linePiece (t.sign * r₀) (t.sign * r₁)).trace ⊆ closure half := by
    rw [l3 h1]; rintro _ ⟨r, -, rfl⟩; exact realPt_mem _
  rwa [N63_6Fin.map_joinK isClosed_closure.isCompact (e1.trans l1.symm) bs ls cφ] at h3

/-- **Almost every walk.** -/
theorem ae_along (hk : ordinary k) (hw : w.valid) (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) :
    ∀ᵐ c ∂(upLaw k t w).map (fun c => c.map φ), Along t w φ c := by
  have : IsProbabilityMeasure ((passWord k t w).field k) := N7_1F.isProb_word k _
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base k hk t w hw)).meas
  have ma : AEMeasurable (fun h => (upPass k t w h).arc) ((passWord k t w).field k) := hmeas.fst
  have hup : upLaw k t w = ((passWord k t w).field k).map (fun h => (upPass k t w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have hsub : ∀ᵐ c ∂upLaw k t w, c.trace ⊆ closure half := by
    rw [hup]
    refine N11_4Strokes.ae_map_any ma ?_
    filter_upwards [ae_nice (t := t) hk hw] with h hN
    exact N11_4Sgl.arc_sub hN hk hw
  have : IsProbabilityMeasure (upLaw k t w) := by rw [hup]; exact (Measure.isProbabilityMeasure_map_iff ma).2 inferInstance
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw k t w) := N17_2Chart.aemeasurable_map isClosed_closure.isCompact cφ hsub
  obtain ⟨S, hP, hgood, -⟩ := N11_4Sge.h73 hk t w hw
  refine N11_4Strokes.ae_map_any mm ?_
  rw [hup]
  refine N11_4Strokes.ae_map_any ma ?_
  filter_upwards [hgood, ae_nice (t := t) hk hw] with h hg hN
  exact along_of hk hw cφ iφ hN hg.1

end IGBlueprint.Lib.N11_4Shj
