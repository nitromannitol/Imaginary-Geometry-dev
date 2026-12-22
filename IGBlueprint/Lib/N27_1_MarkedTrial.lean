import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_SampleGap
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1_ExitWitness
import IGBlueprint.Lib.N27_1_LandingLive
import IGBlueprint.Lib.N27_1_LandingPoint
import IGBlueprint.Lib.N27_1_IncomingRead
import IGBlueprint.Lib.N27_1_CapGap
import IGBlueprint.Lib.N27_1_TrialAt
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_FixBank

/-! Node 27.1, piece 14e: a marked success at a banked cap is a trial. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}

/-- A marked success of the receiver ray at a ready bank is a trial of that ray. -/
theorem markedTrial {u : Background} {z : ℂ} {θ T : ℝ} {g : ℂ → ℂ}
    {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {a : Passage} {v : Ray} {V : Set ℂ}
    (hk : flowing k) (hg : Transfer.capOK u.U k e z g α L)
    (hv : Transfer.regular u.U z v) (hT : T ∈ a.I)
    (hoff : a.offset = -θ * (Seed.flow k 0 0).σ)
    (hd : Disjoint (g '' trialDisk) (a.earlier T)) (hb : readyBank a T e g L)
    (hV : closure (g '' trialDisk) ⊆ V)
    (hs : markedSuccess (Passage.ray u.U z v k θ) k e g L) :
    a.trial (Passage.ray u.U z v k θ) k e T V := by
  obtain ⟨c, τ, t, x, hx, hc0, hw, ht, hcap, hpos, hsec⟩ := hs
  have hgc : ContinuousOn g (closure trialDisk) := hg.1
  have hgi : InjOn g (closure trialDisk) := hg.2.1
  have hgm : MapsTo g (closure trialDisk) (points u.U) := hg.2.2.1
  have hgl : PairLift (closure trialDisk) g L := hg.2.2.2.2.2.1
  obtain ⟨hExh, hcons, hcont, -, hreg⟩ := hv
  have hlive := (ArcSample (z := z) hreg k θ).1
  have hout := ExitWitness (k := k) (θ := θ) hExh hcons hcont hreg
  have hTD := N27_1.TrialDisk
  have hK : IsCompact (closure N27_1.trialDisk) := hTD.2.2.2.1
  have hC : IsCompact (g '' closure N27_1.trialDisk) := hK.image_of_continuousOn hgc
  obtain ⟨htI, harc, hIic, hbC, hstart, hne⟩ :=
    LandingLive hlive hout hC (image_subset_iff.2 hgm) (hcap.trans (image_mono subset_closure))
  have hxK : (x : ℂ) ∈ closure N27_1.trialDisk :=
    (hTD.2.2.2.2 x).2 ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
  obtain ⟨uu, F, huT, hiso, hstr, hgx, hside, hcal⟩ := hb.2 x hx
  have hland := LandingPoint hk hc0 hw ht hxK hpos hgc hbC
  have hread := IncomingRead hk hc0 hw ht hxK hpos hgl harc hsec
  have hoff' : (Passage.ray u.U z v k θ).offset = a.offset := by
    rw [hoff]
    simp [Passage.ray, Passage.fromRay, Passage.project, Passage.logLine]
  have hcc := CapGap (C := g '' N27_1.trialDisk) hgc hgi hgl hTD.2.1.closure hxK hside hstr
    hiso.1 hgx hcal hland hk hc0 hw ht hpos hread huT hiso harc hIic hbC hstart hne hcap hd hoff'
  obtain ⟨s', t', f, m, l, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcc
  exact TrialAt hT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hV

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
