import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_FreeCut
import IGBlueprint.Lib.N27_1_HalfBounds
import IGBlueprint.Lib.N27_1_FrontShape
import IGBlueprint.Lib.N27_1_PuncturedFront
import IGBlueprint.Lib.N27_1_TailAvoid
import IGBlueprint.Lib.N27_1_BoundedLegs
import IGBlueprint.Lib.N27_1_JoinTail

/-! Node 27.1, card 230: the access component at a rational cut. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

/-- A rational cut of the ray with the access data of node 27.1. -/
def rationalAccess (a : PlaneRay) (s : ℚ) : Prop :=
  let T := a.exitTime tipBall
  let K := frontAt a s
  (s : ℝ) < T ∧ a.X s ∈ Ioo 0 fullTurn ∧ clearTail a s T ∧
  IsCompact K ∧ IsConnected K ∧ SphereRiemann.LocConn K ∧ K ⊆ IGBlueprint.H ∧
  above a s ∈ K ∧ IsConnected (K \ {above a s}) ∧
  ∃ (q : ℂ) (d : ℝ) (U : Set Sph), q ∈ K ∧ q ≠ above a s ∧ 0 < q.im ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K) ∧ (seg q d 1).re ≠ 0 ∧
    IsComp (half \ pt '' cutSet K q d) U ∧ pt (above a s) ∈ closure U ∧ pt 0 ∈ closure U ∧
    (∀ t ∈ Ioc (s : ℝ) T, pt (above a t) ∈ U) ∧
    ∃ S : Set ℂ, IsConnected S ∧ S ⊆ ball 0 2 ∧ pt '' S ⊆ U ∧
      above a '' Ioc (s : ℝ) T ⊆ S ∧ (0 : ℂ) ∈ closure S

theorem CutComponent {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    (hK : tipSet a ⊆ closedBall Complex.I (1/2)) (ht : dist (tipPoint a) Complex.I = 1/2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hsp : 0 ≤ σ*(tipPoint a).re)
    {s : ℚ} (hs : (s : ℝ) < a.exitTime tipBall) (hx : a.X s ∈ Ioo 0 fullTurn)
    (hclear : clearTail a s (a.exitTime tipBall)) {q : ℂ} (hq : q ∈ frontAt a s)
    (hn : ∀ t ∈ Icc (s : ℝ) (a.exitTime tipBall), q ≠ above a t)
    (hp : 0 < q.im) (ha : ∀ u ∈ Ioc (0 : ℝ) 1, seg q (-6*σ) u ∉ tipSet a)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, σ * (seg q (-6*σ) u).re ≤ 0)
    (hd : (seg q (-6*σ) 1).re ≠ 0) :
    rationalAccess a s := by
  have hKT : frontAt a s ⊆ tipSet a :=
    image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hs.le)))
  have hFT : frontAt a (a.exitTime tipBall) = tipSet a := rfl
  have hKb := hKT.trans hK
  obtain ⟨hcomp, hconn, hlc, hmem⟩ := FrontShape hc h0 (s : ℝ)
  have hpunct := PuncturedFront hs hc h0 hclear
  have hKH : frontAt a s ⊆ IGBlueprint.H := fun z hz => by
    have h := (HalfBounds (hKb hz)).2.2.1
    show 0 < z.im
    linarith
  obtain ⟨W, hW, hWf, hWb, hWp, hW0⟩ := BoundedLegs ht hσ hsp
  have hWG : pt '' W ⊆ half \ pt '' cutSet (frontAt a s) q (-6*σ) :=
    (image_mono hWf).trans (FreeCut hKb hb)
  have htail : ∀ t ∈ Ioc (s : ℝ) (a.exitTime tipBall),
      pt (above a t) ∈ half \ pt '' cutSet (frontAt a s) q (-6*σ) ∧ ‖above a t‖ < 2 := by
    intro t htm
    have hmemT : above a t ∈ tipSet a := ⟨a.η t, Or.inr ⟨t, htm.2, rfl⟩, rfl⟩
    have hcb := hK hmemT
    have h1 := (HalfBounds hcb).2.2.1
    have hav := TailAvoid hclear hn (hFT ▸ ha) t htm
    refine ⟨⟨⟨above a t, show 0 < (above a t).im by linarith, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨z, hz, e⟩
      exact hav (OnePoint.coe_injective e ▸ hz)
    · have h2 : ‖above a t - Complex.I‖ ≤ 1/2 := by
        rw [← dist_eq_norm]; exact mem_closedBall.1 hcb
      have h3 := norm_le_norm_add_norm_sub' (above a t) Complex.I
      rw [Complex.norm_I] at h3
      linarith
  obtain ⟨U, hU, hUs, hU0, hUt, S, hS, hSb, hSU, hSt, hS0⟩ :=
    JoinTail hs hc hW hWp hW0 hWb hWG htail
  exact ⟨hs, hx, hclear, hcomp, hconn, hlc, hKH, hmem, hpunct, q, -6*σ, U, hq,
    hn s ⟨le_rfl, hs.le⟩, hp, fun u hu h => ha u hu (hKT h), hd, hU, hUs, hU0, hUt,
    S, hS, hSb, hSU, hSt, hS0⟩

end IGBlueprint.Lib.N27_1
