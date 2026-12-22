import IGBlueprint.Lib.N27_4_NestSpec
import IGBlueprint.Lib.N27_4_PostRead
import IGBlueprint.Lib.N27_4_FullBearing
import IGBlueprint.Lib.N27_4_RootLift
import IGBlueprint.Lib.N27_4_ChartBearing
import IGBlueprint.Lib.N27_4_AffineAnchor

/-!
# Node 27.4: transport of the secant angles of one visible segment

The chart carries the visible segment after a cut into its chord by an increasing clock, and the pair
angle of the chart is the exact difference of the secant angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem single_transport {k θ x a b : ℝ} {K B : Set ℂ} {S : Stage} {s : ℝ≥0}
    {f F : ℂ → ℂ} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {w : Word} {n : MushroomNestSpec} {c : Curve}
    (ha : 0 < a) (hB : IsHPHull B) (hab : InteractingSLE.fillH (S.track s) ⊆ B)
    (hmo : ∀ z ∈ H, ConformalImage.mapOut B (f z) = (a : ℂ) * z + (b : ℂ))
    (hf : BijOn f H (H \ B)) (he : EqOn F f H) (hc : ContinuousOn F Hbar)
    (hx : F x = S.η s) (hd : DifferentiableOn ℂ F H)
    (hH : H ⊆ K) (hK : K ⊆ Hbar) (hxK : (x : ℂ) ∈ K) (hp : PairLift K F L)
    (hl : ContinuousOn (Function.uncurry L) {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)})
    (harg : ∀ z ∈ H, ∀ w ∈ H, ArgOf (L z w) (N4_2.dd F z w))
    (hα : ∀ z ∈ H, L z z = -(InteractingSLE.Restart.canonDerivLog B (f z)).im)
    (hv : (postCutLaunch w S s f F α x).valid n.toNest)
    (hr : c = ((postCutLaunch w S s f F α x).segment n.toNest (S.liftedFuture s)).map (translate x))
    (hS : S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half) (hs : 0 < s) :
    let u := boundaryPassage k θ c
    let v := boundaryPassage k θ S.path
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ico 0 1) ∧ StrictMonoOn τ (Ico 0 1) ∧
      MapsTo τ (Ico 0 1) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, f (u.pos t) = v.pos (τ t)) ∧
      ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
        u.arg p.1 p.2 + L (u.pos p.1) (u.pos p.2) = v.arg (τ p.1) (τ p.2) := by
  intro u v
  obtain ⟨hcs, hc0, hci, τ, hτc, hτm, hτi, hτ0, hτr⟩ :=
    post_read hS hs hab hf.mapsTo hf.injOn he hc hx n.toNest_valid hv hr
  have hco : Ico (0 : ℝ) 1 ⊆ Icc 0 1 := Ico_subset_Icc_self
  have hread : ∀ t ∈ Ico (0 : ℝ) 1, F (u.pos t) = v.pos (τ t) := fun t ht =>
    congrArg value (hτr t (hco ht))
  have hu0 : u.pos 0 = (x : ℂ) := congrArg value (show c.run 0 = pt (x : ℂ) from hc0)
  have huH : ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ pole ∧ u.pos t ∈ H := fun t ht => by
    obtain ⟨z, hz, hze⟩ := hci ⟨ht.1, ht.2.le⟩
    have h1 : u.pos t = z := (congrArg value hze).symm
    exact ⟨by rw [← hze]; exact OnePoint.coe_ne_infty z, by rw [h1]; exact hz⟩
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, show c.run 0 = pt (x : ℂ) from hc0]
      exact OnePoint.coe_ne_infty _
    · exact (huH t ⟨h, ht.2⟩).1
  obtain ⟨hul, hur, -⟩ := boundaryPassage_spec (k := k) (θ := θ) hfin (hcs.mono hco)
    (by rw [show value (c.run 0) = (x : ℂ) from hu0]; exact Complex.ofReal_im x)
    fun t ht => le_of_lt (show 0 < (u.pos t).im from (huH t ht).2)
  obtain ⟨-, -, hvl, -⟩ := chord_passage_spec (k := k) (θ := θ) hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2.2
  have huK : MapsTo u.pos (Ico 0 1) K := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hu0]
      exact hxK
    · exact hH (huH t ⟨h, ht.2⟩).2
  have h12 : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0m : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have h12m : (1/2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨h12.1.le, h12.2⟩
  have hτmo : StrictMonoOn τ (Ico 0 1) := hτm.mono hco
  have hτio : MapsTo τ (Ico 0 1) (Ioo 0 1) := fun t ht => hτi (hco ht)
  refine ⟨τ, hτc.mono hco, hτmo, hτio, fun t ht => ?_, ?_⟩
  · rw [← he (huH t ht).2]
    exact hread t ⟨ht.1.le, ht.2⟩
  refine root_lift hp (continuousOn_boundaryPassage_pos hfin) huK hul hvl (hτc.mono hco) hτmo hτio
    hread ?_
  obtain ⟨R, A, hRp, hAc, hAl, hAf, hAv⟩ := full_bearing (k := k) (θ := θ) hS hs
  have hFB : MapsTo F H (H \ B) := fun z hz => by
    rw [he hz]
    exact hf.mapsTo hz
  have hY := vertical_anchor ha hB hH hxK (hc.mono hK) hd hp hl harg hFB
    (fun z hz => by rw [he hz]; exact hmo z hz) (fun z hz => by rw [he hz]; exact hα z hz) R
  have hch := charted_bearing (D := H \ InteractingSLE.fillH (S.track s)) hH hxK hp hd.continuousOn
    (fun z hz => ⟨(hFB hz).1, fun h => (hFB hz).2 (hab h)⟩) diff_subset hAc
    (by rw [hx]; exact hAl) (by rw [hx]; exact hAf) (by rw [hx]; exact hRp) hY
    (u.pos (1/2)) (huH _ h12).2
  have h1 : u.arg 0 (1/2) = (u.pos (1/2) - u.pos 0).arg := hur _ h12
  have h2 : v.arg (StrongMarkov.cl S s) (τ (1/2)) = A (v.pos (τ (1/2))) :=
    hAv _ ⟨by rw [← hτ0]; exact hτmo h0m h12m h12.1, (hτio h12m).2⟩
  rw [h1, hu0, hτ0, h2, ← hread _ h12m]
  exact hch

end IGBlueprint.Lib.N27_4
