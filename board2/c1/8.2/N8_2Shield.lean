import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Updates
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N8_2Couple

/-!
# Node 8.2: reduction of shield limits to the downward walk marginal (C1 board draft, not compiled)

`Wall.shieldLimit` is weak convergence (`WeakFor Curve.fd`) of shield laws, and `Curve.fd` is the
distance of the `MetricSpace Curve` instance (`CurveBorel.dist_eq_fd`), whose Borel structure is the
`MeasurableSpace Curve` instance. So `WeakFor Curve.fd` is convergence against bounded continuous
functions, and it transfers through continuous maps.

* `weakFor_map`: `WeakFor Curve.fd` transfers through a continuous map of curves.
* `shieldLaw_eq`: the shield law is the downward walk marginal, read in the incident chart and
  reversed. The pocket chart is only continuous on `closure half` (it is `pole` below), so the
  reading uses the folded chart `N6_3.foldChart` (continuous by `N6_3.continuous_foldChart`), which
  agrees with the chart on walks in `closure half`; that walks lie there almost surely is a
  hypothesis here, supplied later by 7.3.
* `shieldLimit_of_walks`: shield limits (the body of S08's `Wall.shieldLimit`) follow from weak
  convergence of the downward walk marginals in pocket coordinates.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N8_2Shield
open IGBlueprint

/-- **Weak convergence for `Curve.fd` transfers through continuous maps.** -/
theorem weakFor_map {ι : Type} {L : Filter ι} {μ : ι → Measure Curve} {ν : Measure Curve}
    {F : Curve → Curve} (hF : Continuous F) (h : WeakFor Curve.fd L μ ν) :
    WeakFor Curve.fd L (fun i => (μ i).map F) (ν.map F) := by
  intro f hf ⟨C, hC⟩
  have hfc : Continuous f := N8_2Couple.continuous_of_pointwise hf
  have hg : Continuous (f ∘ F) := hfc.comp hF
  have hmap : ∀ m : Measure Curve, ∫ x, f x ∂(m.map F) = ∫ x, (f ∘ F) x ∂m := fun m =>
    integral_map hF.measurable.aemeasurable hfc.measurable.aestronglyMeasurable
  simp only [hmap]
  refine h (f ∘ F) (fun x ε hε => ?_) ⟨C, fun x => hC (F x)⟩
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hg x ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have := hδε y (by rw [dist_comm]; exact hy)
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this

/-- The folded chart of the incident pocket. -/
def readChart (M : Curve) (s : Side) : SphereMap := N6_3.foldChart (incident M s.sign).chart

/-- The chart-and-reverse reading of the downward walk. -/
def readDown (M : Curve) (s : Side) (c : Curve) : Curve := (c.map (readChart M s)).rev

theorem continuous_readDown {M : Curve} {s : Side}
    (hch : ContinuousOn (incident M s.sign).chart (closure half)) : Continuous (readDown M s) :=
  N17_2Rev.continuous_rev.comp (N17_2Chart.continuous_mapCurve (N6_3.continuous_foldChart hch))

/-- Walks in the closed upper half read alike in the chart and in the folded chart. -/
def InHalf (ab : WalkPair) : Prop := ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half

/-- **The shield law is the read downward marginal** of the directed walk law in pocket
coordinates, when the walks lie in the closed upper half almost surely. -/
theorem shieldLaw_eq (k : ℝ) (s : Side) (u : Wall) {M : Curve}
    (hch : ContinuousOn (incident M s.sign).chart (closure half))
    (hin : ∀ᵐ ab ∂directWalkLaw k s (u.inSide (incident M s.sign)), InHalf ab) :
    shieldLaw k s u M =
      ((directWalkLaw k s (u.inSide (incident M s.sign))).map Prod.snd).map (readDown M s) := by
  have hm : Continuous (fun c : Curve => c.map (readChart M s)) :=
    N17_2Chart.continuous_mapCurve (N6_3.continuous_foldChart hch)
  have hfold : ∀ c : Curve, c.trace ⊆ closure half →
      c.map (incident M s.sign).chart = c.map (readChart M s) := fun c hc =>
    N17_2Chart.map_congr hc (fun z hz => (N6_3.foldChart_of_mem _ hz).symm)
  have hae : (fun ab : WalkPair =>
        (ab.1.map (incident M s.sign).chart, ab.2.map (incident M s.sign).chart)) =ᵐ[
        directWalkLaw k s (u.inSide (incident M s.sign))]
      fun ab => (ab.1.map (readChart M s), ab.2.map (readChart M s)) := by
    filter_upwards [hin] with ab hab
    rw [hfold ab.1 hab.1, hfold ab.2 hab.2]
  have hpair : Measurable fun ab : WalkPair =>
      (ab.1.map (readChart M s), ab.2.map (readChart M s)) :=
    (hm.measurable.comp measurable_fst).prodMk (hm.measurable.comp measurable_snd)
  have hshield : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
  rw [shieldLaw, bufferedWalks]
  simp only
  rw [Measure.map_congr hae, Measure.map_map hshield hpair,
    Measure.map_map (continuous_readDown hch).measurable measurable_snd]
  rfl

/-- **Shield limits from the downward walk marginals in pocket coordinates.** The conclusion is the
body of `Wall.shieldLimit u v k s M` (defined in S08, which Lib cannot import). -/
theorem shieldLimit_of_walks {k : ℝ} {s : Side} {M : Curve} {u : Wall} {v : ℕ → Wall}
    (hch : ContinuousOn (incident M s.sign).chart (closure half))
    (hinu : ∀ᵐ ab ∂directWalkLaw k s (u.inSide (incident M s.sign)), InHalf ab)
    (hinv : ∀ n, ∀ᵐ ab ∂directWalkLaw k s ((v n).inSide (incident M s.sign)), InHalf ab)
    (h : WeakFor Curve.fd atTop
      (fun n => (directWalkLaw k s ((v n).inSide (incident M s.sign))).map Prod.snd)
      ((directWalkLaw k s (u.inSide (incident M s.sign))).map Prod.snd)) :
    WeakFor Curve.fd atTop (fun n => shieldLaw k s (v n) M) (shieldLaw k s u M) := by
  have e : (fun n => shieldLaw k s (v n) M) = fun n =>
      ((directWalkLaw k s ((v n).inSide (incident M s.sign))).map Prod.snd).map (readDown M s) :=
    funext fun n => shieldLaw_eq k s (v n) hch (hinv n)
  rw [e, shieldLaw_eq k s u hch hinu]
  exact weakFor_map (continuous_readDown hch) h

end IGBlueprint.Lib.N8_2Shield
