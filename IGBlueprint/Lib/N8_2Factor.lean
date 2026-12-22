import IGBlueprint.Lib.N8_2MatchOn
import IGBlueprint.Lib.N42_1RecordOperations

/-!
# Node 8.2: the downward reading kernel through a chart code (C1 board draft)

`downRead k r y` is the arc of the turned pass of side `r.2.2.1.opp` and wall `r.2.2.2.flip`,
mapped by the retained-arc chart `downChart r`. The turned-pass arc `flipArc k s u y` depends on
the record only through the side and the remaining wall. So the reading kernel factors pointwise
as the turned-pass arc law `flipLaw k s u` pushed by the chart. No covariance identity for the
field is used.

* `downRead_eq` (definitional).
* `readKernel_downRead_eq`: if `flipArc` is measurable, its traces lie a.s. in the closed half-plane,
  and a code `F : C(K,Sph)` agrees on `K` with the chart (continuous on `closure half`), then
  `readKernel k downRead r = (flipLaw k s u).map (mapCurve F)`.
* `codedKernel L (F, z) = (L z).map (mapCurve F)` and `readKernel_downRead_coded`: on a set `S` of
  records where these conditions hold, with `flipLaw k s u = L (ω (s,u))` for a wall code `ω`,
  the reading kernel is `codedKernel L (codeOf code ω r)`. This is the `hfac` premise of
  `N8_2MatchOn.downMatchOn_of_ae_cont`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Factor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split

/-- The arc of the turned pass in its own reference half-plane, from the upward side, the
remaining wall and the upward noise (the inner term of `downRead`). -/
def flipArc (k : ℝ) (s : Side) (u : Wall) (noise : HField) : Curve :=
  Pass.arc ⟨k, s.opp, u.flip, pullAdd hWin (fun y => -y⁻¹)
      (fun y => chi k * (2 * y.arg - Real.pi) + s.sign * 2 * lp k) noise⟩

/-- The law of the turned-pass arc under the fresh field of the upward word. -/
def flipLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve :=
  ((passWord k s u).field k).map (flipArc k s u)

/-- The retained-arc chart that carries the turned-pass arc to the downward arc. -/
def downChart (r : UpData) : SphereMap :=
  (incident (arcOf r.2.1) r.2.2.1.opp.sign).chart ∘ exchange

/-- **The downward reading is the charted turned-pass arc** (definitional). -/
theorem downRead_eq (k : ℝ) (r : UpData) (y : HField) :
    downRead k r y = (flipArc k r.2.2.1 r.2.2.2 y).map (downChart r) := rfl

theorem measurable_mapCurve_const (F : C(N42_1ChartRead.K, Sph)) :
    Measurable (N42_1RecordOperations.mapCurve F) :=
  N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)

/-- **Pointwise factorization of the downward reading kernel.** -/
theorem readKernel_downRead_eq {k : ℝ} {r : UpData} {F : C(N42_1ChartRead.K, Sph)}
    (hF : Measurable (flipArc k r.2.2.1 r.2.2.2))
    (hc : ContinuousOn (downChart r) (closure half))
    (he : ∀ z : N42_1ChartRead.K, F z = downChart r z)
    (htr : ∀ᵐ y ∂(passWord k r.2.2.1 r.2.2.2).field k,
      (flipArc k r.2.2.1 r.2.2.2 y).trace ⊆ closure half) :
    readKernel k (fun p => downRead k p.1 p.2) r =
      (flipLaw k r.2.2.1 r.2.2.2).map (N42_1RecordOperations.mapCurve F) := by
  unfold readKernel flipLaw
  rw [Measure.map_map (measurable_mapCurve_const F) hF]
  refine Measure.map_congr ?_
  filter_upwards [htr] with y hy
  show downRead k r y = N42_1RecordOperations.mapCurve F (flipArc k r.2.2.1 r.2.2.2 y)
  rw [downRead_eq]
  exact (N42_1RecordOperations.mapCurve_eq hc he hy).symm

/-- The coded downward kernel: a law of turned-pass arcs at a wall code, pushed by a chart code. -/
def codedKernel {Z : Type*} (L : Z → Measure Curve) (p : C(N42_1ChartRead.K, Sph) × Z) :
    Measure Curve :=
  (L p.2).map (N42_1RecordOperations.mapCurve p.1)

theorem isProbabilityMeasure_codedKernel {Z : Type*} {L : Z → Measure Curve}
    (hL : ∀ z, IsProbabilityMeasure (L z)) (p : C(N42_1ChartRead.K, Sph) × Z) :
    IsProbabilityMeasure (codedKernel L p) := by
  haveI := hL p.2
  unfold codedKernel
  exact inferInstance

/-- The record code: the chart code of the record together with the wall code of its side and
remaining wall. -/
def codeOf {Z : Type*} (code : UpData → C(N42_1ChartRead.K, Sph)) (ω : Side × Wall → Z)
    (r : UpData) : C(N42_1ChartRead.K, Sph) × Z :=
  (code r, ω (r.2.2.1, r.2.2.2))

theorem measurable_codeOf {Z : Type*} [MeasurableSpace Z]
    {code : UpData → C(N42_1ChartRead.K, Sph)} {ω : Side × Wall → Z}
    (hcode : Measurable code) (hω : Measurable ω) : Measurable (codeOf code ω) := by
  have h2 : Measurable fun r : UpData => r.2.2 := measurable_snd.comp measurable_snd
  exact hcode.prodMk (hω.comp (h2.fst.prodMk h2.snd))

/-- **The coded factorization on a set of records** (the `hfac` premise of
`N8_2MatchOn.downMatchOn_of_ae_cont`). -/
theorem readKernel_downRead_coded {Z : Type*} {k : ℝ} {L : Z → Measure Curve}
    {ω : Side × Wall → Z} {code : UpData → C(N42_1ChartRead.K, Sph)} {S : Set UpData}
    (hL : ∀ s u, flipLaw k s u = L (ω (s, u)))
    (hS : ∀ r ∈ S, Measurable (flipArc k r.2.2.1 r.2.2.2) ∧
      ContinuousOn (downChart r) (closure half) ∧
      (∀ z : N42_1ChartRead.K, code r z = downChart r z) ∧
      ∀ᵐ y ∂(passWord k r.2.2.1 r.2.2.2).field k,
        (flipArc k r.2.2.1 r.2.2.2 y).trace ⊆ closure half) :
    ∀ r ∈ S, readKernel k (fun p => downRead k p.1 p.2) r = codedKernel L (codeOf code ω r) := by
  intro r hr
  obtain ⟨hF, hc, he, htr⟩ := hS r hr
  rw [readKernel_downRead_eq hF hc he htr, hL]
  rfl

end IGBlueprint.Lib.N8_2Factor
