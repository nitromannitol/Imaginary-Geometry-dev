import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N22_1ExitRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (dyad flr tendsto_dyad_flr dyad_flr_le)

/-- Dyadic evaluation uses only the generated prefix of the radial
path, even when the driver has been frozen after the compact exit. -/
theorem aemeasurable_tip_at_prefix {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Ω → Radial} (hr : AEMeasurable r P) {t S : Ω → ℝ≥0}
    (ht : AEMeasurable t P)
    (hc : ∀ᵐ x ∂P, t x ≤ S x ∧ ContinuousOn (r x).tip (Icc 0 (S x)) ∧
      ∀ u ≤ S x, N20_1T.tipM u (r x).W = (r x).tip u) :
    AEMeasurable (fun x => (r x).tip (t x)) P := by
  let v (n : ℕ) (x : Ω) := N20_1T.tipM (dyad n (flr n (ht.mk t x))) (hr.mk r x).W
  have hv (n : ℕ) : Measurable (v n) := by
    have hi : Measurable (fun x => flr n (ht.mk t x)) := by
      unfold flr
      exact Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp ht.measurable_mk).mul measurable_const)
    intro A hA
    have he : v n ⁻¹' A = ⋃ k : ℕ, {x | flr n (ht.mk t x) = k} ∩
        (fun x => N20_1T.tipM (dyad n k) (hr.mk r x).W) ⁻¹' A := by ext x; simp [v]
    rw [he]
    exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter
      (((N20_1T.measurable_tipM _).comp (N20_1T.measurable_W.comp hr.measurable_mk)) hA)
  refine ((StronglyMeasurable.limUnder (l:=atTop) fun n => (hv n).stronglyMeasurable).measurable.aemeasurable).congr ?_
  filter_upwards [hc, hr.ae_eq_mk, ht.ae_eq_mk] with x hx hxr hxt
  have hdy : ∀ n, dyad n (flr n (t x)) ∈ Icc 0 (S x) :=
    fun n => ⟨zero_le _, (dyad_flr_le n (t x)).trans hx.1⟩
  have hwithin : Tendsto (fun n => dyad n (flr n (t x))) atTop (𝓝[Icc 0 (S x)] (t x)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr _, Eventually.of_forall hdy⟩
  have hlim : Tendsto (fun n => v n x) atTop (𝓝 ((r x).tip (t x))) := by
    have h := (hx.2.1 (t x) ⟨zero_le _, hx.1⟩).comp hwithin
    convert h using 1
    funext n
    simp only [v, ←hxr, ←hxt, hx.2.2 _ (hdy n).2]
  exact hlim.limUnder_eq

end IGBlueprint.Lib.N25_6
