import IGBlueprint.Lib.N28_4FinPolar
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N29_6FinStop
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N26_3FinPlane
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.S28ReturnsData
import IGBlueprint.S21Entrance

/-!
# The companion of node 28.4: dimension of the traces, polarity of fixed points

`traceDimension`: the traces have dimension at most `1+p.q/8` and miss fixed points, for every background. In the plane it is
`ae_dimH_range` and `ae_notMem_range`; in a proper domain every compact exit is absolutely
continuous with respect to the whole-plane path (`N29_6Fin.transfer`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- The trace has dimension at most `d` and misses `v`. -/
def Thin (d : ℝ) (v : ℂ) (c : Curve) : Prop :=
  dimH c.finiteTrace ≤ ENNReal.ofReal d ∧ v ∉ c.finiteTrace

variable {p : Seed} {U V : Window} {m : ℂ → ℝ} {v z : ℂ}

theorem ae_thin_ray (hp : p.good) (hq : p.q < 4) (hv : v ≠ 0) :
    ∀ᵐ e ∂p.rayLaw, ∀ T, Thin (1+p.q/8) v (e.prefixTo T) := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, ae_dimH_range hp hq, ae_notMem_range hp hq hv]
    with e he hd hr T
  rw [Thin, N26_1Fin.finiteTrace_prefix (he.1 T)]
  constructor
  · rw [PlaneRay.trace, insert_eq, dimH_union, dimH_singleton]
    exact max_le (by positivity) ((dimH_mono (image_subset_range _ _)).trans hd)
  · rintro (h | ⟨t, -, rfl⟩)
    · exact hv h
    · exact hr ⟨t, rfl⟩

theorem ae_thin_exit (hp : p.good) (hq : p.q < 4) (hU : properData U m) (hV : exitWindow V U)
    (hv : v ≠ 0) : ∀ᵐ x ∂exitJoint p m V U, Thin (1+p.q/8) v (x.1.exitPath V) := by
  refine N29_6Fin.transfer hp hU hV (uniqueExit p hp U m hU V hV)
    (P := fun e => Thin (1+p.q/8) v (e.exitPath V)) (fun e hl => ?_)
    ((ae_thin_ray hp hq hv).mono fun e h => h _)
  have h1 : (N26_1Fin.bare V e).exitPath V = e.exitPath V := by
    unfold PlaneRay.exitPath
    rw [N26_1Fin.bare_exit hl]
    exact N29_6Fin.prefixTo_congr (T := e.exitTime V)
      (fun u hu => by change e.η (min (e.exitTime V) u) = e.η u; rw [min_eq_right hu]) le_rfl
  rw [h1]

theorem ae_thin_maximal (hp : p.good) (hq : p.q < 4) (hU : properData U m) (hv : v ≠ 0) :
    ∀ᵐ x ∂maximal p U m, ∀ i, Thin (1+p.q/8) v (Ray.code U x.1 i) := by
  have hE := N25_1Fin.exitLaws_of n22_1_of hp hU
  refine ae_all_iff.2 fun i => ?_
  have h1 := hE.max.2.2 i
  exact ae_of_ae_map h1.1 (h1.2 ▸ ae_thin_exit hp hq hU (hE.ex.1 i).1 hv)

theorem thin_translate {d : ℝ} {c : Curve} (h : Thin d (v - z) c) : Thin d v (c.map (translate z)) := by
  have h1 : (c.map (translate z)).finiteTrace = (fun w => w + z) '' c.finiteTrace := by
    unfold Curve.finiteTrace
    rw [N30_2Trace.trace_map c (N5_2.continuous_translate z)]
    ext w
    constructor
    · rintro ⟨y, hy, hw⟩
      induction y using OnePoint.rec with
      | infty => exact absurd hw.symm (OnePoint.coe_ne_infty w)
      | coe u => exact ⟨u, hy, OnePoint.coe_injective hw⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨pt u, hu, rfl⟩
  rw [Thin, h1]
  constructor
  · refine le_trans ?_ h.1
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simp).dimH_image_le _
  · rintro ⟨u, hu, hw⟩
    exact h.2 (by rw [← hw]; simpa using hu)

variable {Ω : Type} [MeasurableSpace Ω]

theorem ae_thin_sample {b : Background} (hp : p.good) (hq : p.q < 4) (hf : b.fits p) {P : Measure Ω}
    {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) (hv : v ≠ z) :
    ∀ᵐ x ∂P, ∀ i, Thin (1+p.q/8) v (Ray.geometry b.U z (γ x) i) := by
  have hv' : v - z ≠ 0 := sub_ne_zero.2 hv
  suffices h1 : ∀ᵐ x ∂P, ∀ i, Thin (1+p.q/8) (v-z) (Ray.code (around b.U z) (γ x) i) from
    h1.mono fun x hx i => thin_translate (hx i)
  obtain ⟨hz, -, hs⟩ := hs
  rcases N25_1Fin.bg_cases hf with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact ae_of_ae_map (f := fun x => (γ x, _)) hs'.1
      (hs'.2 ▸ ae_thin_maximal hp hq (N30_2Around.properData_around _ h1 hU h3 h2 hz) hv')
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := N25_1Fin.entLaws_of IGBlueprint.n21_2 hp
    have hex : Exhausts ⊤ (exhauster ⊤) := N29_1.exhauster_top
    have hthin : ∀ᵐ y ∂entrance p, ∀ T, Thin (1+p.q/8) (v-z) (y.1.prefixTo T) := by
      have h1 : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
      exact ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (h1.1.1 ▸ ae_thin_ray hp hq hv')
    have hl : ∀ᵐ y ∂entrance p, ∀ i, Leaves (exhauster ⊤ i) y.1 := ae_all_iff.2 fun i =>
      (ae_of_ae_map measurable_fst.aemeasurable
        (hE.ray _ (hex.1 i).1.1 (hex.1 i).1.2.2.1)).mono fun y hy => hy.2
    rw [← he.2] at hthin hl
    filter_upwards [hal, ae_of_ae_map he.1 hthin, ae_of_ae_map he.1 hl] with x ⟨j, _, hj⟩ hx hl i
    rw [hj, N25_1Fin.around_top hU]
    change Thin _ _ ((((e x).addIndex j).exitRay (exhauster ⊤ i)).exitPath (exhauster ⊤ i))
    rw [N26_3Fin.exitPath_sequence (hl i) j]
    exact hx _

/-- **The companion of 28.4.** -/
theorem traceDimension :
    ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (b : Background) (p : Seed) (_ : p.good)
      (_ : p.q < 4) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld b.U)
      (γ : Ω → ι → Ray) (_ : RayFamily b p P z θ h γ),
      (∀ᵐ x ∂P, ∀ i, dimH (Ray.rangeAt b.U (z i) (γ x i)) ≤ ENNReal.ofReal (1+p.q/8)) ∧
        ∀ i, ∀ v ∈ points b.U, v ≠ z i → ∀ᵐ x ∂P, v ∉ Ray.rangeAt b.U (z i) (γ x i) := by
  intro Ω ι _ _ b p hp hq P z θ h γ hf
  constructor
  · refine ae_all_iff.2 fun i => ?_
    filter_upwards [ae_thin_sample (v := z i + 1) hp hq hf.1 (hf.2.2.2.1 i) (by simp)] with x hx
    rw [Ray.rangeAt, dimH_iUnion]
    exact iSup_le fun n => (hx n).1
  · intro i v _ hv
    filter_upwards [ae_thin_sample hp hq hf.1 (hf.2.2.2.1 i) hv] with x hx hm
    obtain ⟨n, hn⟩ := mem_iUnion.1 hm
    exact (hx n).2 hn

end IGBlueprint.Lib.N28_4Fin
