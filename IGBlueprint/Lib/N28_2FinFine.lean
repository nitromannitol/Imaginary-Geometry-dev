import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N23_1FinStop
import IGBlueprint.S21Entrance

/-!
# Node 28.2: almost sure geometry of one sampled ray

`Fine V γ`: the ray is a consistent walk through the exhausting windows (`Walks`) and every level
is ordinary in the sense of node 23.1. `ae_fine`: a ray sample is fine, from the frozen statements
of nodes 22.1 and 23.1 (node 21.2 is used through its proof).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- The frozen statement of node 23.1. -/
def Frozen23_1 : Prop := type_of% @IGBlueprint.n23_1

structure Fine (V : Window) (γ : Ray) : Prop where
  walks : N25_6Fin.Walks V γ
  ord : ∀ n, (γ n).ordinaryTo (Ray.endTime V γ n)
  cover : ⋃ i, points (exhauster V i) = points V

theorem walks_of_rg {p : Seed} {V : Window} {γ : Ray} (h : Rg p V γ) : N25_6Fin.Walks V γ := by
  have hat : ∀ n, (γ n).η (Ray.endTime V γ n) ∈ closure (points (exhauster V n)) := by
    intro n
    obtain ⟨-, h2, -⟩ := (h.adm n).1
    have hcont : ContinuousWithinAt (γ n).η (Iio (Ray.endTime V γ n)) (Ray.endTime V γ n) :=
      ((h.adm n).2.1.1.2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self
    exact hcont.mem_closure (by rw [closure_Iio]; exact self_mem_Iic) fun s hs => h2 s hs
  refine ⟨fun i => (h.ex.1 i).2.2, hat, h.cons, fun n => (h.adm n).2.1.1, fun n t ht => ?_⟩
  have hcl : closure (points (exhauster V n)) ⊆ points V := (h.ex.1 n).1.2.2.2
  rcases ht.lt_or_eq with h1 | rfl
  · exact hcl (subset_closure ((h.adm n).1.2.1 t h1))
  · exact hcl (hat n)

variable {Ω : Type} [MeasurableSpace Ω]

theorem ae_fine (h22 : Frozen22_1) (h23 : Frozen23_1) {b : Background} {p : Seed} (hp : p.good)
    (hq : p.q < 4) (hb : b.fits p) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hs : RaySample b p P z θ h γ) : ∀ᵐ x ∂P, Fine (around b.U z) (γ x) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := exitLaws_of h22 hp hV
    have h4 : ∀ᵐ y ∂maximal p (around U z) (fun w => m (w + z) + θ * p.σ), ∀ n,
        (y.1 n).ordinaryTo (Ray.endTime (around U z) y.1 n) := ae_all_iff.2 fun n => by
      have h5 := (h23 p hp hq).2.1 _ (exhauster (around U z) n) _ hV (hE.ex.1 n).1
      rw [← (hE.max.2.2 n).2] at h5
      exact ae_of_ae_map (hE.max.2.2 n).1 h5
    rw [← hs'.2] at h4
    filter_upwards [rg_proper hE hs', ae_of_ae_map hs'.1 h4] with x x1 x2
    exact ⟨walks_of_rg x1, x2, x1.ex.2⟩
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hE := entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
    have hfull := hE.full
    have h1 : IsEntrance p (entrance p) :=
      Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
    have ho : ∀ᵐ y ∂entrance p, ∀ T, y.1.ordinaryTo T := by
      have h2 := (h23 p hp hq).1
      rw [← h1.1.1] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    rw [← he.2] at hfull ho
    filter_upwards [hal, ae_of_ae_map he.1 hfull, ae_of_ae_map he.1 ho] with x ⟨j, _, hj⟩ hx hx'
    have hr : Rg p ⊤ ((e x).addIndex j).sequence := rg_plane hx j
    rw [hj, around_top hU]
    refine ⟨walks_of_rg hr, fun n => ?_, hr.ex.2⟩
    have h0 := (hr.ex.1 n).1.1
    have hc : Continuous (e x).η := N24_5.continuous_η_of_generated fun T => (hx.can.2 T).1
    exact N23_1Fin.ordinaryTo_exit_congr (e := (e x).exitRay (exhauster ⊤ n)) rfl
      (N23_1Fin.ordinaryTo_exitRay hc (Starts.tendsto hx.st) h0 hx')

end IGBlueprint.Lib.N28_2Fin
