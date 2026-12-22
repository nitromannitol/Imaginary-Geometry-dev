import IGBlueprint.Lib.N25_1FinRead
import IGBlueprint.Lib.N22_1FinSel

/-!
# Node 25.1: a plane ray as a sequence of stopped rays, and the integers of the field

* `rg_plane`, `stop_plane`: the sequence of a canonical ray is regular; its stopped rays.
* `exists_turn_rep`, `exists_turn_loc`: the integers between a field and its representatives, in
  the plane and in a window.
* `near_read`: the values on tests near the seed of the locally pinned field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric

variable {p : Seed} {e : PlaneRay} {W O : Window}

/-- A canonical ray which leaves every compact window. -/
structure Full (e : PlaneRay) : Prop where
  can : e.canonical
  st : e ∈ Starts
  lv : ∀ W : Window, (0 : ℂ) ∈ points W → IsCompact (closure (points W)) → Leaves W e

theorem full_of (hc : e.canonical) (hs : e ∈ Starts)
    (h : ∀ V U : Window, insideCompactly V U → ∃ s, e.η s ∉ points V) : Full e :=
  ⟨hc, hs, fun W h0 hW => leaves_of h0 (Starts.tendsto hs) hs.1.2.1 (h W ⊤ ⟨hW, subset_univ _⟩)⟩

theorem Full.adm (h : Full e) (h0 : (0 : ℂ) ∈ points W) (hW : IsCompact (closure (points W))) :
    Adm p W (e.exitRay W) := by
  have hsp : SamePast e (e.exitRay W) (e.exitTime W) := SamePast.absolute e _
  have hl := h.lv W h0 hW
  have hT : (e.exitRay W).exitTime W = e.exitTime W := exitTime_congr hsp hl le_rfl
  have hl' := leaves_congr hsp hl le_rfl
  have hc := h.can.2 (e.exitTime W)
  refine ⟨⟨hl'.1, hl'.2, ?_⟩, ?_, fun _ => ?_⟩
  · show (e.exitRay W).absolute ((e.exitRay W).exitTime W) = e.exitRay W
    rw [hT]
    exact absolute_absolute e le_rfl
  · rw [hT]; exact hsp.admissibleTo ⟨hc.1, hc.2.1⟩
  · rw [hT]; exact hsp.passiveTo hc.2

theorem Full.exit_exit (h : Full e) (h0 : (0 : ℂ) ∈ points W) (hWO : points W ⊆ points O)
    (hO : IsCompact (closure (points O))) : (e.exitRay O).exitRay W = e.exitRay W := by
  have hW := hO.of_isClosed_subset isClosed_closure (closure_mono hWO)
  have hl := h.lv W h0 hW
  have hle : e.exitTime W ≤ e.exitTime O :=
    exitTime_le h0 (Starts.tendsto h.st) fun hh => (h.lv O (hWO h0) hO).1 (hWO hh)
  unfold PlaneRay.exitRay
  rw [exitTime_congr (SamePast.absolute e _) hl hle, absolute_absolute _ hle]

theorem rg_plane (h : Full e) (i : ℤ) : Rg p ⊤ (e.addIndex i).sequence := by
  have hex : Exhausts ⊤ (exhauster ⊤) := N29_1.exhauster_top
  have ha : ∀ n, Adm p (exhauster ⊤ n) (e.exitRay (exhauster ⊤ n)) := fun n =>
    h.adm (hex.1 n).1.1 (hex.1 n).1.2.2.1
  have h1 : Rg p ⊤ e.sequence := ⟨hex, ha, fun n => ⟨(ha n).1, h.exit_exit (hex.1 n).1.1
    (subset_closure.trans (hex.1 n).2.2) (hex.1 (n + 1)).1.2.2.1⟩⟩
  exact h1.addIndex i

theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  cases e
  simp only [PlaneRay.addIndex, PlaneRay.mk.injEq, and_true]
  funext s; push_cast; ring

theorem stop_plane (h : Full e) (i j : ℤ) (h0 : (0 : ℂ) ∈ points W)
    (hW : IsCompact (closure (points W))) :
    (Ray.stop ⊤ W (e.addIndex i).sequence).addIndex j =
      (e.addIndex (i + j)).absolute (e.exitTime W) := by
  have hr := rg_plane (p := default) h i
  have hWt : insideCompactly W ⊤ := ⟨hW, subset_univ _⟩
  obtain ⟨n, hn⟩ := exists_level hr.ex hWt
  have h2 : ((e.addIndex i).sequence n).exitRay W = (e.exitRay W).addIndex i := by
    show ((e.exitRay (exhauster ⊤ n)).exitRay W).addIndex i = _
    rw [h.exit_exit h0 (subset_closure.trans hn) (hr.ex.1 n).1.2.2.1]
  rw [hr.stop_eq h0 hWt (subset_closure.trans hn), h2, addIndex_addIndex]
  rfl

/-! ### The integers -/

theorem exists_turn_rep {r : ℝ} (hr : 0 < r) (g : PlaneField) :
    ∃ m : ℤ, g = shift (reduceField r g).rep (m * r) :=
  N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec (V := ⊤) ⟨0, trivial⟩ hr (reduceField r g)).1

theorem exists_turn_loc {r : ℝ} (hr : 0 < r) (hO : (points O).Nonempty) (g : PlaneField) :
    ∃ m : ℤ, (Background.plane r).gauge.localize O g = shift (restrictField O g) (m * r) := by
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1
    (N25_2Pin.rep_spec hO hr (reduceField r (restrictField O g))).1.symm
  exact ⟨m, hm⟩

/-- A test near the seed, at its place. -/
def atSeed (z : ℂ) (φ : TestC) : TestC :=
  ⟨fun w => φ (w + -z), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-z)), subset_univ _⟩

theorem tsupport_atSeed (z : ℂ) (φ : TestC) :
    tsupport (atSeed z φ : ℂ → ℝ) = (· + -z) ⁻¹' tsupport (φ : ℂ → ℝ) :=
  N30_2Around.tsupport_translate _ _

theorem mass_atSeed (z : ℂ) (φ : TestC) : mass (atSeed z φ) = mass φ :=
  integral_add_right_eq_self (fun w => φ w) (-z)

theorem move_atSeed {V : Window} (z : ℂ) (c : ℝ) (hV : V = around ⊤ z) (g : PlaneField) (φ : TestC)
    (φ' : Test V) (hφ : ∀ w, φ' w = φ w) :
    moveField V z c g φ' = g (atSeed z φ) + c * mass φ := by
  subst hV
  have h1 := moveField_mv (U := ⊤) (z := z) c g (atSeed z φ)
  have h2 : mv z (atSeed z φ) = φ' := by
    ext w
    rw [mv_apply, hφ]
    show φ (w + z + -z) = φ w
    rw [add_neg_cancel_right]
  rw [h2, mass_atSeed] at h1
  exact h1

end IGBlueprint.Lib.N25_1Fin
