import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N28_2RideCorr
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_5SeedFields

/-! A completed ride of a reserved helper is a crossing. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5 (Lab Draw)

/-- Centring a field at `z`, adding a constant and undoing both restricts the field. -/
theorem move_back {V O : Window} (hOV : O ≤ V) (z : ℂ) (c : ℝ) (f : Fld V) :
    moveField O (-z) (-c) (moveField (around V z) z c f) = restrictField O f := by
  have hm1 : MapsTo (fun w : ℂ => w + z) (points (around V z)) (points V) := fun w hw =>
    N27_5.points_around_iff.1 hw
  have hm2 : MapsTo (fun w : ℂ => w + (-z)) (points V) (points (around V z)) := fun w hw =>
    N27_5.points_around_iff.2 (by simpa using hw)
  have h1 : restrictField O (moveField V (-z) (-c) (moveField (around V z) z c f)) =
      moveField O (-z) (-c) (moveField (around V z) z c f) :=
    N21_2.restrictField_pullAdd hOV (differentiable_id.add_const (-z)).differentiableOn
      (add_left_injective (-z)).injOn hm2 continuousOn_const _
  rw [← h1, N25_1.moveField_inv z c hm1 hm2 f]

theorem across_of_ride {p : Seed} {F : Frame} (hv : F.valid p) {B : HelperTest}
    {x : PlanePair p} (hx : PlaneReg p x)
    {f : Fld F.V} {y : Draw} (hN : F.Near p x f) (hT : F.Typical p B f y) (hR : F.Regular p y)
    {i : ℤ} {t T r s : ℝ} {g : ℝ → ℝ} {b : Passage} (hb : b ∈ F.row p y 1)
    (h : Rides (strand p x i (F.m 1)) b p.q r s g) (hr : r < t) (hs : T < s)
    (hO : MapsTo (strand p x i (F.m 1)).pos (Icc r s) (points F.O))
    (hm : ∀ q ∈ Icc r s, F.l.marked ⊤ (x.1.addIndex i).sequence q (F.m 1))
    (he : b.earlier (g r) ⊆ points F.O) : Across p x i (F.m 1) t T B := by
  obtain ⟨⟨q, lab⟩, hq, rfl⟩ := hb
  obtain rfl : q = 1 := hq
  obtain ⟨hD, hOV, hOc, hz0, ⟨N, hON, hNl⟩, -, -⟩ := hv
  obtain ⟨hA, htail⟩ := hR (1, lab)
  obtain ⟨hrs, hsub, hmono, hcont, hcor, hlift⟩ := h
  obtain ⟨-, hpos, hloc⟩ := hx.strand i (F.m 1)
  set b := F.ray p y (1, lab) with hbdef
  have hrI : r ∈ Icc r s := left_mem_Icc.2 hrs.le
  have hsI : s ∈ Icc r s := right_mem_Icc.2 hrs.le
  have hOVle : F.O ≤ F.V := subset_closure.trans hOV.2
  have hlt : g r < g s := hmono hrI hsI hrs
  have honto : SurjOn g (Icc r s) (Icc (g r) (g s)) := intermediate_value_Icc hrs.le hcont
  have hbI : Icc (g r) (g s) ⊆ b.I := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := honto hw
    exact (hcor v hv).1
  have hbf : ∀ w ∈ Icc (g r) (g s), b.fresh w := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := honto hw
    exact (hcor v hv).2.1
  have hzO : F.z 1 lab.1 ∈ points F.O := by
    refine he (mem_closure_of_tendsto htail ?_)
    filter_upwards [Iic_mem_atBot (g r)] with w hw
    exact ⟨w, ⟨hA.down _ (hcor r hrI).1 hw, hw⟩, rfl⟩
  have hinj : InjOn (strand p x i (F.m 1)).pos (Icc r s) := by
    intro v hv w hw hvw
    refine hmono.injOn hv hw (fresh_inj (hcor v hv).2.1 (hcor w hw).2.1 ?_)
    rw [(hcor v hv).2.2, (hcor w hw).2.2, hvw]
  have hcorr : N27_3.Corr (strand p x i (F.m 1)) b r s (g r) (g s) g :=
    ⟨hmono, hcont, rfl, rfl, honto, fun v hv => (hcor v hv).2.2.symm⟩
  have hag : (strand p x i (F.m 1)).agreesOn b p.q r s (g r) (g s) :=
    N27_3.agreesOn_of_corr hrs hlt hcorr (by rw [hpos]; exact hx.cont.continuousOn) hinj
      (hA.cont.mono hbI) (fun v _ => hloc v) (fun w hw => hA.loc w (hbI hw)) hrI (hlift r hrI)
  have hchart : moveField F.O (-F.z 1 lab.1) (-F.θ p 1 * chi p.q)
      (moveField (around F.V (F.z 1 lab.1)) (F.z 1 lab.1) (F.θ p 1 * chi p.q) f) =
      F.l.field F.O p x.2.rep := by
    rw [neg_mul, move_back hOVle]
    exact hN
  exact ⟨F.V, F.O, F.l, F.z 1 lab.1, hD, hOV, hOc, hz0,
    ⟨hNl.1.mono (subset_closure.trans hON.2), fun w hw => hNl.2 w (hON.2 (subset_closure hw))⟩,
    hzO, _, hT (1, lab), hchart, r, s, g r, g s, hr, hs, hsub, hO, hm, ⟨hlt, hbI, hbf⟩, hag⟩

end IGBlueprint.Lib.N28_2
