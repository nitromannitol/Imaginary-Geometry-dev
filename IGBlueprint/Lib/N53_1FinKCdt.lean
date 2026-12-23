import IGBlueprint.Lib.N53_1FinKVis
import IGBlueprint.Lib.N48_2FinFld

/-!
# Node 53.1, `HostStep`: the field of a disk is the field of the plane

`cdt_of`: the data `Cdt` of a disk. The field of the disk is read in the section of its wall, which is a shift of the plane field by a period; the period is a full turn
of the argument of the chart. `ray_data`: for almost every plane field the rays from the marks have the contact data of 62.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin (pth rays)
open IGBlueprint.Lib.N36_2Fin (ang prj arl uns_eq)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_3Fin (Meet meet_ae)

variable {k : ℝ}

/-- **The data of a disk.** -/
theorem cdt_of {S₀ : Set Sample} {E E' : ℂ → PlaneRay} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {q : ℕ → ℂ} {i m : ℕ}
    (G : Pln k E E' (range q) δ A P s₀ s₁ t₀ t₁ l (q i) (q m)) (hc : ContinuousOn (l.chartAt (q i)) (closure half)) {g g' : PlaneField} (hg : fieldCongr (sd k).r g g')
    {R : Side → ℂ → Passage} (hR : ∀ e, ∀ v ∈ range q, Rp k (ang e) (pth (e.select E E') v) (R e v))
    (hM : ∀ e, ∀ v ∈ range q, ∀ e', ∀ v' ∈ range q, Meet k (tst k S₀) g (R e v) (R e' v')) :
    ∃ B, Cdt k S₀ E E' (range q) l (q i) (l.unsigned k (q i) g') g R B := by
  obtain ⟨n, rfl⟩ := hg
  have hk := G.W.flow
  have eF : EqOn (localCoord (l.chartAt (q i))) (prj l (q i)) H := fun ζ hζ => G.loc_eq (subset_closure hζ)
  have hi : InjOn l.project H := fun x hx y hy e => by
    refine OnePoint.coe_injective (G.chart_inj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_)
    show l.chartAt (q i) (pt x) = l.chartAt (q i) (pt y)
    rw [G.at_cl (subset_closure hx), G.at_cl (subset_closure hy)]
    exact congrArg (fun w => pt (w + q i)) e
  have hip : InjOn (prj l (q i)) H := fun x hx y hy e => hi hx hy (add_right_cancel e)
  have hL := N48_2Fin.prj_lift (z := q i) G.val
  have hd : DifferentiableOn ℂ (prj l (q i)) H :=
    (Complex.differentiable_exp.comp_differentiableOn (N34_5FinDsk.lift_conf G.val).1).add_const (q i)
  have hB : Lift H (localCoord (l.chartAt (q i))) fun ζ => arl l ζ - n * (2 * π) := by
    refine ⟨hL.1.sub continuousOn_const, fun ζ hζ => ?_⟩
    rw [(eF.eventuallyEq_of_mem (N29_7Fin.H_open.mem_nhds hζ)).deriv_eq]
    exact (N29_1.argOf_add_int_mul n).1 (by rw [show arl l ζ - n * (2 * π) + n * fullTurn = arl l ζ by unfold fullTurn; ring]; exact hL.2 ζ hζ)
  refine ⟨fun ζ => arl l ζ - n * (2 * π), hR, hM, hc, hd.congr eF, fun x hx y hy e => hip hx hy (by rwa [eF hx, eF hy] at e), hB, ?_⟩
  have hr : (sd k).r = chi k * (2 * π) := by
    have h1 := (N34_5FinDsk.seed_flow k hk.1).1
    have h2 : (sd k).r / fullTurn - chi k = 0 := h1
    have h3 : (sd k).r / (2 * π) = chi k := sub_eq_zero.1 h2
    rwa [div_eq_iff (by positivity)] at h3
  rw [uns_eq hk.1 G.val hi]
  have hT : MapsTo (prj l (q i)) (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  have h1 := PlaneTurn.pullAdd_shift (V := hWin) (U := ⊤) hd hip hT (g := fun ζ => -chi k * (arl l ζ - n * (2 * π))) (g' := fun ζ => -chi k * arl l ζ)
    (continuousOn_const.mul hB.1) (n * (sd k).r) (n * (sd k).r) (fun ζ _ => by show -chi k * _ = _ - _; rw [hr]; ring) g
  rw [h1, sub_self, N25_2Pin.shift_zero]
  exact N14_1.pullAdd_congrOn (fun z hz => (eF hz).symm) (fun _ _ => rfl) _

/-- **The rays from the marks have the contact data.** -/
theorem ray_data (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {S₀ : Set Sample} (hS : Carrier k S₀) (q : ℕ → ℂ) :
    ∀ᵐ g ∂plaw (sd k), ∃ R : Side → ℂ → Passage, (∀ e, ∀ v ∈ range q, Rp k (ang e) (pth (e.select (rays F (π / 2) g) (rays F (-π / 2) g)) v) (R e v)) ∧
      ∀ e, ∀ v ∈ range q, ∀ e', ∀ v' ∈ range q, Meet k (tst k S₀) g (R e v) (R e' v') := by
  choose T hTm hT hT' using fun p : Side × ℕ => exists_ray_sample hk hF (ang p.1) (q p.2)
  have hcs : Countable Side := by infer_instance
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) (fun p : Side × ℕ => q p.2) (fun p => ang p.1) id (fun h p => T p h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun p => hT p⟩
  filter_upwards [meet_ae hk hfam (usual_tst hk hS), ae_all_iff.2 hT', ae_all_iff.2 fun p : Side × ℕ => ae_ray hk hF (ang p.1) (q p.2)] with g a3 a4 a5
  have hsel : ∀ (e : Side) v, e.select (rays F (π / 2) g) (rays F (-π / 2) g) v = ray F (ang e) v g := fun e v => by cases e <;> rfl
  have hex : ∀ v : ℂ, ∃ j, v ∈ range q → q j = v := fun v => by
    by_cases h : v ∈ range q
    · obtain ⟨j, hj⟩ := h; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using hex
  refine ⟨fun e v => Passage.ray ⊤ (q (J v)) (T (e, J v) g) k (ang e), fun e v hv => ?_, fun e v hv e' v' hv' => (a3 (e, J v) (e', J v')).2⟩
  obtain ⟨n, hn⟩ := a4 (e, J v)
  dsimp only at hn ⊢
  rw [hn, hJ v hv]
  have := rp_ray (k := k) (θ := ang e) (z := q (J v)) (a5 (e, J v)) n
  dsimp only at this
  rw [hJ v hv] at this
  show Rp k (ang e) (pos (e.select (rays F (π / 2) g) (rays F (-π / 2) g) v) v) _
  rw [hsel]; exact this

end IGBlueprint.Lib.N53_1Fin
