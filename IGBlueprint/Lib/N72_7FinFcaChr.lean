import IGBlueprint.Lib.N72_7FinFcaPhi
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N72_3FinInj
import IGBlueprint.Lib.N37_4FinTipOwJ
import IGBlueprint.Lib.N14_1FinTrcFwdPar
import IGBlueprint.Lib.N44_2FinTgt

/-!
# Node 72.7, `CarryStepH`: the chart of the walk

The walk has its target on the lap: its chart is `oc d φ` after the change `mv m x₀` of the target. The lift, the domain and the field of this chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good)
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_H psi_injOn psi_diff targ_lift H_ne' target_pt)
open IGBlueprint.Lib.N72_5Fin (passageField)
open QuantumZipper (H)

/-! ### The change of the target -/

/-- From the frame with the target `m` to the outward frame. -/
def mv (m x₀ : ℝ) : SphereMap := translate (x₀ : ℂ) ∘ targetMap m

/-- The same in coordinates. -/
def mc (m x₀ : ℝ) (z : ℂ) : ℂ := psi m z + x₀

variable {m x₀ : ℝ}

theorem mv_turn (hm : m ≠ 0) : N47_2Fin.Turn (mv m x₀) := (N47_2Fin.turn_translate x₀).comp (N47_2Fin.turn_target hm)

theorem mv_pt {z : ℂ} (hz : z ≠ -m) : mv m x₀ (pt z) = pt (mc m x₀ z) := by
  show translate (x₀ : ℂ) (targetMap m (pt z)) = _
  rw [target_pt hz, mc, psi_val hz]; rfl

theorem mc_H (hm : m ≠ 0) : MapsTo (mc m x₀) H H := fun z hz => by
  have h1 : 0 < (psi m z).im := psi_H hm hz
  show 0 < (psi m z + x₀).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1

theorem mc_diff : DifferentiableOn ℂ (mc m x₀) H := (psi_diff m).add_const _

theorem mc_inj (hm : m ≠ 0) : InjOn (mc m x₀) H := fun _ hz _ hw e => psi_injOn hm hz hw (add_right_cancel e)

theorem mc_lift (hm : m ≠ 0) : Lift H (mc m x₀) (targetArgument m) := by
  obtain ⟨h1, h2⟩ := targ_lift hm
  refine ⟨h1, fun z hz => ?_⟩
  have := h2 z hz
  rwa [show deriv (mc m x₀) z = deriv (psi m) z from deriv_add_const _]

variable {Φ : SphereMap} {a : ℂ → ℝ} {p : ConeProfile} {x : DiskPair}

theorem coord_mv (z : ℂ) (hz : z ∈ H) : localCoord (Φ ∘ mv m x₀) z = localCoord Φ (mc m x₀ z) := by
  show value (Φ (mv m x₀ (pt z))) = value (Φ (pt (mc m x₀ z)))
  rw [mv_pt (H_ne' hz)]

theorem lift_diff {f : ℂ → ℂ} (ha : Lift H f a) : DifferentiableOn ℂ f H := fun z hz =>
  (differentiableAt_of_deriv_ne_zero (ha.2 z hz).1).differentiableWithinAt

theorem cht_mv (hm : m ≠ 0) (h : Cht Φ) : Cht (Φ ∘ mv m x₀) := by
  have t := mv_turn (x₀ := x₀) hm
  refine ⟨h.cont.comp t.cont.continuousOn t.maps', h.inj.comp t.inj.injOn t.maps', h.up.comp t.maps, ?_⟩
  exact (h.diff.comp mc_diff (mc_H hm)).congr fun z hz => coord_mv z hz

theorem image_mv (hm : m ≠ 0) : (Φ ∘ mv m x₀) '' half = Φ '' half := by rw [image_comp, (mv_turn hm).image]

theorem lift_mv (hm : m ≠ 0) (h : Cht Φ) (ha : Lift H (localCoord Φ) a) :
    Lift H (localCoord (Φ ∘ mv m x₀)) (fun z => a (mc m x₀ z) + targetArgument m z) := by
  obtain ⟨h1, h2⟩ := N14_1.lift_comp_on N59_2Fin.isOpen_uh N59_2Fin.isOpen_uh h.diff mc_diff (mc_H hm) ha (mc_lift hm)
  refine ⟨h1, fun z hz => ?_⟩
  have := h2 z hz
  rwa [show deriv (localCoord Φ ∘ mc m x₀) z = deriv (localCoord (Φ ∘ mv m x₀)) z from
    (Filter.eventuallyEq_of_mem (N59_2Fin.isOpen_uh.mem_nhds hz) fun w hw => (coord_mv w hw).symm).deriv_eq] at this

/-- The window seen from the target. -/
def mw (m x₀ : ℝ) (V : Window) : Window := ⟨H ∩ mc m x₀ ⁻¹' points V, mc_diff.continuousOn.isOpen_inter_preimage N59_2Fin.isOpen_uh V.isOpen⟩

/-- **The field seen from the target.** -/
theorem field_mv (hm : m ≠ 0) (h : Cht Φ) (hU : InjOn coneProjection (Φ '' half)) (ha : ContinuousOn a H) {V : Window} (hV : V ≤ hWin) {g₀ : HField}
    (e : restrictField V g₀ = restrictField V (passageField p x Φ a)) :
    restrictField (mw m x₀ V) (targetField (dual p.K) m (moveField hWin x₀ 0 g₀)) =
      restrictField (mw m x₀ V) (passageField p x (Φ ∘ mv m x₀) fun z => a (mc m x₀ z) + targetArgument m z) := by
  have hW : points hWin = H := N4_1.points_hWin
  have hp : ∀ z ∈ H, Φ (pt z) = pt (localCoord Φ z) := fun z hz => h.pt_eq hz
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ Φ)) H :=
    (((differentiableOn_const _).div h.diff fun y hy => N72_6Fin.ne0 (h.mapsH hy)).cexp).congr fun z hz => N72_6Fin.Car.proj_val hp h.mapsH hz
  have q3 : MapsTo (localCoord (coneProjection ∘ Φ)) H (points dWin) := fun z hz => by
    rw [N46_3Fin.dpts, N72_6Fin.Car.proj_val hp h.mapsH hz]
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact N72_6Fin.Car.turn_neg (h.mapsH hz)
  have hne : ∀ z ∈ H, coneProjection (Φ (pt z)) = pt (localCoord (coneProjection ∘ Φ) z) := fun z hz => by
    rw [N72_6Fin.Car.proj_val hp h.mapsH hz, hp z hz, N72_6Fin.cone_pt (N72_6Fin.ne0 (h.mapsH hz))]
  have qi : InjOn (localCoord (coneProjection ∘ Φ)) H := fun z hz w hw e => by
    have h1 : coneProjection (Φ (pt z)) = coneProjection (Φ (pt w)) := by rw [hne z hz, hne w hw, e]
    have h2 := hU ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ h1
    exact OnePoint.coe_injective (h.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) h2)
  have qa : ContinuousOn (N72_6Fin.Car.padd p Φ a) H := N72_6Fin.Car.padd_cont h.diff h.mapsH ha
  set b : ℂ → ℝ := fun z => -chi (dual p.K) * targetArgument m z with hb
  have cb : ContinuousOn b H := continuousOn_const.mul (targ_lift hm).1
  have wH : ∀ {z}, z ∈ points (mw m x₀ V) → z ∈ H := fun hz => hz.1
  have wV : MapsTo (mc m x₀) (points (mw m x₀ V)) (points V) := fun z hz => hz.2
  have wle : mw m x₀ V ≤ hWin := fun z hz => by show z ∈ points hWin; rw [hW]; exact hz.1
  -- both fields come from the outward frame
  have e1 : ∀ k : HField, targetField (dual p.K) m (moveField hWin x₀ 0 k) = pullAdd hWin (mc m x₀) b k := fun k => by
    unfold targetField coordField moveField
    rw [N4_6FieldCompose.pullAdd_comp (V := hWin) (W := hWin) (f := fun w : ℂ => w + (x₀ : ℂ)) (a := fun _ => (0 : ℝ)) (g := localCoord (targetMap m)) (by fun_prop) (add_left_injective _).injOn
      (fun z hz => ?_) continuousOn_const (hW ▸ psi_diff m) (hW ▸ psi_injOn hm) (hW ▸ fun z hz => psi_H hm hz) (hW ▸ cb)]
    · refine N21_2Fin.pullAdd_congr_window _ (fun z _ => rfl) fun z _ => ?_
      show (0 : ℝ) + _ = _; rw [zero_add]
    · rw [hW] at hz ⊢
      show 0 < (z + (x₀ : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  have e2 : passageField p x (Φ ∘ mv m x₀) (fun z => a (mc m x₀ z) + targetArgument m z) = pullAdd hWin (mc m x₀) b (passageField p x Φ a) := by
    rw [N72_6Fin.Car.passage_eq, N72_6Fin.Car.passage_eq, N4_6FieldCompose.pullAdd_comp (V := hWin) (W := hWin) (hW ▸ q2) (hW ▸ qi) (hW ▸ q3) (hW ▸ qa) (hW ▸ mc_diff)
      (hW ▸ mc_inj hm) (hW ▸ mc_H hm) (hW ▸ cb)]
    refine N21_2Fin.pullAdd_congr_window _ (fun z hz => ?_) fun z hz => ?_
    · rw [hW] at hz
      show value (coneProjection (Φ (mv m x₀ (pt z)))) = value (coneProjection (Φ (pt (mc m x₀ z))))
      rw [mv_pt (H_ne' hz)]
    · rw [hW] at hz
      show N72_6Fin.Car.padd p (Φ ∘ mv m x₀) (fun z => a (mc m x₀ z) + targetArgument m z) z = N72_6Fin.Car.padd p Φ a (mc m x₀ z) + -chi (dual p.K) * targetArgument m z
      unfold N72_6Fin.Car.padd
      rw [coord_mv z hz]; ring
  have r : ∀ k : HField, restrictField (mw m x₀ V) (pullAdd hWin (mc m x₀) b k) = pullAdd (mw m x₀ V) (mc m x₀) b k := fun k =>
    N37_4Fin.restrict_view (U := hWin) wle mc_diff (mc_inj hm) (hW ▸ mc_H hm) cb k
  have s : ∀ k : HField, pullAdd (mw m x₀ V) (mc m x₀) b (restrictField V k) = pullAdd (mw m x₀ V) (mc m x₀) b k := fun k =>
    N25_6Fin.pullAdd_restr (mc_diff.mono fun _ h => wH h) ((mc_inj hm).mono fun _ h => wH h) wV hV (cb.mono fun _ h => wH h) k
  rw [e1, e2, r, r, ← s g₀, e, s]

/-! ### The chart of the picture -/

variable {d : ConeCollision} {g : HField} {φ : SphereMap} {V : Window} {O : Region} {q v₀ v₁ σ₀ σ₁ : ℝ}

theorem oc_cht (hg : Good p x.1) (hd : d.record p x) (h : Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) : Cht (Fot.oc d φ) := by
  have hc := near_cht h
  have t := N47_2Fin.turn_exchange
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -, h2, -⟩ := hd.1
  have hu : MapsTo d.embed half half := fun y hy => h2 ⟨y, hy, rfl⟩
  exact ⟨h1.2.comp (hc.cont.comp t.cont.continuousOn t.maps') fun y hy => hc.maps (t.maps' hy),
    (N72_6Fin.emb_inj hg hd).comp (hc.inj.comp t.inj.injOn t.maps') fun y hy => hc.maps (t.maps' hy), fun y hy => hu (hc.up (t.maps hy)), lift_diff h.arg⟩

theorem oc_image : Fot.oc d φ '' half = d.embed '' (φ '' half) := by
  show (d.embed ∘ φ ∘ exchange) '' half = _
  rw [image_comp, image_comp, N47_2Fin.turn_exchange.image]

/-- **The domain lies once over the disc.** -/
theorem oc_cone (hd : d.record p x) (h : Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) : InjOn coneProjection (Fot.oc d φ '' half) := by
  rw [oc_image]
  obtain ⟨-, -, -, -, -, h3, -, -, -, -, h4, -, -, -, h5, -⟩ := hd.1
  have key : ∀ y ∈ φ '' half, coneProjection (d.embed y) = d.chart (IGBlueprint.ConeCollision.raw y) := fun y hy => by
    have := h5 (subset_closure (h.sub hy)); rw [h4] at this; exact this
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
  rw [key y hy, key y' hy'] at e
  have := h3.1.2.2.1.injOn (N72_3Fin.Pair.raw_disc (h.sub hy)) (N72_3Fin.Pair.raw_disc (h.sub hy')) e
  rw [h.cone hy hy' this]

end IGBlueprint.Lib.N72_7Fin.Fca
