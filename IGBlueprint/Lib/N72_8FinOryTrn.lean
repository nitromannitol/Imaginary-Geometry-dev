import IGBlueprint.Lib.N72_1FinSrc
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 72.8, `OldRay`: full turns of the angle

`cps_half`: compact connected sets in the half-plane have positive capacity. `ray_turn`: the ray of the angle `θ + 2π` is the ray of the angle `θ` with one more turn of
its driver. `ray_turns`: so for each integer number of turns the positions and the live times are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ory

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N72_0FinSrc (Cps)
open IGBlueprint.Lib.N43_2Fin (Xr Lv version isProb_law)
open IGBlueprint.Lib.N43_1Fin (half_greenian)
open IGBlueprint.Lib.N28_2Fin (around_maps)

/-- A compact connected set with two points at different distances from a real point has positive capacity. -/
theorem cps_two {W : Window} {z : ℂ} (hW : points W = {w | w + z ∈ H}) {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKW : K ⊆ points W) {u v : ℂ} (hu : u ∈ K) (hv : v ∈ K) (x : ℝ) (hlt : ‖u - (x - z)‖ < ‖v - (x - z)‖) : 0 < capacity W K := by
  have ha : 0 < ‖u - (x - z)‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h1 : u + z = x := by linear_combination h
    have h2 := hKW hu
    rw [hW] at h2
    have h3 : (0 : ℝ) < (u + z).im := h2
    rw [h1, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  have h1 := N26_3Fin.log_le_capacity hK hKW (c := x - z) ha hlt.le (fun r hr => by
      obtain ⟨w, hw, h3⟩ := hKc.intermediate_value hu hv (f := fun w => ‖w - (x - z)‖) (by fun_prop) ⟨hr.1.le, hr.2.le⟩
      exact ⟨w, mem_sphere_iff_norm.2 h3, hw⟩) fun r hr => by
    have hr0 : 0 < r := ha.trans hr.1
    refine ⟨x - z + r, ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [hW]
      intro h2
      have h3 : (0 : ℝ) < ((x : ℂ) - z + r + z).im := h2
      simp at h3
  have h2 : 0 < Real.log (‖v - (x - z)‖ / ‖u - (x - z)‖) := Real.log_pos ((one_lt_div ha).2 hlt)
  have h3 : 0 < 16 * π ^ 2 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) h3.le

/-- **Compact connected sets in the half-plane, seen from any point, have positive capacity.** -/
theorem cps_half {W : Window} {z : ℂ} (hW : points W = {w | w + z ∈ H}) : Cps W := by
  intro K hK hKc hKW ⟨u, hu, v, hv, huv⟩
  by_contra hn
  have key : ∀ x : ℝ, ‖u - (x - z)‖ = ‖v - (x - z)‖ := fun x =>
    le_antisymm (not_lt.1 fun h => hn (cps_two hW hK hKc hKW hv hu x h)) (not_lt.1 fun h => hn (cps_two hW hK hKc hKW hu hv x h))
  have hU : 0 < (u + z).im := by have := hKW hu; rw [hW] at this; exact this
  have hV : 0 < (v + z).im := by have := hKW hv; rw [hW] at this; exact this
  have sq : ∀ x : ℝ, ((u + z).re - x) ^ 2 + (u + z).im ^ 2 = ((v + z).re - x) ^ 2 + (v + z).im ^ 2 := fun x => by
    have h := congrArg (· ^ 2) (key x)
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h
    simp only [Complex.add_re, Complex.add_im]
    linear_combination h
  have e1 : (u + z).re = (v + z).re := by linear_combination (sq 0 - sq 1) / 2
  have e2 : (u + z).im = (v + z).im := by
    have h := sq 0
    rw [e1] at h
    have h2 : (u + z).im ^ 2 = (v + z).im ^ 2 := by linear_combination h
    exact (pow_left_inj₀ hU.le hV.le two_ne_zero).1 h2
  exact huv (add_right_cancel (Complex.ext e1 e2))

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **One full turn of the angle gives the same ray**, with one more turn of the driver. (Pattern of `N72_1Fin.source_turn`.) -/
theorem ray_turn (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (θ : ℝ) :
    ∀ᵐ h ∂b.law, halfRay k (θ + 2 * π) b z h = (halfRay k θ b z h).addIndex 1 := by
  set p : Seed := .flow k 0 0 with hp
  have ht : (hWin : Window) ≠ ⊤ := half_greenian.2.1
  have a1 := (version (θ := θ) hk hb hz).2.2.2
  have a2 := (version (θ := θ + 2 * π) hk hb hz).2.2.2
  dsimp only at a1 a2
  rw [ite_eq_right (show ¬ (Background.proper hWin b.mean).U = ⊤ from ht)] at a1 a2
  have hz' : z ∈ points hWin := N7_3Fin.points_hWin ▸ hz
  have hg : p.good := PlaneTurn.flow_good hk
  have hr : 2 * π * p.σ = p.r := PlaneTurn.flow_turn hk.1
  have hW : properData (around hWin z) fun w => b.mean (w + z) + θ * p.σ :=
    N30_2Around.properData_around _ half_greenian.1 ht half_greenian.2.2.1 (N25_6Fin.mean_spec hb).1 hz'
  have hcap : Cps (around hWin z) := cps_half (z := z) (by rw [N25_6Fin.points_around ht, N7_3Fin.points_hWin])
  have e : (fun w => (Background.proper hWin b.mean).m (w + z) + (θ + 2 * π) * p.σ) = fun w => (b.mean (w + z) + θ * p.σ) + p.r := by
    funext w; rw [← hr]; show b.mean (w + z) + _ = _; ring
  rw [e] at a2
  have hF : ∃ F, PlaneVersion p F := (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  obtain ⟨G, hG⟩ := N72_1Fin.known_ae hg hF (N29_8Prop.properData_add hW p.r) hcap
  have a2' : b.law.map _ = _ := a2.2
  have a1' : b.law.map _ = _ := a1.2
  have b2 : ∀ᵐ y ∂maximal (Seed.flow k 0 0) (around (Background.proper hWin b.mean).U z) fun w => b.mean (w + z) + θ * p.σ + p.r, y.1 = G y.2 := hG
  rw [← a2'] at b2
  rw [N72_1Fin.maximal_turn hg hW] at hG
  change ∀ᵐ y ∂(maximal (Seed.flow k 0 0) (around (Background.proper hWin b.mean).U z) fun w => (Background.proper hWin b.mean).m (w + z) + θ * (Seed.flow k 0 0).σ).map _, _ at hG
  rw [← a1'] at hG
  have hT : Measurable fun x : MaxPair (around hWin z) => ((x.1.addIndex 1, shift x.2 p.r) : MaxPair (around hWin z)) :=
    ((PlaneTurn.measurable_ray_addIndex 1).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)
  filter_upwards [ae_of_ae_map a1.1 (ae_of_ae_map hT.aemeasurable hG), ae_of_ae_map a2.1 b2] with h h1 h2
  dsimp only [id] at h1 h2
  rw [h1, h2]
  refine congrArg G ?_
  have h3 : moveField (around hWin z) z ((θ + 2 * π) * p.σ) h = shift (moveField (around hWin z) z (θ * p.σ) h) p.r := by
    rw [← N29_12Fin.move_shift around_maps, N29_8Prop.moveField_shift around_maps]
    congr 1
    rw [← hr]; ring
  exact h3

/-- The positions and the live times do not see the turns of the driver. -/
theorem same_add {h : HField} {θ' : ℝ} (e : halfRay k θ' b z h = (halfRay k θ b z h).addIndex 1) :
    Xr k θ' b z h = Xr k θ b z h ∧ Lv k θ' b z h = Lv k θ b z h := by
  unfold Xr Lv; rw [e]; exact ⟨rfl, rfl⟩

/-- **Full turns of the angle.** -/
theorem ray_turns (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (θ : ℝ) : ∀ᵐ h ∂b.law, ∀ n : ℤ,
    Xr k (θ + 2 * π * n) b z h = Xr k θ b z h ∧ Lv k (θ + 2 * π * n) b z h = Lv k θ b z h := by
  have h1 := ae_all_iff.2 fun n : ℤ => ray_turn hk hb hz (θ + 2 * π * n)
  filter_upwards [h1] with h hh n
  have st : ∀ n : ℤ, Xr k (θ + 2 * π * (n + 1 : ℤ)) b z h = Xr k (θ + 2 * π * n) b z h ∧ Lv k (θ + 2 * π * (n + 1 : ℤ)) b z h = Lv k (θ + 2 * π * n) b z h := fun n => by
    have h2 := same_add (hh n)
    rwa [show θ + 2 * π * n + 2 * π = θ + 2 * π * (n + 1 : ℤ) by push_cast; ring] at h2
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => exact ⟨(st _).1.trans ih.1, (st _).2.trans ih.2⟩
  | pred n ih =>
    have h2 := st (-n - 1)
    rw [show (-(n : ℤ) - 1 + 1) = -n by ring] at h2
    exact ⟨h2.1.symm.trans ih.1, h2.2.symm.trans ih.2⟩

end IGBlueprint.Lib.N72_8Fin.Ory
