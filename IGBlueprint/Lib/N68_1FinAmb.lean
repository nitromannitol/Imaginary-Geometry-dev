import IGBlueprint.Lib.N68_1FinShr
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N60_4FinMod

/-!
# Node 68.1: the wall for the two walks of the frame

`amb_wall`: a point of the shore on the side where the walk `s` runs, not separated from `0` by `e`, is on the walk `s` if it is on the other walk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (Is)
open IGBlueprint.Lib.N64_2Fin (I_mem)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {s : Side}

theorem dth_bij {u : ℂ} (hu : u ∈ H) : Function.Bijective (diskToHalf u) := by
  have h2 : star u - u ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have h3 : (star u).im = -u.im := rfl
    rw [Complex.sub_im, h3] at h1
    have h4 : 0 < u.im := hu
    simp at h1; linarith
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => x.elim (pt 1) (fun w => if w = star u then pole else pt ((w - u) / (w - star u))), ?_, ?_⟩
  · intro x
    induction x using OnePoint.rec with
    | infty => show (if star u = star u then pole else _) = _; rw [ite_eq_left rfl]; rfl
    | coe z =>
      show OnePoint.elim (if z = 1 then pole else pt ((u - z * star u) / (1 - z))) _ _ = _
      split_ifs with h
      · rw [h]; rfl
      · have h3 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
        show (if (u - z * star u) / (1 - z) = star u then pole else pt _) = _
        have h4 : (u - z * star u) / (1 - z) - star u = (u - star u) / (1 - z) := by field_simp; ring
        have h5 : (u - z * star u) / (1 - z) - u = z * (u - star u) / (1 - z) := by field_simp; ring
        have h6 : u - star u ≠ 0 := fun h => h2 (by linear_combination -h)
        rw [ite_eq_right fun h7 => div_ne_zero h6 h3 (by rw [← h4, h7, sub_self]), h4, h5]
        congr 1; field_simp
  · intro x
    induction x using OnePoint.rec with
    | infty => show (if (1:ℂ) = 1 then pole else _) = _; rw [ite_eq_left rfl]; rfl
    | coe w =>
      show diskToHalf u (if w = star u then pole else pt ((w - u) / (w - star u))) = _
      split_ifs with h
      · rw [h]; rfl
      · have h3 : w - star u ≠ 0 := sub_ne_zero.2 h
        show (if (w - u) / (w - star u) = 1 then pole else pt _) = _
        have h4 : 1 - (w - u) / (w - star u) = (u - star u) / (w - star u) := by field_simp; ring
        have h6 : u - star u ≠ 0 := fun h => h2 (by linear_combination -h)
        rw [ite_eq_right fun h7 => div_ne_zero h6 h3 (by rw [← h4, h7, sub_self]), h4]
        congr 1; field_simp; ring

/-- The map from the disc of the frame to the half-plane of the walks. -/
def bk : Sph ≃ₜ Sph := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (dth_bij I_mem)) (N59_2Fin.continuous_diskToHalf _ I_mem)).trans
  N16_1Fin.mob_exchange.homeo

theorem bk_apply (x : Sph) : bk x = exchange (diskToHalf Complex.I x) := rfl

/-- The frame of the target `pole`. -/
def fr0 (d : TargetFrame) : TargetFrame := ⟨d.K, d.w, pole, d.g⟩

theorem pole_front : (pole : Sph) ∈ frontier half := by
  rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩

theorem fr0_par (d : TargetFrame) : (fr0 d).toParent = diskToHalf Complex.I := by
  have h1 : (fr0 d).f = id := ite_eq_left rfl
  show (fr0 d).f ∘ _ = _
  rw [h1]; rfl

theorem dth_open (d : TargetFrame) : diskToHalf Complex.I '' disc = half := by
  rw [← fr0_par d]; exact N64_2Fin.par_open (d := fr0 d) pole_front (OnePoint.coe_ne_infty (0:ℂ)).symm

theorem bk_half (d : TargetFrame) {x : Sph} (hx : x ∈ disc) : bk x ∈ half :=
  N16_1Fin.mob_exchange.half.mapsTo (dth_open d ▸ mem_image_of_mem _ hx)

theorem bk_conf (d : TargetFrame) {z : ℂ} (hz : pt z ∈ disc) : bk (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord bk) z := by
  have h1 := N64_2Fin.par_diff (d := fr0 d) pole_front (OnePoint.coe_ne_infty (0:ℂ)).symm hz
  rw [fr0_par] at h1
  refine ⟨fun e => N17_2Comp.pole_not_mem_half (e ▸ bk_half d hz), ?_⟩
  have hO : IsOpen (pt ⁻¹' disc) := N47_2Fin.isRegion_disc.1.preimage OnePoint.continuous_coe
  have h2 : ∀ w, pt w ∈ disc → pt (localCoord (diskToHalf Complex.I) w) = diskToHalf Complex.I (pt w) ∧ localCoord (diskToHalf Complex.I) w ∈ H := fun w hw => by
    have h3 : diskToHalf Complex.I (pt w) ∈ half := dth_open d ▸ mem_image_of_mem _ hw
    have h4 := N16_1Fin.pt_value_half h3
    exact ⟨h4, N6_6.mem_of_pt_mem_half (h4.symm ▸ h3)⟩
  refine ((N16_1Fin.mob_exchange.hol _ (h2 z hz).2).comp z h1.2).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hz] with w hw
  show value (exchange (diskToHalf Complex.I (pt w))) = value (exchange (pt (localCoord (diskToHalf Complex.I) w)))
  rw [(h2 w hw).1]

namespace Sit

variable (S : Sit d u C D₀)
include S

/-- The walks in the half-plane with the pole at `e`. -/
theorem walk_is : Is (d.Z.projected bk) (d.Y.map bk) ∧ (d.Y.map bk).start = pole ∧ (d.Y.map bk).finish = pt 0 := by
  have h := S.frm
  have hB := S.frame.band.1
  have hsd : ∀ B ∈ d.Z.disks, B.U ⊆ disc := fun B hB' => open_disc (N57_2Fin.disk_open hB') (subset_closure.trans ((disk_closed hB').trans h.closed_sub))
  have hE : Emb bk d.Z d.Z.disks := by
    refine ⟨bk.continuous.continuousOn, bk.injective.injOn, fun B hB' hp => pole_cdisc (subset_closure (hsd B hB' hp)), fun B hB' z hz => bk_conf d (hsd B hB' hz)⟩
  obtain ⟨h1, h2, h3⟩ := N60_4Fin.ordered_homeo bk hB.1 hE
  have hch := S.frame.chord
  have e1 := N59_2.map_endpoints (A := graphPath d.K d.v d.h) (f := roundIn Complex.I) ((continuousOn_roundIn I_mem).mono hch.2.2)
  have e2 := N59_2.map_endpoints (A := d.Y) (f := bk) bk.continuous.continuousOn
  have e3 : ∀ x ∈ closure half, bk (roundIn Complex.I x) = exchange x := fun x hx => by rw [bk_apply, (dth_roundIn I_mem hx).2]
  refine ⟨⟨h1, ?_, ?_⟩, ?_, ?_⟩
  · rw [h2]; rintro _ ⟨x, hx, rfl⟩
    exact N17_2Raw.mapsTo_exchange (dth_maps I_mem (h.closed_sub hx))
  · rw [h3]; rintro _ ⟨B, hB', rfl⟩ _ ⟨x, hx, rfl⟩
    exact bk_half d (hsd B hB' hx)
  · refine e2.1.trans ?_
    rw [show d.Y.start = _ from e1.1, hch.1, e3 _ N6_6.pt_zero_mem_closure_half, N59_2Fin.exchange_zero]
  · refine e2.2.trans ?_
    rw [show d.Y.finish = _ from e1.2, hch.2.1, e3 _ N17_2Chart.pole_mem, N59_2Fin.exchange_pole]

/-- The real points near `0` before the turn of the frame. -/
theorem back_real {x : Sph} {y : ℝ} (e : d.f x = realPt y) (hy : y ∈ s.opp.ray) (hW : Win d.e y) :
    ∃ y' ∈ s.opp.ray, x = realPt y' := by
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hy; unfold Side.ray at hy; rw [mem_ofPred_eq, mul_zero] at hy; exact lt_irrefl _ hy
  by_cases hp : d.e = pole
  · rw [show d.f = id from ite_eq_left hp] at e; exact ⟨y, hy, e⟩
  obtain ⟨p, h1, h2⟩ := hW.resolve_left hp
  have ep : d.p = p := by unfold TargetFrame.p; rw [h1]; rfl
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
  have hpy : p - y ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
  have hinj : InjOn d.f univ := (N64_2Fin.turn_f S.he S.he0).inj.injOn
  have h3 : d.f (realPt (p * y / (p - y))) = realPt y := by
    rw [show d.f = targetMap d.p from ite_eq_right hp, ep]
    show (if ((p * y / (p - y) : ℝ) : ℂ) = -((p : ℝ) : ℂ) then pole else pt ((p : ℂ) * ((p * y / (p - y) : ℝ) : ℂ) / ((p : ℂ) + ((p * y / (p - y) : ℝ) : ℂ)))) = _
    have h4 : p + p * y / (p - y) = p * p / (p - y) := by field_simp; ring
    have h5 : p * p / (p - y) ≠ 0 := div_ne_zero (mul_ne_zero hp0 hp0) hpy
    rw [ite_eq_right fun h6 => h5 (by rw [← h4]; have : (p * y / (p - y) : ℝ) = -p := by exact_mod_cast h6
                                      linarith), ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_div, h4]
    show realPt _ = realPt y
    congr 1; field_simp
  refine ⟨p * y / (p - y), ?_, hinj (mem_univ _) (mem_univ _) (e.trans h3.symm)⟩
  have h4 : p * y / (p - y) = (p * p / (p * (p - y))) * y := by field_simp
  have h5 : 0 < p * p / (p * (p - y)) := div_pos (mul_self_pos.2 hp0) h2
  show 0 < s.opp.sign * _
  rw [h4]
  have h6 : 0 < s.opp.sign * y := hy
  nlinarith [mul_pos h5 h6]

/-- **The wall for the walks of the frame.** -/
theorem amb_wall {y : ℝ} (h : realPt y ∈ (d.ambient s.opp).trace) (hy : y ∈ s.opp.ray) (hW : Win d.e y) : realPt y ∈ (d.ambient s).trace := by
  rw [S.amb_trace] at h ⊢
  obtain ⟨z, hz, e⟩ := h
  obtain ⟨y', hy', e'⟩ := S.back_real e hy hW
  obtain ⟨hI, h0, h1⟩ := S.walk_is
  have hy0 : y' ≠ 0 := fun h => by
    rw [h] at hy'; unfold Side.ray at hy'; rw [mem_ofPred_eq, mul_zero] at hy'; exact lt_irrefl _ hy'
  have hb : bk z = realPt (-y'⁻¹) := by rw [bk_apply, e', exch_real hy0]
  have ht : ∀ r : Side, ((d.Z.projected bk) r).trace = bk '' (d.Z r).trace := fun r => N54_1Fin.trace_map_on bk.continuous.continuousOn
  have h2 : realPt (-y'⁻¹) ∈ ((d.Z.projected bk) s.opp).trace := by rw [ht, ← hb]; exact mem_image_of_mem _ hz
  have h3 : realPt (-y'⁻¹) ∈ ((d.Z.projected bk) s).trace := by
    cases s
    · refine wall_neg hI h0 h1 ?_ h2
      have h4 : 0 < Side.sign .right * y' := hy'
      simp only [Side.sign, one_mul] at h4
      exact neg_neg_of_pos (inv_pos.2 h4)
    · refine wall_pos hI h0 h1 ?_ h2
      have h4 : 0 < Side.sign .left * y' := hy'
      simp only [Side.sign] at h4
      exact neg_pos.2 (inv_lt_zero.2 (by linarith))
  rw [ht, ← hb] at h3
  obtain ⟨z', hz', e2⟩ := h3
  rw [bk.injective e2] at hz'
  exact ⟨z, hz', e⟩

end Sit

end IGBlueprint.Lib.N68_1Fin
