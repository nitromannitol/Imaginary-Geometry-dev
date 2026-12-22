import IGBlueprint.Lib.N17_3FinGen
import IGBlueprint.Lib.N17_3FinStep

/-!
# Node 17.3: from the strip back to the half-plane

`Reads K T x`: the homeomorphism `T` reads the critical path of the strip as the critical path of the half-plane, and
its reversed reflection as the reversed path, and it takes the cut point `0` to `x`. `exists_reads`: such a map exists
for every real `x ≠ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N17_1Fin (tn mob_tn tn_eq tn_mark tn_zero tn_pole)
open IGBlueprint.Lib.N16_1Fin (Mob mob_dilation)

variable {K : ℝ}

/-! ### The strip chart -/

theorem tn_pt {w : ℂ} (hw : w ≠ 0) : tn (pt w) = pt (-w⁻¹ - 1) := by
  rw [← tn_eq]
  show translate (-1) (exchange (pt w)) = _
  rw [N6_3.exchange_pt hw]; rfl

/-- The inverse of the strip chart. -/
theorem tnn_pt {w : ℂ} (hw : w ≠ 0) (hw' : w ≠ -1) : tn (tn (pt w)) = pt (-(1 + w)⁻¹) := by
  have h1 : 1 + w ≠ 0 := fun h => hw' (by linear_combination h)
  have h2 : -w⁻¹ - 1 ≠ 0 := by
    have : -w⁻¹ - 1 = -((1 + w) / w) := by field_simp; ring
    rw [this]; exact neg_ne_zero.2 (div_ne_zero h1 hw)
  rw [tn_pt hw, tn_pt h2]
  congr 1
  have : -w⁻¹ - 1 = -((1 + w) / w) := by field_simp; ring
  rw [this]
  field_simp
  ring

theorem mark_pt : realPt (-1) = pt (-1) := by show pt ((-1 : ℝ) : ℂ) = _; norm_num

theorem sm_pt {w : ℂ} (hw : w ≠ -1) : stripMirror (pt w) = pt ((starRingEnd ℂ (1 + w))⁻¹ - 1) := by
  have h1 : w + 1 ≠ 0 := fun h => hw (by linear_combination h)
  show translate (-1) (antiExchange (pt (w + 1))) = _
  rw [N3_2.anti_pt h1, map_inv₀, add_comm w 1]; rfl

theorem anti_zero : antiExchange (pt 0) = pole := by
  show mirror (exchange (pt 0)) = _
  rw [N7_1C.exchange_zero]; rfl

theorem tn_cube (z : Sph) : tn (tn (tn z)) = z := by
  induction z using OnePoint.rec with
  | infty =>
    show tn (tn (tn pole)) = pole
    rw [tn_pole, tn_mark, tn_zero]
  | coe w =>
    show tn (tn (tn (pt w))) = pt w
    by_cases h0 : w = 0
    · rw [h0, tn_zero, tn_pole, tn_mark]
    by_cases h1 : w = -1
    · rw [h1, ← mark_pt, tn_mark, tn_zero, tn_pole]
    have h2 : 1 + w ≠ 0 := fun h => h1 (by linear_combination h)
    rw [tnn_pt h0 h1, tn_pt (neg_ne_zero.2 (inv_ne_zero h2))]
    congr 1
    rw [inv_neg, inv_inv]; ring

/-- **The reflection of the strip is the reflection in the unit circle.** -/
theorem tnn_sm (z : Sph) : tn (tn (stripMirror z)) = antiExchange (tn (tn z)) := by
  induction z using OnePoint.rec with
  | infty =>
    show tn (tn (stripMirror pole)) = antiExchange (tn (tn pole))
    rw [sm_pole, tn_pole, tn_mark, tn_zero, anti_zero]
  | coe w =>
    show tn (tn (stripMirror (pt w))) = antiExchange (tn (tn (pt w)))
    by_cases h0 : w = 0
    · rw [h0, sm_zero, tn_zero, tn_pole, mark_pt, N3_2.anti_pt (by norm_num)]; norm_num
    by_cases h1 : w = -1
    · rw [h1, ← mark_pt, sm_mark, tn_mark, tn_pole, tn_mark, tn_zero, ← anti_zero, N3_2.anti_invol]
    have h2 : 1 + w ≠ 0 := fun h => h1 (by linear_combination h)
    have h3 : starRingEnd ℂ (1 + w) ≠ 0 := (map_ne_zero _).2 h2
    have h4 : (starRingEnd ℂ (1 + w))⁻¹ - 1 ≠ 0 := fun h => h0 (by
      have h5 : (starRingEnd ℂ (1 + w))⁻¹ = 1 := by linear_combination h
      have h7 := congrArg (starRingEnd ℂ) (inv_eq_one.1 h5)
      rw [Complex.conj_conj, map_one] at h7
      linear_combination h7)
    have h6 : (starRingEnd ℂ (1 + w))⁻¹ - 1 ≠ -1 := fun h => inv_ne_zero h3 (by linear_combination h)
    rw [sm_pt h1, tnn_pt h4 h6, tnn_pt h0 h1, N3_2.anti_pt (neg_ne_zero.2 (inv_ne_zero h2))]
    congr 1
    rw [inv_neg, inv_inv, map_neg, add_sub_cancel, inv_inv]

/-! ### The reading maps -/

/-- The law of the reversed critical path. -/
def back (K : ℝ) : Measure Curve := (critical K).map starPath

theorem measurable_plain (T : Sph ≃ₜ Sph) : Measurable fun c : Curve => c.map T := measurable_moved T false

theorem measurable_tn : Measurable fun c : Curve => c.map tn := measurable_moved mob_tn.homeo false

theorem measurable_star : Measurable starPath := measurable_moved antiH true

theorem crit_mirror (hK : narrow K) : (critical K).map (fun c : Curve => c.map mirror) = critical K :=
  N3_2.adj_mirror K (crit K) (crit K) (by linarith [hK.1])

theorem measurable_mir : Measurable fun c : Curve => c.map mirror := measurable_moved mirrorH false

theorem back_mirror (hK : narrow K) : (back K).map (fun c : Curve => c.map mirror) = back K := by
  unfold back
  rw [Measure.map_map measurable_mir measurable_star]
  conv_rhs => rw [← crit_mirror hK, Measure.map_map measurable_star measurable_mir]
  exact congrArg (fun f => (critical K).map f) (funext fun c => (star_mirror c).symm)

/-- The reversed law, by the reflection in the unit circle and the mirror. -/
theorem reverse_eq (P : Measure Curve) : reverseLaw P = (P.map starPath).map fun c : Curve => c.map mirror := by
  unfold reverseLaw
  rw [Measure.map_map measurable_mir measurable_star]
  refine congrArg (fun f => P.map f) (funext fun c => ?_)
  show c.rev.map exchange = (c.rev.map antiH).map mirrorH
  rw [map_map_all]
  congr 1
  funext z
  show exchange z = mirror (antiExchange z)
  exact (N1_1.mirror_mirror _).symm

theorem reverse_back (hK : narrow K) : reverseLaw (critical K) = back K :=
  (reverse_eq _).trans (back_mirror hK)

theorem scaled_crit (hK : narrow K) : Scaled (critical K) := scaled_adj hK _ _

theorem scaled_back (hK : narrow K) : Scaled (back K) := by
  rw [← reverse_back hK]
  exact ⟨N17_2Rev.reverseLaw_dil _ (scaled_crit hK).dil, N17_2Raw.reverseLaw_trace _ (scaled_crit hK).trace⟩

/-- The map `T` reads the strip in the half-plane. -/
structure Reads (K : ℝ) (T : Sph ≃ₜ Sph) (x : ℝ) : Prop where
  closed : MapsTo T (closure half) (closure half)
  pole : T pole = pt 0
  mark : T (realPt (-1)) = IGBlueprint.pole
  zero : T (pt 0) = realPt x
  carry : Carry (critical K) (critical K) T false
  carryBack : Carry (critical K) (back K) (smH.trans T) true
  law : (stripCounter K).map (fun c => c.map T) = critical K
  lawBack : (stripCounter K).map (fun c => (turn true c).map (smH.trans T)) = back K

theorem strip_law (K : ℝ) : stripCounter K = (critical K).map fun c => c.map tn := by
  unfold stripCounter inChart; rw [tn_eq]

/-- The reading map for a negative point. -/
theorem reads_neg (hK : narrow K) {a : ℝ} (ha : 0 < a) :
    Reads K (((mob_dilation ha).comp (mob_tn.comp mob_tn)).homeo) (-a) := by
  have hP := scaled_crit hK
  have hQ := scaled_back hK
  set M := (mob_dilation ha).comp (mob_tn.comp mob_tn) with hM
  have hv : ∀ z, M.homeo z = dilation a (tn (tn z)) := fun z => rfl
  have e1 : smH.trans M.homeo = (mob_tn.comp mob_tn).homeo.trans (antiH.trans (mob_dilation ha).homeo) := by
    ext1 z
    show dilation a (tn (tn (stripMirror z))) = dilation a (antiExchange (tn (tn z)))
    rw [tnn_sm]
  have e2 : mob_tn.homeo.trans M.homeo = (mob_dilation ha).homeo := by
    ext1 z
    show dilation a (tn (tn (tn z))) = dilation a z
    rw [tn_cube]
  have e3 : mob_tn.homeo.trans (smH.trans M.homeo) = antiH.trans (mob_dilation ha).homeo := by
    ext1 z
    show dilation a (tn (tn (stripMirror (tn z)))) = dilation a (antiExchange z)
    rw [tnn_sm, tn_cube]
  refine ⟨M.closed, ?_, ?_, ?_, carry_mob hP M, ?_, ?_, ?_⟩
  · rw [hv, tn_pole, tn_mark, ← N7_3Fin.realPt_zero, N61_1.dilation_realPt, mul_zero]
  · rw [hv, tn_mark, tn_zero]; rfl
  · rw [hv, tn_zero, tn_pole, N61_1.dilation_realPt, mul_neg_one]
  · rw [e1]
    exact (carry_mob hP (mob_tn.comp mob_tn)).trans ((carry_anti hP hQ rfl).trans (carry_mob hQ (mob_dilation ha)))
  · rw [strip_law, Measure.map_map (measurable_plain M.homeo) measurable_tn]
    refine Eq.trans (congrArg (fun f => (critical K).map f) (funext fun c => ?_)) (hP.dil a ha)
    show (c.map mob_tn.homeo).map M.homeo = c.map (mob_dilation ha).homeo
    rw [map_map_all, e2]
  · rw [strip_law, Measure.map_map (measurable_moved (smH.trans M.homeo) true) measurable_tn]
    refine Eq.trans (b := (back K).map fun c : Curve => c.map (dilation a)) ?_ (hQ.dil a ha)
    unfold back
    rw [Measure.map_map (show Measurable fun c : Curve => c.map (dilation a) from measurable_plain (mob_dilation ha).homeo) measurable_star]
    refine congrArg (fun f => (critical K).map f) (funext fun c => ?_)
    show (turn true ((turn false c).map mob_tn.homeo)).map (smH.trans M.homeo) =
      ((turn true c).map antiH).map (mob_dilation ha).homeo
    rw [turn_moved, e3, map_map_all]
    rfl

theorem Reads.mirror (hK : narrow K) {T : Sph ≃ₜ Sph} {x : ℝ} (h : Reads K T x) : Reads K (T.trans mirrorH) (-x) := by
  have hP := scaled_crit hK
  have hQ := scaled_back hK
  have m0 : IGBlueprint.mirror (pt 0) = pt 0 := N5_4.mirror_pt_zero
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, h.carry.trans (carry_mirror hP hP (crit_mirror hK)),
    h.carryBack.trans (carry_mirror hQ hQ (back_mirror hK)), ?_, ?_⟩
  · exact (MapsTo.closure (fun z hz => (N5_4.mirror_mem_half_iff _).2 hz) N3_2.continuous_mirror) (h.closed hz)
  · show IGBlueprint.mirror (T _) = _; rw [h.pole, m0]
  · show IGBlueprint.mirror (T _) = _; rw [h.mark]; rfl
  · show IGBlueprint.mirror (T _) = _; rw [h.zero, N5_4.mirror_realPt]
  · refine Eq.trans ?_ (crit_mirror hK)
    conv_rhs => rw [← h.law, Measure.map_map measurable_mir (measurable_plain T)]
    exact congrArg (fun f => (stripCounter K).map f) (funext fun c => (map_map_all c T mirrorH).symm)
  · refine Eq.trans ?_ (back_mirror hK)
    conv_rhs => rw [← h.lawBack, Measure.map_map measurable_mir (measurable_moved (smH.trans T) true)]
    exact congrArg (fun f => (stripCounter K).map f) (funext fun c => (map_map_all c.rev (smH.trans T) mirrorH).symm)

/-- **The reading maps.** -/
theorem exists_reads (hK : narrow K) {x : ℝ} (hx : x ≠ 0) : ∃ T, Reads K T x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have := reads_neg hK (neg_pos.2 h)
    rw [neg_neg] at this; exact ⟨_, this⟩
  · have := (reads_neg hK h).mirror hK
    rw [neg_neg] at this; exact ⟨_, this⟩

end IGBlueprint.Lib.N17_3Fin
