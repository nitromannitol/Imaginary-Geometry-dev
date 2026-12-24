import IGBlueprint.Lib.N72_3FinInj
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N64_5FinLft

/-!
# Node 72.3: the whole path is the lift

`path_cut`: the radial path is cut at a time. `coneA`: the cone projection of the whole path is the radial path. `liftA`: the lift of the profile is the whole path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run prec_iff Whole pathF path_def arc_def arcF)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed cov_zero cov_ne cov_cont rs rs_mem rs_one rs_cont rs_mono rst rst_eq)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_5Fin
open IGBlueprint.ConeCollision (raw)

local notation "I" => unitInterval

/-- The inverse map on the sphere. -/
def back (r : Radial) (T : ℝ≥0) : SphereMap := fun z => pt (r.inv T (value z))

theorem back_cont {r : Radial} (hA : AllGen r.W) (T : ℝ≥0) : ContinuousOn (back r T) (pt '' closure D) := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 : ContinuousWithinAt (fun z => r.inv T (value z)) (pt '' closure D) (pt z) :=
    ContinuousWithinAt.comp (t := closure D) (g := r.inv T) (f := value) ((hA.gen0 T).1 z hz) N59_2Fin.continuousAt_value.continuousWithinAt (by
      rintro _ ⟨w, hw, rfl⟩; exact hw)
  exact Tendsto.comp (OnePoint.continuous_coe.tendsto (r.inv T z)) h1

theorem pathF_disc {r : Radial} (hw : Whole r) (s : ℝ) : pathF r s ∈ pt '' closure D := by
  unfold pathF
  split_ifs
  · exact ⟨_, by rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hw.tip_mem _, rfl⟩
  · exact ⟨0, subset_closure (Metric.mem_ball_self one_pos), rfl⟩

/-- **The path is cut at the time `T`.** -/
theorem path_cut {r : Radial} (hw : Whole r) (hA : AllGen r.W) {T : ℝ≥0} (hr : r.resume T) :
    r.path = (r.arc T).join ((r.rest T).path.map (back r T)) := by
  have hF := hw.cont_path
  have hw' := N61_2Fin.whole_rest hw hA T
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hT := T.coe_nonneg
  have h2 := N47_2Fin.part_of (d := r.path) (G := fun s => pathF r (rs T s)) (σ := fun s => φ (rs T s)) (a := 0) (b := 1) zero_le_one
    (hφ.cont.comp (rs_cont hT) fun s hs => rs_mem hT hs) (fun x hx y hy hxy => hφ.mono (rs_mem hT hx) (rs_mem hT hy) (rs_mono hT hx hy hxy))
    fun s hs => hφ.run _ (rs_mem hT hs)
  have e1 : rs T 0 = T / (1 + T) := by unfold rs; simp
  rw [rs_one, hφ.one, e1] at h2
  have h3 : (r.rest T).path.map (back r T) = Curve.ofFun fun s => pathF r (rs T (0 + (1 - 0) * s)) := by
    have hc : ContinuousOn (fun s => back r T (pathF (r.rest T) s)) (Icc 0 1) :=
      (back_cont hA T).comp hw'.cont_path fun s _ => pathF_disc hw' s
    rw [path_def, N62_7Fin.map_ofFun hw'.cont_path hc]
    refine N1_2.ofFun_congr fun s hs => ?_
    rw [show (0 : ℝ) + (1 - 0) * s = s by ring, rst_eq r T hs]
    unfold rst pathF
    split_ifs with h
    · show pt _ = pt _
      rw [(hr _ (by rw [hw.life]; exact ENNReal.coe_lt_top)).1]; rfl
    · show pt (r.inv T 0) = pt 0
      rw [show r.inv T 0 = 0 from radialInv_zero (hA.cont.comp continuous_real_toNNReal).continuousOn]
  have hg : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ∈ Icc (0:ℝ) 1 ∧ pathF r (x / (1 + x)) = pt (r.tip x.toNNReal) := fun x hx => by
    have h0 : (0:ℝ) < 1 + x := by linarith
    have h1 : x / (1 + x) < 1 := (div_lt_one h0).2 (by linarith)
    refine ⟨⟨div_nonneg hx h0.le, h1.le⟩, ?_⟩
    unfold pathF
    rw [ite_eq_left h1, show x / (1 + x) / (1 - x / (1 + x)) = x by field_simp; ring]
  have hTs : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (T : ℝ) * s := fun s hs => mul_nonneg hT hs.1
  have h4 := N47_2Fin.part_of (d := r.path) (G := arcF r T) (σ := fun s => φ ((T * s) / (1 + T * s))) (a := 0) (b := 1)
    zero_le_one
    (hφ.cont.comp (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by have := hTs s hs; positivity) fun s hs => (hg _ (hTs s hs)).1)
    (fun x hx y hy hxy => hφ.mono (hg _ (hTs x hx)).1 (hg _ (hTs y hy)).1 (by
      have a1 := hTs x hx
      have a2 := hTs y hy
      have a3 : (T : ℝ) * x ≤ T * y := mul_le_mul_of_nonneg_left hxy hT
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith))
    fun s hs => (hφ.run _ (hg _ (hTs s hs)).1).trans (hg _ (hTs s hs)).2
  simp only [mul_zero, zero_div, mul_one, hφ.zero] at h4
  have hT1 := hφ.maps (hg T hT).1
  rw [arc_def, h3, ← h2]
  refine Eq.trans ?_ (congrArg (fun C : Curve => C.join _) (h4.trans (N1_2.ofFun_congr fun s _ => by ring_nf)))
  rw [N60_4Fin.join_adj _ hT1.1 hT1.2, N60_4Fin.part_all]

/-! ### The two covers -/

theorem dil_dil (x : Sph) : dilation (-1) (dilation (-1) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show dilation (-1) (dilation (-1) (pt z)) = pt z; rw [dil_pt, dil_pt, neg_neg]

theorem cov_dil : coverDisk Complex.I = dilation (-1) ∘ coverDisk 1 := by
  funext x
  rw [← cone_eq]
  exact (dil_dil _).symm

/-- A lift from `1` is a lift of the turned path from `i`. -/
theorem lifts_iff {A P : Curve} : A.liftsFrom Complex.I (P.map (dilation (-1))) ↔ A.liftsFrom 1 P := by
  have hd : Continuous (dilation (-1)) := N17_2Rev.continuous_dilation_neg_one
  have hdd : (P.map (dilation (-1))).map (dilation (-1)) = P := by
    rw [N73_1Fin.map_map_univ _ hd hd]
    exact N60_4Fin.map_self fun x _ => dil_dil x
  have hs : ∀ Q : Curve, (Q.map (dilation (-1))).start = dilation (-1) Q.start := fun Q => (N7_4Fin.map_facts' hd.continuousOn).1
  have hc : ContinuousOn (coverDisk Complex.I) A.trace ↔ ContinuousOn (coverDisk 1) A.trace := by
    constructor
    · intro h
      have := hd.comp_continuousOn h
      exact this.congr fun x _ => by rw [cov_dil]; exact (dil_dil _).symm
    · intro h; rw [cov_dil]; exact hd.comp_continuousOn h
  have e0 : cpt (2 * Complex.I.arg) = dilation (-1) (cpt (2 * (1 : ℂ).arg)) := by
    unfold cpt; rw [dil_pt, arg_I, arg_1, cis_pi, cis_0]
  unfold Curve.liftsFrom
  rw [hc, hs, e0]
  refine and_congr ⟨fun h => ?_, fun h => by rw [h]⟩ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩)))
  · have := congrArg (dilation (-1)) h; rwa [dil_dil, dil_dil] at this
  · have h1 := h.2
    rw [cov_dil, ← N60_4Fin.map_comp h.1 hd.continuousOn] at h1
    have h2 := congrArg (fun C : Curve => C.map (dilation (-1))) h1
    simp only [hdd] at h2
    rw [← h2, N73_1Fin.map_map_univ _ hd hd]
    exact (N60_4Fin.map_self fun x _ => dil_dil x).symm
  · rw [cov_dil, ← N60_4Fin.map_comp h.1 hd.continuousOn, h.2]

namespace Pair

variable {K : ℝ} {e : Prop} {r : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ s v : ℝ} {V : Chamber}
  (h : Pair K e r (r.rest t) t E W X R Y Z q V) (hk : Two (whole X Y E) X Y E θ) (hn : AtFoot E W q n)
  (hw : Whole r) (hA : AllGen r.W) (hr : r.resume t)

section
include h hn

theorem J_A (hk : Two (whole X Y E) X Y E θ) : (whole X Y E).trace ⊆ (join E Z W n).closed := h.whole_in hk hn

include hw hA hr

/-- **The projection of the whole path is the radial path.** -/
theorem coneA : (whole X Y E).map coneProjection = r.path := by
  have hJ := h.F_cont hn
  have hc : IsCompact (join E Z W n).closed := (band_closed _).isCompact
  have hX : X.trace ⊆ (join E Z W n).closed := h.X_closed.trans (by rw [(h.joined hn).2.1]; exact subset_union_right)
  have hEY := h.Ec.mono h.root.sub
  have hYt : (Y.map E).trace = E '' Y.trace := (N7_4Fin.map_facts' hEY).2.2
  have hY : (Y.map E).trace ⊆ (join E Z W n).closed := by
    rw [hYt, (h.joined hn).2.1]; exact (image_mono h.root.cover).trans subset_union_left
  unfold whole
  rw [N63_6Fin.map_joinK hc (h.old.finish.trans h.Y_ends.1.symm) hX hY hJ, h.old.lift, path_cut hw hA hr]
  congr 1
  rw [N60_4Fin.map_comp hEY (hJ.mono (hYt ▸ hY)), ← h.root.path]
  have ha : ContinuousOn (fun z => pt (cis ((r.rest t).W 0) * value (raw z))) Y.trace := by
    refine OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul fun x hx => ?_)
    have h1 : ContinuousAt value (raw x) := by
      obtain ⟨z, hz⟩ : ∃ z, raw x = pt z := by unfold ConeCollision.raw; split_ifs; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      rw [hz]; exact N59_2Fin.continuousAt_value
    exact h1.comp_continuousWithinAt (h.root.cont.mono h.root.cover x hx)
  rw [N60_4Fin.map_comp ha ((back_cont hA t).mono ?_)]
  · refine N60_4Fin.map_congr fun x hx => ?_
    show coneProjection (E x) = back r t (pt _)
    rw [h.F_E (h.root.sub hx)]
    show pt (r.inv t (cis (r.W t) * value (raw x))) = pt (r.inv t (cis (r.W (t + 0)) * value (raw x)))
    rw [add_zero]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h1 : ‖value (raw x)‖ ≤ 1 := by
      rcases cl_cases (h.root.sub hx) with h3 | rfl | ⟨y, rfl⟩
      · obtain ⟨z, hz, e1⟩ := raw_disc h3
        rw [← e1, N59_2Fin.value_pt]; exact (mem_ball_zero_iff.1 hz).le
      · rw [raw_pole, N59_2Fin.value_pt, norm_zero]; exact zero_le_one
      · rw [show realPt y = pt (y : ℂ) from rfl, raw_pt, N59_2Fin.value_pt, norm_raw, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero]
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_mul,
      show ‖cis ((r.rest t).W 0)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I _, one_mul]
    exact h1

omit hw hA hr hn in
include hk in
/-- The whole path is at `0` only at its end. -/
theorem A_open : pt 0 ∉ (whole X Y E).openTrace := by
  rintro ⟨s, hs, e1⟩
  rcases le_total s θ with h1 | h1
  · obtain ⟨v, hv, ev, -⟩ := hk.old_time ⟨hs.1.le, h1⟩
    exact zero_off h (e1 ▸ ev ▸ h.X_closed (run_mem _ hv))
  · obtain ⟨τ, σ, r1, hσ⟩ := id hk.new
    obtain ⟨v, hv, e2⟩ := hσ.surj (r1.mem ⟨h1, hs.2.le⟩)
    have e3 : E (Y.run v) = pt 0 := by rw [← hσ.run v hv, e2, r1.run s ⟨h1, hs.2.le⟩, e1]
    have e4 := h.old.inj (h.root.sub (run_mem Y hv)) N17_2Chart.pole_mem (e3.trans h.old.pole.symm)
    have e5 : v ∈ Y.times pole := ⟨hv, e4⟩
    rw [h.root.last] at e5
    have e6 : τ s = τ 1 := by
      rw [← e2, mem_singleton_iff.1 e5, r1.one]
      have := hσ.one
      exact this
    exact hs.2.ne (r1.mono.injOn ⟨h1, hs.2.le⟩ ⟨hk.mem.2.le, le_rfl⟩ e6)

include hk in
/-- **The whole path is a lift.** -/
theorem lifts1 (h0 : r.W 0 = 0) : (whole X Y E).liftsFrom 1 r.path := by
  refine ⟨?_, h.whole_ends.1, (h.whole_in hk hn).trans (h.joined_cl hn), h.A_open hk, ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hw.cont_path
    have e0 := (N57_2Fin.lift_ok hw hA 1 (by rw [h0, arg_1])).1.1
    exact e0
  · rw [← cone_eq]; exact (h.F_cont hn).mono (h.whole_in hk hn)
  · rw [← cone_eq]; exact h.coneA hn hw hA hr

include hk in
/-- **The lift of the profile.** -/
theorem liftA (h0 : r.W 0 = 0) (p : ConeProfile) (g : DiskField) : p.lift (r, g) = whole X Y E ∧
    (whole X Y E).liftsFrom Complex.I (r.path.map (dilation (-1))) := by
  have h1 := h.lifts1 hk hn hw hA hr h0
  have h2 := lifts_iff.2 h1
  refine ⟨?_, h2⟩
  have h3 : (p.lift (r, g)).liftsFrom Complex.I (r.path.map (dilation (-1))) :=
    Classical.epsilon_spec (p := fun X : Curve => X.liftsFrom Complex.I (r.path.map (dilation (-1)))) ⟨_, h2⟩
  have e0 : r.W 0 = 2 * (1 : ℂ).arg := by rw [h0, arg_1]
  rw [N57_2Fin.lift_unique hw hA 1 e0 (lifts_iff.1 h3), N57_2Fin.lift_unique hw hA 1 e0 h1]

end

end Pair

end IGBlueprint.Lib.N72_3Fin
