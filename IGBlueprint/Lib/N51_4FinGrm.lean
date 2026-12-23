import IGBlueprint.Lib.N51_4FinDefs
import IGBlueprint.Lib.N51_4FinThr
import IGBlueprint.Lib.N57_2FinNr
import IGBlueprint.Lib.N49_2FinCut

/-!
# Node 51.4: the germ of the target (the step `ChartStep`)

`Φ` is the lifted inverse chart `Ph` of the cut. By the first clause for the plain path the two banks `Z'` meet arbitrarily near the target. A contact
`p` so late that the tail of the path after it does not touch the past path (`late`; the tip tends to the target) is a cut of both lifts; after it the
banks of the whole path are the images of the later banks (`tail_banks`). So the first hits of the outside of a ball which excludes `Φ p` agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip_exp)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N59_2Fin (wc)

variable {r r' : Radial} {T : ℝ≥0}

theorem tip_ne (hA : AllGen r.W) (t : ℝ≥0) : r.tip t ≠ 0 := by
  show radialTip r.W t ≠ 0
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t)]; exact Complex.exp_ne_zero _

/-- **After a late time the path does not touch its past.** -/
theorem late (h : Whole r) (hA : AllGen r.W) (T : ℝ≥0) : ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ u, t₀ ≤ u → ‖r.tip (T + u)‖ < 1 ∧ ∀ s ≤ T, r.tip s ≠ r.tip (T + u) := by
  have hc : Continuous fun s => ‖r.tip s‖ := h.tip_cont.norm
  obtain ⟨s₀, hs₀, hm⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_isMinOn ⟨0, ⟨le_rfl, bot_le⟩⟩ hc.continuousOn
  have hδ : 0 < ‖r.tip s₀‖ := norm_pos_iff.2 (tip_ne hA s₀)
  have h1 : Tendsto (fun u : ℝ≥0 => ‖r.tip (T + u)‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ≥0 => T + u) atTop atTop := tendsto_atTop_mono (fun u => (le_add_self : u ≤ T + u)) tendsto_id
    have h3 := (h.lim.comp h2).norm
    rw [norm_zero] at h3; exact h3
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
  refine ⟨max t₁ 1, lt_max_of_lt_right one_pos, fun u hu => ⟨(ht₁ u ((le_max_left _ _).trans hu)).trans_le ?_, fun s hs e => ?_⟩⟩
  · have h3 := tip_mem_closure hA.cont (hA.gen0 0)
    rw [N49_2Fin.closD, mem_closedBall_zero_iff] at h3
    exact (hm ⟨le_rfl, bot_le⟩).trans h3
  have h2 := ht₁ u ((le_max_left _ _).trans hu)
  rw [← e] at h2
  exact absurd (hm ⟨bot_le, hs⟩) (not_le.2 h2)

/-- The lifted tip is interior when the tip is not on the circle. -/
theorem late_half (hA : AllGen r.W) {t : ℝ≥0} (h : ‖r.tip t‖ < 1) : wp (lc r t) ∈ half := by
  refine wp_half ?_
  have h1 : ‖radialTip r.W t‖ < 1 := h
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), norm_exp_I_mul, Real.exp_lt_one_iff, neg_lt_zero] at h1
  unfold lc; simpa using h1

section Tail

variable (hw : Whole r) (hA : AllGen r.W) (hw' : Whole r') (hA' : AllGen r'.W) (hL : Later r r' T) {t : ℝ≥0}
  (hlate : ∀ u, t ≤ u → ∀ s ≤ T, r.tip s ≠ r.tip (T + u))
include hA hA' hL hlate

theorem off_str {u : ℝ≥0} (hu : t ≤ u) : ph r.W T (lc r' u) ∉ Str r.W T := by
  rw [← later hA hA' hL]
  rintro ⟨s, hs, j, e⟩
  exact hlate u hu s hs (tip_of hA (j := j) e).symm

include hw hw' in
/-- **The banks after a late cut.** -/
theorem tail_banks {κ κ' : ℝ≥0 → ℝ} (k : Kap r κ) (k' : Kap r' κ') (ht : 0 < t) (hc : Cut (liftC r').run (κ' t)) {W Z : BankPair}
    (hW : Is W (liftC r)) (hZ : Is Z (liftC r')) : Cut (liftC r).run (κ (T + t)) ∧
      Tb W (liftC r) (κ (T + t)) = (Tb Z (liftC r') (κ' t)).projected (Ph r.W T) := by
  have hC : Cut (liftC r).run (κ (T + t)) := by
    refine k.cut_of hA (ht.trans_le le_add_self) (fun s hs u hu e => ?_) hw
    obtain ⟨u', rfl⟩ := exists_add_of_le ((self_le_add_right T t).trans hu)
    have hu' : t ≤ u' := le_of_add_le_add_left hu
    rcases le_total s T with h1 | h1
    · exact absurd (tip_of hA (j := 0) (by simpa using e)) (hlate u' hu' s h1)
    obtain ⟨s', rfl⟩ := exists_add_of_le h1
    have hs' : s' ≤ t := le_of_add_le_add_left hs
    rw [later hA hA' hL, later hA hA' hL] at e
    have e1 : wp (lc r' u') = wp (lc r' s') := by
      refine Ph_inj hA (T := T) (wp_closure (lc_im hA' _)) (wp_closure (lc_im hA' _)) ?_ fun _ => ?_
      · unfold Ph; rw [ite_eq_right (wp_ne _), ite_eq_right (wp_ne _), wc_wp, wc_wp, e]
      · rw [wc_wp]; exact off_str hA hA' hL hlate hu'
    obtain ⟨e2, e3⟩ := hc.2 (κ' s') ⟨by rw [← k'.zero]; exact k'.mono.monotone bot_le, k'.mono.monotone hs'⟩ (κ' u')
      ⟨k'.mono.monotone hu', (k'.lt _).le⟩ (by rw [k'.run, k'.run, e1])
    rw [k'.mono.injective e2, k'.mono.injective e3]; exact ⟨rfl, rfl⟩
  refine ⟨hC, ?_⟩
  have h1 := (hW.tb hC).1
  have h2 := (hZ.tb hc).1
  have h0 : 0 ≤ κ' t := by rw [← k'.zero]; exact k'.mono.monotone bot_le
  have hf : ((liftC r').part (κ' t) 1).finish = pt 0 := by
    show ((liftC r').part (κ' t) 1).run 1 = _
    unfold Curve.part
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun s => (liftC r').run (κ' t + (1 - κ' t) * s)) ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
    refine hφ.finish.trans ?_
    rw [mul_one, add_sub_cancel]; exact lift_end hA' hw'
  have h3 := (h2.map hA (T := T) hf fun w hx hx0 => by
    rw [N15_1.trace_part _ h0 (k'.lt t).le le_rfl] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    have hx1 : x < 1 := hx.2.lt_of_ne fun e => hx0 (by rw [e]; exact lift_end hA' hw')
    obtain ⟨u, rfl⟩ := k'.surj x ⟨h0.trans hx.1, hx1⟩
    rw [k'.run, wc_wp]
    exact off_str hA hA' hL hlate (k'.mono.le_iff_le.1 hx.1)).1
  rw [← k.shift hA hA' hL k' hw' t] at h3
  exact h1.uniq h3

end Tail

theorem ball_of {x : Sph} {u : ℂ} (h : x ≠ pt u) : ∃ ρ > 0, x ∉ pt '' ball u ρ := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, one_pos, by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e⟩
  | coe w =>
    refine ⟨dist w u, dist_pos.2 fun e => h (by rw [e]; rfl), ?_⟩
    rintro ⟨w', hw', e⟩
    rw [OnePoint.coe_injective e] at hw'
    exact lt_irrefl _ (mem_ball.1 hw')

theorem dth_ne {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : z ∈ closure D) (h0 : z ≠ 0) : diskToHalf u (pt z) ≠ pt u := fun e => by
  have h1 : ∀ {w : ℂ}, w ∈ closure D → pt w ∈ closure disc := fun hw => N47_2Fin.mem_cdisc.2 (by rwa [N49_2Fin.closD, mem_closedBall_zero_iff] at hw)
  have e0 : diskToHalf u (pt 0) = pt u := N51_1Fin.toH_zero u
  have h2 := congrArg (roundIn u) (e.trans e0.symm)
  rw [N47_2Fin.roundIn_dth hu (h1 hz), N47_2Fin.roundIn_dth hu (h1 (subset_closure (mem_ball_self one_pos)))] at h2
  exact h0 (OnePoint.coe_injective h2)

/-- **The germ.** -/
theorem germ (hw : Whole r) (hA : AllGen r.W) (hw' : Whole r') (hA' : AllGen r'.W) (hL : Later r r' T) {u v : ℂ} (hu : u ∈ H)
    (h0 : r.W 0 = 2 * u.arg) (h0' : r'.W 0 = 2 * v.arg) {Z : BankPair} (hZ : Z.occupiedAt v (liftC r')) :
    ∃ ρ > 0, ∀ W : BankPair, W.encloses (liftC r) → ∀ s, (W s).through (awayFrom u ρ) = ((Z s).map (Ph r.W T)).through (awayFrom u ρ) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  obtain ⟨κ', k'⟩ := exists_kap hw' hA'
  obtain ⟨t₀, ht₀, hl⟩ := late hw hA T
  have hord := hZ.1.1
  have hZi : Is Z (liftC r') := ⟨hord, hZ.1.2.2.1, hZ.1.2.2.2⟩
  obtain ⟨-, l2, l3, l4, l5⟩ := lift_ok hw' hA' v h0'
  have hcX := N17_2Window.continuous_run (liftC r')
  -- a contact near the target
  have hK : IsClosed ((liftC r').run '' Icc 0 (κ' t₀)) := (isCompact_Icc.image hcX).isClosed
  have h00 : ∀ {t}, 0 ≤ κ' t := fun {t} => by rw [← k'.zero]; exact k'.mono.monotone bot_le
  have hO : pt 0 ∈ ((liftC r').run '' Icc 0 (κ' t₀))ᶜ := by
    rintro ⟨x, hx, e⟩
    have h1 : x ∈ (liftC r').times (pt 0) := ⟨⟨hx.1, hx.2.trans (k'.lt _).le⟩, e⟩
    rw [l3] at h1
    exact absurd (hx.2.trans_lt (k'.lt t₀)) (by rw [mem_singleton_iff.1 h1]; exact lt_irrefl _)
  have hst : ∀ s, (Z s).start = pt 0 := fun s => (hord.1 s).2.1.trans l2
  obtain ⟨a, ha, ha'⟩ := start_time (c := Z .left) hK.isOpen_compl (by rw [hst]; exact hO)
  obtain ⟨p, ⟨x, hx, hxp⟩, hp⟩ := hZ.2.2.2.2.2.2 a ha
  have hpO : p ∈ ((liftC r').run '' Icc 0 (κ' t₀))ᶜ := by rw [← hxp]; exact ha' x (Ioo_subset_Icc_self hx)
  have hp0 : p ≠ pt 0 := fun e => by
    have h1 := (hord.1 .left).1 ⟨hx.1.le, hx.2.le.trans ha.2.le⟩ ⟨le_rfl, zero_le_one⟩ (hxp.trans (e.trans (hst .left).symm))
    exact hx.1.ne' h1
  obtain ⟨y, hy, hyp⟩ := (hord.2.2.2.2.2.2.1 .left).1 hp.1
  have hy1 : y < 1 := hy.2.lt_of_ne fun e => hp0 (by rw [← hyp, e]; exact lift_end hA' hw')
  obtain ⟨t, rfl⟩ := k'.surj y ⟨hy.1, hy1⟩
  have ht : t₀ < t := by
    by_contra hn
    exact hpO ⟨κ' t, ⟨hy.1, k'.mono.monotone (not_lt.1 hn)⟩, hyp⟩
  have hcut : Cut (liftC r').run (κ' t) := by
    refine contact_cut hord hp (fun e => hpO ?_) (fun e => hp0 (e.symm.trans l2)) hy hyp
    rw [← e]; exact ⟨0, ⟨le_rfl, h00⟩, rfl⟩
  have hl' : ∀ u, t ≤ u → ∀ s ≤ T, r.tip s ≠ r.tip (T + u) := fun u hu => (hl u (ht.le.trans hu)).2
  -- the image of the contact
  have hq : Ph r.W T p = wp (lc r (T + t)) := by
    rw [← hyp, k'.run, later hA hA' hL]; unfold Ph; rw [ite_eq_right (wp_ne _), wc_wp]
  have hqh : Ph r.W T p ∈ half := by rw [hq]; exact late_half hA (hl t ht.le).1
  obtain ⟨ρ, hρ, hρ'⟩ := ball_of (x := coverIn u (Ph r.W T p)) (u := u) (by
    rw [hq]
    show diskToHalf u (coverDisk u _) ≠ _
    rw [cover_wp, lc_exp hA u h0]
    exact dth_ne hu (tip_mem_closure hA.cont (hA.gen0 _)) (tip_ne hA _))
  refine ⟨ρ, hρ, fun W hW s => ?_⟩
  have hWi : Is W (liftC r) := ⟨hW.1, hW.2.2.1, hW.2.2.2⟩
  obtain ⟨c1, c2⟩ := tail_banks hw hA hw' hA' hL hl' k k' (ht₀.trans ht) hcut hWi hZi
  have hmem : Ph r.W T p ∈ awayFrom u ρ := ⟨hqh, hρ'⟩
  have e1 : (liftC r).run (κ (T + t)) = Ph r.W T p := by rw [k.run, hq]
  have b1 := N47_2Fin.first_run (bank_through (N47_2Fin.pre_of_ordered hW.1) c1 s)
  have b2 := N47_2Fin.first_run (bank_through (N47_2Fin.pre_of_ordered hord) hcut s)
  have pos : ∀ {c : Curve} {z : Sph}, c.start = pt 0 → z ≠ pt 0 → c.run (c.firstTime {z}) = z → c.firstTime {z} ∈ Ioc (0:ℝ) 1 := fun {c z} h1 h2 h3 =>
    ⟨(fmem c z).1.lt_of_ne fun e => h2 (by rw [← h3, ← e]; exact h1), (fmem c z).2⟩
  have e2 := congrFun c2 s
  have e3 : (W s).part 0 ((W s).firstTime {(liftC r).run (κ (T + t))}) =
    ((Z s).part 0 ((Z s).firstTime {(liftC r').run (κ' t)})).map (Ph r.W T) := e2
  have hWs : (W s).start = pt 0 := (hW.1.1 s).2.1.trans (lift_end hA hw)
  have q1 := through_part (A := awayFrom u ρ) (pos hWs (by rw [k.run]; exact wp_ne _) b1) (by rw [b1, e1]; exact hmem)
  have q2 := through_image (A := awayFrom u ρ) (c := Z s) (Φ := Ph r.W T) ((Ph_cont hA).mono fun w hw1 => l5 ((hord.2.2.2.2.2.2.1 s).1 hw1))
    (pos (hst s) (by rw [hyp]; exact hp0) b2) (by rw [b2, hyp]; exact hmem)
  rw [← q1, e3, q2]

/-! ### The chart of the cut -/

variable {c : OneCut}

/-- **The lifted chart is a lift of the chart of the cut.** -/
theorem lifts (h : N49_1Fin.Cu c) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg) : liftsTo c c.u (Ph c.r.W c.t) := by
  refine ⟨Ph_zero, Ph_cont hA, fun x hx => ?_⟩
  have hz : value (coverDisk c.v x) ∈ closure D ∧ pt (value (coverDisk c.v x)) = coverDisk c.v x := by
    by_cases hx0 : x = pt 0
    · have e : coverDisk c.v x = pt 0 := by unfold coverDisk; rw [ite_eq_left hx0]
      rw [e]; exact ⟨subset_closure (mem_ball_self one_pos), rfl⟩
    · have h2 := wp_wc hx0
      rw [← h2, cover_wp]
      refine ⟨?_, rfl⟩
      rw [N49_2Fin.closD, mem_closedBall_zero_iff]
      show ‖cis (2 * c.v.arg) * Complex.exp (Complex.I * wc x)‖ ≤ 1
      rw [norm_mul, show ‖cis (2 * c.v.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, norm_exp_I_mul, Real.exp_le_one_iff, neg_nonpos]
      exact wc_im hx0 hx
  show diskToHalf c.u (coverDisk c.u (Ph c.r.W c.t x)) = c.f (diskToHalf c.v (coverDisk c.v x))
  rw [cov_ph hA h0 (v' := c.v) x hx, ← hz.2, N49_2Fin.f_disk h hz.1, hz.2]
  have hg := h.sep
  have ev : 2 * c.v.arg = 2 * π - c.gap := by
    have h1 : c.v.arg = (fullTurn - c.gap) / 2 := by
      unfold OneCut.v
      have h2 : c.gap < 2 * π := hg.2
      have h3 : (0:ℝ) < c.gap := hg.1
      unfold cis fullTurn
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [h1]; unfold fullTurn; ring
  have e : c.r.W c.t - 2 * c.v.arg = c.V - 2 * π := by
    rw [ev]; show c.r.W c.t - (2 * π - (c.V - c.r.W c.t)) = _; ring
  have e2 : cis (c.V - 2 * π) = cis c.V := by
    unfold cis; push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [e, e2]; rfl

/-- **The path after the cut.** -/
theorem after_eq (h : N49_1Fin.Cu c) (hw : Whole c.r) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg) (hw' : Whole r') (hA' : AllGen r'.W)
    (hL : Later c.r r' c.t) (hΦ : liftsTo c c.u (Ph c.r.W c.t)) :
    (c.r.path.map (diskToHalf c.u)).after ((c.r.arc c.t).map (diskToHalf c.u)) = (liftC r').map (c.f ∘ coverIn c.v) := by
  have hT := N59_2Fin.continuous_diskToHalf c.u h.u
  obtain ⟨t, ht, h1, h2⟩ := tail_curve hw c.t hT
  have hLc : 0 < N1_1.Lc (c.r.path.map (diskToHalf c.u)) := by
    refine N1_1.Lc_pos_of_ne ?_
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hw.cont_path
    rw [N6_3Fin.map_finish_of hT, N6_3Fin.map_start_of hT, path_def, hφ.finish, hφ.start]
    have e1 : pathF c.r 1 = pt 0 := by unfold pathF; rw [ite_eq_right (lt_irrefl _)]
    have e0 : pathF c.r 0 = pt (c.r.tip 0) := by unfold pathF; rw [ite_eq_left one_pos]; simp
    rw [e1, e0, show diskToHalf c.u (pt 0) = pt c.u from N51_1Fin.toH_zero c.u]
    exact dth_ne h.u (tip_mem_closure hA.cont (hA.gen0 _)) (tip_ne hA _)
  have hc := (Ph_cont hA (T := c.t)).comp (liftF_cont hw' hA') fun s _ => liftF_mem hA' s
  have key : ∀ s ∈ Icc (0:ℝ) 1, (c.f ∘ coverIn c.v) (liftF r' s) = diskToHalf c.u (rst c.r c.t s) := fun s hs => by
    rw [← hΦ.2.2 (liftF_mem hA' s)]
    show diskToHalf c.u (coverDisk c.u (Ph c.r.W c.t (liftF r' s))) = _
    rw [later_liftF hA hA' hL hs, liftF_cover hA c.u h0, rst_eq c.r c.t hs]
  have hcr : ContinuousOn (fun s => diskToHalf c.u (rst c.r c.t s)) (Icc 0 1) := by
    refine (hT.comp_continuousOn (hw.cont_path.comp (rs_cont c.t.coe_nonneg) fun s hs => rs_mem c.t.coe_nonneg hs)).congr fun s hs => ?_
    show _ = diskToHalf c.u (pathF c.r (rs c.t s))
    rw [rst_eq c.r c.t hs]
  rw [← h1, N1_1.after_part _ ht hLc, h2]
  unfold liftC
  rw [N62_7Fin.map_ofFun (liftF_cont hw' hA') (hcr.congr key)]
  exact (N62_7Fin.ofFun_congr hcr fun s hs => (key s hs).symm).symm

/-- **The step `ChartStep`.** -/
theorem chartStep : ChartStep := fun c r' h hw hA h0 hw' hA' h0' hr => by
  have hL : Later c.r r' c.t := ⟨_, hr⟩
  have hΦ := lifts h hA h0
  rw [trace_eq hw' hA' _ h0', trace_eq hw hA _ h0]
  exact ⟨_, hΦ, after_eq h hw hA h0 hw' hA' hL hΦ, fun Z' hZ => germ hw hA hw' hA' hL h.u h0 h0' hZ⟩

end IGBlueprint.Lib.N51_4Fin
