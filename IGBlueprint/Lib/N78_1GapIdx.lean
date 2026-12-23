import IGBlueprint.Lib.N78_1Transport
import IGBlueprint.Lib.N27_1_WallIndex
import IGBlueprint.Lib.N27_1_TrialGraph
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_1StoppedRead

/-! The integer of a landing: flow rays with the same curves differ by one shift of turns (78.1, GapZero). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (exitCurve Starts starts_of exitCurve_eq)
open IGBlueprint.Lib.N27_1.Q025.Items

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- The integer of the landing of the ray, at every point where it lands. -/
def LandIdx (u : ℂ) (γ : Ray) (j : ℤ) : Prop :=
  ∀ y : ℝ, Ray.lands hWin u γ (realPt y) → (Passage.ray hWin u γ 1 0).terminalIndex y j

/-- A ray with the properties used by the transport and by the readers. -/
structure FineRay (γ : Ray) : Prop where
  good : GoodRay γ
  use : WallReadout.usable Vw γ

/-! ### Passages -/

theorem late_nb {I : Set ℝ} (hI : IsOpen I) (hn : I.Nonempty) : (late I).NeBot := by
  refine ⟨fun h => ?_⟩
  have h0 : (∅ : Set ℝ) ∈ late I := h ▸ mem_bot
  obtain ⟨s, hs, hsub⟩ := (N27_1.TermIndex.mem_late_iff hn).1 h0
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hI s hs
  refine hsub (show s + δ/2 ∈ I ∩ Ioi s from ⟨hb ?_, ?_⟩)
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  · show s < s + δ/2
    linarith

theorem late_mem {I : Set ℝ} (hn : I.Nonempty) : ∀ᶠ u in late I, u ∈ I := by
  obtain ⟨s, hs⟩ := hn
  exact mem_of_superset (N27_1.TermIndex.tail_mem_late hs) inter_subset_left

theorem index_shift {a b : Passage} {k : ℤ} (hn : a.I.Nonempty) (hI : b.I = a.I)
    (hpos : ∀ t ∈ a.I, b.pos t = a.pos t)
    (harg : ∀ s ∈ a.I, ∀ t ∈ a.I, b.arg s t = a.arg s t + k * fullTurn)
    {x : ℝ} {j : ℤ} (h : a.terminalIndex x j) : b.terminalIndex x (j + k) := by
  have he : a.pos =ᶠ[late a.I] b.pos := (late_mem hn).mono fun u hu => (hpos u hu).symm
  refine ⟨?_, ?_⟩
  · rw [hI]
    exact h.1.congr' he
  · rw [hI]
    filter_upwards [h.2, late_mem hn] with u hu hm
    refine ⟨by rw [hpos u hm]; exact hu.1, ?_⟩
    have e1 : a.arg u =ᶠ[late a.I] fun t => b.arg u t - k * fullTurn :=
      (late_mem hn).mono fun t ht => by
        show a.arg u t = b.arg u t - k * fullTurn
        rw [harg u hm t ht, add_sub_cancel_right]
    have h2 := (hu.2.congr' e1).add_const (k * fullTurn)
    simp only [sub_add_cancel] at h2
    have e2 : ((x:ℂ) - a.pos u).arg + j * fullTurn + k * fullTurn =
        ((x:ℂ) - b.pos u).arg + ((j + k : ℤ) : ℝ) * fullTurn := by
      rw [hpos u hm]
      push_cast
      ring
    rwa [e2] at h2

theorem index_unique {a : Passage} (hI : IsOpen a.I) (hn : a.I.Nonempty) {x : ℝ} {i j : ℤ}
    (hi : a.terminalIndex x i) (hj : a.terminalIndex x j) : i = j := by
  have := late_nb hI hn
  obtain ⟨u, hu, hu'⟩ := (hi.2.and hj.2).exists
  have h := tendsto_nhds_unique hu.2 hu'.2
  have h2 := mul_right_cancel₀ (show fullTurn ≠ 0 by unfold fullTurn; positivity)
    (add_left_cancel h)
  exact_mod_cast h2

/-! ### Lifted secants -/

theorem logSecants_shift {I : Set ℝ} (hI : ∀ t ∈ I, Iic t ⊆ I) {v w : ℝ → ℂ} (c : ℂ)
    (h : ∀ t ∈ I, w t = v t + c) : logSecants I w = logSecants I v := by
  unfold logSecants
  congr 1
  funext a
  refine propext (and_congr ?_ (forall₂_congr fun t ht => ?_))
  · unfold liftedSecants
    refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
    rw [h _ hp.2.1, h _ hp.1, add_sub_add_right_eq_sub]
  · refine eventually_congr ?_
    filter_upwards [eventually_le_atBot t] with s hs
    rw [h t ht, h s (hI t ht hs), add_sub_add_right_eq_sub]

theorem expTurn_shift (u w c : ℂ) : expTurn (u + c) (w + c) = expTurn u w + c.im := by
  unfold expTurn
  rw [add_sub_add_right_eq_sub, Complex.add_im]
  by_cases h : u = w
  · rw [if_pos h, if_pos (by rw [h])]
    ring
  · rw [if_neg h, if_neg (fun e => h (add_right_cancel e))]
    ring

theorem exp_turns (k : ℤ) : Complex.exp ((k * fullTurn : ℝ) * Complex.I) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by unfold fullTurn; push_cast; ring⟩

/-! ### Two rays with the same curves -/

theorem U_agree {γ : Ray} (hu : WallReadout.usable Vw γ) {i j : ℕ} {s : ℝ}
    (hi : s ≤ sS γ i) (hj : s ≤ sS γ j) : (γ i).U s = (γ j).U s := by
  have hmono : Monotone (Ray.endTime Vw γ) :=
    (strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1).monotone
  have key : ∀ a b : ℕ, a ≤ b → s ≤ sS γ a → (γ a).U s = (γ b).U s := by
    intro a b hab ha
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [ih]
      have hs : s ≤ Ray.endTime Vw γ m := le_trans ha (hmono hm)
      have h := congrArg (fun e : PlaneRay => e.U s) ((hu.2.2.1 m).2 s hs)
      simpa only [PlaneRay.absolute, Function.comp, min_self] using h
  rcases le_total i j with h | h
  · exact key i j h hi
  · exact (key j i h hj).symm

theorem exit_prefix {v : Ray} (hex : Exhausts Vw (exhauster Vw)) (hv : GoodRay v) (n : ℕ) :
    exitCurve (Wn n) (v (jn n)) = (v (jn n)).prefixTo (tT v n) := by
  obtain ⟨-, h0⟩ := ray_cont hex hv (jn n)
  have hst : v (jn n) ∈ Starts :=
    starts_of ⟨(hv.reg (jn n)).1.1.1, (hv.reg (jn n)).1.1.2, (hv.reg (jn n)).1.2⟩ h0
  rw [exitCurve_eq (Wn n) hst]
  rfl

theorem exit_of_dseq {v w : Ray} {n : ℕ} (h : dseq v n = dseq w n) :
    exitCurve (Wn n) (v (jn n)) = exitCurve (Wn n) (w (jn n)) := by
  have key : ∀ c : Curve, (c.map (translate Complex.I)).map (translate (-Complex.I)) = c := by
    intro c
    have hK := N4_1.isCompact_trace c
    have hF : ContinuousOn (translate Complex.I) c.trace :=
      (N5_2.continuous_translate Complex.I).continuousOn
    rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hF) subset_rfl hF (mapsTo_image _ _)
      (N5_2.continuous_translate (-Complex.I)).continuousOn]
    have e : translate (-Complex.I) ∘ translate Complex.I = id :=
      funext fun x => translate_neg_translate Complex.I x
    rw [e, N1_1.map_id]
  have h2 := congrArg (fun c : Curve => c.map (translate (-Complex.I))) h
  simpa only [dseq, key] using h2

/-- Equal window exit curves give equal exit times and equal paths up to them. -/
theorem same_stage {v w : Ray} (hex : Exhausts Vw (exhauster Vw)) (hv : GoodRay v)
    (hw : GoodRay w) (h : dseq v = dseq w) (n : ℕ) :
    tT v n = tT w n ∧ (v (jn n)).geometricTo (tT v n) ∧ (w (jn n)).geometricTo (tT v n) ∧
      EqOn (v (jn n)).η (w (jn n)).η (Iic (tT v n)) := by
  have hc := exit_of_dseq (congrFun h n)
  rw [exit_prefix hex hv, exit_prefix hex hw] at hc
  have gv := N30_1PastGeometry.geometricTo_mono (hv.geo (jn n)) (exit_W hex hv n).2.2
  have gw := N30_1PastGeometry.geometricTo_mono (hw.geo (jn n)) (exit_W hex hw n).2.2
  obtain ⟨ht, hη⟩ := N27_1.StoppedRead.eq_of_prefixTo_to gv gw (hv.reg (jn n)) (hw.reg (jn n)) hc
  exact ⟨ht, gv, ht ▸ gw, hη⟩

/-- With the curve data in the event, the live times are the times before some window exit. -/
theorem live_tT {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)
    (h : dseq γ ∈ event) (t : ℝ) : (∃ n, t ≤ sS γ n) ↔ (∃ n, t ≤ tT γ n) := by
  obtain ⟨⟨β, hβ⟩, ⟨y, hP⟩, htail⟩ := h
  have hL : limUnder atTop (dseq γ) = β := hβ.limUnder_eq
  rw [hL] at hP htail
  obtain ⟨-, hα⟩ := hP
  have hlT := (tail_iff hex hg hα.2.1).1 htail
  exact live_eq (y := y) (sS_strict hex hg) (tT_strict hex hg) (tT_le hex hg)
    (path_cont hex hg) (fun t ht => path_H hex hg ht) hlT t

/-- **Two fine rays with the same window exit curves differ by a whole number of turns.** -/
theorem same_rays {v w : Ray} (hex : Exhausts Vw (exhauster Vw)) (hv : FineRay v)
    (hw : FineRay w) (h : dseq v = dseq w) (hev : dseq v ∈ event) :
    (∀ t, Ray.live Vw w t ↔ Ray.live Vw v t) ∧ ∃ k : ℤ,
      (∀ t, Ray.live Vw v t →
        Ray.logPath Vw w t = Ray.logPath Vw v t + (k * fullTurn : ℝ) * Complex.I) ∧
      (w (jn 0)).U (tT v 0) = (v (jn 0)).U (tT v 0) + k * fullTurn := by
  have hS := same_stage hex hv.good hw.good h
  have hlv := live_tT hex hv.good hev
  have hlw := live_tT hex hw.good (h ▸ hev)
  have hT : tT v = tT w := funext fun n => (hS n).1
  have hlive : ∀ t, Ray.live Vw w t ↔ Ray.live Vw v t := by
    intro t
    show (∃ n, t ≤ sS w n) ↔ (∃ n, t ≤ sS v n)
    rw [hlw, hlv, hT]
  refine ⟨hlive, ?_⟩
  have hshift : ∀ m, ∃ k : ℤ, ∀ s ≤ tT v m,
      (w (jn m)).U s = (v (jn m)).U s + k * fullTurn := fun m =>
    N27_1.StoppedRead.U_shift_of_prefix_to (hS m).2.2.1 (hS m).2.1 (hS m).2.2.2.symm
  choose K hK using hshift
  have hmono : StrictMono (tT v) := strictMono_nat_of_lt_succ (tT_strict hex hv.good)
  have hvS : ∀ m, tT v m ≤ sS v (jn m) := fun m => (exit_W hex hv.good m).2.2
  have hwS : ∀ m, tT v m ≤ sS w (jn m) := fun m => by
    rw [(hS m).1]
    exact (exit_W hex hw.good m).2.2
  have hK0 : ∀ m, K m = K 0 := by
    intro m
    have h0m : tT v 0 ≤ tT v m := hmono.monotone (Nat.zero_le m)
    have a := hK m _ h0m
    have b := hK 0 _ le_rfl
    rw [U_agree hw.use (h0m.trans (hwS m)) (hwS 0), U_agree hv.use (h0m.trans (hvS m)) (hvS 0), b] at a
    have h2 := mul_right_cancel₀ (show fullTurn ≠ 0 by unfold fullTurn; positivity)
      (add_left_cancel a)
    exact_mod_cast h2.symm
  refine ⟨K 0, fun t ht => ?_, hK 0 _ le_rfl⟩
  obtain ⟨m, hm⟩ := (hlv t).1 ht
  have hvt : t ≤ sS v (sInf {n | t ≤ Ray.endTime Vw v n}) := Nat.sInf_mem ht
  have hwt : t ≤ sS w (sInf {n | t ≤ Ray.endTime Vw w n}) := Nat.sInf_mem ((hlive t).2 ht)
  set Nv := sInf {n | t ≤ Ray.endTime Vw v n} with hNv
  set Nw := sInf {n | t ≤ Ray.endTime Vw w n} with hNw
  have hη : ∀ s ≤ t, (w Nw).η s = (v Nv).η s := by
    intro s hs
    have hsm : s ≤ tT v m := hs.trans hm
    have e1 : (v Nv).η s = (v (jn m)).η s := by
      have a := path_eq hex hv.good (hs.trans hvt)
      have b := path_eq hex hv.good (hsm.trans (hvS m))
      exact add_right_cancel (a.symm.trans b)
    have e2 : (w Nw).η s = (w (jn m)).η s := by
      have a := path_eq hex hw.good (hs.trans hwt)
      have b := path_eq hex hw.good (hsm.trans (hwS m))
      exact add_right_cancel (a.symm.trans b)
    rw [e1, e2]
    exact ((hS m).2.2.2 hsm).symm
  have hU : (w Nw).U t = (v Nv).U t + K 0 * fullTurn := by
    rw [U_agree hw.use hwt (hm.trans (hwS m)), U_agree hv.use hvt (hm.trans (hvS m)),
      hK m t hm, hK0 m]
  have htr : ((w Nw).absolute t).trace t = ((v Nv).absolute t).trace t := by
    rw [N22_1.trace_absolute, N22_1.trace_absolute, min_self]
    unfold PlaneRay.trace
    have e : (w Nw).η '' Iic t = (v Nv).η '' Iic t := image_congr fun s hs => hη s (mem_Iic.1 hs)
    rw [e]
  have hUa : ((w Nw).absolute t).U t = ((v Nv).absolute t).U t + K 0 * fullTurn := by
    simpa only [PlaneRay.absolute, Function.comp, min_self] using hU
  have hrot : ((w Nw).absolute t).U t = (((v Nv).absolute t).addIndex (K 0)).U t := hUa
  have htr' : ((w Nw).absolute t).trace t = (((v Nv).absolute t).addIndex (K 0)).trace t := htr
  have hc := N29_1.tipLog_congr hrot htr'
  rw [N29_1.tipLog_addIndex] at hc
  show ((w Nw).absolute t).tipLog t = ((v Nv).absolute t).tipLog t + _
  rw [hc]
  unfold deck fullTurn
  push_cast
  ring

/-- The passage of a ray at `u`. -/
theorem ray_I (u : ℂ) (γ : Ray) :
    (Passage.ray hWin u γ 1 0).I = {t | Ray.live (around hWin u) γ t} := rfl

theorem ray_position (u : ℂ) (γ : Ray) (t : ℝ) :
    (Passage.ray hWin u γ 1 0).pos t = Complex.exp (Ray.logPath (around hWin u) γ t) + u := by
  show Complex.exp ((deck 0 ∘ Ray.logPath (around hWin u) γ) t) + u = _
  simp [deck]

theorem ray_arg (u : ℂ) (γ : Ray) (s t : ℝ) :
    (Passage.ray hWin u γ 1 0).arg s t =
      logSecants {r | Ray.live (around hWin u) γ r} (Ray.logPath (around hWin u) γ) s t +
        expTurn (Ray.logPath (around hWin u) γ s) (Ray.logPath (around hWin u) γ t) := by
  have h : deck 0 ∘ Ray.logPath (around hWin u) γ = Ray.logPath (around hWin u) γ := by
    funext r
    simp [deck]
  show logSecants {r | Ray.live (around hWin u) γ r} (deck 0 ∘ Ray.logPath (around hWin u) γ) s t +
    expTurn ((deck 0 ∘ Ray.logPath (around hWin u) γ) s)
      ((deck 0 ∘ Ray.logPath (around hWin u) γ) t) = _
  rw [h]

/-- The integers of two fine rays with the same window exit curves differ by the same shift. -/
theorem same_index {v w : Ray} (hex : Exhausts Vw (exhauster Vw)) (hv : FineRay v)
    (hw : FineRay w) (h : dseq v = dseq w) (hev : dseq v ∈ event) {k : ℤ}
    (hlive : ∀ t, Ray.live Vw w t ↔ Ray.live Vw v t)
    (hlog : ∀ t, Ray.live Vw v t →
      Ray.logPath Vw w t = Ray.logPath Vw v t + (k * fullTurn : ℝ) * Complex.I)
    {y : ℝ} {j : ℤ} (hj : (Passage.ray hWin Complex.I v 1 0).terminalIndex y j) :
    (Passage.ray hWin Complex.I w 1 0).terminalIndex y (j + k) := by
  have ha : around hWin Complex.I = Vw := around_eq Complex.I_im
  obtain ⟨-, hne, hdown, -⟩ := hv.use.1
  have hIv : (Passage.ray hWin Complex.I v 1 0).I = {t | Ray.live Vw v t} := by
    rw [ray_I, ha]
  refine index_shift (a := Passage.ray hWin Complex.I v 1 0) (by rw [hIv]; exact hne) ?_ ?_ ?_ hj
  · rw [hIv, ray_I, ha]
    exact Set.ext hlive
  · intro t ht
    rw [hIv] at ht
    rw [ray_position, ray_position, ha, hlog t ht, Complex.exp_add, exp_turns, mul_one]
  · intro s hs t ht
    rw [hIv] at hs ht
    have hI : {r | Ray.live Vw w r} = {r | Ray.live Vw v r} := Set.ext hlive
    rw [ray_arg, ray_arg, ha, hI, logSecants_shift hdown _ hlog, hlog s hs, hlog t ht,
      expTurn_shift]
    have him : (((k * fullTurn : ℝ) : ℂ) * Complex.I).im = k * fullTurn := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    rw [him]
    ring

end IGBlueprint.Lib.N78_1
