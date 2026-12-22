import IGBlueprint.Lib.N25_6FinTub
import IGBlueprint.Lib.N23_1TargetWindow
import IGBlueprint.Lib.RadSewC

/-!
# Node 25.6: the exit time of a general opening

`exit_spec`: the first time the chart of the tip visits the stopping set is positive, finite, and
bounded by `exitBd o`; up to this time the tips stay in the region and avoid the pole.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N24_1Fin

/-- The exit time. -/
def Tub.time (o : Tub) (r : Radial) : ℝ≥0 := sInf {t | o.inv (r.tip t) ∈ o.E}

/-- The regular radial paths of the opening. -/
structure Rg (o : Tub) (r : Radial) : Prop extends Reg o.toOpening r

theorem im_inv_nonneg {o : Tub} (hz : 0 < o.z.im) {v : ℂ} (hv : v ∈ closure D) (hne : v ≠ o.poleImage) :
    0 ≤ (o.inv v).im := by
  rw [inv_eq o.toOpening hne]
  have hn : ‖v‖ ≤ 1 := by
    have h1 : closure D ⊆ closedBall (0 : ℂ) 1 := closure_ball_subset_closedBall
    simpa using h1 hv
  rcases lt_or_eq_of_le hn with h | h
  · exact (im_mob_pos hz (norm_pole hz) h).le
  · exact (N23_1.im_mob_eq_zero (norm_pole hz) h).ge

theorem isCompact_image_K {o : Tub} (g : Ge o) : IsCompact (o.f '' o.K) :=
  g.K_compact.image_of_continuousOn ((continuousOn_f g.z_pos).mono g.K_im)

namespace Rg

variable {o : Tub} {r : Radial} (h : Rg o r) (g : Ge o)
include h g

theorem inv_cont_at {t : ℝ≥0} (hne : radialTip r.W t ≠ o.poleImage) :
    ContinuousAt (fun s => o.inv (radialTip r.W s)) t := by
  unfold Opening.inv
  exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
    (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)

theorem inv_tip_zero : o.inv (radialTip r.W 0) = 0 := by
  rw [h.tip_zero, ← f_zero g.z_pos, inv_f g.z_pos (by simp)]

/-- Off the stopping set and off the pole the tips stay in the region. -/
theorem stay_of_ne {S : ℝ≥0} (hE : ∀ s < S, o.inv (radialTip r.W s) ∉ o.E)
    (hne : ∀ s < S, radialTip r.W s ≠ o.poleImage) : ∀ s < S, o.inv (radialTip r.W s) ∈ o.K := by
  intro s hs
  have hpre : IsPreconnected ((fun s => o.inv (radialTip r.W s)) '' Iio S) :=
    isPreconnected_Iio.image _ fun t ht => (h.inv_cont_at g (hne t ht)).continuousWithinAt
  have him : ∀ t < S, 0 ≤ (o.inv (radialTip r.W t)).im := fun t ht =>
    im_inv_nonneg g.z_pos (RadSew.tip_mem_closure h.cont (h.gen t)) (hne t ht)
  have h1 := isPreconnected_iff_subset_of_disjoint.1 hpre o.U o.Kᶜ g.U_open
    g.K_compact.isClosed.isOpen_compl
    (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hK : o.inv (radialTip r.W t) ∈ o.K
      · exact Or.inl (g.K_U ⟨hK, hE t ht⟩)
      · exact Or.inr hK)
    (by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, ht, rfl⟩, hU, hK⟩
      exact hK (g.U_K _ hU (him t ht)))
  have h0 : (0 : ℂ) ∈ (fun s => o.inv (radialTip r.W s)) '' Iio S :=
    ⟨0, zero_le.trans_lt hs, h.inv_tip_zero g⟩
  rcases h1 with h2 | h2
  · exact g.U_K _ (h2 ⟨s, hs, rfl⟩) (him s hs)
  · exact absurd g.zero_K (h2 h0)

/-- Before the exit the tip does not visit the pole. -/
theorem tip_ne {T : ℝ≥0} (ht : ∀ s < T, o.inv (radialTip r.W s) ∉ o.E) :
    ∀ s ≤ T, radialTip r.W s ≠ o.poleImage := by
  have hz0 : 0 < o.z.im := g.z_pos
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hse⟩ := hcon
  set Q := {t : ℝ≥0 | radialTip r.W t = o.poleImage} with hQ
  have hQc : IsClosed Q := isClosed_eq h.tip_cont continuous_const
  have ht₁ := hQc.csInf_mem ⟨s, hse⟩ (OrderBot.bddBelow Q)
  set t₁ := sInf Q with ht₁d
  have hle : t₁ ≤ s := csInf_le (OrderBot.bddBelow Q) hse
  have hpos : 0 < t₁ := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0] at ht₁
    exact cis_ne_pole hz0 (h.tip_zero.symm.trans ht₁)
  have hK := isCompact_image_K g
  have hne : ∀ v < t₁, radialTip r.W v ≠ o.poleImage := fun v hv he =>
    notMem_of_lt_csInf' (s := Q) hv he
  have hmem : MapsTo (radialTip r.W) (Iio t₁) (o.f '' o.K) := fun v hv =>
    ⟨o.inv (radialTip r.W v), h.stay_of_ne g (S := t₁)
      (fun v hv => ht v (hv.trans_le (hle.trans hs))) hne v hv, f_inv hz0 (hne v hv)⟩
  have hcl : t₁ ∈ closure (Iio t₁) := by
    rw [closure_Iio' (a := t₁) ⟨0, hpos⟩]; exact self_mem_Iic
  have h1 := hK.isClosed.closure_subset
    (h.tip_cont.continuousWithinAt.mem_closure hcl hmem)
  obtain ⟨w, -, hw⟩ := h1
  exact f_ne_pole' hz0 w (hw.trans ht₁)

theorem stay {T : ℝ≥0} (hT : 0 < T) (ht : ∀ s < T, o.inv (radialTip r.W s) ∉ o.E) :
    ∀ s ≤ T, radialTip r.W s ≠ o.poleImage ∧ o.inv (radialTip r.W s) ∈ o.K := by
  have hne := h.tip_ne g ht
  have hlt := h.stay_of_ne g ht fun s hs => hne s hs.le
  intro s hs
  refine ⟨hne s hs, ?_⟩
  rcases lt_or_eq_of_le hs with h1 | rfl
  · exact hlt s h1
  · have hcl : s ∈ closure (Iio s) := by
      rw [closure_Iio' (a := s) ⟨0, hT⟩]; exact self_mem_Iic
    exact g.K_compact.isClosed.closure_subset
      ((h.inv_cont_at g (hne s le_rfl)).continuousWithinAt.mem_closure hcl fun v hv => hlt v hv)

theorem exists_exit : {t : ℝ≥0 | o.inv (r.tip t) ∈ o.E}.Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hall : ∀ t : ℝ≥0, o.inv (radialTip r.W t) ∉ o.E := fun t hc => by
    have : t ∈ {t : ℝ≥0 | o.inv (r.tip t) ∈ o.E} := hc
    rw [hcon] at this; exact this
  set T : ℝ≥0 := (max (exitBd o) 0 + 1).toNNReal with hT
  have hTe : (T : ℝ) = max (exitBd o) 0 + 1 :=
    Real.coe_toNNReal _ (by linarith [le_max_right (exitBd o) 0])
  have hT0 : 0 < T := by
    rw [← NNReal.coe_pos, hTe]; linarith [le_max_right (exitBd o) 0]
  have htip := h.stay g hT0 fun v _ => hall v
  have hin := inside_of_tips g h.cont h.zero (fun s _ => h.gen s) htip
  have h2 := (clear_at g h.cont h.zero (h.gen T) htip hin).2.1
  rw [hTe] at h2
  linarith [le_max_left (exitBd o) 0]

/-- **The exit.** -/
theorem exit_spec : 0 < o.time r ∧ (∀ s < o.time r, o.inv (radialTip r.W s) ∉ o.E) ∧
    o.inv (radialTip r.W (o.time r)) ∈ o.E ∧
    (∀ s ≤ o.time r, radialTip r.W s ≠ o.poleImage) := by
  set Q := {t : ℝ≥0 | o.inv (r.tip t) ∈ o.E} with hQ
  have hEe : o.time r = sInf Q := rfl
  have hlt : ∀ s < o.time r, o.inv (radialTip r.W s) ∉ o.E := fun s hs hc =>
    notMem_of_lt_csInf' (hEe ▸ hs) (show s ∈ Q from hc)
  have hne := h.tip_ne g (T := o.time r) hlt
  have hc := h.inv_cont_at g (hne _ le_rfl)
  have hge : o.inv (radialTip r.W (o.time r)) ∈ o.E := by
    have hcl : o.time r ∈ closure Q := by
      rw [hEe]; exact csInf_mem_closure (h.exists_exit g) (OrderBot.bddBelow Q)
    exact g.E_closed.closure_subset (hc.continuousWithinAt.mem_closure hcl fun s hs => hs)
  refine ⟨?_, hlt, hge, hne⟩
  rw [pos_iff_ne_zero]
  intro h0
  rw [h0, h.inv_tip_zero g] at hge
  exact g.zero_E hge

theorem tips {s : ℝ≥0} (hs : s ≤ o.time r) :
    ∀ v ≤ s, radialTip r.W v ≠ o.poleImage ∧ o.inv (radialTip r.W v) ∈ o.K := by
  obtain ⟨h0, h1, -, -⟩ := h.exit_spec g
  exact fun v hv => h.stay g h0 h1 v (hv.trans hs)

theorem inside {s : ℝ≥0} (hs : s ≤ o.time r) : Inside (eps o) o.pivot (wp r.W) s :=
  inside_of_tips g h.cont h.zero (fun s _ => h.gen s) (h.tips g hs)

theorem clear {s : ℝ≥0} (hs : s ≤ o.time r) :
    Yp (eps o) o.pivot (wp r.W) s ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (s : ℝ) ≤ exitBd o ∧ o.am ≤ Ao o r.W s ∧
      fwdHull (chordDriver (Ao o r.W) (Co o r.W) (Θo o r.W) r.W (Uo o r.W) s) (Uo o r.W s) ⊆
        o.K := clear_at g h.cont h.zero (h.gen s) (h.tips g hs) (h.inside g hs)

theorem window {s : ℝ≥0} (hs : s ≤ o.time r) :
    IsWindow r.W s (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) :=
  window_of_inside g h.cont h.zero s.coe_nonneg (h.inside g hs)

end Rg

end IGBlueprint.Lib.N25_6Fin.Tube
