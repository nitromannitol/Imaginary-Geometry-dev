import IGBlueprint.Lib.N72_2FinFoE
import IGBlueprint.Lib.N24_1FinPole

/-!
# Node 72.2, FollowStep: the chordal trace of a wide opening

The trace of the opening in the capacity clock, the fillings, and the hypotheses of the potential identity (`Reg.brHyp`). The proofs follow
`N24_1FinFill` and `N24_1FinPole`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open QuantumZipper (H)

/-- The radial time at a chordal time, up to the exit. -/
def So (o : Wop) (r : Radial) (v : ℝ) : ℝ := invClock (Uo o r.W) (o.time r) v

/-- The chordal trace of the opening. -/
def ηo (o : Wop) (r : Radial) (v : ℝ) : ℂ := o.inv (radialTip r.W (So o r v).toNNReal)

/-- The capacity of the exit. -/
def eo (o : Wop) (r : Radial) : ℝ := Uo o r.W (o.time r)

namespace Reg

variable {o : Wop} {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem win : IsWindow r.W (o.time r) (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) :=
  h.window g le_rfl

theorem eo_pos : 0 < eo o r := by
  have hw := h.win g
  have hE := (h.exit_spec g).1
  have := hw.strictMonoOn_u (left_mem_Icc.2 hw.nonneg) (right_mem_Icc.2 hw.nonneg)
    (NNReal.coe_pos.2 hE)
  rwa [hw.u_zero] at this

theorem So_mem {v : ℝ} (hv : v ∈ Icc 0 (eo o r)) : So o r v ∈ Icc 0 (o.time r : ℝ) := by
  have hw := h.win g
  exact (invClock_spec hw.nonneg hw.continuousOn_u hw.u_zero hv).1

theorem u_So {v : ℝ} (hv : v ∈ Icc 0 (eo o r)) : Uo o r.W (So o r v) = v := by
  have hw := h.win g
  exact (invClock_spec hw.nonneg hw.continuousOn_u hw.u_zero hv).2

theorem So_u {s : ℝ} (hs : s ∈ Icc 0 (o.time r : ℝ)) : So o r (Uo o r.W s) = s := by
  have hw := h.win g
  exact invClock_clock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero hs

theorem u_mem {s : ℝ} (hs : s ∈ Icc 0 (o.time r : ℝ)) : Uo o r.W s ∈ Icc 0 (eo o r) := by
  have hw := h.win g
  exact clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero hs

theorem continuous_So : Continuous (So o r) := by
  have hw := h.win g
  exact continuous_invClock hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero

theorem ηo_u {s : ℝ≥0} (hs : s ≤ o.time r) : ηo o r (Uo o r.W s) = o.inv (radialTip r.W s) := by
  rw [ηo, h.So_u g ⟨s.coe_nonneg, hs⟩, Real.toNNReal_coe]

theorem ηo_cont : ContinuousOn (ηo o r) (Icc 0 (eo o r)) := by
  intro v hv
  have hS := h.So_mem g hv
  have hne := (h.exit_spec g).2.2.2 (So o r v).toNNReal
    (Real.toNNReal_le_iff_le_coe.2 hS.2)
  have h1 : ContinuousAt (fun s => o.inv (radialTip r.W s)) (So o r v).toNNReal := by
    unfold Opening.inv
    exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
      (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)
  exact (ContinuousAt.comp (f := fun v => (So o r v).toNNReal) h1
    (continuous_real_toNNReal.comp (h.continuous_So g)).continuousAt).continuousWithinAt

theorem ηo_zero : ηo o r 0 = 0 := by
  have hw := h.win g
  have h1 := h.ηo_u g (s := 0) zero_le
  rw [NNReal.coe_zero, hw.u_zero, h.tip_zero, ← f_zero g.z_pos, inv_f g.z_pos (by simp)] at h1
  exact h1

theorem ηo_mem {v : ℝ} (hv : v ∈ Icc 0 (eo o r)) :
    ηo o r v ∈ o.K ∧ (v < eo o r → ηo o r v ∈ o.V) := by
  have hS := h.So_mem g hv
  obtain ⟨-, h1, h2, -⟩ := h.exit_spec g
  have hle : (So o r v).toNNReal ≤ o.time r := Real.toNNReal_le_iff_le_coe.2 hS.2
  refine ⟨(h.tips g le_rfl _ hle).2, fun hlt => ?_⟩
  refine h1 _ (lt_of_le_of_ne hle fun he => ?_)
  have : So o r v = o.time r := by rw [← he, Real.coe_toNNReal _ hS.1]
  have h3 := h.u_So g hv
  rw [this] at h3
  exact hlt.ne' h3

theorem ηo_exit : ηo o r (eo o r) ∉ o.V := by
  have := h.ηo_u g (s := o.time r) le_rfl
  rw [show eo o r = Uo o r.W (o.time r) from rfl, this]
  exact (h.exit_spec g).2.2.1

theorem ηo_image {t : ℝ≥0} (ht : t ≤ o.time r) :
    ηo o r '' Icc 0 (Uo o r.W t) = (fun s => o.inv (radialTip r.W s)) '' Icc 0 t := by
  have hw := h.win g
  have htm : (t : ℝ) ∈ Icc 0 (o.time r : ℝ) := ⟨t.coe_nonneg, ht⟩
  rw [← RadialChordal.u_image hw htm, image_image]
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, ?_⟩
    have := h.ηo_u g (s := s.toNNReal) ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)
    rw [Real.coe_toNNReal _ hs.1] at this
    exact this.symm
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs.2⟩, h.ηo_u g (hs.2.trans ht)⟩

/-- **The hulls of the chordal driver are filled by the trace.** -/
theorem fill_eq {t : ℝ≥0} (ht : t ≤ o.time r) :
    fwdHull (Do o r) (Uo o r.W t) = fillH (ηo o r '' Icc 0 (Uo o r.W t)) := by
  have hw := h.win g
  have hz := g.z_pos
  have hA0 := Ao_zero g h.cont h.zero
  have hC0 := Co_zero g h.cont h.zero
  have hθ0 := cis_Θo_zero g h.cont h.zero
  have hut := h.u_mem g (s := t) ⟨t.coe_nonneg, ht⟩
  set Γ := ηo o r '' Icc 0 (Uo o r.W t) with hΓ
  have hΓc : IsCompact Γ := isCompact_Icc.image_of_continuousOn
    ((h.ηo_cont g).mono (Icc_subset_Icc_right hut.2))
  have hΓR : Γ ⊆ o.K := by
    rintro _ ⟨v, hv, rfl⟩
    exact (h.ηo_mem g ⟨hv.1, hv.2.trans hut.2⟩).1
  -- the chart of the domain
  have hdom : ∀ w : ℂ, 0 < w.im → (o.f w ∈ radialDomain r.W t ↔ w ∉ fwdHull (Do o r) (Uo o r.W t)) := by
    intro w hwi
    have h1 := hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz hwi)
    rw [hA0, hC0, hθ0, ← inv_eq o (f_ne_pole hz hwi.le), inv_f hz hwi.le] at h1
    exact h1
  have hU : radialDomain r.W t = connectedComponentIn (D \ radialTip r.W '' Icc 0 t) 0 :=
    (h.gen t).2.2.2.2.2
  -- points off the trace are points off the tips
  have hoff : ∀ w : ℂ, 0 < w.im → w ∉ Γ → o.f w ∈ D \ radialTip r.W '' Icc 0 t := by
    intro w hwi hwΓ
    refine ⟨f_mem_D hz hwi, ?_⟩
    rintro ⟨s, hs, hse⟩
    refine hwΓ ?_
    rw [hΓ, h.ηo_image g ht]
    exact ⟨s, hs, by show o.inv (radialTip r.W s) = w; rw [hse, inv_f hz hwi.le]⟩
  have key : QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) = QuantumZipper.H \ fillH Γ := by
    apply Subset.antisymm
    · -- the domain is connected, unbounded and off the trace
      have hpre : IsPreconnected (QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t)) :=
        (isHPHull_fwdHull (Do_cont h g) hut.1).isConnected.isPreconnected
      refine HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hΓc.isClosed hpre ?unb ?sub
      case sub =>
        intro w hw'
        refine ⟨hw'.1, fun hwΓ => ?_⟩
        have h1 := (hdom w hw'.1).2 hw'.2
        rw [hU] at h1
        refine (connectedComponentIn_subset _ _ h1).2 ?_
        rw [hΓ, h.ηo_image g ht] at hwΓ
        obtain ⟨s, hs, hse⟩ := hwΓ
        refine ⟨s, hs, ?_⟩
        have hne := (h.exit_spec g).2.2.2 s (hs.2.trans ht)
        rw [← hse]; exact (f_inv hz hne).symm
      case unb =>
        intro hbd
        have hK := (isHPHull_fwdHull (Do_cont h g) hut.1)
        obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
        obtain ⟨M', hM'⟩ := hK.2.1.subset_closedBall 0
        set L : ℝ := max (max M M') 0 + 1 with hL
        have hLi : ((L : ℂ) * Complex.I) ∈ QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) := by
          refine ⟨?_, fun hc => ?_⟩
          · show 0 < ((L : ℂ) * Complex.I).im
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
              Complex.I_re, mul_zero, add_zero]
            have := le_max_right (max M M') 0
            linarith
          · have h1 := hM' hc
            rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs] at h1
            have h2 := le_abs_self L
            have h3 := le_max_left (max M M') 0
            have h4 := le_max_right M M'
            linarith
        have h1 := hM hLi
        rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 := le_abs_self L
        have h3 := le_max_left (max M M') 0
        have h4 := le_max_left M M'
        linarith
    · intro w hw'
      refine ⟨hw'.1, (hdom w hw'.1).1 ?_⟩
      rw [hU]
      have hpre : IsPreconnected (o.f '' (QuantumZipper.H \ fillH Γ)) :=
        (HalfPlaneSep.isPreconnected_H_diff_fillH hΓc.isClosed hΓc.isBounded).image _
          ((continuousOn_f hz).mono fun w hw => le_of_lt (show 0 < w.im from hw.1))
      have hzmem : o.z ∈ QuantumZipper.H \ fillH Γ := ⟨hz, fun hc => g.z_L (fillH_mono hΓR hc)⟩
      refine hpre.subset_connectedComponentIn ⟨o.z, hzmem, f_center⟩ ?_ ⟨w, hw', rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hoff x hx.1 fun hxΓ => hx.2 ⟨hx.1, Or.inl (subset_closure hxΓ)⟩
  have h1 : fwdHull (Do o r) (Uo o r.W t) ⊆ QuantumZipper.H := fun w hw => hw.1
  have h2 : fillH Γ ⊆ QuantumZipper.H := fillH_subset_H _
  rw [← sdiff_sdiff_cancel_left h1, key, sdiff_sdiff_cancel_left h2]

end Reg

namespace Reg

variable {o : Wop} {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem hull_L : fwdHull (Do o r) (eo o r) ⊆ o.L := (h.clear g le_rfl).2.2.2

theorem hull_mono {u v : ℝ} (huv : u ≤ v) : fwdHull (Do o r) u ⊆ fwdHull (Do o r) v := by
  intro z hz
  by_contra hc
  exact (Ito.mem_diff_fwdHull_of_le ⟨hz.1, hc⟩ huv).2 hz

theorem hull_L' {u : ℝ} (hu : u ≤ eo o r) : fwdHull (Do o r) u ⊆ o.L := (h.hull_mono g hu).trans (h.hull_L g)

theorem pole_mem {u : ℝ} (hu : u ≤ eo o r) : o.z ∈ H \ fwdHull (Do o r) u :=
  ⟨g.z_pos, fun hc => g.z_L (h.hull_L' g hu hc)⟩

theorem mapOut {u : ℝ} (hu : 0 ≤ u) : IsMapOut (fwdHull (Do o r) u) (unc (Do o r) u) :=
  isMapOut_fwdMap (Do_cont h g) (Do_zero h g) hu

theorem isHull {u : ℝ} (hu : 0 ≤ u) : IsHPHull (fwdHull (Do o r) u) :=
  isHPHull_fwdHull (Do_cont h g) hu

/-- The hypotheses of the potential identity hold up to the exit. -/
theorem brHyp (α b : ℝ) : BrHyp (Do o r) (eo o r) (ηo o r) o.z α b (o.cut α b) o.N o.ℓ where
  cont := Do_cont h g
  zero := Do_zero h g
  t_pos := h.eo_pos g
  trace_cont := h.ηo_cont g
  fill := fun s hs => by
    have hS := h.So_mem g ⟨hs.1.le, hs.2⟩
    have := h.fill_eq g (t := (So o r s).toNNReal) (Real.toNNReal_le_iff_le_coe.2 hS.2)
    rwa [Real.coe_toNNReal _ hS.1, h.u_So g ⟨hs.1.le, hs.2⟩] at this
  pole := h.pole_mem g le_rfl
  open_N := g.open_N
  zero_N := g.zero_N
  hull_N := (closure_mono (h.hull_L g)).trans g.L_N
  f_eq := g.f_eq α b
  dens_N := g.dens_N α b
  br_cont := g.br_cont
  br_exp := g.br_exp
  br_real := g.br_real

end Reg

end IGBlueprint.Lib.N72_2Fin.Fo
