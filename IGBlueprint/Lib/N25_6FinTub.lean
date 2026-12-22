import IGBlueprint.Lib.N24_1FinTime
import IGBlueprint.Lib.N24_1FinCut
import IGBlueprint.Lib.N24_1FinPole

/-!
# Node 25.6: an opening with a general stopping set

`Tub` is an opening together with a closed stopping set `E`, a compact region `K` which contains the
path up to the stop, and a cut profile of the pole. The half disk of node 24.1 is replaced by an
arbitrary buffered cap. This file has the canonical window of such an opening: along a window whose
tips stay in `K`, the hull stays in `K` (`hull_sub`), the pole keeps its clearance and the window is
deterministically short (`clear_at`).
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

/-- An opening with a stopping set. -/
structure Tub extends Opening where
  /-- the stopping set -/
  E : Set ℂ
  /-- the closed region of the path up to the stop -/
  K : Set ℂ
  /-- an open set which carries the region off the stopping set -/
  U : Set ℂ
  /-- a neighbourhood of the region on which the cut profile is the profile of the pole -/
  N : Set ℂ
  /-- the lower bound for the height of the image of the pole -/
  am : ℝ
  /-- the bound for the abscissa of the image of the pole -/
  M : ℝ
  /-- the cut profile -/
  F : ℝ → ℝ → InteractingSLE.Restart.FlowStopIdentCMI.CMCut

instance : Coe Tub Opening := ⟨Tub.toOpening⟩

/-- The geometric part of the validity. -/
structure Ge (o : Tub) : Prop extends Geo o.toOpening where
  E_closed : IsClosed o.E
  zero_E : (0 : ℂ) ∉ o.E
  E_K : o.E ⊆ o.K
  K_compact : IsCompact o.K
  zero_K : (0 : ℂ) ∈ o.K
  K_im : ∀ w ∈ o.K, 0 ≤ w.im
  U_open : IsOpen o.U
  K_U : o.K \ o.E ⊆ o.U
  U_K : ∀ w ∈ o.U, 0 ≤ w.im → w ∈ o.K
  conn : IsPreconnected {w : ℂ | 0 < w.im ∧ w ∉ o.K}
  z_K : o.z ∉ o.K
  z_N : o.z ∉ o.N
  am_pos : 0 < o.am
  pole : ∀ (V : ℝ → ℝ) (s : ℝ), Continuous V → V 0 = 0 → 0 ≤ s → fwdHull V s ⊆ o.K →
    o.am ≤ (fwdMap V s o.z).im ∧ |(fwdMap V s o.z).re| ≤ o.M
  N_open : IsOpen o.N
  K_N : o.K ⊆ o.N
  F_eq : ∀ α b : ℝ, ∀ w ∈ o.N, 0 < w.im →
    ∃ k : ℤ, (o.F α b).f w = poleFun α b o.z w + 2 * Real.pi * α * k
  dens_N : ∀ α b : ℝ, ∀ w ∈ o.N, QuantumZipper.K3.greenDensity (o.F α b).f w = 0

variable {o : Tub} {W : Angle} {T : ℝ≥0} {θ A C u : ℝ → ℝ}

theorem Ge.zero_N (g : Ge o) : (0 : ℂ) ∈ o.N := g.K_N g.zero_K

/-- **The hull stays in the region.** -/
theorem hull_sub (g : Ge o) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (hθ0 : cis (θ 0) = o.poleImage)
    (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ o.inv (radialTip W s) ∈ o.K) :
    fwdHull (chordDriver A C θ W u T) (u T) ⊆ o.K := by
  have hz0 : 0 < o.z.im := g.z_pos
  intro ζ hζ
  by_contra hout
  have hζH : 0 < ζ.im := hζ.1
  set S := {w : ℂ | 0 < w.im ∧ w ∉ o.K} with hS
  have hpre : IsPreconnected (o.f '' S) :=
    g.conn.image _ ((continuousOn_f hz0).mono fun w hw => hw.1.le)
  have hsub : o.f '' S ⊆ D \ radialTip W '' Icc 0 T := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨f_mem_D hz0 hw.1, ?_⟩
    rintro ⟨s, hs, hse⟩
    have := (htip s hs.2).2
    rw [hse, inv_f hz0 hw.1.le] at this
    exact hw.2 this
  have h0 : (0 : ℂ) ∈ o.f '' S := ⟨o.z, ⟨hz0, g.z_K⟩, f_center⟩
  have hmem : o.f ζ ∈ radialDomain W T := by
    rw [hgen.2.2.2.2.2]
    exact hpre.subset_connectedComponentIn h0 hsub ⟨ζ, ⟨hζH, hout⟩, rfl⟩
  have := (chart_mem hw le_rfl hmem).2
  rw [hA0, hC0, hθ0, ← inv_eq o.toOpening (f_ne_pole hz0 hζH.le), inv_f hz0 hζH.le] at this
  exact this hζ

/-- The deterministic bound for the cotangent of the half angle of the pole. -/
def cotBd (o : Tub) : ℝ := o.M / o.am

/-- The deterministic bound for the radial exit time. -/
def exitBd (o : Tub) : ℝ := 2 * Real.log (o.z.im / o.am)

theorem Ge.M_nonneg (g : Ge o) : |o.z.re| ≤ o.M ∧ o.am ≤ o.z.im := by
  have hh : fwdHull (fun _ : ℝ => (0 : ℝ)) 0 = ∅ :=
    QuantumZipper.RS.fwdHull_zero_eq_empty continuous_const
  have h := g.pole (fun _ => 0) 0 continuous_const rfl le_rfl (by rw [hh]; exact empty_subset _)
  have hz : o.z ∈ QuantumZipper.H \ fwdHull (fun _ : ℝ => (0 : ℝ)) 0 := by
    rw [hh]; exact ⟨g.z_pos, notMem_empty _⟩
  have h1 := N24_1Fin.unc_zero (W := fun _ : ℝ => (0 : ℝ)) continuous_const le_rfl hz
  have h2 : fwdMap (fun _ : ℝ => (0 : ℝ)) 0 o.z = o.z := by simpa [unc] using h1
  rw [h2] at h
  exact ⟨h.2, h.1⟩

/-- **The pole keeps away from the driver, and the scale is bounded below.** -/
theorem pole_bound (g : Ge o) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (hθ0 : cis (θ 0) = o.poleImage)
    (hc0 : chordDriver A C θ W u T 0 = 0)
    (hK : fwdHull (chordDriver A C θ W u T) (u T) ⊆ o.K) :
    |zc θ W T| ≤ cotBd o ∧ o.am ≤ A T := by
  have hz0 : 0 < o.z.im := g.z_pos
  have hut : 0 ≤ u T := (hw.u_mem (right_mem_Icc.2 hw.nonneg)).1
  have hp := g.pole _ _ hw.continuous_chordDriver hc0 hut hK
  have hz0' : mob (A 0) (C 0) (cis (θ 0)) 0 = o.z := by
    rw [RadialChordal.mob_zero _ _ (cis_ne_zero _), hA0, hC0]
    exact (z_eq o.toOpening).symm
  have hpole := fwdMap_pole hw (t := T) le_rfl (s := (T : ℝ)) ⟨T.coe_nonneg, le_rfl⟩
  rw [hz0'] at hpole
  have e : fwdMap (chordDriver A C θ W u T) (u T) o.z = (A T : ℂ) * (Complex.I - (zc θ W T : ℂ)) := by
    have := hpole
    linear_combination this
  rw [e] at hp
  have e1 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ))).im = A T := by simp
  have e2 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ))).re = -(A T * zc θ W T) := by simp
  rw [e1, e2, abs_neg, abs_mul] at hp
  have ha := g.am_pos
  have hAT : 0 < A T := ha.trans_le hp.1
  refine ⟨?_, hp.1⟩
  rw [cotBd, le_div_iff₀ ha]
  rw [abs_of_pos hAT] at hp
  calc |zc θ W T| * o.am ≤ |zc θ W T| * A T := mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact hp.2

/-- **The window is deterministically short.** -/
theorem time_bound (g : Ge o) (hw : IsWindow W T θ A C u) (hA0 : A 0 = o.z.im)
    (hA : o.am ≤ A T) : (T : ℝ) ≤ exitBd o := by
  have hT := hw.nonneg
  have h7 := g.am_pos
  have hz := g.z_pos
  have hanti : AntitoneOn (fun s => Real.log (A s) + s / 2) (Icc 0 (T : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (T : ℝ))
      (f' := fun s => -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s + 1 / 2) ?_ ?_ ?_
    · intro s hs
      exact (((hw.A_deriv s hs).continuousWithinAt).log (hw.A_pos s hs).ne').add
        (continuousWithinAt_id.div_const 2)
    · intro s hs
      rw [interior_Icc] at hs ⊢
      have hs' : s ∈ Icc 0 (T : ℝ) := Ioo_subset_Icc_self hs
      exact (((hw.A_deriv s hs').mono Ioo_subset_Icc_self).log (hw.A_pos s hs').ne').add
        ((hasDerivWithinAt_id s _).div_const 2)
    · intro s hs
      rw [interior_Icc] at hs
      have hp := hw.A_pos s (Ioo_subset_Icc_self hs)
      have : -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s = -((zc θ W s ^ 2 + 1) / 2) := by
        field_simp
      show -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s + 1 / 2 ≤ 0
      rw [this]
      nlinarith [sq_nonneg (zc θ W s)]
  have h := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [zero_div, add_zero, hA0] at h
  have h1 := Real.log_le_log h7 hA
  rw [exitBd, Real.log_div hz.ne' h7.ne']
  linarith

/-! ### The clamp level -/

/-- The deterministic clamp level of the opening. -/
def eps (o : Tub) : ℝ := (Real.pi - 2 * Real.arctan (cotBd o)) / 2

theorem eps_pos (o : Tub) : 0 < eps o := by
  have := Real.arctan_lt_pi_div_two (cotBd o)
  unfold eps; linarith

theorem cotBd_nonneg (g : Ge o) : 0 ≤ cotBd o :=
  div_nonneg ((abs_nonneg _).trans g.M_nonneg.1) g.am_pos.le

theorem eps_lt (g : Ge o) : 2 * eps o ≤ Real.pi := by
  have := Real.arctan_nonneg.2 (cotBd_nonneg g)
  unfold eps; linarith

theorem eps_lt_pi (g : Ge o) : eps o < Real.pi := by
  have := eps_lt g; have := eps_pos o; linarith

/-- A bound for the cotangent of the half angle keeps the angle inside. -/
theorem mem_of_cot {y : ℝ} (hy : y ∈ Ioo 0 (2 * Real.pi))
    (h : |Real.cot (y / 2)| ≤ cotBd o) : y ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) := by
  rw [cot_eq_tan] at h
  have h1 : Real.arctan (Real.tan (Real.pi / 2 - y / 2)) = Real.pi / 2 - y / 2 :=
    Real.arctan_tan (by linarith [hy.2]) (by linarith [hy.1])
  have h2 := Real.arctan_mono (abs_le.1 h).1
  have h3 := Real.arctan_mono (abs_le.1 h).2
  rw [Real.arctan_neg] at h2
  rw [h1] at h2 h3
  unfold eps
  constructor <;> linarith

theorem pivot_mem (g : Ge o) : o.pivot ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) := by
  have hz0 : 0 < o.z.im := g.z_pos
  refine mem_of_cot (pivot_spec o.toOpening hz0).1 ?_
  have h := re_eq o.toOpening hz0
  have ha := g.am_pos
  have e : |o.z.re| = o.z.im * |Real.cot (o.pivot / 2)| := by
    rw [h, abs_neg, abs_mul, abs_of_pos hz0]
  rw [cotBd, le_div_iff₀ ha]
  obtain ⟨h1, h2⟩ := g.M_nonneg
  have h3 : 0 ≤ |Real.cot (o.pivot / 2)| := abs_nonneg _
  rw [e] at h1
  nlinarith

/-! ### The canonical window -/

/-- The canonical pole angle, scale, translation and clock of the opening. -/
def Θo (o : Tub) (W : Angle) : ℝ → ℝ := θp (th0 o.toOpening) (eps o) o.pivot (wp W)
def Ao (o : Tub) (W : Angle) : ℝ → ℝ := Ap o.z.im (eps o) o.pivot (wp W)
def Co (o : Tub) (W : Angle) : ℝ → ℝ := Cp o.z.im (eps o) o.pivot (wp W)
def Uo (o : Tub) (W : Angle) : ℝ → ℝ := up o.z.im (eps o) o.pivot (wp W)

section Canon

variable (g : Ge o) (hW : Continuous W) (hW0 : W 0 = o.a.w)
include g hW hW0

theorem window_of_inside {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    IsWindow W T (Θo o W) (Ao o W) (Co o W) (Uo o W) :=
  isWindow_of_inside (k := 0) hW (continuous_wp hW) (fun _ _ => rfl)
    (by rw [wp_zero, hW0, th0]; simp) (eps_pos o) (eps_lt_pi g) g.z_pos hT hin

theorem Θo_zero : Θo o W 0 = th0 o.toOpening := θp_zero (continuous_wp hW) (eps_pos o) (eps_lt_pi g)

theorem Θo_sub (r : ℝ) : Θo o W r - W r.toNNReal = Yp (eps o) o.pivot (wp W) r := by
  have := θp_sub (w := wp W) (ε := eps o) (y0 := o.pivot) (th0 o.toOpening) r
  have e : wp W r = W r.toNNReal := rfl
  have e2 : th0 o.toOpening = o.a.w + o.pivot := rfl
  rw [wp_zero, hW0, e] at this
  unfold Θo
  linarith

theorem Zp_zero : Zp (eps o) o.pivot (wp W) 0 = Real.cot (o.pivot / 2) := by
  have h := pivot_mem g
  have he := eps_pos o
  rw [Zp, Yp_zero (continuous_wp hW) he (eps_lt_pi g),
    gDrift_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring

theorem Ao_zero : Ao o W 0 = o.z.im := Ap_zero

theorem Co_zero : Co o W 0 = o.z.re := by
  rw [Co, Cp_zero, Zp_zero g hW hW0, re_eq o.toOpening g.z_pos]

theorem cis_Θo_zero : cis (Θo o W 0) = o.poleImage := by
  rw [Θo_zero g hW hW0]; exact (pivot_spec o.toOpening g.z_pos).2

theorem driver_zero {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T 0 = 0 := by
  rw [(window_of_inside g hW hW0 hT hin).chordDriver_zero, wch, Ao_zero g hW hW0,
    Co_zero g hW hW0, zc, Θo_sub g hW hW0, Yp_zero (continuous_wp hW) (eps_pos o)
    (eps_lt_pi g), re_eq o.toOpening g.z_pos]
  ring

/-- One window: at its end the pole has twice the clearance. -/
theorem clear_at {T : ℝ≥0} (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ o.inv (radialTip W s) ∈ o.K)
    (hin : Inside (eps o) o.pivot (wp W) T) :
    Yp (eps o) o.pivot (wp W) T ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (T : ℝ) ≤ exitBd o ∧ o.am ≤ Ao o W T ∧
      fwdHull (chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T) (Uo o W T) ⊆ o.K := by
  have hw := window_of_inside g hW hW0 T.coe_nonneg hin
  have hK := hull_sub g hw (Ao_zero g hW hW0) (Co_zero g hW hW0)
    (cis_Θo_zero g hW hW0) hgen htip
  obtain ⟨h1, h2⟩ := pole_bound g hw (Ao_zero g hW hW0) (Co_zero g hW hW0)
    (cis_Θo_zero g hW hW0) (driver_zero g hW hW0 T.coe_nonneg hin) hK
  refine ⟨?_, time_bound g hw (Ao_zero g hW hW0) h2, h2, hK⟩
  rw [zc, Θo_sub g hW hW0] at h1
  have hT := hin T ⟨T.coe_nonneg, le_rfl⟩
  have he := eps_pos o
  exact mem_of_cot ⟨by linarith [hT.1], by linarith [hT.2]⟩ h1

/-- **The clearance of the pole as long as the tips stay in the region.** -/
theorem inside_of_tips {T : ℝ≥0} (hgen : ∀ s ≤ T, diskGenerated W s)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ o.inv (radialTip W s) ∈ o.K) :
    Inside (eps o) o.pivot (wp W) T := by
  have he := eps_pos o
  set Y := Yp (eps o) o.pivot (wp W) with hY
  have hYc : ContinuousOn Y (Icc 0 (T : ℝ)) :=
    continuousOn_Yp (continuous_wp hW) he (eps_lt_pi g) T.coe_nonneg
  set h : ℝ → ℝ := fun t => min (Y t) (2 * Real.pi - Y t) with hh
  have hhc : ContinuousOn h (Icc 0 (T : ℝ)) := hYc.inf (continuousOn_const.sub hYc)
  have key : ∀ t ∈ Icc 0 (T : ℝ), eps o < h t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hr2⟩ := hcon
    set B := {t ∈ Icc 0 (T : ℝ) | h t ≤ eps o} with hB
    have hBc : IsClosed B := by
      have := hhc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := eps o))
      exact this
    have hBn : B.Nonempty := ⟨r, hr, hr2⟩
    have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have ht := hBc.csInf_mem hBn hBb
    set t₁ := sInf B with ht₁
    have hin : Inside (eps o) o.pivot (wp W) t₁ := by
      have hlt : ∀ s ∈ Ico 0 t₁, Y s ∈ Icc (eps o) (2 * Real.pi - eps o) := fun s hs => by
        have hsB : s ∉ B := notMem_of_lt_csInf hs.2 hBb
        have : ¬ h s ≤ eps o := fun hc => hsB ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hc⟩
        have := (lt_min_iff.1 (not_le.1 this))
        exact ⟨this.1.le, by linarith [this.2]⟩
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt' | heq
      · exact hlt s ⟨hs.1, hlt'⟩
      · have hs1 := hs.1
        rw [heq] at hs1 ⊢
        rcases eq_or_lt_of_le hs1 with h0 | h0
        · rw [← h0, Yp_zero (continuous_wp hW) he (eps_lt_pi g)]
          have := pivot_mem g
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · have hcl : t₁ ∈ closure (Ico 0 t₁) := by
            rw [closure_Ico h0.ne]; exact ⟨hs1, le_rfl⟩
          exact isClosed_Icc.closure_subset
            (((hYc.mono (Icc_subset_Icc_right ht.1.2)) t₁ ⟨hs1, le_rfl⟩ |>.mono
              Ico_subset_Icc_self).mem_closure hcl hlt)
    have hc : ((t₁.toNNReal : ℝ≥0) : ℝ) = t₁ := Real.coe_toNNReal _ ht.1.1
    have hle : t₁.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.1.2
    have h2 := (clear_at g hW hW0 (hgen _ hle) (fun s hs => htip s (hs.trans hle))
      (by rw [hc]; exact hin)).1
    rw [hc] at h2
    have h3 : 2 * eps o ≤ h t₁ := le_min h2.1 (by linarith [h2.2])
    linarith [ht.2]
  intro t ht
  have := lt_min_iff.1 (key t ht)
  exact ⟨this.1.le, by linarith [this.2]⟩

end Canon

end IGBlueprint.Lib.N25_6Fin.Tube
