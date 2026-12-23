import IGBlueprint.Lib.N72_2FinFoB
import IGBlueprint.Lib.N24_1FinIn
import IGBlueprint.Lib.N24_1FinPole
import InteractingSLE.Spec.ZhanGT4.D9Clear

/-!
# Node 72.2, FollowStep: wide openings

A wide opening is an opening of 24.1 with a window `V` in place of the half disk. `K` is a compact set which contains each path from `0` up to
its exit from `V`; the pole `z` lies in the unbounded domain of `K`; `N` is an open set about the filling of `K`, with a branch `ℓ` of the
logarithm of `1 - w/z` and a cutoff of the profile of the pole. The angle and the height of the pole are bounded below up to the exit by
numbers which depend only on `K` (`pole_bound`). The proofs follow `N24_1FinExit`, `N24_1FinIn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE (IsHPHull IsMapOut fillH)
open InteractingSLE.Restart.FlowStopIdentCMI (CMCut)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath
open IGBlueprint.Lib.N24_1Fin

/-- A wide opening. The number `R` bounds the filling of `K` and the pole. -/
structure Wop extends Opening where
  V : Set ℂ
  K : Set ℂ
  N : Set ℂ
  ℓ : ℂ → ℂ
  cut : ℝ → ℝ → CMCut

instance : Coe Wop Opening := ⟨Wop.toOpening⟩

/-- The filled window. -/
def Wop.L (o : Wop) : Set ℂ := fillH o.K

/-- What is asked of a wide opening. -/
structure Geo (o : Wop) : Prop where
  ordered : o.a.ordered
  marks : ∀ i, cis (o.a.v i) ≠ o.poleImage
  z_pos : 0 < o.z.im
  R_pos : 0 < o.R
  z_R : ‖o.z‖ < 4 * o.R
  L_R : o.L ⊆ closedBall 0 o.R
  V_R : o.V ⊆ closedBall 0 o.R
  V_open : IsOpen o.V
  V_zero : (0 : ℂ) ∈ o.V
  V_ne : (o.V)ᶜ.Nonempty
  K_compact : IsCompact o.K
  L_hull : IsHPHull o.L
  z_L : o.z ∉ o.L
  tip_K : ∀ (p : ℝ≥0 → ℂ) (T : ℝ≥0), ContinuousOn p (Icc 0 T) → p 0 = 0 → (∀ s < T, p s ∈ o.V) → ∀ s ≤ T, p s ∈ o.K
  L_N : closure o.L ⊆ o.N
  open_N : IsOpen o.N
  zero_N : (0 : ℂ) ∈ o.N
  f_eq : ∀ α b : ℝ, ∀ w ∈ o.N, w ∈ QuantumZipper.H → (o.cut α b).f w = brFun α b o.ℓ o.z w
  dens_N : ∀ α b : ℝ, ∀ w ∈ o.N, QuantumZipper.K3.greenDensity (o.cut α b).f w = 0
  br_cont : ContinuousOn o.ℓ o.N
  br_exp : ∀ w ∈ o.N, Complex.exp (o.ℓ w) = 1 - w / o.z
  br_real : ∀ x : ℝ, (x : ℂ) ∈ o.N → (o.ℓ x).im = (poleLog o.z x).im

theorem Geo.gap_ne {o : Wop} (g : Geo o) : ∀ i, o.a.gap i ≠ o.pivot := gap_ne_pivot g.z_pos g.marks

theorem Geo.z_mem {o : Wop} (g : Geo o) : o.z ∈ QuantumZipper.H \ o.L := ⟨g.z_pos, g.z_L⟩

/-- The height of the pole when the whole window is mapped out. -/
def dl (o : Wop) : ℝ := (InteractingSLE.ConformalImage.mapOut o.L o.z).im

theorem dl_pos {o : Wop} (g : Geo o) : 0 < dl o :=
  (InteractingSLE.ConformalImage.isMapOut_mapOut g.L_hull).1.2.mapsTo g.z_mem

theorem dl_le {o : Wop} (g : Geo o) {A : Set ℂ} {φ : ℂ → ℂ} (hA : IsHPHull A) (hφ : IsMapOut A φ) (hAL : A ⊆ o.L) :
    dl o ≤ (φ o.z).im :=
  InteractingSLE.ZhanGT4.im_le_im_of_subset hA g.L_hull hAL hφ
    (InteractingSLE.ConformalImage.isMapOut_mapOut g.L_hull) g.z_mem

theorem dl_le_z {o : Wop} (g : Geo o) : dl o ≤ o.z.im :=
  (InteractingSLE.ConformalImage.isMapOut_mapOut g.L_hull).im_le g.L_hull g.z_mem

section Window

variable {o : Wop} {W : Angle} {T : ℝ≥0} {θ A C u : ℝ → ℝ}

/-- **The hull stays in the filled window.** -/
theorem hull_sub (g : Geo o) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (hθ0 : cis (θ 0) = o.poleImage)
    (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ o.inv (radialTip W s) ∈ o.K) :
    fwdHull (chordDriver A C θ W u T) (u T) ⊆ o.L := by
  have hz0 := g.z_pos
  intro ζ hζ
  by_contra hout
  have hζH : 0 < ζ.im := hζ.1
  set S := QuantumZipper.H \ o.L with hS
  have hSim : ∀ w ∈ S, 0 < w.im := fun w hw => hw.1
  have hpre : IsPreconnected (o.f '' S) :=
    g.L_hull.isConnected.isPreconnected.image _ ((continuousOn_f hz0).mono fun w hw => (hSim w hw).le)
  have hsub : o.f '' S ⊆ D \ radialTip W '' Icc 0 T := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨f_mem_D hz0 (hSim w hw), ?_⟩
    rintro ⟨s, hs, hse⟩
    have := (htip s hs.2).2
    rw [hse, inv_f hz0 (hSim w hw).le] at this
    exact hw.2 ⟨hw.1, Or.inl (subset_closure this)⟩
  have h0 : (0 : ℂ) ∈ o.f '' S := ⟨o.z, g.z_mem, f_center⟩
  have hmem : o.f ζ ∈ radialDomain W T := by
    rw [hgen.2.2.2.2.2]
    exact hpre.subset_connectedComponentIn h0 hsub ⟨ζ, ⟨hζH, hout⟩, rfl⟩
  have := (chart_mem hw le_rfl hmem).2
  rw [hA0, hC0, hθ0, ← inv_eq o (f_ne_pole hz0 hζH.le), inv_f hz0 hζH.le] at this
  exact this hζ

/-- The deterministic bound for the cotangent of the half angle of the pole. -/
def cotBd (o : Wop) : ℝ := 10 * o.R / dl o

/-- The deterministic bound for the radial exit time. -/
def exitBd (o : Wop) : ℝ := 2 * Real.log (o.z.im / dl o)

/-- **The pole keeps away from the driver, and the scale is bounded below.** -/
theorem pole_bound (g : Geo o) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (_hθ0 : cis (θ 0) = o.poleImage)
    (hc0 : chordDriver A C θ W u T 0 = 0)
    (hK : fwdHull (chordDriver A C θ W u T) (u T) ⊆ o.L) :
    |zc θ W T| ≤ cotBd o ∧ dl o ≤ A T := by
  have hz0 := g.z_pos
  have hR := g.R_pos
  set U := chordDriver A C θ W u T with hU
  have hUc : Continuous U := hw.continuous_chordDriver
  have hut : 0 ≤ u T := (hw.u_mem (right_mem_Icc.2 hw.nonneg)).1
  have hKR := hK.trans g.L_R
  have hW5 : |U (u T)| ≤ 5 * o.R := by
    have hrd : ((⟨⟨fun t : ℝ≥0 => U t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩ : Stage).realDriver) =
        fun s : ℝ => U s.toNNReal := rfl
    have hhull : fwdHull (fun s : ℝ => U s.toNNReal) (u T) = fwdHull U (u T) :=
      InteractingSLE.Theorem14.SB.Cf.fwdHull_congr hut (lt_add_one _) fun r hr => by
        rw [Real.coe_toNNReal r hr.1]
    have := N5_4Fin.abs_W_le_of_hull (a := ⟨⟨fun t : ℝ≥0 => U t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩)
      (s := (u T).toNNReal) (R := o.R) (hUc.comp NNReal.continuous_coe) (by simpa using hc0) hR
      (by rw [hrd, Real.coe_toNNReal _ hut, hhull]; exact hKR)
    simpa [Real.coe_toNNReal _ hut] using this
  have hz0' : mob (A 0) (C 0) (cis (θ 0)) 0 = o.z := by
    rw [RadialChordal.mob_zero _ _ (cis_ne_zero _), hA0, hC0]
    exact (z_eq o).symm
  have hpole := fwdMap_pole hw (t := T) le_rfl (s := (T : ℝ)) ⟨T.coe_nonneg, le_rfl⟩
  rw [hz0', ← hU] at hpole
  have hmo := InteractingSLE.isMapOut_fwdMap hUc hc0 hut
  have hhu := InteractingSLE.isHPHull_fwdHull hUc hut
  have hzm : o.z ∈ QuantumZipper.H \ fwdHull U (u T) := ⟨hz0, fun h => g.z_L (hK h)⟩
  have hup := norm_mapOut_lt hhu hmo hR hKR hzm g.z_R
  have hdn := dl_le g hhu hmo hK
  simp only [hpole] at hup hdn
  have e1 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ)) + (U (u T) : ℂ)).im = A T := by simp
  have e2 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ)) + (U (u T) : ℂ)).re = -(A T * zc θ W T) + U (u T) := by
    simp
  have hre := (Complex.abs_re_le_norm _).trans hup
  rw [e1] at hdn
  rw [e2] at hre
  refine ⟨?_, hdn⟩
  have hd := dl_pos g
  have hprod : A T * |zc θ W T| ≤ 10 * o.R := by
    have h1 : |A T * zc θ W T| = A T * |zc θ W T| := by rw [abs_mul, abs_of_pos (hd.trans_le hdn)]
    rw [← h1]
    have h2 := abs_le.1 hre
    have h3 := abs_le.1 hW5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [cotBd, le_div_iff₀ hd]
  calc |zc θ W T| * dl o ≤ |zc θ W T| * A T := mul_le_mul_of_nonneg_left hdn (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact hprod

/-- **The window is deterministically short.** -/
theorem time_bound (g : Geo o) (hw : IsWindow W T θ A C u) (hA0 : A 0 = o.z.im)
    (hz : 0 < o.z.im) (hA : dl o ≤ A T) : (T : ℝ) ≤ exitBd o := by
  have hT := hw.nonneg
  have h7 := dl_pos g
  -- the logarithm of the scale decreases at least at speed `1/2`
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

end Window

/-- The deterministic clamp level of the opening. -/
def eps (o : Wop) : ℝ := (Real.pi - 2 * Real.arctan (cotBd o)) / 2

theorem eps_pos (o : Wop) : 0 < eps o := by
  have := Real.arctan_lt_pi_div_two (cotBd o)
  unfold eps; linarith

theorem cotBd_nonneg {o : Wop} (g : Geo o) : 0 ≤ cotBd o := by
  unfold cotBd
  exact div_nonneg (by linarith [g.R_pos]) (dl_pos g).le

theorem eps_lt {o : Wop} (g : Geo o) : 2 * eps o ≤ Real.pi := by
  have := Real.arctan_nonneg.2 (cotBd_nonneg g)
  unfold eps; linarith

theorem eps_lt_pi {o : Wop} (g : Geo o) : eps o < Real.pi := by
  have := eps_lt g; have := eps_pos o; linarith

/-- A bound for the cotangent of the half angle keeps the angle inside. -/
theorem mem_of_cot {o : Wop} {y : ℝ} (hy : y ∈ Ioo 0 (2 * Real.pi))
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

theorem pivot_mem {o : Wop} (g : Geo o) : o.pivot ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) := by
  have hz0 := g.z_pos
  refine mem_of_cot (pivot_spec o hz0).1 ?_
  have h := re_eq o hz0
  have hd := dl_pos g
  have e : |o.z.re| = o.z.im * |Real.cot (o.pivot / 2)| := by
    rw [h, abs_neg, abs_mul, abs_of_pos hz0]
  rw [cotBd, le_div_iff₀ hd]
  have h1 : 0 ≤ |Real.cot (o.pivot / 2)| := abs_nonneg _
  have h2 := (Complex.abs_re_le_norm o.z).trans g.z_R.le
  have h3 := dl_le_z g
  rw [e] at h2
  nlinarith [g.R_pos]

/-- The canonical pole angle, scale, translation and clock of the opening. -/
def Θo (o : Wop) (W : Angle) : ℝ → ℝ := θp (th0 o) (eps o) o.pivot (wp W)
def Ao (o : Wop) (W : Angle) : ℝ → ℝ := Ap o.z.im (eps o) o.pivot (wp W)
def Co (o : Wop) (W : Angle) : ℝ → ℝ := Cp o.z.im (eps o) o.pivot (wp W)
def Uo (o : Wop) (W : Angle) : ℝ → ℝ := up o.z.im (eps o) o.pivot (wp W)

section Canon

variable {o : Wop} (g : Geo o) {W : Angle} (hW : Continuous W)
  (hW0 : W 0 = o.a.w)
include g hW hW0

theorem window_of_inside {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    IsWindow W T (Θo o W) (Ao o W) (Co o W) (Uo o W) :=
  isWindow_of_inside (k := 0) hW (continuous_wp hW) (fun _ _ => rfl)
    (by rw [wp_zero, hW0, th0]; simp) (eps_pos o) (eps_lt_pi g) g.z_pos hT hin

theorem Θo_zero : Θo o W 0 = th0 o := θp_zero (continuous_wp hW) (eps_pos o) (eps_lt_pi g)

theorem Θo_sub (r : ℝ) : Θo o W r - W r.toNNReal = Yp (eps o) o.pivot (wp W) r := by
  have := θp_sub (w := wp W) (ε := eps o) (y0 := o.pivot) (th0 o) r
  have e : wp W r = W r.toNNReal := rfl
  have e2 : th0 o = o.a.w + o.pivot := rfl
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
  rw [Co, Cp_zero, Zp_zero g hW hW0, re_eq o g.z_pos]

theorem cis_Θo_zero : cis (Θo o W 0) = o.poleImage := by
  rw [Θo_zero g hW hW0]; exact (pivot_spec o g.z_pos).2

theorem driver_zero {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T 0 = 0 := by
  rw [(window_of_inside g hW hW0 hT hin).chordDriver_zero, wch, Ao_zero g hW hW0,
    Co_zero g hW hW0, zc, Θo_sub g hW hW0, Yp_zero (continuous_wp hW) (eps_pos o)
    (eps_lt_pi g), re_eq o g.z_pos]
  ring

/-- One window: at its end the pole has twice the clearance. -/
theorem clear_at {T : ℝ≥0} (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ o.inv (radialTip W s) ∈ o.K)
    (hin : Inside (eps o) o.pivot (wp W) T) :
    Yp (eps o) o.pivot (wp W) T ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (T : ℝ) ≤ exitBd o ∧ dl o ≤ Ao o W T ∧
      fwdHull (chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T) (Uo o W T) ⊆
        o.L := by
  have hw := window_of_inside g hW hW0 T.coe_nonneg hin
  have hK := hull_sub g hw (Ao_zero g hW hW0) (Co_zero g hW hW0)
    (cis_Θo_zero g hW hW0) hgen htip
  obtain ⟨h1, h2⟩ := pole_bound g hw (Ao_zero g hW hW0) (Co_zero g hW hW0)
    (cis_Θo_zero g hW hW0) (driver_zero g hW hW0 T.coe_nonneg hin) hK
  refine ⟨?_, time_bound g hw (Ao_zero g hW hW0) g.z_pos h2, h2, hK⟩
  rw [zc, Θo_sub g hW hW0] at h1
  have hT := hin T ⟨T.coe_nonneg, le_rfl⟩
  have he := eps_pos o
  exact mem_of_cot ⟨by linarith [hT.1], by linarith [hT.2]⟩ h1

/-- **The clearance of the pole up to the exit of the half disk.** -/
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

end IGBlueprint.Lib.N72_2Fin.Fo
