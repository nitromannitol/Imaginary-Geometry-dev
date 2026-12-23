import IGBlueprint.Lib.N72_7FinCccLim
import IGBlueprint.Lib.N72_7FinAcnRed
import IGBlueprint.Lib.N72_7FinAcfFld
import IGBlueprint.Lib.N72_7FinCcfPas

/-!
# Node 72.7, `CcpCut`: the field near the corner

`corReads_of`: a field which is `rcw` satisfies `CorReads`. `fld_cor`: near the last mark the outward field of the chord to it is, up to a constant, the passage field in the
chart of the corner. Both are the statements of `AbsCut` after the Moebius map `mo`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_7Fin.Ccf (mo am mo_H mo_deriv mo_inj mo_small mo_real mo_diff mo_cont am_at am_slit am_argOf phc adc xi phc_diff phc_inj phc_D ne_eight twc)
open IGBlueprint.Lib.N72_7Fin.Abf (ph ad ph_D ph_diff ph_inj ta_lift mu mu_cont)
open IGBlueprint.Lib.N72_7Fin.Ccn (ct4 ca4 ct4_sym ca4_lift cw_pts kc_coord kc_kh jc_ne)

variable {p : ConeProfile} {h ρ τ k A e : ℝ} {w : Word} {b : CircleWord}

theorem mo_ball {z : ℂ} (hz : ‖z‖ < 2) : ‖mo z‖ < 1/4 := (mo_small hz (by norm_num)).trans (by norm_num)

theorem cw_H : points capWin ⊆ H := fun z hz => (show z ∈ ball 0 2 ∩ H from hz).2

theorem mo_cap : MapsTo mo (points capWin) (points cap) := fun z hz => by
  rw [cap_pts]
  exact ⟨mo_H (cw_H hz), mem_ball_zero_iff.2 (mo_ball (mem_ball_zero_iff.1 (show z ∈ ball 0 2 ∩ H from hz).1))⟩

theorem am_cont : ContinuousOn am H := fun z hz => (am_at (am_slit hz)).continuousWithinAt

/-- The coordinate of `kc`. -/
theorem loc_kc {z : ℂ} (hz : z ∈ H) : localCoord (kc ρ τ) z = localCoord (kh ρ τ) (mo z) := by
  have h1 : (16 : ℂ) - 2 * z ≠ 0 := Ccf.den_ne (ne_eight hz)
  show value (kc ρ τ (pt z)) = value (kh ρ τ (pt (mo z)))
  rw [kc_kh, Ccg.jb_pt h1]; rfl

theorem kh_diff (h0 : 0 < ρ) {z : ℂ} (hz : z ∈ H) : DifferentiableAt ℂ (localCoord (kh ρ τ)) z :=
  differentiableAt_of_deriv_ne_zero ((kb_lift (τ := τ) h0).2 z hz).1

/-- An argument for `kh` gives an argument for `kc`. -/
theorem lift_kc (h0 : 0 < ρ) {b₀ : ℂ → ℝ} (hb : Lift H (localCoord (kh ρ τ)) b₀) : Lift H (localCoord (kc ρ τ)) fun z => b₀ (mo z) + am z := by
  have hH : IsOpen H := N59_2Fin.isOpen_uh
  refine ⟨(hb.1.comp mo_diff.continuousOn fun z hz => mo_H hz).add am_cont, fun z hz => ?_⟩
  have h1 : HasDerivAt (fun z => localCoord (kh ρ τ) (mo z)) (deriv (localCoord (kh ρ τ)) (mo z) * deriv mo z) z :=
    (kh_diff h0 (mo_H hz)).hasDerivAt.comp z (mo_deriv (ne_eight hz)).differentiableAt.hasDerivAt
  have h2 : localCoord (kc ρ τ) =ᶠ[𝓝 z] fun z => localCoord (kh ρ τ) (mo z) := by filter_upwards [hH.mem_nhds hz] with u hu using loc_kc hu
  rw [h2.deriv_eq, h1.deriv]
  exact N4_5X.argOf_mul (hb.2 _ (mo_H hz)) (am_argOf (ne_eight hz))

theorem am_real {s : ℝ} (hs : |s| < 2) : Tendsto am (𝓝[H] (s : ℂ)) (𝓝 0) := by
  have e : (16 : ℂ) - 2 * (s : ℂ) = ((16 - 2 * s : ℝ) : ℂ) := by push_cast; ring
  have hp : 0 < 16 - 2 * s := by linarith [(abs_lt.1 hs).2]
  have h1 : ContinuousAt am (s : ℂ) := am_at (by rw [e]; exact Complex.ofReal_mem_slitPlane.2 hp)
  have h2 : am (s : ℂ) = 0 := by unfold am; rw [e, Complex.arg_ofReal_of_nonneg hp.le]; simp
  have := h1.tendsto
  rw [h2] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- An argument for `kc` with the value zero on the diameter. -/
theorem exists_kc (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : ∃ b₀ : ℂ → ℝ, EqOn b₀ (ea ρ τ) (H ∩ ball 0 (1/2)) ∧ Lift H (localCoord (kc ρ τ)) (fun z => b₀ (mo z) + am z) ∧
    ∀ s ∈ Ioo (-2 : ℝ) 2, Tendsto (fun z => b₀ (mo z) + am z) (𝓝[H] (s : ℂ)) (𝓝 0) := by
  obtain ⟨b₀, c1, c2, -⟩ := reads_of (k := 1) h0 h1 hτ (F := rd 1 ρ τ (centeredOut 1 0)) (g := 0) rfl
  refine ⟨b₀, arg_unique h0 h1 hτ c1 (c2 0 ⟨by norm_num, by norm_num⟩), lift_kc h0 c1, fun s hs => ?_⟩
  have hs' : |s| < 2 := abs_lt.2 hs
  have h3 : ‖mo (s : ℂ)‖ < 1/4 := mo_ball (by rwa [Complex.norm_real])
  rw [mo_real, Complex.norm_real] at h3
  have h4 : Tendsto mo (𝓝[H] (s : ℂ)) (𝓝[H] (((s / (16 - 2 * s) : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using mo_H hz⟩
    rw [← mo_real]
    refine ((mo_deriv fun h => ?_).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have : s = 8 := by exact_mod_cast h
    linarith [hs.2]
  have h5 := (c2 _ (abs_lt.1 (h3.trans (by norm_num : (1/4 : ℝ) < 1/2)))).comp h4
  simpa using h5.add (am_real hs')

/-- **The converse of `Ccn.reads_eq`.** -/
theorem corReads_of (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {F : Fld capWin} {g : HField} (h : F = rcw k ρ τ (centeredOut k g)) : CorReads k ρ τ F g := by
  obtain ⟨b₀, -, a2, a3⟩ := exists_kc h0 h1 hτ
  refine ⟨_, a2, a3, ?_⟩
  have h4 := Ccn.arg_unique h0 h1 hτ a2 (a3 0 ⟨by norm_num, by norm_num⟩)
  rw [h]; unfold rcw; rw [ct_eq hτ]
  exact (N14_1.pullAdd_congrOn (fun z hz => kc_coord (le_of_lt (show 0 < z.im from cw_H hz)) (mem_ball_zero_iff.1 (cw_sub hz)))
    (fun z hz => congrArg (-chi k * ·) (h4 ⟨cw_H hz, (show z ∈ ball 0 2 ∩ H from hz).1⟩)) _).symm

/-- **`rcw` is `rd` after `mo`.** -/
theorem rcw_rd (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) (g : HField) : rcw k ρ τ g = pullAdd capWin mo (fun z => -chi k * am z) (rd k ρ τ g) := by
  obtain ⟨b₀, a1, a2, a3⟩ := exists_kc h0 h1 hτ
  have h4 := Ccn.arg_unique h0 h1 hτ a2 (a3 0 ⟨by norm_num, by norm_num⟩)
  have hs := et_sym h0 h1 hτ
  unfold rcw rd; rw [ct_eq hτ]
  refine Eq.symm ((N4_6FieldCompose.pullAdd_comp (U := hWin) (V := cap) (W := capWin) (hs.diff.mono cap_sub) (hs.inj.mono cap_sub) (fun z hz => hs.up z (cap_sub hz) (cap_im hz))
    (continuousOn_const.mul ((ea_lift h0 h1 hτ).1.mono cap_sub)) (mo_diff.mono cw_H) (mo_inj.mono cw_H) mo_cap (continuousOn_const.mul (am_cont.mono cw_H)) g).trans ?_)
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) g
  have h5 := h4 ⟨cw_H hz, (show z ∈ ball 0 2 ∩ H from hz).1⟩
  have h6 := a1 ⟨cap_im (mo_cap hz), cap_sub (mo_cap hz)⟩
  show -chi k * ea ρ τ (mo z) + -chi k * am z = -chi k * ca4 ρ τ z
  rw [← h5, ← h6]; ring

/-- **The passage side after `mo`.** -/
theorem adc_mo (h0 : 0 < ρ) (h1 : ρ < 1) (f : DiskField) (c : ℝ) : pullAdd capWin mo (fun z => -chi (dual p.K) * am z) (shift (pullAdd cap (ph A ρ) (ad p A ρ 0 0) f) c) =
    shift (pullAdd capWin (phc A ρ) (adc p A ρ) f) (c - 2 * π * chi (dual p.K)) := by
  have hπ : ρ ≤ π := by linarith [Real.pi_gt_three]
  have hD : points dWin = D := N46_1Noise.dpts
  have d1 : DifferentiableOn ℂ (ph A ρ) (points cap) := ph_diff.mono capH
  have i1 : InjOn (ph A ρ) (points cap) := (ph_inj h0 hπ).mono capH
  have m1 : MapsTo (ph A ρ) (points cap) (points dWin) := fun z hz => by rw [hD]; exact ph_D h0 (cap_im hz)
  have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => (cap_im hz).le
  have cad : ContinuousOn (ad p A ρ 0 0) (points cap) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h0).1.mono capH))
  have d2 : DifferentiableOn ℂ (phc A ρ) (points capWin) := phc_diff.mono cw_H
  have i2 : InjOn (phc A ρ) (points capWin) := (phc_inj h0 hπ).mono cw_H
  have m2 : MapsTo (phc A ρ) (points capWin) (points dWin) := fun z hz => by rw [hD]; exact phc_D h0 (cw_H hz)
  have cam : ContinuousOn (fun z => -chi (dual p.K) * am z) (points capWin) := continuousOn_const.mul (am_cont.mono cw_H)
  have e1 := N21_2.pullAdd_shift_window (U := cap) (V := capWin) (mo_diff.mono cw_H) (mo_inj.mono cw_H) mo_cap cam (pullAdd cap (ph A ρ) (ad p A ρ 0 0) f) c
  rw [e1, N4_6FieldCompose.pullAdd_comp (U := dWin) (V := cap) (W := capWin) d1 i1 m1 cad (mo_diff.mono cw_H) (mo_inj.mono cw_H) mo_cap cam f]
  have key : EqOn (fun z => ad p A ρ 0 0 (mo z) + -chi (dual p.K) * am z) (fun z => adc p A ρ z + -(2 * π * chi (dual p.K))) (points capWin) := fun z _ => by
    have h2 : (xi A ρ z).re = A + ρ * (mu (mo z)).re := by
      show ((A : ℂ) + ρ * mu (mo z)).re = _
      simp
    have h3 : (xi A ρ z).im = ρ * (mu (mo z)).im := by
      show ((A : ℂ) + ρ * mu (mo z)).im = _
      simp
    show ad p A ρ 0 0 (mo z) + -chi (dual p.K) * am z = adc p A ρ z + -(2 * π * chi (dual p.K))
    unfold ad adc twc; rw [h2, h3]; push_cast; ring
  have cadc : ContinuousOn (adc p A ρ) (points capWin) := by
    have h2 : ContinuousOn (fun z => ad p A ρ 0 0 (mo z) + -chi (dual p.K) * am z + 2 * π * chi (dual p.K)) (points capWin) :=
      ((cad.comp (mo_diff.continuousOn.mono cw_H) mo_cap).add cam).add continuousOn_const
    refine h2.congr fun z hz => ?_
    have := key hz
    simp only at this
    linarith
  rw [N14_1.pullAdd_congrOn (fun _ _ => rfl) key f]
  show shift (pullAdd capWin (phc A ρ) (fun z => adc p A ρ z + -(2 * π * chi (dual p.K))) f) c = _
  rw [N28_2P3.pullAdd_const d2 i2 m2 cadc]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- What is known of the word at the time `v`: the marks are at the target `A` or below the arc. -/
structure CWd (p : ConeProfile) (A ρ : ℝ) (b : CircleWord) : Prop where
  legal : b.legal
  tot : b.total = p.c
  trn : ∀ i, b.turns i = 0
  lo : ∀ i, b.w ≤ b.v i
  mark : ∀ i, b.v i = A ∨ b.v i < A - ρ
  gap : b.w < A - ρ
  tip : A + ρ < b.w + 2 * π

/-- The far point lies beyond the half disc and before the tip. -/
structure CFar (p : ConeProfile) (A ρ e : ℝ) (b : CircleWord) : Prop where
  wd : CWd p A ρ b
  lo : A + ρ < b.w + e
  hi : e < 2 * π

/-- The word with the same tip and one mark. The field near the target does not see the marks. -/
def dum (p : ConeProfile) (A ρ : ℝ) (b : CircleWord) : CircleWord := ⟨b.w, [((b.w + (A - ρ)) / 2, p.c, 0)]⟩

theorem dum_far (hp : Fit p) (h0 : 0 < ρ) (h : CFar p A ρ e b) : Far p A ρ e (dum p A ρ b) := by
  have g1 := h.wd.gap
  have g2 := h.wd.tip
  have hc := N72_3Fin.low hp
  have hv : ∀ i, (dum p A ρ b).v i = (b.w + (A - ρ)) / 2 := by
    show ∀ i : Fin 1, _
    intro i; fin_cases i; rfl
  have ht : ∀ i, (dum p A ρ b).turns i = 0 := by
    show ∀ i : Fin 1, _
    intro i; fin_cases i; rfl
  have hr : ∀ i, (dum p A ρ b).ρ i = p.c := by
    show ∀ i : Fin 1, _
    intro i; fin_cases i; rfl
  have hg : ∀ i, (dum p A ρ b).gap i = (A - ρ - b.w) / 2 := fun i => by
    unfold CircleWord.gap CircleWord.offset; rw [hv, ht]
    show (b.w + (A - ρ)) / 2 + 2 * π * ((0 : ℤ) : ℝ) - b.w = _
    push_cast; ring
  have hs : ∀ q : ℝ → Prop, (∑ i, if q ((dum p A ρ b).gap i) then (dum p A ρ b).ρ i else 0) = if q ((A - ρ - b.w) / 2) then p.c else 0 := fun q => by
    simp only [hg, hr]
    show (∑ _i : Fin 1, _) = _
    rw [Fin.sum_univ_one]
  have hsum : (dum p A ρ b).total = p.c := by
    unfold CircleWord.total
    simp only [hr]
    show (∑ _i : Fin 1, _) = _
    rw [Fin.sum_univ_one]
  refine ⟨⟨⟨⟨fun i j _ => by rw [hg, hg], fun i => by rw [hg]; exact ⟨by linarith, by linarith⟩⟩, fun x hx => ⟨?_, ?_⟩⟩, hsum, ht, fun i => ?_, fun i => ?_, g1, g2⟩, h.lo, h.hi⟩
  · have := hs fun t => t ≤ x
    refine lt_of_lt_of_eq ?_ this.symm
    split_ifs
    exacts [hc, by norm_num]
  · have := hs fun t => x ≤ t
    refine lt_of_lt_of_eq ?_ this.symm
    split_ifs
    exacts [hc, by norm_num]
  · rw [hv]; show b.w < _; linarith
  · rw [hv]; linarith

/-- **The field near the corner, up to a constant.** -/
theorem fld_cor (hp : Fit p) (h0 : 0 < ρ) (h1 : ρ < 1) (h : CFar p A ρ e b) {f : DiskField} {g : HField} (hF : FldAt p A ρ e b f g) :
    Gt ρ (tp A b.w) ∧ ∃ c : ℝ, rcw (dual p.K) ρ (tp A b.w) (centeredOut (dual p.K) (sw p.K (px A e b.w) (pc A e b.w) g)) =
      shift (pullAdd capWin (phc A ρ) (adc p A ρ) (-f)) c := by
  have hd := dum_far hp h0 h
  have hτ' := far_gt h0 h1 hd
  have hτ : Gt ρ (tp A b.w) := hτ'
  obtain ⟨c, hc⟩ := fldStep p hp A ρ e h0 h1 _ hd f g hF
  exact ⟨hτ, _, (rcw_rd h0 h1 hτ _).trans ((congrArg (pullAdd capWin mo fun z => -chi (dual p.K) * am z) hc).trans (adc_mo h0 h1 (-f) c))⟩

end IGBlueprint.Lib.N72_7Fin.Ccc
