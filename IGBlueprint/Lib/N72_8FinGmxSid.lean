import IGBlueprint.Lib.N72_8FinGmxEdg
import IGBlueprint.Lib.N29_7FinOld

/-!
# Node 72.8, `GoMixed`: the corner is on the left of the source

`trap`: let a simple chord `X` be at the real point `t₀ > 0` at the time `t`. The points just left of `t₀` are shut in by the past: no convex picture `F '' N` off the past contains
such a point and a later point of `X`. The secants to the later point turn by `π`, those to the shut in point by `-π`. `Edge.left`: so the corner is on the left of the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

/-- **The points between the source and a contact on the right are shut in.** -/
theorem trap {X : Curve} (hX : X.Simple) (hXh : halfChord X) {t t₀ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (et : X.run t = realPt t₀) {F : ℂ → ℂ} {N : Set ℂ} (hN : Convex ℝ N)
    (hF : ContinuousOn F N) (hm : MapsTo F N Hbar) (hoff : ∀ ζ ∈ N, ∀ u ∈ Icc 0 t, F ζ ≠ value (X.run u)) {y : ℂ} (hy : y ∈ N) {q : ℝ} (ey : F y = q) (hq : q ∈ Ioo 0 t₀)
    {ζ : ℂ} (hζ : ζ ∈ N) {r : ℝ} (hr : r ∈ Ioo t 1) (er : value (X.run r) = F ζ) : False := by
  have hp := Real.pi_pos
  obtain ⟨α, hα, -⟩ := N72_5Fin.chord_sec hX hXh
  set c : ℝ → ℂ := fun u => value (X.run u) with hc
  have i0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
  have i1 : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
  have mI : ∀ u ∈ Icc 0 t, u ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have cc : ContinuousOn c (Icc 0 t) := fun u hu =>
    ((WindSwap.continuousAt_value (chord_fin hX hXh (mI u hu))).comp (N17_2Window.continuous_run X).continuousAt).continuousWithinAt
  have cu : ∀ u ∈ Icc 0 t, 0 ≤ (c u).im := fun u hu => chord_up hX hXh (mI u hu)
  have c0 : c 0 = 0 := by show value X.start = 0; rw [hXh.1]; rfl
  have c1 : c t = (t₀ : ℂ) := by show value (X.run t) = _; rw [et]; rfl
  -- the joint lift
  obtain ⟨Λ, l1, -, l3⟩ := N5_3LiftBase.exists_arg_lift_convex (D := Icc 0 t ×ˢ N) (f := fun z : ℝ × ℂ => F z.2 - c z.1) ((convex_Icc 0 t).prod hN)
    ((hF.comp continuousOn_snd fun z hz => hz.2).sub (cc.comp continuousOn_fst fun z hz => hz.1)) (fun z hz => sub_ne_zero.2 (hoff _ hz.2 _ hz.1)) (z₀ := (0, y)) ⟨i0, hy⟩
    (N27_3Fin.argOf_arg (sub_ne_zero.2 (hoff _ hy _ i0)))
  have lu : ∀ ζ ∈ N, ContinuousOn (fun u => Λ (u, ζ)) (Icc 0 t) := fun ζ hζ => l1.comp (by fun_prop) fun u hu => ⟨hu, hζ⟩
  -- the secants at both ends, as functions of the point
  have key : ∀ u ∈ Icc 0 t, (c u).im = 0 → Λ (u, ζ) - (F ζ - c u).arg = Λ (u, y) - (F y - c u).arg := fun u hu h0 => by
    refine N4_1Gap.lifts_sub_const (a := fun ζ => Λ (u, ζ)) (b := fun ζ => (F ζ - c u).arg) (v := fun ζ => F ζ - c u) hN.isPreconnected
      (l1.comp (by fun_prop) fun ζ hζ => ⟨hu, hζ⟩) (N29_7Fin.contOn_arg.comp (hF.sub continuousOn_const) fun ζ hζ => ⟨?_, sub_ne_zero.2 (hoff ζ hζ u hu)⟩)
      (fun ζ hζ => ⟨l3 (u, ζ) ⟨hu, hζ⟩, N27_3Fin.argOf_arg (sub_ne_zero.2 (hoff ζ hζ u hu))⟩) hζ hy
    rw [Complex.sub_im, h0, sub_zero]; exact hm hζ
  have k0 := key 0 i0 (by rw [c0]; rfl)
  have k1 := key t i1 (by rw [c1]; exact Complex.ofReal_im _)
  -- the later point
  have hr0 : r ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hr.1, hr.2⟩
  have dm : ∀ u ∈ Icc 0 t, ((u, r) : ℝ × ℝ) ∈ secantDomain (Ico (0 : ℝ) 1) := fun u hu => ⟨mI u hu, ⟨hr0.1.le, hr0.2⟩, hu.2.trans_lt hr.1⟩
  have k2 := N4_1Gap.lifts_sub_const (a := fun u => Λ (u, ζ)) (b := fun u => α u r) (v := fun u => F ζ - c u) isPreconnected_Icc (lu ζ hζ)
    (hα.1.1.comp (f := fun u : ℝ => (u, r)) (by fun_prop) dm)
    (fun u hu => ⟨l3 (u, ζ) ⟨hu, hζ⟩, by have := hα.1.2 _ (dm u hu); rw [← er]; exact this⟩) i1 i0
  have nrm : ∀ u ∈ Icc 0 t, (c u).im = 0 → α u r ∈ Icc 0 π → α u r = (F ζ - c u).arg := fun u hu h0 h1 => by
    refine N62_8Fin.argOf_pi (z := F ζ - c u) (by have := hα.1.2 _ (dm u hu); rw [← er]; exact this) (N27_3Fin.argOf_arg (sub_ne_zero.2 (hoff ζ hζ u hu))) ?_
    have h2 := Complex.arg_nonneg_iff.2 (show 0 ≤ (F ζ - c u).im by rw [Complex.sub_im, h0, sub_zero]; exact hm hζ)
    have h3 := Complex.arg_le_pi (F ζ - c u)
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
  have e0 := nrm 0 i0 (by rw [c0]; rfl) (hα.2.1 hXh.1 r hr0)
  have e1 := nrm t i1 (by rw [c1]; exact Complex.ofReal_im _) (real_sec hX hXh hα ht (by rw [et]; exact Complex.ofReal_im _) r hr)
  -- the point which is shut in
  have k3 := N4_1Gap.lifts_sub_const (a := fun u => Λ (u, y)) (b := fun u => (c u - F y).arg + π) (v := fun u => F y - c u) isPreconnected_Icc (lu y hy)
    ((N29_7Fin.contOn_arg.comp (f := fun u => c u - F y) (cc.sub continuousOn_const) fun u hu =>
      ⟨by show 0 ≤ (c u - F y).im; rw [Complex.sub_im, ey, Complex.ofReal_im, sub_zero]; exact cu u hu, sub_ne_zero.2 (hoff y hy u hu).symm⟩).add continuousOn_const)
    (fun u hu => ⟨l3 (u, y) ⟨hu, hy⟩, by have := N27_3Fin.argOf_neg (N27_3Fin.argOf_arg (sub_ne_zero.2 (hoff y hy u hu).symm)); rwa [neg_sub] at this⟩) i1 i0
  have a1 : (F y - c 0).arg = 0 := by rw [ey, c0, sub_zero]; exact Complex.arg_ofReal_of_nonneg hq.1.le
  have a2 : (F y - c t).arg = π := by rw [ey, c1, ← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (by linarith [hq.2])
  have a3 : (c 0 - F y).arg = π := by rw [ey, c0, zero_sub, ← Complex.ofReal_neg]; exact Complex.arg_ofReal_of_neg (by linarith [hq.1])
  have a4 : (c t - F y).arg = 0 := by rw [ey, c1, ← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith [hq.2])
  rw [a1] at k0; rw [a2] at k1; rw [a3, a4] at k3
  rw [e0, e1] at k2
  linarith

variable {p : ConeProfile} {S T : WalkTests} {x : DiskPair} {X R : Curve} {t t₀ h k v₀ w : ℝ} {Φ : SphereMap} {U : Region} {a : ℂ → ℝ} {G G' : HField} {κ : ℝ → ℝ}

/-- The half disc with the open negative line. -/
def lid (ε : ℝ) : Set ℂ := {z | z ∈ ball (0 : ℂ) ε ∧ (0 < z.im ∨ z.im = 0 ∧ z.re < 0)}

theorem lid_bar {ε : ℝ} {z : ℂ} (h : z ∈ lid ε) : z ∈ Hbar := by
  rcases h.2 with h | h
  · exact le_of_lt h
  · exact h.1.ge

theorem lid_convex (ε : ℝ) : Convex ℝ (lid ε) := by
  rintro z ⟨h1, h2⟩ w ⟨h3, h4⟩ a b ha hb hab
  refine ⟨convex_ball _ _ h1 h3 ha hb hab, ?_⟩
  rcases ha.eq_or_lt with e | ha
  · rw [← e, zero_add] at hab; subst hab; rw [← e]; simpa using h4
  rcases hb.eq_or_lt with e | hb
  · rw [← e, add_zero] at hab; subst hab; rw [← e]; simpa using h2
  have e1 : (a • z + b • w).im = a * z.im + b * w.im := by simp
  have e2 : (a • z + b • w).re = a * z.re + b * w.re := by simp
  rw [e1, e2]
  rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
  · left; positivity
  · left; rw [h4.1, mul_zero, add_zero]; positivity
  · left; rw [h2.1, mul_zero, zero_add]; positivity
  · right; rw [h2.1, h4.1]; exact ⟨by ring, by nlinarith [mul_neg_of_pos_of_neg ha h2.2, mul_neg_of_pos_of_neg hb h4.2]⟩

/-- **Close to the corner the picture of the chart is off the past.** -/
theorem corner_off (hC : Corner p S x X t t₀ Φ U a h G) (hX : X.Simple) (hXh : halfChord X) (ht : t ∈ Ioo (0 : ℝ) 1) (et : X.run t = realPt t₀) :
    ∃ ε > 0, ∀ ζ ∈ lid ε, ∀ u ∈ Icc 0 t, localCoord Φ ζ ≠ value (X.run u) := by
  obtain ⟨l, hl, hd⟩ := hC.down
  have hF := corner_flat hC
  have h0 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have cB : IsClosed ((X.run '' Icc 0 l)) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have e0 : pt (localCoord Φ 0) = X.run t := by
    rw [et, ← hC.at_zero, ← hC.fin_pt h0]; show _ = Φ (pt ((0 : ℝ) : ℂ)); rw [Complex.ofReal_zero]
  have hn : pt (localCoord Φ 0) ∉ X.run '' Icc 0 l := by
    rw [e0]; rintro ⟨m, hm, h1⟩
    have := hX ⟨hm.1, hm.2.trans (hl.2.trans ht.2).le⟩ ⟨ht.1.le, ht.2.le⟩ h1
    linarith [hm.2, hl.2]
  have hc : ∀ᶠ ζ in 𝓝[Hbar] (0 : ℂ), pt (localCoord Φ ζ) ∉ X.run '' Icc 0 l :=
    (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hF.cont 0 h0)).eventually (cB.isOpen_compl.mem_nhds hn)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hc
  refine ⟨ε, hε, fun ζ hζ u hu e => ?_⟩
  have hb := lid_bar hζ
  have e1 : pt (localCoord Φ ζ) = X.run u := by rw [e]; exact N17_2Chart.pt_value (chord_fin hX hXh ⟨hu.1, hu.2.trans_lt ht.2⟩)
  rcases le_total u l with h2 | h2
  · exact h1 ⟨hζ.1, hb⟩ ⟨u, ⟨hu.1, h2⟩, e1.symm⟩
  · have h3 : X.run u ∈ ((linePiece 1 0).map Φ).trace := by
      rw [hd, N15_1.trace_part X hl.1.le hl.2.le ht.2.le]; exact ⟨u, ⟨h2, hu.2⟩, rfl⟩
    have h4 : (linePiece 1 0).trace ⊆ closure half := by
      rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact cl_pt (by show (0 : ℝ) ≤ (y : ℂ).im; simp)
    rw [N67_1Fin.trace_map' (hC.cont.mono h4), N62_7Fin.Slit.line_trace, uIcc_of_ge zero_le_one] at h3
    obtain ⟨_, ⟨y, hy, rfl⟩, h5⟩ := h3
    have h6 := hC.inj (cl_pt (by show (0 : ℝ) ≤ (y : ℂ).im; simp)) (cl_pt hb) (h5.trans (by rw [← e1, ← hC.fin_pt hb]))
    have h7 : ζ = (y : ℂ) := (OnePoint.coe_injective h6).symm
    rcases hζ.2 with h8 | h8
    · rw [h7, Complex.ofReal_im] at h8; exact lt_irrefl _ h8
    · rw [h7, Complex.ofReal_re] at h8; linarith [h8.2, hy.1]

/-- The chart is increasing on the negative line, up to the corner. -/
theorem corner_mono (hC : Corner p S x X t t₀ Φ U a h G) : StrictMonoOn (fun y : ℝ => (localCoord Φ y).re) (Iic 0) := by
  have hF := corner_flat hC
  have hr : ∀ y : ℝ, (y : ℂ) ∈ Hbar := fun y => by show (0 : ℝ) ≤ (y : ℂ).im; simp
  have hc : ContinuousOn (fun y : ℝ => (localCoord Φ y).re) (Iic 0) :=
    Complex.continuous_re.comp_continuousOn (hF.cont.comp Complex.continuous_ofReal.continuousOn fun y _ => hr y)
  have hi : InjOn (fun y : ℝ => (localCoord Φ y).re) (Iic 0) := fun y hy y' hy' e =>
    Complex.ofReal_injective (hF.inj (hr y) (hr y') (Complex.ext e (by rw [hF.real y hy, hF.real y' hy'])))
  intro u hu v hv huv
  obtain ⟨m, hm⟩ := exists_lt (min u (-2))
  have hm1 : m < u := hm.trans_le (min_le_left _ _)
  have hm2 : m < -2 := hm.trans_le (min_le_right _ _)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (show m ≤ 0 by linarith) (hc.mono fun y hy => hy.2) (hi.mono fun y hy => hy.2) with h | h
  · exact h ⟨hm1.le, hu⟩ ⟨(hm1.trans huv).le, hv⟩ huv
  · exfalso
    obtain ⟨δ, hδ, h1⟩ := flat_incr hF (show (-1 : ℝ) < 0 by norm_num)
    have hd := min_le_left δ 1
    have hd' := min_le_right δ 1
    have hd0 : 0 < min δ 1 := lt_min hδ one_pos
    have h2 := h1 (-1 - min δ 1 / 2) ⟨by linarith, by linarith⟩ (-1) ⟨by linarith, by linarith⟩
    have h3 := h (show -1 - min δ 1 / 2 ∈ Icc m 0 from ⟨by linarith, by linarith⟩) (show (-1 : ℝ) ∈ Icc m 0 from ⟨by linarith, by norm_num⟩) (by linarith)
    rw [Complex.sub_re] at h2
    dsimp only at h3; linarith

/-- **The corner is on the left of the source.** -/
theorem Edge.left (E : Edge T k h Φ X t G G' R v₀ w κ) (hC : Corner p S x X t t₀ Φ U a h G) (hX : X.Simple) (hXh : halfChord X) (ht : t ∈ Ioo (0 : ℝ) 1)
    (et : X.run t = realPt t₀) (hz : t₀ ≠ 0) : t₀ < 0 := by
  by_contra hn
  have h0 : 0 < t₀ := lt_of_le_of_ne (not_lt.1 hn) hz.symm
  have hF := corner_flat hC
  obtain ⟨ε, hε, hoff⟩ := corner_off hC hX hXh ht et
  have hr : ∀ y : ℝ, (y : ℂ) ∈ Hbar := fun y => by show (0 : ℝ) ≤ (y : ℂ).im; simp
  have e0 : localCoord Φ ((0 : ℝ) : ℂ) = t₀ := by show value (Φ (realPt 0)) = _; rw [hC.at_zero]; rfl
  -- a point of the arc
  obtain ⟨y, hy, hyε, hyq⟩ : ∃ y : ℝ, y < 0 ∧ -ε < y ∧ 0 < (localCoord Φ y).re := by
    have h2 : Tendsto (fun y : ℝ => (localCoord Φ y).re) (𝓝[<] 0) (𝓝 t₀) := by
      have h3 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[<] 0) (𝓝[Hbar] ((0 : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun y => hr y⟩
      have h4 := (Complex.continuous_re.tendsto _).comp ((hF.cont _ (hr 0)).tendsto.comp h3)
      rwa [e0, Complex.ofReal_re] at h4
    obtain ⟨y, h3, h4⟩ := ((h2.eventually (lt_mem_nhds h0)).and (Ioo_mem_nhdsLT (show -ε < 0 by linarith))).exists
    exact ⟨y, h4.2, h4.1, h3⟩
  have hyN : (y : ℂ) ∈ lid ε := ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hy]; linarith, Or.inr ⟨Complex.ofReal_im y, by simpa using hy⟩⟩
  have hyt : (localCoord Φ y).re < t₀ := by
    have := corner_mono hC (show y ∈ Iic 0 from hy.le) (show (0 : ℝ) ∈ Iic 0 from le_refl (0 : ℝ)) hy
    dsimp only at this; rwa [e0, Complex.ofReal_re] at this
  -- a later point
  have hc : ContinuousAt (fun s => value (R.run s) + 1) v₀ :=
    ((WindSwap.continuousAt_value (chord_fin E.simple E.half ⟨E.hv.1.le, E.hv.2⟩)).comp (N17_2Window.continuous_run R).continuousAt).add continuousAt_const
  have hc0 : value (R.run v₀) + 1 = 0 := by rw [E.corner]; show ((-1 : ℝ) : ℂ) + 1 = 0; push_cast; ring
  obtain ⟨s, h1, h2⟩ : ∃ s, value (R.run s) + 1 ∈ ball (0 : ℂ) ε ∧ s ∈ Ioo v₀ w := by
    have h1 : ∀ᶠ s in 𝓝 v₀, value (R.run s) + 1 ∈ ball (0 : ℂ) ε := hc.eventually_mem (isOpen_ball.mem_nhds (by
      show value (R.run v₀) + 1 ∈ _; rw [hc0]; exact mem_ball_self hε))
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT E.hw.1)).exists
  have hsI : s ∈ Icc v₀ w := Ioo_subset_Icc_self h2
  have hsN : value (R.run s) + 1 ∈ lid ε := ⟨h1, E.off s ⟨h2.1, h2.2.le⟩⟩
  refine trap hX hXh ht et (lid_convex ε) (hF.cont.mono fun z hz => lid_bar hz) (fun z hz => ?_) hoff hyN (q := (localCoord Φ y).re)
    (Complex.ext (by simp) (by rw [hF.real y hy.le, Complex.ofReal_im])) ⟨hyq, hyt⟩ hsN (r := κ s) ⟨?_, (E.maps hsI).2⟩ (by rw [E.run s hsI]; rfl)
  · rcases (show (0 : ℝ) ≤ z.im from lid_bar hz).eq_or_lt with h3 | h3
    · rcases hz.2 with h4 | h4
      · exact absurd h4 (by rw [← h3]; exact lt_irrefl _)
      · show (0 : ℝ) ≤ _
        rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [h4.1]), hF.real _ h4.2.le]
    · exact le_of_lt (show 0 < (localCoord Φ z).im from hF.up h3)
  · rw [← E.at_]; exact E.mono ⟨le_rfl, E.hw.1.le⟩ hsI h2.1

end IGBlueprint.Lib.N72_8Fin.Gmx
