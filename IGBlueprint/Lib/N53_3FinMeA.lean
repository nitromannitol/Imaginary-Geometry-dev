import IGBlueprint.Lib.N53_2FinCut
import IGBlueprint.Lib.N29_4FinNext
import IGBlueprint.Lib.N44_2FinSem
import IGBlueprint.Lib.N53_1FinETop

/-!
# Node 53.3: the last growth of a cut is near the driver

`far_real`: two cuts of the path of one stage, at times `S ≤ T`, with a small hull between them. A real point far from the driver has the same image in the later
chart as a real point has in the earlier chart. **`late_growth`**: so the image was visited before the time `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (Cut vp Fc Fc_eq)
open IGBlueprint.Lib.N29_4Fin (Kf Gf hull mapOut)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Fi_Gf Gf_Fi Fi_nearId Fi_lim)
open IGBlueprint.Lib.N50_2Fin (Fits)
open InteractingSLE (IsMapOut isMapOut_fwdMap IsHPHull)
open QuantumZipper (fwdHull fwdMap)
local notation "QH" => QuantumZipper.H

variable {A B : Curve} {β : Stage} {S T : ℝ≥0} {ε : ℝ}

/-- The hull between two times, seen in the earlier chart. -/
theorem between (FA : Fits A β T) (FB : Fits B β S) (hST : S ≤ T)
    (hC : fwdHull (fun r => β.toDrive.realDriver (S + r) - β.toDrive.realDriver S) ((T : ℝ) - S) ⊆ closedBall 0 ε) :
    Kf (vp B) 1 ⊆ Kf (vp A) 1 ∧
      Gf (vp B) 1 '' (Kf (vp A) 1 \ Kf (vp B) 1) ⊆ closedBall ((β.toDrive.realDriver S : ℝ) : ℂ) ε := by
  have hST' : (S : ℝ) ≤ T := by exact_mod_cast hST
  refine ⟨?_, ?_⟩
  · rw [FA.hull, FB.hull]
    exact (QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).1 hST'
  rintro _ ⟨v, hv, rfl⟩
  have h1 := isMapOut_fwdMap FB.dc FB.dz S.coe_nonneg
  rw [← FB.hull] at h1
  have hvH : v ∈ QH \ Kf (vp B) 1 := ⟨(hull FA.cut.valid 1).1 hv.1, hv.2⟩
  have h2 : Gf (vp B) 1 v = fwdMap β.toDrive.realDriver S v + β.toDrive.realDriver S :=
    IsMapOut.eqOn (hull FB.cut.valid 1) (mapOut FB.cut.valid 1) h1 hvH
  have h3 : v ∈ fwdHull β.toDrive.realDriver ((S : ℝ) + ((T : ℝ) - S)) \ fwdHull β.toDrive.realDriver S := by
    rw [add_sub_cancel, ← FA.hull, ← FB.hull]; exact hv
  rw [QuantumZipper.fwdHull_add_diff FB.dc S.coe_nonneg (sub_nonneg.2 hST')] at h3
  have h4 := mem_closedBall_zero_iff.1 (hC h3.2)
  rw [h2, mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  exact h4

/-- **A far real point is a real point of the earlier chart.** -/
theorem far_real (FA : Fits A β T) (FB : Fits B β S) (hST : S ≤ T) (hε : 0 < ε)
    (hC : fwdHull (fun r => β.toDrive.realDriver (S + r) - β.toDrive.realDriver S) ((T : ℝ) - S) ⊆ closedBall 0 ε) {y : ℝ}
    (hy : 10 * ε ≤ |y - β.toDrive.realDriver S|) : ∃ y' : ℝ, 4 * ε ≤ |y' - β.toDrive.realDriver S| ∧ Fc A y = Fc B y' := by
  set x : ℝ := β.toDrive.realDriver S with hx
  obtain ⟨hAB, hCs⟩ := between FA FB hST hC
  have hvA := FA.cut.valid
  have hvB := FB.cut.valid
  have hg := mapOut hvB 1
  have hCh := hg.isHPHull_image (hull hvB 1) (hull hvA 1) hAB
  have hgC := InteractingSLE.ConformalImage.isMapOut_mapOut hCh
  set gC := InteractingSLE.ConformalImage.mapOut (Gf (vp B) 1 '' (Kf (vp A) 1 \ Kf (vp B) 1)) with hgCd
  have hcomp := IsMapOut.eqOn (hull hvA 1) (hg.comp (hull hvB 1) (hull hvA 1) hAB hgC) (mapOut hvA 1)
  have hsub : QH \ Kf (vp A) 1 ⊆ QH \ Kf (vp B) 1 := fun z hz => ⟨hz.1, fun h => hz.2 (hAB h)⟩
  let ω : ℂ → ℂ := fun z => Gf (vp B) 1 (Fi (vp A) 1 z)
  have hζ : ∀ z ∈ QH, Fi (vp A) 1 z ∈ QH \ Kf (vp A) 1 := fun z hz => (Fi_conf hvA 1).2.mapsTo hz
  have hωz : ∀ z ∈ QH, gC (ω z) = z := fun z hz => (hcomp (hζ z hz)).trans (Gf_Fi hvA hz)
  have hωH : ∀ z ∈ QH, ω z ∈ QH \ (Gf (vp B) 1 '' (Kf (vp A) 1 \ Kf (vp B) 1)) := fun z hz => by
    refine ⟨hg.1.2.mapsTo (hsub (hζ z hz)), ?_⟩
    rintro ⟨v, hv, e⟩
    exact (hζ z hz).2 (hg.1.2.injOn ⟨(hull hvA 1).1 hv.1, hv.2⟩ (hsub (hζ z hz)) e ▸ hv.1)
  have hfar : ∀ z ∈ QH, 9 * ε < ‖z - x‖ → 4 * ε ≤ ‖ω z - x‖ ∧ ‖ω z - z‖ ≤ ε := fun z hz hzx => by
    have h1 : 4 * ε ≤ ‖ω z - x‖ := by
      by_contra hn
      have := hgC.norm_sub_center_le (x := x) hCh hε hCs (hωH z hz)
      rw [hωz z hz] at this; linarith
    refine ⟨h1, ?_⟩
    have := hgC.norm_sub_le_of_four_mul_le (x := x) hCh hε hCs (hωH z hz).1 h1
    rwa [hωz z hz, norm_sub_rev] at this
  have hne := N29_3R.neBot y
  let 𝒰 : Ultrafilter ℂ := Ultrafilter.of (𝓝[QH] (y : ℂ))
  have hU : (𝒰 : Filter ℂ) ≤ 𝓝[QH] (y : ℂ) := Ultrafilter.of_le _
  have hz : Tendsto (fun z : ℂ => z) 𝒰 (𝓝 (y : ℂ)) := hU.trans nhdsWithin_le_nhds
  have hH : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ QH := hU self_mem_nhdsWithin
  have hyn : 9 * ε < ‖(y : ℂ) - x‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hev : ∀ᶠ z : ℂ in (𝒰 : Filter ℂ), 9 * ε < ‖z - x‖ := ((hz.sub_const _).norm).eventually (lt_mem_nhds hyn)
  have hev2 : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ ball (y : ℂ) 1 := hz (ball_mem_nhds _ one_pos)
  have hcpt : ∀ᶠ z in (𝒰 : Filter ℂ), ω z ∈ closedBall (y : ℂ) (1 + ε) := by
    filter_upwards [hH, hev, hev2] with z h1 h2 h3
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at h3
    calc ‖ω z - y‖ = ‖(ω z - z) + (z - y)‖ := by ring_nf
      _ ≤ ‖ω z - z‖ + ‖z - y‖ := norm_add_le _ _
      _ ≤ 1 + ε := by linarith [(hfar z h1 h2).2]
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω₀ ∈ closedBall (y : ℂ) (1 + ε), Tendsto ω 𝒰 (𝓝 ω₀) :=
    (isCompact_closedBall _ _).ultrafilter_le_nhds (𝒰.map ω) (le_principal_iff.2 hcpt)
  have h4 : 4 * ε ≤ ‖ω₀ - x‖ := ge_of_tendsto ((hω₀.sub_const _).norm) (by filter_upwards [hH, hev] with z h1 h2 using (hfar z h1 h2).1)
  have him : 0 ≤ ω₀.im := ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hω₀) (by filter_upwards [hH] with z h1 using le_of_lt (hωH z h1).1)
  have him0 : ω₀.im = 0 := by
    by_contra hn
    have h5 : ω₀ ∈ QH \ (Gf (vp B) 1 '' (Kf (vp A) 1 \ Kf (vp B) 1)) := by
      refine ⟨lt_of_le_of_ne him (Ne.symm hn), fun h => ?_⟩
      have := hCs h; rw [mem_closedBall, dist_eq_norm] at this; linarith
    have h6 := (hgC.1.1.continuousOn.continuousAt (hCh.isOpen.mem_nhds h5)).tendsto.comp hω₀
    have h7 : gC ω₀ = (y : ℂ) := tendsto_nhds_unique h6 (hz.congr' (by filter_upwards [hH] with z h1 using (hωz z h1).symm))
    have h8 : gC ω₀ ∈ QH := hgC.1.2.mapsTo h5
    rw [h7] at h8
    exact absurd (show 0 < (y : ℂ).im from h8) (by simp)
  have he : ω₀ = ((ω₀.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
  refine ⟨ω₀.re, ?_, ?_⟩
  · rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4; exact h4
  rw [Fc_eq, Fc_eq, ← he]
  have h5 : Tendsto (Fi (vp B) 1) (𝓝[{z : ℂ | 0 ≤ z.im}] ω₀) (𝓝 (Fi (vp B) 1 ω₀)) := (Fi_nearId hvB 1).cont _ him
  have h6 := h5.comp (tendsto_nhdsWithin_iff.2 ⟨hω₀, by filter_upwards [hH] with z h1 using le_of_lt (hωH z h1).1⟩)
  refine tendsto_nhds_unique ((Fi_lim hvA 1 y).mono_left hU) (h6.congr' ?_)
  filter_upwards [hH] with z h1
  exact Fi_Gf hvB (hsub (hζ z h1))

/-- **All positive times of the stage are times of cuts.** -/
theorem fits_all {b : Curve} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) : ∃ τ : ℝ≥0 → ℝ, (∀ S, 0 < S → τ S ∈ Ioo (0 : ℝ) 1 ∧ Fits (b.part 0 (τ S)) β S) ∧
    (∀ S S', 0 < S → S < S' → τ S < τ S') ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ S, 0 < S ∧ τ S = t := by
  have hβ : N16_1Fin.Nice β := N16_1Fin.nice_of_goodSt hg
  subst hb
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  have hI : ∀ S : ℝ≥0, N36_2Fin.usr S ∈ unitInterval ∧ N36_2Fin.usr S < 1 := fun S => N36_2Fin.usr_mem S.coe_nonneg
  have hrun : ∀ S : ℝ≥0, β.path.run (φ (N36_2Fin.usr S)) = pt (β.η S) := fun S => (h.run _ (hI S).1).trans (N53_2Fin.from_usr S)
  have hmono : ∀ {S S' : ℝ≥0}, S ≤ S' → φ (N36_2Fin.usr S) ≤ φ (N36_2Fin.usr S') := fun hS => h.mono (hI _).1 (hI _).1 (N53_2Fin.usr_le hS)
  have h1 : ∀ S : ℝ≥0, 0 < S → φ (N36_2Fin.usr S) ∈ Ioo (0 : ℝ) 1 := fun S hS => by
    refine ⟨lt_of_le_of_ne (h.maps (hI S).1).1 fun h0 => ?_, lt_of_le_of_ne (h.maps (hI S).1).2 fun h0 => ?_⟩
    · refine N15_1.eta_grows hg.1.1 hβ.2.2.1 hβ.2.2.2 hS (by rw [hg.2.1]; exact ENNReal.coe_lt_top) ?_
      rintro _ ⟨r, hr, rfl⟩
      have h2 : φ (N36_2Fin.usr r) = φ (N36_2Fin.usr (0 : ℝ≥0)) := by
        have a1 := hmono hr.1
        have a2 := hmono hr.2
        have a3 := (h.maps (hI 0).1).1
        rw [← h0] at a2; exact le_antisymm (a2.trans a3) a1
      have h3 := (hrun r).symm.trans ((congrArg _ h2).trans (hrun 0))
      exact .inl ⟨0, ⟨le_rfl, le_rfl⟩, (OnePoint.coe_injective h3).symm⟩
    · have h2 := hrun S
      rw [h0, ← N33_1FinHo.clock_one h, h.run 1 ⟨zero_le_one, le_rfl⟩] at h2
      unfold Stage.fromTime at h2
      rw [ite_eq_right (lt_irrefl _)] at h2
      unfold Stage.endPoint at h2
      rw [ite_eq_left hg.2.1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have h2 : ∀ S : ℝ≥0, 0 < S → Fits (β.path.part 0 (φ (N36_2Fin.usr S))) β S := fun S hS => by
    have ht := h1 S hS
    have hA := N53_2Fin.cut_part hg rfl ht
    refine ⟨hA, hg, hS, ?_⟩
    ext y
    by_cases hy : y ∈ H
    · rw [N50_2Fin.cut_sv hA hy, N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
      exact (N50_2Fin.stage_sv hβ h S hy).symm
    · exact iff_of_false (fun h1 => hy h1.1) fun h1 => hy ((QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1)
  refine ⟨fun S => φ (N36_2Fin.usr S), fun S hS => ⟨h1 S hS, h2 S hS⟩, fun S S' hS hlt => lt_of_le_of_ne (hmono hlt.le) fun e => ?_, fun t ht => ?_⟩
  · have e : φ (N36_2Fin.usr S) = φ (N36_2Fin.usr S') := e
    have a1 := (h2 S hS).cap
    have a2 := (h2 S' (hS.trans hlt)).cap
    rw [← e] at a2
    exact hlt.ne (a1.symm.trans a2)
  · obtain ⟨S, hS, -⟩ := N53_2Fin.time_of h ⟨ht.1.le, ht.2.le⟩ ht.2
    refine ⟨S, pos_iff_ne_zero.2 fun h0 => ?_, hS⟩
    rw [h0, show N36_2Fin.usr ((0 : ℝ≥0) : ℝ) = 0 by simp [N36_2Fin.usr], N33_1FinHo.clock_zero h] at hS
    exact ht.1.ne hS

/-- **The last growth is near the driver.** -/
theorem late_growth {b : Curve} {t δ : ℝ} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (hr : RayStart b) (hc : N48_4Fin.Chd b)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) : ∃ τ ∈ Ioo 0 t, ∀ y ∈ Icc ((b.part 0 t).endImage .left) ((b.part 0 t).endImage .right),
      δ ≤ |y - β.W ((b.part 0 t).halfCut.cap 1)| → (b.part 0 t).hydroChart (realPt y) ∈ (b.part 0 τ).trace := by
  obtain ⟨τ, h1, h2, h3⟩ := fits_all hg hb
  obtain ⟨T, hT, rfl⟩ := h3 t ht
  set ε := δ / 40 with hεd
  have hε : 0 < ε := by positivity
  have FA := (h1 T hT).2
  have hu := FA.dc
  obtain ⟨ρ, hρ, h4⟩ := Metric.continuousAt_iff.1 (hu.continuousAt (x := (T : ℝ))) (ε / 8) (by positivity)
  obtain ⟨S, hS0, hST, hS1, hS2⟩ : ∃ S : ℝ≥0, 0 < S ∧ S < T ∧ (T : ℝ) - S < ρ ∧ (T : ℝ) - S < (ε / 12) ^ 2 := by
    have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
    set m := min (min ρ ((ε / 12) ^ 2)) T / 2 with hm
    have hm0 : 0 < min (min ρ ((ε / 12) ^ 2)) T := by positivity
    have m1 := (min_le_left (min ρ ((ε / 12) ^ 2)) (T : ℝ)).trans (min_le_left _ _)
    have m2 := (min_le_left (min ρ ((ε / 12) ^ 2)) (T : ℝ)).trans (min_le_right _ _)
    have m3 := min_le_right (min ρ ((ε / 12) ^ 2)) (T : ℝ)
    refine ⟨⟨T - m, by linarith⟩, NNReal.coe_pos.1 (by show 0 < (T : ℝ) - m; linarith), NNReal.coe_lt_coe.1 (by show (T : ℝ) - m < T; linarith), ?_, ?_⟩
    · show (T : ℝ) - (T - m) < _; linarith
    · show (T : ℝ) - (T - m) < _; linarith
  have hST' : (0 : ℝ) < T - S := sub_pos.2 (by exact_mod_cast hST)
  have hosc : ∀ r ∈ Icc (S : ℝ) T, |β.toDrive.realDriver r - β.toDrive.realDriver T| < ε / 8 := fun r hr => by
    have := h4 (x := r) (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]; linarith [hr.1])
    rwa [Real.dist_eq] at this
  have hSS := hosc S ⟨le_rfl, by linarith⟩
  obtain ⟨hτ, FB⟩ := h1 S hS0
  have hC : fwdHull (fun r => β.toDrive.realDriver (S + r) - β.toDrive.realDriver S) ((T : ℝ) - S) ⊆ closedBall 0 ε := by
    refine (QuantumZipper.CaraR.fwdHull_subset_closedBall (by fun_prop) hST' (M := ε / 4) fun x hx => ?_).trans (closedBall_subset_closedBall ?_)
    · have := hosc (S + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [abs_lt] at this hSS
      rw [abs_le]; constructor <;> linarith [this.1, this.2, hSS.1, hSS.2]
    · have h6 : Real.sqrt ((T : ℝ) - S) ≤ ε / 12 := by
        rw [Real.sqrt_le_left (by positivity)]; exact hS2.le
      linarith
  refine ⟨τ S, ⟨hτ.1, h2 S T hS0 hST⟩, fun y hy hyδ => ?_⟩
  have CA := N53_2Fin.ccut_of hg hb hr hc ht
  have CB := N53_2Fin.ccut_of hg hb hr hc hτ
  have hW : β.W (((b.part 0 (τ T)).halfCut.cap 1)) = β.toDrive.realDriver T := by
    rw [FA.cap]; show _ = β.W (T : ℝ).toNNReal; rw [Real.toNNReal_coe]
  rw [hW] at hyδ
  obtain ⟨y', hy1, hy2⟩ := far_real FA FB hST.le hε hC (y := y) (by
    have := abs_sub_abs_le_abs_sub (y - β.toDrive.realDriver T) (y - β.toDrive.realDriver S)
    rw [show y - β.toDrive.realDriver T - (y - β.toDrive.realDriver S) = β.toDrive.realDriver S - β.toDrive.realDriver T by ring] at this
    linarith)
  have hvB := FB.cut.valid
  have hyc := CA.chart (y : ℂ) (by simp)
  show (b.part 0 (τ T)).hydroChart (pt (y : ℂ)) ∈ _
  rw [hyc, hy2]
  have hmid := CA.mid y hy
  rw [hy2] at hmid
  rw [Fc_eq] at hmid ⊢
  rcases (N29_8Fin.Fi_bdry hvB (t := 1) y').2.2 with h5 | h5
  swap
  · exact FB.cut.mem_track.1 h5
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Fi (vp (b.part 0 (τ S))) 1 y' = (x : ℂ) := ⟨_, Complex.ext rfl (by simp [h5])⟩
  rw [hx] at hmid hn
  have hx0 : x ≠ 0 := fun h => hn (by
    have h6 : (b.part 0 (τ S)).start = pt 0 := FB.cut.start
    rw [h, Complex.ofReal_zero, ← h6]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : Side, 0 < d.sign * x := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have hex : (vp (b.part 0 (τ S))).extent d 1 < d.sign * x := by
    rw [N53_2Fin.vp_extent]; exact not_le.1 fun h => hn ((CB.ray d x hd).2 h)
  obtain ⟨r, hr0, hrd⟩ := N29_4Fin.free hvB hex
  have hbv := N29_3R.tendsto_bv (hull hvB 1) (mapOut hvB 1) hr0 hrd
  have hyB := (N44_2Fin.free_edge hvB hex hx).1
  have hre : N29_3R.bv (Gf (vp (b.part 0 (τ S))) 1) x = (y' : ℂ) := by
    rw [hyB]; exact Complex.ext (by simp [N29_4Fin.Bv]) (by rw [N29_3R.im_bv (hull hvB 1) (mapOut hvB 1) hr0 hrd]; simp)
  rw [hre] at hbv
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hbv (ball_mem_nhds _ hε))
  -- a point of the later cut in the half-plane near `x`
  obtain ⟨v, hv, hvx⟩ := hmid
  obtain ⟨p, hpA, hpH, hpb⟩ : ∃ p : ℂ, pt p ∈ (b.part 0 (τ T)).trace ∧ 0 < p.im ∧ p ∈ ball (x : ℂ) (min r r') := by
    have k1 : (𝓝[{t | t ∈ unitInterval ∧ (b.part 0 (τ T)).run t ∈ half}] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (FA.cut.dns hv)
    have k2 : Tendsto (b.part 0 (τ T)).run (𝓝[{t | t ∈ unitInterval ∧ (b.part 0 (τ T)).run t ∈ half}] v) (𝓝 (pt (x : ℂ))) := by
      have := (N1_2.continuousOn_run (b.part 0 (τ T))) v hv
      rw [ContinuousWithinAt, show (b.part 0 (τ T)).run v = pt (x : ℂ) from hvx] at this
      exact this.mono_left (nhdsWithin_mono _ fun t ht => ht.1)
    have k3 : pt '' ball (x : ℂ) (min r r') ∈ 𝓝 (pt (x : ℂ)) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self (lt_min hr0 hr'), rfl⟩
    obtain ⟨t, ⟨p, hp, e⟩, ht1, ht2⟩ := ((k2.eventually k3).and (eventually_mem_nhdsWithin)).exists
    obtain ⟨p', hp', e'⟩ := ht2
    rw [← e] at e'
    obtain rfl := OnePoint.coe_injective e'
    exact ⟨p', ⟨t, ht1, e.symm⟩, hp', hp⟩
  have hpK : p ∈ Kf (vp (b.part 0 (τ T))) 1 := (N50_2Fin.cut_sv FA.cut hpH).2 fun h => (N53_1Fin.sv_off h).2 hpA
  have hpB : p ∉ Kf (vp (b.part 0 (τ S))) 1 := disjoint_left.1 hrd (ball_subset_ball (min_le_left _ _) hpb)
  have k4 := (between FA FB hST.le hC).2 ⟨p, ⟨hpK, hpB⟩, rfl⟩
  have k5 := hsub ⟨ball_subset_ball (min_le_right _ _) hpb, hpH⟩
  have k6 : ‖(y' : ℂ) - β.toDrive.realDriver S‖ < 2 * ε := by
    rw [mem_closedBall, dist_eq_norm] at k4
    rw [mem_preimage, mem_ball, dist_eq_norm, norm_sub_rev] at k5
    calc _ = ‖((y' : ℂ) - Gf (vp (b.part 0 (τ S))) 1 p) + (Gf (vp (b.part 0 (τ S))) 1 p - β.toDrive.realDriver S)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at k6
  linarith

end IGBlueprint.Lib.N53_3Fin.Me
