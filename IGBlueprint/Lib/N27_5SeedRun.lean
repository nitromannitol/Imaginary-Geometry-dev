import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N5_2P

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

/-- A run of a curve can be read on any continuous parametrization of it. -/
theorem runs_ofFun {D : Window} {Q : ℝ → Sph} (hQ : ContinuousOn Q unitInterval) {J : Curve}
    {x1 x2 : ℝ} (h1 : 0 < x1) (h12 : x1 < x2) (h2 : x2 < 1)
    (h0 : Q 0 ≠ Q x1) (hend : ∃ x ∈ Icc x2 1, Q x2 ≠ Q x) (hmap : MapsTo Q (Icc 0 x2) (onSphere D))
    (hdis : Disjoint (Q '' Ico 0 x1) J.trace) (hinj : InjOn Q (Icc x1 x2))
    (hpart : Curve.ofFun (fun u => Q (x1 + (x2 - x1) * u)) = J) :
    Runs D (Curve.ofFun Q) J := by
  set q : RawCurve := ⟨fun t => Q t, hQ.comp_continuous continuous_subtype_val Subtype.prop⟩
    with hq
  have hc : Curve.ofFun Q = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw (q := q) fun u => rfl
  have hx1 : x1 ∈ unitInterval := ⟨h1.le, (h12.trans h2).le⟩
  have hx2 : x2 ∈ unitInterval := ⟨(h1.trans h12).le, h2.le⟩
  have hqx : ∀ x ∈ unitInterval, q (projIcc 0 1 zero_le_one x) = Q x := by
    intro x hx
    rw [projIcc_of_mem zero_le_one hx]
    rfl
  have hL : 0 < Curve.clock q 1 := by
    rcases (N4_3Rep.clock_nonneg q 1).lt_or_eq with h | h
    · exact h
    exfalso
    have h3 : Curve.clock q ⟨x1, hx1⟩ = 0 :=
      le_antisymm ((N4_3Rep.clock_mono q (b := 1) hx1.2).trans h.symm.le)
        (N4_3Rep.clock_nonneg _ _)
    have h4 := N4_3Rep.eq_of_clock_eq q (a := ⟨0, unitInterval.zero_mem⟩)
      (b := ⟨x1, hx1⟩) h1.le (by
        rw [h3]
        exact N4_3Rep.clock_zero q)
    exact h0 h4
  have hr : ∀ x ∈ unitInterval, (Curve.ofRaw q).run (StrongMarkov.phr q x) = Q x := by
    intro x hx
    rw [StrongMarkov.run_phr hL, hqx x hx]
  have hphr : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, x < y → Q x ≠ Q y →
      StrongMarkov.phr q x < StrongMarkov.phr q y := by
    intro x hx y hy hxy hne
    refine lt_of_le_of_ne (StrongMarkov.monotone_phr q hxy.le) fun h => hne ?_
    rw [← hr x hx, ← hr y hy, h]
  have h12' : Q x1 ≠ Q x2 := fun h =>
    h12.ne (hinj (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h)
  have hs : 0 < StrongMarkov.phr q x1 := by
    have := hphr 0 unitInterval.zero_mem x1 hx1 h1 h0
    rwa [StrongMarkov.phr_zero hL] at this
  have hst : StrongMarkov.phr q x1 < StrongMarkov.phr q x2 := hphr x1 hx1 x2 hx2 h12 h12'
  have ht : StrongMarkov.phr q x2 < 1 := by
    obtain ⟨x, hx, hne⟩ := hend
    have hxI : x ∈ unitInterval := ⟨hx2.1.trans hx.1, hx.2⟩
    have h3 : x2 < x := lt_of_le_of_ne hx.1 fun h => hne (by rw [h])
    have h4 := hphr x2 hx2 x hxI h3 hne
    have h5 := StrongMarkov.monotone_phr q hx.2
    rw [StrongMarkov.phr_one hL] at h5
    exact h4.trans_le h5
  have himg : ∀ x ∈ unitInterval, ∀ y ∈ Icc 0 (StrongMarkov.phr q x),
      ∃ x' ∈ Icc 0 x, StrongMarkov.phr q x' = y := by
    intro x hx y hy
    have h := intermediate_value_Icc hx.1 (StrongMarkov.continuous_phr q).continuousOn
    rw [StrongMarkov.phr_zero hL] at h
    exact h hy
  rw [hc]
  refine ⟨_, _, hs, hst, ht, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x', hx', rfl⟩ := himg x2 hx2 y hy
    rw [hr x' ⟨hx'.1, hx'.2.trans hx2.2⟩]
    exact hmap hx'
  · refine hdis.mono_left ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x', hx', rfl⟩ := himg x1 hx1 y ⟨hy.1, hy.2.le⟩
    have hx'1 : x' < x1 := by
      refine lt_of_le_of_ne hx'.2 fun h => ?_
      rw [h] at hy
      exact lt_irrefl _ hy.2
    exact ⟨x', ⟨hx'.1, hx'1⟩, (hr x' ⟨hx'.1, hx'.2.trans hx1.2⟩).symm⟩
  · have hsur : ∀ y ∈ Icc (StrongMarkov.phr q x1) (StrongMarkov.phr q x2),
        ∃ x' ∈ Icc x1 x2, StrongMarkov.phr q x' = y := fun y hy =>
      intermediate_value_Icc h12.le (StrongMarkov.continuous_phr q).continuousOn hy
    intro y hy y' hy' he
    obtain ⟨a, ha, rfl⟩ := hsur y hy
    obtain ⟨b, hb, rfl⟩ := hsur y' hy'
    rw [hr a ⟨h1.le.trans ha.1, ha.2.trans h2.le⟩,
      hr b ⟨h1.le.trans hb.1, hb.2.trans h2.le⟩] at he
    rw [hinj ha hb he]
  · rw [StrongMarkov.part_ofRaw hL hx1 hx2 h12.le, ← hpart]
    refine N5_2.ofFun_congr fun u hu => ?_
    exact hqx _ (StrongMarkov.affine_mem hx1 hx2 h12.le hu)

/-- A helper merging into the receiver before `r` and staying clear of the piece records
that piece on every late code curve. -/
theorem helper_runs {U A : Window} {z : ℂ} {v : Ray} (hv : N27_1.Q025.Items.Transfer.regular U z v)
    {a0 : Passage} {k a r t b : ℝ} (har : a < r) (hrt : r < t) (htb : t < b)
    (ha0 : a0.freshInterval a b) (hc0 : ContinuousOn a0.pos (Icc a b))
    (hA : MapsTo a0.pos (Icc a b) (points A))
    {O : Set ℂ} (hOA : O ⊆ points A) (hOd : Disjoint O (a0.pos '' Icc r t))
    (hconf : a0.confinedHelper (Passage.ray U z v k 0) k a r b O) :
    ∀ᶠ n in atTop, Runs A ((Ray.code (around U z) v n).map (translate z)) (a0.piece r t) := by
  obtain ⟨s, hs, t', ht', w, hw, htw, hO, hag, hfr, -⟩ := hconf
  set h := Passage.ray U z v k 0 with hh
  have hz := hv.1
  have hcons := hv.2.1
  have hreg := hv.2.2.1
  have hord := N27_1.StageOrder hz hcons hreg
  have hsb : s < b := hs.2.trans (hrt.trans htb)
  have hab : a < b := hs.1.trans hsb
  have hwI : w ∈ h.I := hfr.2.1 (right_mem_Icc.2 htw.le)
  -- the positions of the helper on its live times
  have hstage : ∀ n y, y ≤ Ray.endTime (around U z) v n → y ∈ h.I ∧ h.pos y = (v n).η y + z := by
    intro n y hy
    have hyI : y ∈ h.I := ⟨n, hy⟩
    refine ⟨hyI, ?_⟩
    rw [N27_1.Q025.Items.Transfer.passage_pos hv hyI,
      N27_1.Q025.Items.Transfer.atPoint_stage hv hy]
  have hIdown : ∀ y ∈ h.I, ∀ y' ≤ y, y' ∈ h.I := by
    rintro y ⟨n, hn⟩ y' hy'
    exact ⟨n, hy'.trans hn⟩
  have hcont : ContinuousOn h.pos (Icc t' w) := by
    obtain ⟨n, hn⟩ : w ∈ h.I := hwI
    have hη : Continuous (v n).η := (hreg n).1.1.2
    have hη' : Continuous fun y => (v n).η y + z := hη.add continuous_const
    refine hη'.continuousOn.congr fun y hy => ?_
    exact (hstage n y (hy.2.trans hn)).2
  have hmov : N27_3.Moving h t' w := fun y hy => (hfr.2.2 y hy).1
  have hinj0 : InjOn a0.pos (Icc a b) := N27_3.injOn_of_fresh ha0.2.1 ha0.2.2
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1.le
  obtain ⟨φ, hφ⟩ := N27_3.corr_of_piece_eq hsb htw (hc0.mono hsub) (hinj0.mono hsub)
    hcont hmov hag.1
  have hrI : r ∈ Icc s b := ⟨hs.2.le, (hrt.trans htb).le⟩
  have htI : t ∈ Icc s b := ⟨(hs.2.trans hrt).le, htb.le⟩
  have hφrt : φ r < φ t := hφ.mono hrI htI hrt
  have hφm := hφ.maps hsb.le
  have hφrw : φ r ∈ Icc t' w := hφm hrI
  have hφtw : φ t ∈ Icc t' w := hφm htI
  have hφtlt : φ t < w := hφ.right ▸ hφ.mono htI (right_mem_Icc.2 hsb.le) htb
  -- the helper starts in `O`
  have hzO : z ∈ O := by
    refine hO ?_
    obtain ⟨n, hn⟩ : t' ∈ h.I := ht'
    have hlim : Tendsto (fun y => (v n).η y + z) atBot (𝓝 z) := by
      simpa using (hreg n).2.add_const z
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot t'] with y hy
    have h1 := hstage n y (hy.trans hn)
    exact ⟨y, ⟨h1.1, hy⟩, h1.2⟩
  have hzA : z ∈ points A := hOA hzO
  have hzr : z ∉ a0.pos '' Icc r t := Set.disjoint_left.1 hOd hzO
  -- late stages
  obtain ⟨n0, hn0⟩ : w ∈ h.I := hwI
  have hmono : StrictMono (Ray.endTime (around U z) v) :=
    strictMono_nat_of_lt_succ fun m => (hord m).1
  filter_upwards [eventually_gt_atTop n0] with n hn
  set T := Ray.endTime (around U z) v n with hT
  have hwT : w < T := hn0.trans_lt (hmono hn)
  have hst := (hcons n).1
  have hPR : v n ∈ N22_1.PrefixRegular := N22_1.prefixRegular_of_cont (hreg n).1 (hreg n).2
  set Q : ℝ → Sph := fun x => translate z (N22_1.prefixFun (v n) T x) with hQ
  have htr : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous
  have hQc : Continuous Q := htr.comp (N22_1.continuous_prefixFun hPR T)
  have hcode : (Ray.code (around U z) v n).map (translate z) = Curve.ofFun Q := by
    have h1 : Ray.code (around U z) v n = Curve.ofFun (N22_1.prefixFun (v n) T) := rfl
    rw [h1, N5_2.map_ofFun (N22_1.continuous_prefixFun hPR T).continuousOn htr]
    rfl
  have hQ0 : Q 0 = pt z := by
    show translate z (N22_1.prefixFun (v n) T 0) = pt z
    rw [N22_1.prefixFun, if_pos le_rfl]
    show pt (0 + z) = pt z
    rw [zero_add]
  have hQpos : ∀ x, 0 < x → T + Real.log x ≤ T → Q x = pt (h.pos (T + Real.log x)) := by
    intro x hx hle
    show translate z (N22_1.prefixFun (v n) T x) = _
    rw [N22_1.prefixFun, if_neg (not_le.2 hx), (hstage n _ hle).2]
    rfl
  set X : ℝ → ℝ := fun y => Real.exp (y - T) with hX
  have hlogX : ∀ y, T + Real.log (X y) = y := fun y => by
    simp only [hX, Real.log_exp]
    ring
  have hQX : ∀ y ≤ T, Q (X y) = pt (h.pos y) := by
    intro y hy
    rw [hQpos (X y) (Real.exp_pos _) (by rw [hlogX]; exact hy), hlogX]
  have hXlog : ∀ x, 0 < x → X (T + Real.log x) = x := fun x hx => by
    simp only [hX]
    rw [add_sub_cancel_left, Real.exp_log hx]
  have hlog_le : ∀ x y, 0 < x → x ≤ X y → T + Real.log x ≤ y := by
    intro x y hx hxy
    have := Real.log_le_log hx hxy
    rw [hX, Real.log_exp] at this
    linarith
  have hφrT : φ r ≤ T := (hφrw.2.trans hwT.le)
  have hφtT : φ t ≤ T := (hφtw.2.trans hwT.le)
  have hpos_r : h.pos (φ r) = a0.pos r := (hφ.pos r hrI).symm
  have hA1 : MapsTo Q (Icc 0 (X (φ t))) (onSphere A) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, hQ0]
      exact ⟨z, hzA, rfl⟩
    have hyt := hlog_le x (φ t) h0 hx.2
    have hyT := hyt.trans hφtT
    rw [hQpos x h0 hyT]
    refine ⟨_, ?_, rfl⟩
    set y := T + Real.log x with hy
    rcases le_or_gt y t' with hyc | hyc
    · exact hOA (hO (subset_closure ⟨y, ⟨(hstage n y hyT).1, hyc⟩, rfl⟩))
    · obtain ⟨x', hx', hxy⟩ := hφ.onto ⟨hyc.le, hyt.trans hφtw.2⟩
      have hx't : x' ≤ t := (hφ.mono.le_iff_le hx' htI).1 (hxy.le.trans hyt)
      rw [← hxy, ← hφ.pos x' hx']
      exact hA (hsub hx')
  have hD : Disjoint (Q '' Ico 0 (X (φ r))) (a0.piece r t).trace := by
    have hpc : ContinuousOn (fun u => pt (a0.pos (r + (t - r) * u))) unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (hc0.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun u hu => ?_)
      have h1 := mul_le_of_le_one_right (sub_pos.2 hrt).le hu.2
      have h2 := mul_nonneg (sub_pos.2 hrt).le hu.1
      exact ⟨by linarith [show r + (t - r) * u = r + (t - r) * u from rfl], by
        show r + (t - r) * u ≤ b
        linarith⟩
    have htrace : (a0.piece r t).trace ⊆ (fun c : ℂ => pt c) '' (a0.pos '' Icc r t) := by
      rw [show a0.piece r t = Curve.ofFun (fun u => pt (a0.pos (r + (t - r) * u))) from rfl,
        N5_2.trace_ofFun hpc]
      rintro _ ⟨u, hu, rfl⟩
      have h1 := mul_le_of_le_one_right (sub_pos.2 hrt).le hu.2
      have h2 := mul_nonneg (sub_pos.2 hrt).le hu.1
      exact ⟨_, ⟨_, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    refine Set.disjoint_left.2 fun p hp hpJ => ?_
    obtain ⟨c, hc, rfl⟩ := htrace hpJ
    obtain ⟨x, hx, hxp⟩ := hp
    have hne : c ∉ O := fun hcO => Set.disjoint_left.1 hOd hcO hc
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, hQ0] at hxp
      exact hne (OnePoint.coe_injective hxp ▸ hzO)
    have hyr := hlog_le x (φ r) h0 hx.2.le
    have hyr' : T + Real.log x < φ r := by
      refine lt_of_le_of_ne hyr fun he => ?_
      have := hXlog x h0
      rw [he] at this
      exact hx.2.ne this.symm
    have hyT := hyr.trans hφrT
    rw [hQpos x h0 hyT] at hxp
    have hcy : h.pos (T + Real.log x) = c := OnePoint.coe_injective hxp
    set y := T + Real.log x with hy
    rcases le_or_gt y t' with hyc | hyc
    · exact hne (hO (subset_closure ⟨y, ⟨(hstage n y hyT).1, hyc⟩, hcy⟩))
    · obtain ⟨x', hx', hxy⟩ := hφ.onto ⟨hyc.le, hyr.trans hφrw.2⟩
      have hx'r : x' < r := (hφ.mono.lt_iff_lt hx' hrI).1 (hxy.trans_lt hyr')
      obtain ⟨d, hd, hdc⟩ := hc
      have : d = x' := by
        refine hinj0 ⟨har.le.trans hd.1, hd.2.trans htb.le⟩ (hsub hx') ?_
        rw [hdc, hφ.pos x' hx', hxy, hcy]
      linarith [hd.1]
  have hXmem : ∀ x ∈ Icc (X (φ r)) (X (φ t)), ∃ x' ∈ Icc r t, φ x' = T + Real.log x := by
    intro x hx
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hx.1
    have h1 : φ r ≤ T + Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx.1
      rw [Real.log_exp] at this
      linarith
    have h2 := hlog_le x (φ t) hx0 hx.2
    have hsubrt : Icc r t ⊆ Icc s b := Icc_subset_Icc hs.2.le htb.le
    exact intermediate_value_Icc hrt.le (hφ.cont.mono hsubrt) ⟨h1, h2⟩
  have hinjQ : InjOn Q (Icc (X (φ r)) (X (φ t))) := by
    intro x hx y hy he
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hx.1
    have hy0 : 0 < y := (Real.exp_pos _).trans_le hy.1
    obtain ⟨x', hx', hxx⟩ := hXmem x hx
    obtain ⟨y', hy', hyy⟩ := hXmem y hy
    have hsubrt : Icc r t ⊆ Icc s b := Icc_subset_Icc hs.2.le htb.le
    have hxT : T + Real.log x ≤ T := (hlog_le x _ hx0 hx.2).trans hφtT
    have hyT : T + Real.log y ≤ T := (hlog_le y _ hy0 hy.2).trans hφtT
    rw [hQpos x hx0 hxT, hQpos y hy0 hyT, ← hxx, ← hyy,
      ← hφ.pos x' (hsubrt hx'), ← hφ.pos y' (hsubrt hy')] at he
    have h1 : x' = y' := hinj0 (hsub (hsubrt hx')) (hsub (hsubrt hy'))
      (OnePoint.coe_injective he)
    have h2 : T + Real.log x = T + Real.log y := by rw [← hxx, ← hyy, h1]
    rw [← hXlog x hx0, ← hXlog y hy0, h2]
  have hXlt : X (φ r) < X (φ t) := Real.exp_lt_exp.2 (by linarith)
  have hpart : Curve.ofFun (fun u => Q (X (φ r) + (X (φ t) - X (φ r)) * u)) = a0.piece r t := by
    have hcorr : N27_3.Corr a0 h r t (φ r) (φ t) φ := by
      have hsubrt : Icc r t ⊆ Icc s b := Icc_subset_Icc hs.2.le htb.le
      exact ⟨hφ.mono.mono hsubrt, hφ.cont.mono hsubrt, rfl, rfl,
        intermediate_value_Icc hrt.le (hφ.cont.mono hsubrt), fun x hx => hφ.pos x (hsubrt hx)⟩
    have hsubw : Icc (φ r) (φ t) ⊆ Icc t' w := Icc_subset_Icc hφrw.1 hφtw.2
    have hc0rt : ContinuousOn a0.pos (Icc r t) := hc0.mono (Icc_subset_Icc har.le htb.le)
    rw [N27_3.piece_eq_of_corr hrt hφrt hcorr hc0rt (hcont.mono hsubw)]
    set F : ℝ → Sph := fun u => pt (h.pos (φ r + (φ t - φ r) * u)) with hF
    have hmemF : ∀ u ∈ unitInterval, φ r + (φ t - φ r) * u ∈ Icc (φ r) (φ t) := by
      intro u hu
      have h1 := mul_le_of_le_one_right (sub_pos.2 hφrt).le hu.2
      have h2 := mul_nonneg (sub_pos.2 hφrt).le hu.1
      exact ⟨by linarith, by linarith⟩
    have hFc : ContinuousOn F unitInterval :=
      OnePoint.continuous_coe.comp_continuousOn ((hcont.mono hsubw).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmemF)
    set x1 := X (φ r) with hx1
    set x2 := X (φ t) with hx2
    have hx1p : 0 < x1 := Real.exp_pos _
    have haff : ∀ u ∈ unitInterval, x1 + (x2 - x1) * u ∈ Icc x1 x2 := by
      intro u hu
      have h1 := mul_le_of_le_one_right (sub_pos.2 hXlt).le hu.2
      have h2 := mul_nonneg (sub_pos.2 hXlt).le hu.1
      exact ⟨by linarith, by linarith⟩
    set g : ℝ → ℝ := fun u => (T + Real.log (x1 + (x2 - x1) * u) - φ r) / (φ t - φ r) with hg
    have hlx1 : T + Real.log x1 = φ r := hlogX _
    have hlx2 : T + Real.log x2 = φ t := hlogX _
    have hgb : ∀ u ∈ unitInterval, φ r ≤ T + Real.log (x1 + (x2 - x1) * u) ∧
        T + Real.log (x1 + (x2 - x1) * u) ≤ φ t := by
      intro u hu
      have h1 := haff u hu
      have h2 := Real.log_le_log hx1p h1.1
      have h3 := Real.log_le_log (hx1p.trans_le h1.1) h1.2
      exact ⟨by linarith, by linarith⟩
    have hmapg : ∀ u ∈ unitInterval, g u ∈ unitInterval := fun u hu =>
      ⟨div_nonneg (by linarith [(hgb u hu).1]) (sub_pos.2 hφrt).le,
        (div_le_one (sub_pos.2 hφrt)).2 (by linarith [(hgb u hu).2])⟩
    have hgc : ContinuousOn g unitInterval := by
      refine ContinuousOn.div_const (ContinuousOn.sub (continuousOn_const.add
        (ContinuousOn.log (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun u hu => (hx1p.trans_le (haff u hu).1).ne')) continuousOn_const) _
    have hgm : MonotoneOn g unitInterval := by
      intro u hu u' hu' huu
      have h1 : x1 + (x2 - x1) * u ≤ x1 + (x2 - x1) * u' :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left huu (sub_pos.2 hXlt).le)
      have h2 := Real.log_le_log (hx1p.trans_le (haff u hu).1) h1
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hφrt).le
    have hg0 : g 0 = 0 := by
      simp only [hg, mul_zero, add_zero, hlx1, sub_self, zero_div]
    have hg1 : g 1 = 1 := by
      have : x1 + (x2 - x1) * 1 = x2 := by ring
      simp only [hg, this, hlx2]
      exact div_self (sub_pos.2 hφrt).ne'
    have hFg : Curve.ofFun (fun u => Q (x1 + (x2 - x1) * u)) = Curve.ofFun (F ∘ g) := by
      refine N5_2.ofFun_congr fun u hu => ?_
      have h1 := haff u hu
      have hxp : 0 < x1 + (x2 - x1) * u := hx1p.trans_le h1.1
      have hle : T + Real.log (x1 + (x2 - x1) * u) ≤ T := (hgb u hu).2.trans hφtT
      rw [hQpos _ hxp hle]
      show pt (h.pos (T + Real.log (x1 + (x2 - x1) * u))) = pt (h.pos (φ r + (φ t - φ r) * g u))
      congr 2
      have : (φ t - φ r) * g u = T + Real.log (x1 + (x2 - x1) * u) - φ r := by
        simp only [hg]
        exact mul_div_cancel₀ _ (sub_pos.2 hφrt).ne'
      rw [this]
      ring
    rw [hFg, StrongMarkov.ofFun_comp' hFc hmapg hgc hgm hg0 hg1]
    rfl
  have hXI : X (φ t) < 1 := by
    rw [hX]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have h01 : Q 0 ≠ Q (X (φ r)) := by
    rw [hQ0, hQX _ hφrT, hpos_r]
    intro he
    exact hzr ⟨r, left_mem_Icc.2 hrt.le, (OnePoint.coe_injective he).symm⟩
  have hend : Q (X (φ t)) ≠ Q 1 := by
    have h1 : Q 1 = Q (X T) := by
      simp only [hX, sub_self, Real.exp_zero]
    rw [h1, hQX _ hφtT, hQX _ le_rfl, (hstage n _ hφtT).2, (hstage n _ le_rfl).2]
    intro he
    have h2 := add_right_cancel (OnePoint.coe_injective he)
    have hin : (v n).η (φ t) ∈ points (exhauster (around U z) n) :=
      hst.2.1 _ (show φ t < (v n).exitTime (exhauster (around U z) n) from
        hφtlt.trans hwT)
    exact hst.1 (show (v n).η ((v n).exitTime (exhauster (around U z) n)) ∈
      points (exhauster (around U z) n) from h2 ▸ hin)
  rw [hcode]
  exact runs_ofFun hQc.continuousOn (Real.exp_pos _) hXlt hXI h01 ⟨1, ⟨hXI.le, le_rfl⟩, hend⟩ hA1 hD hinjQ hpart

end IGBlueprint.Lib.N27_5
