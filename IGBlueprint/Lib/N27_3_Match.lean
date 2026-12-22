import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_3_LineFlow
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N6_3MergeTrace
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N4_6Lifted

/-! Node 27.3: at an oriented gate contact with zero gap the two lines agree afterwards.
The two index integers of the contact agree, so the two argument lifts agree at the contact,
and flow line merging gives a common continuation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Arguments -/

theorem argOf_sub {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ j : ℤ, x - y = j * fullTurn := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx.1
  have h : cis x = cis y := mul_left_cancel₀ hn (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  unfold fullTurn
  linarith

theorem argOf_mul {x y : ℝ} {z w : ℂ} (hx : ArgOf x z) (hy : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
  have h : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  calc z * w = ((‖z‖ : ℂ) * cis x) * ((‖w‖ : ℂ) * cis y) := by rw [← hx.2, ← hy.2]
    _ = (‖z * w‖ : ℂ) * cis (x + y) := by
      rw [norm_mul, h]
      push_cast
      ring

theorem halfArg_eq (e : Side) {w : ℂ} (hw : w ≠ 0) (him : 0 ≤ e.sign * w.im) :
    Flattening.halfArg e w = e.sign * Real.arccos (w.re / ‖w‖) := by
  cases e
  · have h1 : 0 ≤ (starRingEnd ℂ w).im := by
      simp [Side.sign] at him ⊢
      linarith
    have h2 : starRingEnd ℂ w ≠ 0 := by simpa using hw
    have h := Complex.arg_of_im_nonneg_of_ne_zero h1 h2
    rw [Complex.conj_re, Complex.norm_conj] at h
    have e1 : Flattening.halfArg .left w = -(starRingEnd ℂ w).arg := by
      unfold Flattening.halfArg Side.select
      rw [if_pos rfl]
      rfl
    rw [e1, h]
    simp [Side.sign]
  · have h1 : 0 ≤ w.im := by simpa [Side.sign] using him
    have e1 : Flattening.halfArg .right w = w.arg := by
      unfold Flattening.halfArg Side.select
      rw [if_neg (by simp)]
    rw [e1, Complex.arg_of_im_nonneg_of_ne_zero h1 hw]
    simp [Side.sign]

theorem argOf_halfArg (e : Side) {w : ℂ} (hw : w ≠ 0) (him : 0 ≤ e.sign * w.im) :
    ArgOf (e.sign * Real.arccos (w.re / ‖w‖)) w := by
  refine ⟨hw, ?_⟩
  cases e
  · have h1 : 0 ≤ (starRingEnd ℂ w).im := by
      simp [Side.sign] at him ⊢
      linarith
    have h2 : starRingEnd ℂ w ≠ 0 := by simpa using hw
    have h := Complex.arg_of_im_nonneg_of_ne_zero h1 h2
    rw [Complex.conj_re, Complex.norm_conj] at h
    have e2 := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ w))
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_conj, Complex.norm_conj] at e2
    have e3 : Side.left.sign * Real.arccos (w.re / ‖w‖) = -(starRingEnd ℂ w).arg := by
      rw [h]
      simp [Side.sign]
    rw [e3]
    unfold cis
    rw [Complex.ofReal_neg, neg_mul, ← mul_neg]
    exact e2.symm
  · have h1 : 0 ≤ w.im := by simpa [Side.sign] using him
    have e3 : Side.right.sign * Real.arccos (w.re / ‖w‖) = w.arg := by
      rw [Complex.arg_of_im_nonneg_of_ne_zero h1 hw]
      simp [Side.sign]
    rw [e3]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm

theorem convex_below {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 < p.2} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · exact hI hx.1 hy.1 ha hb hab
  · exact hJ hx.2.1 hy.2.1 ha hb hab
  · have h1 : x.1 - x.2 ∈ Iio (0 : ℝ) := sub_neg.2 hx.2.2
    have h2 : y.1 - y.2 ∈ Iio (0 : ℝ) := sub_neg.2 hy.2.2
    have h := convex_Iio (𝕜 := ℝ) (0 : ℝ) h1 h2 ha hb hab
    simp only [mem_Iio, smul_eq_mul, mul_sub] at h
    show a * x.1 + b * y.1 < a * x.2 + b * y.2
    linarith

/-! ### Two passages -/

/-- Two passages with equal offsets and equal index at the contact, the second following the
first as a point set, agree after the contact with their argument lifts. -/
theorem matchedOut_of_follow {a b : Passage} {f : Flattening} {e : Side} {k s t u : ℝ} {m : ℤ}
    {ψ : ℝ → ℝ} (haI : a.I = Ioo 0 1) (hbI : b.I = Ioo 0 1)
    (hA : liftedSecants (Ico 0 1) a.pos a.arg) (hB : liftedSecants (Ico 0 1) b.pos b.arg)
    (hBi : InjOn b.pos (Ico 0 1)) (hBc : ContinuousOn b.pos (Ico 0 1))
    (hoff : a.offset = b.offset)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : a.pos s = b.pos t)
    (hf : f.straight a s) (hside : f.fromSide e b t) (hbr : f.branches e a b s t m m)
    (hu : u ∈ Ioo s 1) (hψu1 : ψ u < 1)
    (hψm : StrictMonoOn ψ (Icc s u)) (hψc : ContinuousOn ψ (Icc s u))
    (hψs : ψ s = t)
    (hψ : ∀ x ∈ Icc s u, b.pos (ψ x) = a.pos x) :
    a.matchedOut b k s t := by
  obtain ⟨⟨hL, hLarg⟩, h0, N, hN, hmono, him⟩ := hf
  -- a short arc of the first passage, straight and with the branch value
  have hS : ∀ᶠ x in 𝓝[>] s, x ∈ N ∧ f.angle a s x = fullTurn * m :=
    Filter.Eventually.and (show ∀ᶠ x in 𝓝[>] s, x ∈ N from mem_nhdsWithin_of_mem_nhds hN) hbr.1
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hS
  set u' := min u c with hu'def
  have hsu' : s < u' := lt_min hu.1 hc
  have hu'u : u' ≤ u := min_le_left _ _
  have hu'1 : u' < 1 := hu'u.trans_lt hu.2
  have hsub' : Ioc s u' ⊆ Ioc s c := Ioc_subset_Ioc_right (min_le_right _ _)
  have hIcc : Icc s u' ⊆ Icc s u := Icc_subset_Icc_right hu'u
  have hsmem : s ∈ Icc s u' := left_mem_Icc.2 hsu'.le
  have hu'mem : u' ∈ Icc s u' := right_mem_Icc.2 hsu'.le
  set q₀ := ψ u' with hq0def
  have htq0 : t < q₀ := by
    rw [← hψs]
    exact hψm (hIcc hsmem) (hIcc hu'mem) hsu'
  have hq01 : q₀ < 1 := by
    refine lt_of_le_of_lt ?_ hψu1
    exact hψm.monotoneOn (hIcc hu'mem) (right_mem_Icc.2 hu.1.le) hu'u
  have hψI : ∀ x ∈ Icc s u', ψ x ∈ Icc t q₀ := by
    intro x hx
    constructor
    · rw [← hψs]
      exact hψm.monotoneOn (hIcc hsmem) (hIcc hx) hx.1
    · exact hψm.monotoneOn (hIcc hx) (hIcc hu'mem) hx.2
  have hFat : f.F (b.pos t) = 0 := by rw [← hst]; exact h0
  have hreal : ∀ q ∈ Ioc t q₀, (f.F (b.pos q)).im = 0 ∧ 0 < (f.F (b.pos q)).re := by
    intro q hq
    have hq' : q ∈ Icc (ψ s) (ψ u') := by rw [hψs]; exact ⟨hq.1.le, hq.2⟩
    obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hsu'.le (hψc.mono hIcc) hq'
    have hsr : s < r := by
      refine lt_of_le_of_ne hr.1 fun h => ?_
      rw [← h, hψs] at hrq
      exact hq.1.ne hrq
    have hrN : r ∈ N := (hsub (hsub' ⟨hsr, hr.2⟩)).1
    have e1 : b.pos q = a.pos r := by rw [← hrq]; exact hψ r (hIcc hr)
    rw [e1]
    refine ⟨him r hrN, ?_⟩
    have h1 := hmono (mem_of_mem_nhds hN) hrN hsr
    simp only [h0, Complex.zero_re] at h1
    exact h1
  -- a time before the contact on the second passage
  have hE : ∀ᶠ x in 𝓝[<] t,
      f.angle b x t = Flattening.halfArg e (-f.F (b.pos x)) + fullTurn * m ∧
        0 ≤ f.height e b x := Filter.Eventually.and hbr.2 hside.1
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hE
  set p := (max l 0 + t) / 2 with hpdef
  have hmax : max l 0 < t := max_lt hl ht.1
  have hp0 : 0 < p := by
    have h1 := le_max_right l 0
    have h2 := ht.1
    rw [hpdef]
    linarith
  have hpt : p < t := by rw [hpdef]; linarith
  have hlp : l ≤ p := by
    have h1 := le_max_left l 0
    rw [hpdef]
    linarith
  -- the region of secants crossing the contact
  set D : Set (ℝ × ℝ) := {z | z.1 ∈ Icc p t ∧ z.2 ∈ Icc t q₀ ∧ z.1 < z.2} with hDdef
  have hD01 : ∀ z ∈ D, z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨hp0.le.trans hz.1.1, hz.1.2.trans_lt ht.2⟩,
      ⟨ht.1.le.trans hz.2.1.1, hz.2.1.2.trans_lt hq01⟩⟩
  set w : ℝ × ℝ → ℂ := fun z => f.F (b.pos z.2) - f.F (b.pos z.1) with hwdef
  have hne : ∀ z ∈ D, b.pos z.1 ≠ b.pos z.2 := fun z hz h =>
    hz.2.2.ne (hBi (hD01 z hz).1 (hD01 z hz).2 h)
  have hw0 : ∀ z ∈ D, w z ≠ 0 := fun z hz h =>
    hne z hz (f.F.injective (sub_eq_zero.1 h).symm)
  have himq : ∀ q ∈ Icc t q₀, (f.F (b.pos q)).im = 0 := by
    intro q hq
    rcases hq.1.eq_or_lt with h | h
    · rw [← h, hFat, Complex.zero_im]
    · exact (hreal q ⟨h, hq.2⟩).1
  have hheight : ∀ x ∈ Icc p t, 0 ≤ f.height e b x := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · simp [Flattening.height, h, hFat]
    · exact (hlsub ⟨hlp.trans hx.1, h⟩).2
  have hwim : ∀ z ∈ D, 0 ≤ e.sign * (w z).im := by
    intro z hz
    have h1 := hheight z.1 hz.1
    have h2 := himq z.2 hz.2.1
    unfold Flattening.height at h1
    simp only [hwdef, Complex.sub_im, h2, zero_sub, mul_neg]
    linarith
  set Φ : ℝ × ℝ → ℝ := fun z => b.arg z.1 z.2 + f.L (b.pos z.1) (b.pos z.2) with hΦdef
  set H₀ : ℝ × ℝ → ℝ := fun z => e.sign * Real.arccos ((w z).re / ‖w z‖) with hHdef
  have hΦarg : ∀ z ∈ D, ArgOf (Φ z) (w z) := by
    intro z hz
    have h1 := hB.2 (z.1, z.2) ⟨(hD01 z hz).1, (hD01 z hz).2, hz.2.2⟩
    have h2 := (hLarg (b.pos z.1) (mem_univ _) (b.pos z.2) (mem_univ _) (hne z hz)).1
    have h3 := argOf_mul h1 h2
    have h4 : b.pos z.2 - b.pos z.1 ≠ 0 := sub_ne_zero.2 (hne z hz).symm
    rwa [mul_div_cancel₀ _ h4] at h3
  have hsec : D ⊆ secantDomain (Ico (0 : ℝ) 1) := fun z hz =>
    ⟨(hD01 z hz).1, (hD01 z hz).2, hz.2.2⟩
  have hb1 : ContinuousOn (fun z : ℝ × ℝ => b.pos z.1) D :=
    hBc.comp continuous_fst.continuousOn fun z hz => (hD01 z hz).1
  have hb2 : ContinuousOn (fun z : ℝ × ℝ => b.pos z.2) D :=
    hBc.comp continuous_snd.continuousOn fun z hz => (hD01 z hz).2
  have hΦc : ContinuousOn Φ D := by
    refine ContinuousOn.add (hB.1.mono hsec) ?_
    exact hL.comp (hb1.prodMk hb2) fun z hz => ⟨mem_univ _, mem_univ _, hne z hz⟩
  have hwc : ContinuousOn w D :=
    (f.F.continuous.comp_continuousOn hb2).sub (f.F.continuous.comp_continuousOn hb1)
  have hHc : ContinuousOn H₀ D := by
    refine continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn ?_)
    exact (Complex.continuous_re.comp_continuousOn hwc).div hwc.norm
      fun z hz => norm_ne_zero_iff.2 (hw0 z hz)
  have hconst : ∀ z ∈ D, ∀ z' ∈ D, Φ z - H₀ z = Φ z' - H₀ z' := by
    intro z hz z' hz'
    exact N29_1.connected_turn_constant (d := fun z => Φ z - H₀ z)
      (convex_below (convex_Icc p t) (convex_Icc t q₀)).isPreconnected (hΦc.sub hHc)
      (fun x hx => argOf_sub (hΦarg x hx) (argOf_halfArg e (hw0 x hx) (hwim x hx))) hz hz'
  have hpD : (p, t) ∈ D := ⟨⟨le_rfl, hpt.le⟩, ⟨le_rfl, htq0.le⟩, hpt⟩
  have hbase : Φ (p, t) - H₀ (p, t) = fullTurn * m := by
    have h1 := (hlsub (show p ∈ Ico l t from ⟨hlp, hpt⟩)).1
    have e1 : w (p, t) = -f.F (b.pos p) := by simp [hwdef, hFat]
    have h2 : Flattening.halfArg e (-f.F (b.pos p)) = H₀ (p, t) := by
      rw [← e1]
      exact halfArg_eq e (hw0 _ hpD) (hwim _ hpD)
    rw [h2] at h1
    have h3 : Φ (p, t) = f.angle b p t := rfl
    linarith
  have hfwd : ∀ q ∈ Ioc t q₀, b.arg t q + f.L (b.pos t) (b.pos q) = fullTurn * m := by
    intro q hq
    have hzD : (t, q) ∈ D := ⟨⟨hpt.le, le_rfl⟩, ⟨hq.1.le, hq.2⟩, hq.1⟩
    have e1 : w (t, q) = f.F (b.pos q) := by simp [hwdef, hFat]
    obtain ⟨hi, hr⟩ := hreal q hq
    have e2 : ‖f.F (b.pos q)‖ = (f.F (b.pos q)).re := by
      have h1 : f.F (b.pos q) = ((f.F (b.pos q)).re : ℂ) :=
        Complex.ext (by simp) (by simp [hi])
      conv_lhs => rw [h1]
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h0H : H₀ (t, q) = 0 := by
      simp only [hHdef, e1, e2, div_self hr.ne', Real.arccos_one, mul_zero]
    have h := hconst (t, q) hzD (p, t) hpD
    rw [hbase, h0H, sub_zero] at h
    exact h
  -- the two lifts agree at the contact, hence on the whole common arc
  have hstart : ∀ r ∈ Ioc s u', a.arg s r = b.arg t (ψ r) := by
    intro r hr
    have hrI : r ∈ Icc s u' := ⟨hr.1.le, hr.2⟩
    have h1 : f.angle a s r = fullTurn * m := (hsub (hsub' hr)).2
    have hq : ψ r ∈ Ioc t q₀ := by
      refine ⟨?_, (hψI r hrI).2⟩
      rw [← hψs]
      exact hψm (hIcc hsmem) (hIcc hrI) hr.1
    have h2 := hfwd (ψ r) hq
    have e1 : b.pos (ψ r) = a.pos r := hψ r (hIcc hrI)
    rw [e1, ← hst] at h2
    unfold Flattening.angle at h1
    linarith
  set D' : Set (ℝ × ℝ) := {z | z.1 ∈ Icc s u' ∧ z.2 ∈ Icc s u' ∧ z.1 < z.2} with hD'def
  have h01 : ∀ x ∈ Icc s u', x ∈ Ico (0 : ℝ) 1 := fun x hx =>
    ⟨hs.1.le.trans hx.1, hx.2.trans_lt hu'1⟩
  have hψ01 : ∀ x ∈ Icc s u', ψ x ∈ Ico (0 : ℝ) 1 := fun x hx =>
    ⟨ht.1.le.trans (hψI x hx).1, (hψI x hx).2.trans_lt hq01⟩
  have hsec' : D' ⊆ secantDomain (Ico (0 : ℝ) 1) := fun z hz =>
    ⟨h01 _ hz.1, h01 _ hz.2.1, hz.2.2⟩
  have hψmaps : ∀ z ∈ D', (ψ z.1, ψ z.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun z hz =>
    ⟨hψ01 _ hz.1, hψ01 _ hz.2.1, hψm (hIcc hz.1) (hIcc hz.2.1) hz.2.2⟩
  set Δ : ℝ × ℝ → ℝ := fun z => a.arg z.1 z.2 - b.arg (ψ z.1) (ψ z.2) with hΔdef
  have hΔc : ContinuousOn Δ D' := by
    refine ContinuousOn.sub (hA.1.mono hsec') ?_
    have h1 : ContinuousOn (fun z : ℝ × ℝ => (ψ z.1, ψ z.2)) D' :=
      ((hψc.mono hIcc).comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
        ((hψc.mono hIcc).comp continuous_snd.continuousOn fun z hz => hz.2.1)
    exact hB.1.comp h1 hψmaps
  have hΔint : ∀ z ∈ D', ∃ j : ℤ, Δ z = j * fullTurn := by
    intro z hz
    have h1 := hA.2 (z.1, z.2) (hsec' hz)
    have h2 := hB.2 (ψ z.1, ψ z.2) (hψmaps z hz)
    have e1 : b.pos (ψ z.1) = a.pos z.1 := hψ _ (hIcc hz.1)
    have e2 : b.pos (ψ z.2) = a.pos z.2 := hψ _ (hIcc hz.2.1)
    simp only [e1, e2] at h2
    exact argOf_sub h1 h2
  have hzero : ∀ x ∈ Icc s u', ∀ y ∈ Icc s u', x < y → a.arg x y = b.arg (ψ x) (ψ y) := by
    intro x hx y hy hxy
    have h1 : (x, y) ∈ D' := ⟨hx, hy, hxy⟩
    have h2 : (s, u') ∈ D' := ⟨hsmem, hu'mem, hsu'⟩
    have h := N29_1.connected_turn_constant (d := Δ)
      (convex_below (convex_Icc s u') (convex_Icc s u')).isPreconnected hΔc hΔint h1 h2
    have h3 : Δ (s, u') = 0 := by
      simp only [hΔdef, hψs]
      rw [hstart u' ⟨hsu', le_rfl⟩, sub_self]
    rw [h3] at h
    exact sub_eq_zero.1 h
  -- equality of the pieces
  have hpiece : a.piece s u' = b.piece t q₀ := by
    set G : ℝ → Sph := fun x => pt (b.pos (t + (q₀ - t) * x)) with hGdef
    set φ : ℝ → ℝ := fun x => (ψ (s + (u' - s) * x) - t) / (q₀ - t) with hφdef
    have hq : 0 < q₀ - t := sub_pos.2 htq0
    have hin : ∀ x ∈ unitInterval, s + (u' - s) * x ∈ Icc s u' := by
      intro x hx
      have h1 : 0 ≤ (u' - s) * x := mul_nonneg (sub_pos.2 hsu').le hx.1
      have h2 : (u' - s) * x ≤ (u' - s) * 1 :=
        mul_le_mul_of_nonneg_left hx.2 (sub_pos.2 hsu').le
      exact ⟨by linarith, by linarith⟩
    have hGc : ContinuousOn G unitInterval := by
      refine OnePoint.continuous_coe.comp_continuousOn (hBc.comp (by fun_prop) ?_)
      intro x hx
      have h1 : 0 ≤ (q₀ - t) * x := mul_nonneg hq.le hx.1
      have h2 : (q₀ - t) * x ≤ (q₀ - t) * 1 := mul_le_mul_of_nonneg_left hx.2 hq.le
      have h3 := ht.1
      exact ⟨by linarith, by linarith⟩
    have hφm : ∀ x ∈ unitInterval, φ x ∈ unitInterval := by
      intro x hx
      have h := hψI _ (hin x hx)
      constructor
      · exact div_nonneg (sub_nonneg.2 h.1) hq.le
      · rw [hφdef]
        exact (div_le_one hq).2 (by linarith [h.2])
    have haff : ContinuousOn (fun x : ℝ => s + (u' - s) * x) unitInterval := by fun_prop
    have hφc : ContinuousOn φ unitInterval :=
      (((hψc.mono hIcc).comp haff hin).sub continuousOn_const).div_const _
    have hφmono : MonotoneOn φ unitInterval := by
      intro x hx y hy hxy
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ t) hq.le
      refine hψm.monotoneOn (hIcc (hin x hx)) (hIcc (hin y hy)) ?_
      have := mul_le_mul_of_nonneg_left hxy (sub_pos.2 hsu').le
      linarith
    have hφ0 : φ 0 = 0 := by simp [hφdef, hψs]
    have hφ1 : φ 1 = 1 := by
      simp only [hφdef, mul_one, add_sub_cancel]
      exact div_self hq.ne'
    have h := N5_2.ofFun_comp hGc hφm hφc hφmono hφ0 hφ1
    show Curve.ofFun (fun x => pt (a.pos (s + (u' - s) * x))) = Curve.ofFun G
    rw [← h]
    refine N5_2.ofFun_congr fun x hx => ?_
    have e1 : t + (q₀ - t) * φ x = ψ (s + (u' - s) * x) := by
      simp only [hφdef]
      rw [mul_div_cancel₀ _ hq.ne']
      ring
    show pt (a.pos (s + (u' - s) * x)) = pt (b.pos (t + (q₀ - t) * φ x))
    rw [e1, hψ _ (hIcc (hin x hx))]
  refine ⟨u', ?_, q₀, ?_, hsu', htq0, hpiece, ?_⟩
  · rw [haI]; exact ⟨hs.1.trans hsu', hu'1⟩
  · rw [hbI]; exact ⟨ht.1.trans htq0, hq01⟩
  · intro x _ y _ _
    refine Filter.Eventually.of_forall fun z => ?_
    intro p' q' h1 h2 h3 h4 h5 _ h7 h8
    have key : ∀ r : ℝ × ℝ, r.1 ∈ Icc s u' → r.2 ∈ Icc t q₀ → a.pos r.1 = b.pos r.2 →
        r.2 = ψ r.1 := by
      intro r hr1 hr2 hr
      refine hBi ⟨ht.1.le.trans hr2.1, hr2.2.trans_lt hq01⟩ (hψ01 _ hr1) ?_
      rw [hψ _ (hIcc hr1), hr]
    rw [hoff, key p' h1 h2 h7, key q' h3 h4 h8, hzero p'.1 h1 q'.1 h3 h5]

/-! ### Two merging lines -/

theorem finish_completed {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ) (h : ζ ≠ ⊤) :
    (completedTrace η ζ).finish = pt (η ζ.toNNReal) := by
  rw [N5_2.completedTrace_eq]
  change (Curve.ofRaw (N5_2.rawOf (N5_2.ctFun η ζ))).finish = _
  have hp (v : unitInterval) : N5_2.rawOf (N5_2.ctFun η ζ) v = N5_2.ctFun η ζ v :=
    N1_2.ofFun_spec (N5_2.continuousOn_ctFun hr) v
  rw [N4_3Rep.finish_ofRaw, hp]
  change N5_2.ctFun η ζ 1 = _
  simp [N5_2.ctFun, h]

/-- A simple completed line is not constant on the whole rest of its life. -/
theorem exists_ne_later {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ)
    (hsimp : (completedTrace η ζ).Simple) {r : ℝ} (hr01 : r ∈ Ioo (0 : ℝ) 1) {σ₀ : ℝ≥0}
    (hσ : (σ₀ : ℝ≥0∞) ≤ ζ) (h : (completedTrace η ζ).run r = pt (η σ₀)) :
    ∃ σ : ℝ≥0, σ₀ ≤ σ ∧ (σ : ℝ≥0∞) ≤ ζ ∧ η σ ≠ η σ₀ := by
  by_contra hn
  push Not at hn
  by_cases hζ : ζ = ⊤
  · have h1 := hr.2 hζ
    have h2 : Tendsto (pt ∘ η) atTop (𝓝 (pt (η σ₀))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop σ₀] with σ h3
      show pt (η σ₀) = pt (η σ)
      rw [hn σ h3 (by rw [hζ]; exact le_top)]
    exact OnePoint.coe_ne_infty _ (tendsto_nhds_unique h2 h1)
  · have e1 : ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) = ζ := ENNReal.coe_toNNReal hζ
    have e2 : σ₀ ≤ ζ.toNNReal := by rwa [← ENNReal.coe_le_coe, e1]
    have h1 : (completedTrace η ζ).run 1 = (completedTrace η ζ).run r := by
      show (completedTrace η ζ).finish = _
      rw [finish_completed hr hζ, hn _ e2 e1.le, h]
    have := hsimp unitInterval.one_mem ⟨hr01.1.le, hr01.2.le⟩ h1
    exact hr01.2.ne' this

theorem continuousOn_invRun {c : Curve} (hs : c.Simple) :
    ContinuousOn (invFunOn c.run unitInterval) (c.run '' unitInterval) := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨c.run '' (unitInterval ∩ K), ?_, ?_⟩
  · exact ((isCompact_Icc.inter_right hK).image (N17_2Window.continuous_run c)).isClosed
  · have hinv : ∀ x ∈ unitInterval, invFunOn c.run unitInterval (c.run x) = x := fun x hx =>
      hs.leftInvOn_invFunOn hx
    ext z
    constructor
    · rintro ⟨hz, x, hx, rfl⟩
      rw [mem_preimage, hinv x hx] at hz
      exact ⟨⟨x, ⟨hx, hz⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxK⟩, rfl⟩, -⟩
      refine ⟨?_, x, hx, rfl⟩
      rw [mem_preimage, hinv x hx]
      exact hxK

/-- Two simple lines which merge after a contact: the second run is a continuous increasing
function of the first. -/
theorem follow_of_merge {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hr₁ : N5_2.Regular η₁ ζ₁) (hr₂ : N5_2.Regular η₂ ζ₂)
    (hs₁ : (completedTrace η₁ ζ₁).Simple) (hs₂ : (completedTrace η₂ ζ₂).Simple)
    (hag : ∀ σ τ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₁ → (τ : ℝ≥0∞) ≤ ζ₂ → η₁ σ = η₂ τ →
      AgreeAsCurvesAfter η₁ ζ₁ σ η₂ ζ₂ τ)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hst : (completedTrace η₁ ζ₁).run s = (completedTrace η₂ ζ₂).run t)
    (hfin : (completedTrace η₁ ζ₁).run s ≠ pole) :
    ∃ u ∈ Ioo s 1, ∃ ψ : ℝ → ℝ, ψ u < 1 ∧ StrictMonoOn ψ (Icc s u) ∧
      ContinuousOn ψ (Icc s u) ∧ ψ s = t ∧
      ∀ x ∈ Icc s u, (completedTrace η₂ ζ₂).run (ψ x) = (completedTrace η₁ ζ₁).run x := by
  set c₁ := completedTrace η₁ ζ₁ with hc₁
  set c₂ := completedTrace η₂ ζ₂ with hc₂
  have hsI : s ∈ unitInterval := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨σ₁, hσ₁, e1⟩ : ∃ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₁ ∧ c₁.run s = pt (η₁ σ) :=
    (N6_3MergeTrace.trace_ct_sub hr₁ (show c₁.run s ∈ c₁.trace from ⟨s, hsI, rfl⟩)).resolve_left
      hfin
  obtain ⟨τ₁, hτ₁, e2⟩ : ∃ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₂ ∧ c₂.run t = pt (η₂ σ) :=
    (N6_3MergeTrace.trace_ct_sub hr₂ (show c₂.run t ∈ c₂.trace from ⟨t, htI, rfl⟩)).resolve_left
      (hst ▸ hfin)
  have h12 : η₁ σ₁ = η₂ τ₁ := OnePoint.coe_injective (e1.symm.trans (hst.trans e2))
  obtain ⟨a, c, hsa, haz, htc, hcz, hend, e, he⟩ := hag σ₁ τ₁ hσ₁ hτ₁ h12
  -- the common part moves
  obtain ⟨σ, hσ1, hσa, hσne⟩ : ∃ σ : ℝ≥0, σ₁ ≤ σ ∧ (σ : ℝ≥0∞) ≤ a ∧ η₁ σ ≠ η₁ σ₁ := by
    by_contra hn
    push Not at hn
    rcases hend with h | h
    · obtain ⟨σ, h1, h2, h3⟩ := exists_ne_later hr₁ hs₁ hs hσ₁ e1
      exact h3 (hn σ h1 (h ▸ h2))
    · obtain ⟨τ, h1, h2, h3⟩ := exists_ne_later hr₂ hs₂ ht hτ₁ e2
      have hτ : τ₁ ≤ τ ∧ (τ : ℝ≥0∞) ≤ c := ⟨h1, h ▸ h2⟩
      set x := e.symm ⟨τ, hτ⟩ with hx
      have h4 := he x
      rw [hx, OrderIso.apply_symm_apply] at h4
      exact h3 (h4.trans ((hn _ x.2.1 x.2.2).trans h12))
  have hσz : (σ : ℝ≥0∞) ≤ ζ₁ := hσa.trans haz
  -- clock times on both lines
  have hL : ∀ {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}, N5_2.Regular η ζ → (completedTrace η ζ).Simple →
      0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1 := by
    intro η ζ _ hsimp
    refine N4_6Lifted.clock_pos_of_nonsingleton fun hsub => ?_
    have h0 : (completedTrace η ζ).run 0 ∈ (completedTrace η ζ).trace :=
      ⟨0, unitInterval.zero_mem, rfl⟩
    have h1 : (completedTrace η ζ).run 1 ∈ (completedTrace η ζ).trace :=
      ⟨1, unitInterval.one_mem, rfl⟩
    exact zero_ne_one (hsimp unitInterval.zero_mem unitInterval.one_mem (hsub h0 h1))
  set κ₁ := N5_2.capacityClock η₁ ζ₁ with hκ₁
  set κ₂ := N5_2.capacityClock η₂ ζ₂ with hκ₂
  have hrun₁ : ∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ ζ₁ → c₁.run (κ₁ x) = pt (η₁ x) := fun x hx =>
    N5_2.capacityClock_run hr₁ (hL hr₁ hs₁) hx
  have hrun₂ : ∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ ζ₂ → c₂.run (κ₂ x) = pt (η₂ x) := fun x hx =>
    N5_2.capacityClock_run hr₂ (hL hr₂ hs₂) hx
  have hκs : (κ₁ σ₁ : ℝ) = s :=
    hs₁ (κ₁ σ₁).2 hsI ((hrun₁ σ₁ hσ₁).trans e1.symm)
  have hκt : (κ₂ τ₁ : ℝ) = t :=
    hs₂ (κ₂ τ₁).2 htI ((hrun₂ τ₁ hτ₁).trans e2.symm)
  have hκσ : s < (κ₁ σ : ℝ) := by
    have h1 : (κ₁ σ₁ : ℝ) ≤ κ₁ σ := N5_2.capacityClock_mono η₁ ζ₁ hσ1
    refine lt_of_le_of_ne (hκs ▸ h1) fun h => ?_
    have h2 := hrun₁ σ hσz
    rw [← h, e1] at h2
    exact hσne (OnePoint.coe_injective h2.symm)
  -- the part of the first line between the two times
  set J : Set ℝ≥0 := Icc σ₁ σ with hJ
  have hJz : ∀ x ∈ J, (x : ℝ≥0∞) ≤ ζ₁ := fun x hx => (ENNReal.coe_le_coe.2 hx.2).trans hσz
  set g := invFunOn c₁.run unitInterval with hg
  have hginv : ∀ x ∈ unitInterval, g (c₁.run x) = x := fun x hx => hs₁.leftInvOn_invFunOn hx
  have hgη : ∀ x ∈ J, g (pt (η₁ x)) = κ₁ x := by
    intro x hx
    rw [← hrun₁ x (hJz x hx)]
    exact hginv _ (κ₁ x).2
  have hgc : ContinuousOn (fun x => g (pt (η₁ x))) J := by
    refine (continuousOn_invRun hs₁).comp ?_ fun x hx => ?_
    · exact OnePoint.continuous_coe.comp_continuousOn (hr₁.1.mono hJz)
    · exact ⟨_, (κ₁ x).2, hrun₁ x (hJz x hx)⟩
  have hcover : ∀ y ∈ Icc s (κ₁ σ : ℝ), ∃ x ∈ J, c₁.run y = pt (η₁ x) := by
    intro y hy
    have h1 : σ₁ ∈ J := left_mem_Icc.2 hσ1
    have h2 : σ ∈ J := right_mem_Icc.2 hσ1
    have hpre : IsPreconnected J := isPreconnected_Icc
    have h3 := hpre.intermediate_value h1 h2 hgc
    have h4 : y ∈ Icc (g (pt (η₁ σ₁))) (g (pt (η₁ σ))) := by
      rw [hgη _ h1, hgη _ h2, hκs]; exact hy
    obtain ⟨x, hx, hxy⟩ := h3 h4
    refine ⟨x, hx, ?_⟩
    have h5 : g (pt (η₁ x)) = y := hxy
    rw [hgη x hx] at h5
    rw [← h5]
    exact hrun₁ x (hJz x hx)
  set u₀ := min (κ₁ σ : ℝ) ((1 + s) / 2) with hu₀
  have hsu₀ : s < u₀ := lt_min hκσ (by linarith [hs.2])
  have hu₀1 : u₀ < 1 := (min_le_right _ _).trans_lt (by linarith [hs.2])
  set h₂ := invFunOn c₂.run unitInterval with hh₂
  set ψ : ℝ → ℝ := fun x => h₂ (c₁.run x) with hψ
  have himg : ∀ x ∈ Icc s u₀, ∃ y ∈ unitInterval, t ≤ y ∧ c₂.run y = c₁.run x := by
    intro x hx
    obtain ⟨z, hz, e3⟩ := hcover x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    have hz' : σ₁ ≤ z ∧ (z : ℝ≥0∞) ≤ a := ⟨hz.1, (ENNReal.coe_le_coe.2 hz.2).trans hσa⟩
    set τ := e ⟨z, hz'⟩ with hτ
    have h4 : η₂ τ = η₁ z := he ⟨z, hz'⟩
    have hτz : ((τ : ℝ≥0) : ℝ≥0∞) ≤ ζ₂ := τ.2.2.trans hcz
    refine ⟨κ₂ τ, (κ₂ τ).2, ?_, ?_⟩
    · rw [← hκt]
      exact N5_2.capacityClock_mono η₂ ζ₂ τ.2.1
    · rw [hrun₂ _ hτz, h4, e3]
  have hψspec : ∀ x ∈ Icc s u₀, c₂.run (ψ x) = c₁.run x ∧ t ≤ ψ x ∧ ψ x ∈ unitInterval := by
    intro x hx
    obtain ⟨y, hy, hty, e3⟩ := himg x hx
    have h1 : ψ x = y := by
      show h₂ (c₁.run x) = y
      rw [← e3]
      exact hs₂.leftInvOn_invFunOn hy
    rw [h1]
    exact ⟨e3, hty, hy⟩
  have hψs : ψ s = t := by
    show h₂ (c₁.run s) = t
    rw [hst]
    exact hs₂.leftInvOn_invFunOn htI
  have hψc : ContinuousOn ψ (Icc s u₀) := by
    refine (continuousOn_invRun hs₂).comp (N17_2Window.continuous_run c₁).continuousOn
      fun x hx => ?_
    obtain ⟨y, hy, -, e3⟩ := himg x hx
    exact ⟨y, hy, e3⟩
  have hψi : InjOn ψ (Icc s u₀) := by
    intro x hx y hy h
    have h1 := (hψspec x hx).1
    have h2 := (hψspec y hy).1
    rw [h, h2] at h1
    exact (hs₁ ⟨hs.1.le.trans hy.1, hy.2.trans hu₀1.le⟩
      ⟨hs.1.le.trans hx.1, hx.2.trans hu₀1.le⟩ h1).symm
  have hψm : StrictMonoOn ψ (Icc s u₀) := by
    refine hψc.strictMonoOn_of_injOn_Icc hsu₀.le ?_ hψi
    rw [hψs]
    exact (hψspec u₀ (right_mem_Icc.2 hsu₀.le)).2.1
  set u := (s + u₀) / 2 with hu
  have hsu : s < u := by rw [hu]; linarith
  have huu₀ : u < u₀ := by rw [hu]; linarith
  have hIcc : Icc s u ⊆ Icc s u₀ := Icc_subset_Icc_right huu₀.le
  refine ⟨u, ⟨hsu, huu₀.trans hu₀1⟩, ψ, ?_, hψm.mono hIcc, hψc.mono hIcc, hψs,
    fun x hx => (hψspec x (hIcc hx)).1⟩
  have h1 := hψm ⟨hsu.le, huu₀.le⟩ (right_mem_Icc.2 hsu₀.le) huu₀
  exact h1.trans_le (hψspec u₀ (right_mem_Icc.2 hsu₀.le)).2.2.2

/-! ### The gate pair -/

theorem chi_pos' {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h4 : Real.sqrt k < 2 := by
    rw [Real.sqrt_lt' two_pos]
    nlinarith [hk.2]
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
  rw [sub_pos, div_lt_div_iff₀ two_pos h0]
  nlinarith

theorem im_value_nonneg {x : Sph} (hx : x ∈ closure half) (hp : x ≠ pole) :
    0 ≤ (value x).im := by
  have h1 : value x ∈ closure H := by
    have h2 : value x ∈ (pt ⁻¹' closure half : Set ℂ) := by
      show pt (value x) ∈ closure half
      rwa [N74_1Full.pt_value hp]
    have h3 : (pt ⁻¹' closure half : Set ℂ) ⊆ closure (pt ⁻¹' half) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap).preimage_closure_subset_closure_preimage
    have h4 : (pt ⁻¹' half : Set ℂ) = H := by
      unfold half
      exact preimage_image_eq _ OnePoint.coe_injective
    exact h4 ▸ h3 h2
  have h5 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  rw [h5] at h1
  exact h1

/-- The secant data of one gate line. -/
theorem passage_data {k θ x : ℝ} {c : Curve} (hs : c.Simple) (h0 : c.start = realPt x)
    (htr : c.trace ⊆ closure half) (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    liftedSecants (Ico 0 1) (boundaryPassage k θ c).pos (boundaryPassage k θ c).arg ∧
      InjOn (boundaryPassage k θ c).pos (Ico 0 1) ∧
      ContinuousOn (boundaryPassage k θ c).pos (Ico 0 1) := by
  have h1 : c.run 0 = realPt x := h0
  have hv : (value (c.run 0)).im = 0 := by
    rw [h1]
    exact Complex.ofReal_im x
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im := fun t ht =>
    im_value_nonneg (htr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩) (hfin t ⟨ht.1.le, ht.2⟩)
  have hinj : InjOn c.run (Ico 0 1) := InjOn.mono Ico_subset_Icc_self hs
  exact ⟨(N27_4.boundaryPassage_spec (k := k) (θ := θ) hfin hinj hv him).1,
    N27_4.injOn_boundaryPassage_pos hs hfin, N27_4.continuousOn_boundaryPassage_pos hfin⟩

/-- Zero gap: the two lines agree after the oriented contact. -/
theorem ae_match_outcome {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      e.sign * g.height k = 0 → (g.first k h).matchedOut (g.second k h) k s t := by
  by_cases hαβ : g.α = g.β
  swap
  · refine ae_of_all _ fun h e T s t _ hD => (hαβ ?_).elim
    have hs : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
    have h0 := (mul_eq_zero.1 hD).resolve_left hs
    have h1 := (mul_eq_zero.1 h0).resolve_right (chi_pos' hk).ne'
    linarith
  obtain ⟨hb, -, hfx, hfy⟩ := hg
  rw [← hαβ] at hfy
  obtain ⟨η₁, ζ₁, hF₁, hL₁⟩ := ae_line_flow hk hb g.x g.α
  obtain ⟨η₂, ζ₂, hF₂, hL₂⟩ := ae_line_flow hk hb g.y g.α
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes :=
    N42_1WordField.gffLaw_boundary g.steps.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn g.steps.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  filter_upwards [N27_4.ae_steps_line_simple hk hb hfx, N27_4.ae_steps_line_simple hk hb hfy,
    hL₁, hL₂, N5_2.ae_continuousOn hF₁, N5_2.ae_continuousOn hF₂,
    N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁,
    N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.α) hF₂,
    N5_2.ae_agree hk hb hB hF₁ hF₂]
    with h hsx hsy e₁ e₂ hc₁ hc₂ ht₁ ht₂ hag e T s t hor _
  obtain ⟨-, hTa, -, hfirst, hsig⟩ := hor
  obtain ⟨-, f, hstr, hside, m, n, hbr, hgap⟩ := hsig
  have hsI : s ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.1.2.1.1
  have htI : t ∈ Ioo (0 : ℝ) 1 := hfirst.2.2.2.1.2.1.1
  have hst : (g.first k h).pos s = (g.second k h).pos t := hfirst.2.2.2.2.1
  have hoff : (g.first k h).offset = (g.second k h).offset := by
    show -g.α * chi k = -g.β * chi k
    rw [hαβ]
  have hmn : m = n := by
    have h1 : g.height k = 0 := by
      show (g.α - g.β) * chi k = 0
      rw [hαβ, sub_self, zero_mul]
    rw [h1, hoff, sub_self, zero_add] at hgap
    have h2 : period k ≠ 0 := by
      show 2 * π * chi k ≠ 0
      exact mul_ne_zero Real.two_pi_pos.ne' (chi_pos' hk).ne'
    have h3 : n - m = 0 := by
      exact_mod_cast (mul_eq_zero.1 hgap.symm).resolve_right h2
    omega
  subst hmn
  have eA : g.first k h = boundaryPassage k g.α (g.steps.line k g.x g.α h) := rfl
  have eB : g.second k h = boundaryPassage k g.β (g.steps.line k g.y g.α h) := by
    show boundaryPassage k g.β (g.steps.line k g.y g.β h) = _
    rw [← hαβ]
  obtain ⟨hsim₁, hstart₁, htr₁, hfin₁⟩ := hsx
  obtain ⟨hsim₂, hstart₂, htr₂, hfin₂⟩ := hsy
  have dA := passage_data (k := k) (θ := g.α) hsim₁ hstart₁ htr₁ hfin₁
  have dB := passage_data (k := k) (θ := g.β) hsim₂ hstart₂ htr₂ hfin₂
  rw [← eA] at dA
  rw [← eB] at dB
  have hrun₁ := hfin₁ s ⟨hsI.1.le, hsI.2⟩
  have hrun₂ := hfin₂ t ⟨htI.1.le, htI.2⟩
  have hrun : (g.steps.line k g.x g.α h).run s = (g.steps.line k g.y g.α h).run t := by
    rw [← N74_1Full.pt_value hrun₁, ← N74_1Full.pt_value hrun₂]
    refine congrArg pt ?_
    have h1 := hst
    rw [eA, eB] at h1
    exact h1
  have r₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
  have r₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
  rw [e₁] at hsim₁ hrun hrun₁
  rw [e₂] at hsim₂ hrun
  obtain ⟨u, hu, ψ, hψ1, hψm, hψc, hψs, hψ⟩ :=
    follow_of_merge r₁ r₂ hsim₁ hsim₂ hag hsI htI hrun hrun₁
  refine matchedOut_of_follow (f := f) (e := e) (m := m) (ψ := ψ) rfl rfl dA.1 dB.1 dB.2.1
    dB.2.2 hoff hsI htI hst hstr hside hbr hu hψ1 hψm hψc hψs fun x hx => ?_
  rw [eA, eB, e₁, e₂]
  exact congrArg value (hψ x hx)

end IGBlueprint.Lib.N27_3
