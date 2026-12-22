import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1Z

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

/-- 7.04: if the final tip is not on the earlier trace, the late points are isolated. -/
theorem lateIsolated {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T)
    (hex : ∀ t < T, b.η T ∉ b.trace t) :
    ∀ᶠ s in 𝓝[<] T, (oldLine b T).isolatedIn (Iic T) s ∧ (oldLine b T).pos s ≠ 0 := by
  obtain ⟨had,-,-,hlc,hli,hexp,-,hsec,-,-⟩ := h
  have hg := had.1
  have hpos : ∀ t ≤ T, (oldLine b T).pos t = b.η t := fun t ht => by
    change Complex.exp (b.tipLog t) + 0 = b.η t
    rw [add_zero, hexp t ht]
  obtain ⟨ε, hε, hslope⟩ := N29_1.exp_slope_pos
  set ρ := min 1 (ε/3) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (by linarith)
  obtain ⟨δ₀, hδ₀, hδc⟩ := Metric.continuousWithinAt_iff.1 (hlc T self_mem_Iic) ρ hρ
  set δ := δ₀/2 with hδdef
  have hδ : 0 < δ := by positivity
  have hrad : ∀ t ∈ Icc (T-δ) T, dist (b.tipLog t) (b.tipLog T) < ρ := by
    intro t ht
    refine hδc ht.2 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hball : ∀ t ∈ Icc (T-δ) T, b.tipLog t ∈ Metric.ball (b.tipLog T) 1 :=
    fun t ht => (hrad t ht).trans_le (min_le_left _ _)
  have hηinj : InjOn b.η (Icc (T-δ) T) := fun x hx y hy hxy => by
    refine hli hx.2 hy.2 (N29_1.exp_injOn_ball _ (hball x hx) (hball y hy) ?_)
    rw [hexp x hx.2, hexp y hy.2, hxy]
  have hηT : b.η T ≠ 0 := by rw [← hexp T le_rfl]; exact Complex.exp_ne_zero _
  have hη0 : 0 < ‖b.η T‖ := norm_pos_iff.2 hηT
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ t ≤ t₀, ‖b.η t‖ ≤ ‖b.η T‖/2 := by
    have := Metric.tendsto_nhds.1 hg.1 (‖b.η T‖/2) (by positivity)
    obtain ⟨t₀, h₀⟩ := eventually_atBot.1 this
    exact ⟨t₀, fun t ht => by simpa [dist_zero_right] using (h₀ t ht).le⟩
  have hηc : ContinuousOn b.η (Iic T) := hg.2.2.1
  set K := b.η '' Icc t₀ (T-δ) with hKdef
  have hK : IsClosed K :=
    (isCompact_Icc.image_of_continuousOn (hηc.mono fun t ht =>
      show t ≤ T by linarith [ht.2])).isClosed
  have hTK : b.η T ∉ K := by
    rintro ⟨t, ht, he⟩
    have htT : t < T := by linarith [ht.2]
    exact hex t htT (Or.inr ⟨t, self_mem_Iic, he⟩)
  have hcT : ContinuousWithinAt b.η (Iic T) T := hηc T self_mem_Iic
  have h1 : ∀ᶠ s in 𝓝[Iic T] T, b.η s ∈ Kᶜ := hcT (hK.isOpen_compl.mem_nhds hTK)
  have h2 : ∀ᶠ s in 𝓝[Iic T] T, ‖b.η T‖/2 < ‖b.η s‖ :=
    hcT.norm (Ioi_mem_nhds (by linarith))
  have hle : 𝓝[<] T ≤ 𝓝[Iic T] T := nhdsWithin_mono _ Iio_subset_Iic_self
  have h3 : ∀ᶠ s in 𝓝[<] T, T - δ < s :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [h1.filter_mono hle, h2.filter_mono hle, h3, self_mem_nhdsWithin]
    with s hsK hsn hsδ hsT
  replace hsT : s < T := hsT
  have good : ∀ t ≤ T, b.η t = b.η s → t = s := by
    intro t ht he
    rcases le_or_gt t t₀ with h4 | h4
    · have := ht₀ t h4
      rw [he] at this
      linarith
    rcases le_or_gt t (T-δ) with h5 | h5
    · exact absurd ⟨t, ⟨h4.le, h5⟩, he⟩ hsK
    exact hηinj ⟨h5.le, ht⟩ ⟨hsδ.le, hsT.le⟩ he
  refine ⟨⟨?_, hsT.le, ?_⟩, ?_⟩
  swap
  · intro N hN hcl
    rw [hpos s hsT.le] at hcl
    have hsub : (oldLine b T).pos '' (Iic T \ N) ⊆
        closedBall (0:ℂ) (‖b.η T‖/2) ∪ b.η '' (Icc t₀ T \ interior N) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hpos t ht.1]
      rcases le_or_gt t t₀ with h4 | h4
      · exact Or.inl (by rw [mem_closedBall, dist_zero_right]; exact ht₀ t h4)
      · exact Or.inr ⟨t, ⟨⟨h4.le, ht.1⟩, fun hi => ht.2 (interior_subset hi)⟩, rfl⟩
    have hcl2 : IsClosed (b.η '' (Icc t₀ T \ interior N)) :=
      ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
        (hηc.mono fun t ht => ht.1.2)).isClosed
    rcases closure_minimal hsub (isClosed_closedBall.union hcl2) hcl with h4 | ⟨t, ht, he⟩
    · rw [mem_closedBall, dist_zero_right] at h4
      linarith
    · have := good t ht.1.2 he
      exact ht.2 (this ▸ mem_interior_iff_mem_nhds.2 hN)
  swap
  · rw [hpos s hsT.le]
    exact norm_pos_iff.1 (lt_trans (by positivity) hsn)
  set d := min (s - (T-δ)) (T - s) / 2 with hddef
  have hd : 0 < d := by
    have : 0 < min (s - (T-δ)) (T - s) := lt_min (by linarith) (by linarith)
    positivity
  have hd1 : d ≤ (s - (T-δ))/2 := by rw [hddef]; gcongr; exact min_le_left _ _
  have hd2 : d ≤ (T - s)/2 := by rw [hddef]; gcongr; exact min_le_right _ _
  set J := Icc (s-d) (s+d) with hJdef
  have hJ : J ⊆ Icc (T-δ) T := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJI : J ⊆ Iic T := fun t ht => (hJ ht).2
  have hpc : ContinuousOn (oldLine b T).pos J :=
    ((Complex.continuous_exp.comp_continuousOn (hlc.mono hJI)).add continuousOn_const)
  have hinj : InjOn (oldLine b T).pos J := fun x hx y hy hxy => by
    refine hηinj (hJ hx) (hJ hy) ?_
    rwa [hpos x (hJI hx), hpos y (hJI hy)] at hxy
  have hsub : secantDomain J ⊆ secantDomain (Iic T) :=
    fun p hp => ⟨hJI hp.1, hJI hp.2.1, hp.2.2⟩
  have hm1 : MapsTo Prod.fst (secantDomain J) (Iic T) := fun p hp => hJI hp.1
  have hm2 : MapsTo Prod.snd (secantDomain J) (Iic T) := fun p hp => hJI hp.2.1
  let w := fun p : ℝ × ℝ => b.tipLog p.2 - b.tipLog p.1
  let Q := fun p => (Complex.exp (w p) - 1) / w p
  have hwc : ContinuousOn w (secantDomain J) :=
    (hlc.comp continuous_snd.continuousOn hm2).sub (hlc.comp continuous_fst.continuousOn hm1)
  have hwne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : w p ≠ 0 := by
    refine sub_ne_zero.2 fun he => hp.2.2.ne' ?_
    exact hli (hJI hp.2.1) (hJI hp.1) he
  have hwlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖w p‖ < ε := by
    have a1 := hrad _ (hJ hp.1)
    have a2 := hrad _ (hJ hp.2.1)
    have a3 : ρ ≤ ε/3 := min_le_right _ _
    calc
      ‖w p‖ ≤ dist (b.tipLog p.2) (b.tipLog T) + dist (b.tipLog p.1) (b.tipLog T) := by
        simpa [w, dist_eq_norm, norm_sub_rev] using
          dist_triangle (b.tipLog p.2) (b.tipLog T) (b.tipLog p.1)
      _ < ε := by linarith
  have hQc : ContinuousOn Q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hwc).sub continuousOn_const).div hwc hwne
  have hQpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (Q p).re :=
    hslope _ (hwlt p hp) (hwne p hp)
  have hQarg : ContinuousOn (fun p => (Q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hQc fun p hp =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hQpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (oldLine b T).arg p.1 p.2 = logSecants (Iic T) b.tipLog p.1 p.2 +
        ((b.tipLog p.1).im + (Q p).arg) := by
    have hne : b.tipLog p.1 ≠ b.tipLog p.2 := fun he =>
      hp.2.2.ne (hli (hJI hp.1) (hJI hp.2.1) he)
    simp [oldLine, Passage.project, expTurn, Q, w, hne]
  refine ⟨d, hd, hJI, hpc, hinj, ?_, fun p hp => ?_⟩
  · exact ((hsec.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn
      (hlc.comp continuous_fst.continuousOn hm1)).add hQarg)).congr hrewrite
  · rw [hrewrite p hp]
    have heq : (oldLine b T).pos p.2 - (oldLine b T).pos p.1 =
        w p * (Complex.exp (b.tipLog p.1) * Q p) := by
      change Complex.exp (b.tipLog p.2) + 0 - (Complex.exp (b.tipLog p.1) + 0) = _
      have hne := hwne p hp
      dsimp only [w, Q] at hne ⊢
      rw [Complex.exp_sub]
      field_simp [hne, Complex.exp_ne_zero]
      ring
    rw [heq]
    have hQne : Q p ≠ 0 := fun he => by simpa [he] using hQpos p hp
    exact N29_1.argOf_product (hsec.2 p (hsub hp))
      (N29_1.argOf_product (N29_1.argOf_exp_im _)
        ⟨hQne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

end Items

end IGBlueprint.Lib.N27_1.Q025
