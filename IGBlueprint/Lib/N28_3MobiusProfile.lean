import IGBlueprint.Lib.N28_3MobiusRescaled
import IGBlueprint.Lib.N28_3SmoothProfiles

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
open QuantumZipper.CA

namespace IGBlueprint.Lib.N28_3

/-- A rescaled bank pulled through a real Möbius coordinate change is a
smooth compactly supported family of profiles, even at scale zero.
The unscaled inverse bank must avoid the real pole. This is the
deterministic uniformity needed for the Sobolev boundary bound. -/
theorem exists_smooth_mobius_profile {a b c d : ℝ} (hdet : 0 < a*d-b*c)
    {ψ η : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η)
    (hψc : HasCompactSupport ψ) (hηc : HasCompactSupport η)
    (hclear : ∀ x ∈ tsupport ψ, -c*x+a ≠ 0)
    (hηpos : ∀ y ∈ tsupport η, 0 < y) :
    ∃ (F : ℝ × ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ F ∧ IsCompact K ∧
      (∀ w ∈ K, 0 < w.im) ∧
      (∀ t, tsupport (fun w => F (t,w)) ⊆ K) ∧
      ∀ (t : ℝ) (ht : t ∈ Ioc 0 1) (z : ℂ), 0 < z.im →
        F (t,z) = ψ (rescaledMobius a b c d (t,z)).re *
          η (rescaledMobius a b c d (t,z)).im *
          Complex.normSq (((a : ℂ)*d-b*c)/((c : ℂ)*restoreHeight (t,z)+d)^2) := by
  let D := Complex.equivRealProdCLM ⁻¹' (tsupport ψ ×ˢ tsupport η)
  have hD : IsCompact D := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (hψc.prod hηc)
  have hDre {z : ℂ} (hz : z ∈ D) : z.re ∈ tsupport ψ := hz.1
  have hDim {z : ℂ} (hz : z ∈ D) : z.im ∈ tsupport η := hz.2
  let J := Icc (0 : ℝ) 1 ×ˢ D
  have hJ : IsCompact J := isCompact_Icc.prod hD
  let invMap := fun p : ℝ × ℂ => (p.1,rescaledMobius d (-b) (-c) a p)
  have hdenInv (p : ℝ × ℂ) (hp : p ∈ J) : ((-c : ℝ) : ℂ)*restoreHeight p+a ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      restoreHeight_re,Complex.zero_re] at hr
    exact hclear p.2.re (hDre hp.2) (by simpa [restoreHeight] using hr)
  have hInvCont : ContinuousOn invMap J :=
    continuous_fst.continuousOn.prodMk ((contDiffOn_rescaledMobius d (-b) (-c) a).continuousOn.mono hdenInv)
  let A := invMap '' J
  have hA : IsCompact A := hJ.image_of_continuousOn hInvCont
  let O := {p : ℝ × ℂ | 0 < p.2.im ∧ (c : ℂ)*restoreHeight p+d ≠ 0}
  have hO : IsOpen O := by
    refine (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)).inter ?_
    exact isOpen_ne_fun ((continuous_const.mul contDiff_restoreHeight.continuous).add continuous_const) continuous_const
  have hAO : A ⊆ O := by
    rintro _ ⟨⟨t,z⟩,hz,rfl⟩
    refine ⟨?_,rescaledMobius_denom_after_inverse hdet (hclear z.re (hDre hz.2))⟩
    change 0 < (rescaledMobius d (-b) (-c) a (t,z)).im
    rw [rescaledMobius_im]
    exact div_pos (mul_pos (by nlinarith) (hηpos z.im (hDim hz.2))) (Complex.normSq_pos.2 (hdenInv (t,z) hz))
  obtain ⟨δ,hδ,hδO⟩ := hA.exists_cthickening_subset_open hO hAO
  obtain ⟨χ,hχ,hrange,hsupp,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := δ) (E := A)) hA.isClosed
    (Metric.self_subset_thickening hδ A)
  have hχsupp : tsupport χ ⊆ Metric.cthickening δ A := by
    rw [tsupport,hsupp]
    exact Metric.closure_thickening_subset_cthickening δ A
  have hχc : IsCompact (tsupport χ) :=
    (hA.cthickening (r := δ)).of_isClosed_subset isClosed_closure hχsupp
  have hχO : tsupport χ ⊆ O := hχsupp.trans hδO
  let K := Prod.snd '' tsupport χ
  have hK : IsCompact K := hχc.image continuous_snd
  have hKH (w : ℂ) (hw : w ∈ K) : 0 < w.im := by
    obtain ⟨p,hp,rfl⟩ := hw
    exact (hχO hp).1
  let G := fun p : ℝ × ℂ => ψ (rescaledMobius a b c d p).re * η (rescaledMobius a b c d p).im *
    Complex.normSq (((a : ℂ)*d-b*c)/((c : ℂ)*restoreHeight p+d)^2)
  have hG : ContDiffOn ℝ ∞ G O := by
    have hm : ContDiffOn ℝ ∞ (rescaledMobius a b c d) O := (contDiffOn_rescaledMobius a b c d).mono (fun p hp => hp.2)
    have hψ' : ContDiffOn ℝ ∞ (fun p => ψ (rescaledMobius a b c d p).re) O :=
      (hψ.comp Complex.reCLM.contDiff).contDiffOn.comp hm (mapsTo_univ _ _)
    have hη' : ContDiffOn ℝ ∞ (fun p => η (rescaledMobius a b c d p).im) O :=
      (hη.comp Complex.imCLM.contDiff).contDiffOn.comp hm (mapsTo_univ _ _)
    have hd : ContDiff ℝ ∞ (fun p => (c : ℂ)*restoreHeight p+d) :=
      (contDiff_const.mul contDiff_restoreHeight).add contDiff_const
    have hden : ContDiffOn ℝ ∞ (fun p => ((c : ℂ)*restoreHeight p+d)^2) O := hd.contDiffOn.pow 2
    have hinv : ContDiffOn ℝ ∞ (Inv.inv : ℂ → ℂ) ({0} : Set ℂ)ᶜ := contDiffOn_inv ℝ
    have hquot : ContDiffOn ℝ ∞ (fun p => ((a : ℂ)*d-b*c)/((c : ℂ)*restoreHeight p+d)^2) O := by
      simpa only [div_eq_mul_inv,Function.comp_apply] using
        (contDiffOn_const (c := ((a : ℂ)*d-b*c))).mul (hinv.comp hden (fun p hp => pow_ne_zero _ hp.2))
    have hn : ContDiff ℝ ∞ Complex.normSq := by
      rw [show Complex.normSq = (fun z : ℂ => z.re^2+z.im^2) from funext fun z => by rw [Complex.normSq_apply]; ring]
      exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    exact (hψ'.mul hη').mul (hn.contDiffOn.comp hquot (mapsTo_univ _ _))
  let F := fun p => χ p * G p
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ O
    · exact (hχ.contDiffOn.mul hG).contDiffAt (hO.mem_nhds hp)
    · have hp' : p ∉ tsupport χ := fun h => hp (hχO h)
      have hzero : F =ᶠ[𝓝 p] 0 := by
        filter_upwards [isOpen_compl_iff.2 isClosed_closure |>.mem_nhds hp'] with q hq
        simp [F,image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨F,K,hF,hK,hKH,?_,?_⟩
  · intro t
    refine closure_minimal ?_ hK.isClosed
    intro w hw
    have h : (t,w) ∈ tsupport χ := by
      by_contra hn
      exact hw (by simp [F,image_eq_zero_of_notMem_tsupport hn])
    exact mem_image_of_mem _ h
  · intro t ht z hz
    change χ (t,z)*G (t,z) = G (t,z)
    by_cases hzero : G (t,z) = 0
    · rw [hzero,mul_zero]
    · let w := rescaledMobius a b c d (t,z)
      have hψw : w.re ∈ tsupport ψ := by
        refine subset_tsupport ψ ?_
        change ψ w.re ≠ 0
        intro he
        apply hzero
        change ψ w.re*η w.im*_ = 0
        rw [he,zero_mul,zero_mul]
      have hηw : w.im ∈ tsupport η := by
        refine subset_tsupport η ?_
        change η w.im ≠ 0
        intro he
        apply hzero
        change ψ w.re*η w.im*_ = 0
        rw [he,mul_zero,zero_mul]
      have hw : w ∈ D := ⟨hψw,hηw⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
      have hmem : (t,z) ∈ A := by
        refine ⟨(t,w),⟨ht',hw⟩,?_⟩
        change (t,rescaledMobius d (-b) (-c) a (t,w)) = (t,z)
        rw [show rescaledMobius d (-b) (-c) a (t,w) = z from rescaledMobius_inverse hdet ht.1 hz]
      rw [(hχ1 (t,z)).1 hmem,one_mul]

end IGBlueprint.Lib.N28_3
