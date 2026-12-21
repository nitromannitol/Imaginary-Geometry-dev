import IGBlueprint.Lib.N3_2ActualImageField
import IGBlueprint.Lib.N3_2OwnDHatBound
import InteractingSLE.Spec.ZhanGT4.DualSeedFieldTube

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- The actual image chart has uniform bounded jets in local boxes
throughout its protected time interval. Neither seed separation nor
regularity of a logarithm is needed for this estimate. -/
theorem uniform_image_boxes {r m M : ℝ} (hr : 0<r) (hm : 0<m) (hM : 0≤M) :
    ∃ R>0,∃ C≥0,∀ {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T e S : ℝ}
      (h : OwnData W K φ T a U) (hI : Icc e S⊆Icc 0 T)
      (hclear : ∀ t∈Icc e S,Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K))
      (hlow : ∀ t∈Icc e S,m≤(deriv (ownExt W U a φ t) (W t)).re)
      (hsize : ∀ t∈Icc e S,|(ownExt W U a φ t (W t)).re|≤M),
      let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W U a φ t) x).re
      let Ft (t x : ℝ) := (dHat (ownExt W U a φ t) (W t) x).re
      ∀ t∈Icc e S,(∃ b c,Icc b c⊆Icc e S ∧ Icc b c∈𝓝[Icc e S] t ∧ t∈Icc b c ∧
        IsLogField (F 0) (F 1) (F 2) (F 3) Ft b c (W t) R C) ∧
        Ft t (W t)= -3*F 2 t (W t) := by
  obtain ⟨R₀,hR₀,B,hB,hRr,hDH⟩ := exists_own_dHat_bounds hr hm
  let R := R₀/8
  let C := M+384*R+96+384/r+3072/r^2+B
  have hR : 0<R := by dsimp [R];positivity
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨R,hR,C,hC,?_⟩
  intro W U a K φ T e S h hI hclear hlow hsize F Ft t ht
  have hWc := h.cont.continuousOn.mono hI
  obtain ⟨η,hη,hηnear⟩ := Metric.mem_nhdsWithin_iff.1
    ((hWc t ht).preimage_mem_nhdsWithin (ball_mem_nhds (W t) hR))
  let b := max e (t-η/2)
  let c := min S (t+η/2)
  have hJ : Icc b c⊆Icc e S := fun s hs=>⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_right _ _)⟩
  have htJ : t∈Icc b c := ⟨max_le ht.1 (by linarith),le_min ht.2 (by linarith)⟩
  have hn : Icc b c∈𝓝[Icc e S] t := box_mem_nhdsWithin_Icc (half_pos hη)
  have hnear (s : ℝ) (hs : s∈Icc b c) : |W s-W t|<R := by
    have hs' : s∈ball t η∩Icc e S := by
      refine ⟨?_,hJ hs⟩
      rw [mem_ball,Real.dist_eq,abs_lt]
      have hl := (le_max_right e (t-η/2)).trans hs.1
      have hu := hs.2.trans (min_le_right S (t+η/2))
      constructor <;> linarith
    simpa [mem_ball,Real.dist_eq] using hηnear hs'
  have hRsmall : R≤r/256 := by dsimp [R];linarith
  have hnearC (s : ℝ) (hs : s∈Icc b c) : dist (W t:ℂ) (W s:ℂ)<R := by
    rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hnear s hs
  have hdisj (s : ℝ) (hs : s∈Icc b c) : Disjoint (ball (W t:ℂ) (2*(4*R)))
      ((fun z=>fwdMap W s z+W s) '' K) := by
    apply (hclear s (hJ hs)).mono_left
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (W t:ℂ) (W s:ℂ),hnearC s hs]
  have hWm (s : ℝ) (hs : s∈Icc b c) : (W s:ℂ)∈ball (W t:ℂ) (4*R) := by
    rw [mem_ball,dist_comm]
    exact (hnearC s hs).trans (by linarith)
  have hq (s : ℝ) (hs : s∈Icc b c) (z : ℂ) (hz : z∈ball (W t:ℂ) (4*R)) :
      dslope (ownExt W U a φ s) (W s) z≠0 := by
    have hz' : z∈ball (W s:ℂ) (2*R₀) := by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (W t:ℂ) (W s:ℂ),hnearC s hs,show R₀=8*R by dsimp [R];ring]
    exact norm_pos_iff.1 ((half_pos hm).trans_le
      (hDH h (hI (hJ hs)) (hclear s (hJ hs)) (hlow s (hJ hs)) z hz').1)
  obtain ⟨⟨C',hField⟩,hTime⟩ := actual_image_field_box h (hJ.trans hI) hdisj hWm hq hR (show 3*R<4*R by linarith)
  refine ⟨⟨b,c,hJ,hn,htJ,{hField with Knonneg:=hC,bound:=?_}⟩,hTime t htJ⟩
  intro s hs x hx
  have hxs : |x-W s|<4*R := by
    have hd := abs_add_le (x-W t) (W t-W s)
    rw [show x-W t+(W t-W s)=x-W s by ring,abs_sub_comm (W t)] at hd
    linarith [hnear s hs]
  have hxb : (x:ℂ)∈ball (W s:ℂ) (4*R) := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact hxs
  have hxr : (x:ℂ)∈ball (W s:ℂ) (r/8) := ball_subset_ball (by linarith) hxb
  have hval := (Complex.abs_re_le_norm (ownExt W U a φ s x-ownExt W U a φ s (W s))).trans
    (h.norm_ownExt_sub_le (hI (hJ hs)) (hclear s (hJ hs)) (mem_ball_self (by positivity))
      (ball_subset_ball (by linarith) hxr))
  simp only [Complex.sub_re,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hval
  have h₀ : |F 0 s x|≤M+384*R := by
    have htri := abs_add_le (F 0 s x-F 0 s (W s)) (F 0 s (W s))
    rw [sub_add_cancel] at htri
    exact htri.trans (by dsimp [F] at *;linarith [hsize s (hJ hs)])
  have h₁ := (Complex.abs_re_le_norm _).trans (h.norm_deriv_ownExt_le (hI (hJ hs))
    (hclear s (hJ hs)) (ball_subset_ball (by linarith) hxr))
  have h₂ := (Complex.abs_re_le_norm _).trans (h.norm_deriv2_ownExt_le (hI (hJ hs))
    (hclear s (hJ hs)) (ball_subset_ball (by linarith) hxr))
  have h₃ := (Complex.abs_re_le_norm _).trans (h.norm_deriv3_ownExt_le (hI (hJ hs)) (hclear s (hJ hs)) hxr)
  have ht' := (Complex.abs_re_le_norm _).trans (hDH h (hI (hJ hs)) (hclear s (hJ hs))
    (hlow s (hJ hs)) x (ball_subset_ball (by dsimp [R];linarith) hxb)).2.1
  have hnon : 0≤384/r := by positivity
  have hnon' : 0≤3072/r^2 := by positivity
  dsimp [C]
  refine ⟨h₀.trans (by linarith),?_,?_,?_,ht'.trans (by linarith)⟩
  · simpa [F] using h₁.trans (by linarith : (96:ℝ)≤M+384*R+96+384/r+3072/r^2+B)
  · simpa [F,Function.iterate_succ_apply'] using h₂.trans (by linarith : 384/r≤M+384*R+96+384/r+3072/r^2+B)
  · simpa [F,Function.iterate_succ_apply'] using h₃.trans (by linarith : 3072/r^2≤M+384*R+96+384/r+3072/r^2+B)

end IGBlueprint.Lib.N3_2
