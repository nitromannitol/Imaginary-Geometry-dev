import IGBlueprint.Lib.N59_2VerticalImage
import IGBlueprint.Lib.N28_3MobiusRescaled
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Function
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- Thin-strip rescalings of a regular real holomorphic chart send a
compact profile into a common compact interior region. -/
theorem reflected_chart_compact_image {G : ℂ→ℂ} {O K : Set ℂ} {J : Set ℝ}
    (hO : IsOpen O) (hG : DifferentiableOn ℂ G O) (hK : IsCompact K) (hKH : K⊆H)
    (hJ : IsOpen J) (hbase : ∀ z∈K,(z.re:ℂ)∈O)
    (hreal : ∀ z∈K,(G (z.re:ℂ)).im=0)
    (hpos : ∀ z∈K,0<(deriv G (z.re:ℂ)).re)
    (hJmap : ∀ z∈K,(G (z.re:ℂ)).re∈J) :
    ∃ r₀>0,∃ L : Set ℂ,IsCompact L ∧ L⊆H ∧ Complex.re '' L⊆J ∧
      ∀ (r : ℝ) (hr : r∈Ioc 0 r₀),MapsTo
        (fun z => verticalScale r⁻¹ (inv_ne_zero hr.1.ne') (G (verticalScale r hr.1.ne' z))) K L := by
  by_cases hne : K.Nonempty
  · have hD := (hG.deriv hO).continuousOn
    let W := O∩{z : ℂ | 0<(deriv G z).re}∩{z : ℂ | (G z).re∈J}
    have hW₁ : IsOpen (O∩{z : ℂ | 0<(deriv G z).re}) :=
      (Complex.continuous_re.continuousOn.comp hD (mapsTo_univ _ _)).isOpen_inter_preimage hO isOpen_Ioi
    have hW : IsOpen W := (Complex.continuous_re.continuousOn.comp hG.continuousOn (mapsTo_univ _ _)).mono inter_subset_left |>.isOpen_inter_preimage hW₁ hJ
    let U := restoreHeight ⁻¹' W
    have hU : IsOpen U := hW.preimage contDiff_restoreHeight.continuous
    have hU0 : ({0}:Set ℝ)×ˢK⊆U := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      have ht' : t=0 := ht
      subst t
      have he : restoreHeight (0,z)=(z.re:ℂ) := by apply Complex.ext <;> simp
      change restoreHeight (0,z)∈W
      rw [he]
      exact ⟨⟨hbase z hz,hpos z hz⟩,hJmap z hz⟩
    obtain ⟨V,N,hV,hN,hV0,hNK,hVN⟩ := generalized_tube_lemma isCompact_singleton hK hU hU0
    obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hV0 (mem_singleton 0)))
    let r₀ := δ/2
    have hr₀ : 0<r₀ := by dsimp [r₀]; positivity
    let S := Icc 0 r₀×ˢK
    have hSU : S⊆U := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      apply hVN
      refine ⟨hδV ?_,hNK hz⟩
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      dsimp [r₀] at ht
      linarith [ht.2]
    let T := restoreHeight '' S
    have hT : IsCompact T := (isCompact_Icc.prod hK).image contDiff_restoreHeight.continuous
    have hTW : T⊆W := image_subset_iff.2 hSU
    have hTO : T⊆O := fun z hz => (hTW hz).1.1
    have hTne : T.Nonempty := by obtain ⟨z,hz⟩ := hne; exact ⟨restoreHeight (0,z),⟨(0,z),⟨⟨le_rfl,hr₀.le⟩,hz⟩,rfl⟩⟩
    obtain ⟨v,hv,hvmin⟩ := hT.exists_isMinOn hTne
      (Complex.continuous_re.continuousOn.comp (hD.mono hTO) (mapsTo_univ _ _))
    let m := (deriv G v).re
    have hm : 0< m := (hTW hv).1.2
    obtain ⟨B,hB⟩ := (hT.image_of_continuousOn (hD.mono hTO)).isBounded.exists_norm_le
    let M := max B 1
    have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨z₀,hz₀,hzmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
    obtain ⟨z₁,hz₁,hzmax⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
    have hz₀pos : 0<z₀.im := hKH hz₀
    let R := (Complex.re ∘ G) '' T
    have hR : IsCompact R := hT.image_of_continuousOn (Complex.continuous_re.continuousOn.comp (hG.continuousOn.mono hTO) (mapsTo_univ _ _))
    have hRJ : R⊆J := by rintro _ ⟨z,hz,rfl⟩; exact (hTW hz).2
    let L := (fun p : ℝ×ℝ => (p.1:ℂ)+(p.2:ℝ)*I) '' (R×ˢIcc (m*z₀.im) (M*z₁.im))
    have hL : IsCompact L := (hR.prod isCompact_Icc).image (by fun_prop)
    refine ⟨r₀,hr₀,L,hL,?_,?_,?_⟩
    · rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      change 0<((a:ℂ)+(b:ℝ)*I).im
      simpa using (mul_pos hm hz₀pos).trans_le hb.1
    · rintro _ ⟨_,⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,rfl⟩
      simpa using hRJ ha
    · intro r hr z hz
      have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (z.re:ℂ)+(t*(r*z.im):ℝ)*I∈T := by
        have he : restoreHeight (t*r,z)=(z.re:ℂ)+(t*(r*z.im):ℝ)*I := by apply Complex.ext <;> simp [mul_assoc]
        rw [←he]
        exact ⟨(t*r,z),⟨⟨mul_nonneg ht.1 hr.1.le,(mul_le_of_le_one_left hr.1.le ht.2).trans hr.2⟩,hz⟩,rfl⟩
      have hbounds := vertical_image_height_bounds (mul_nonneg hr.1.le (hKH hz).le) (hreal z hz)
        (fun t ht => (hG _ (hTO (hseg t ht))).differentiableAt (hO.mem_nhds (hTO (hseg t ht))))
        (m:=m) (M:=M) (fun t ht => ⟨hvmin (hseg t ht),
          (Complex.re_le_norm _).trans ((hB _ (mem_image_of_mem _ (hseg t ht))).trans (le_max_left _ _))⟩)
      have hw : verticalScale r hr.1.ne' z=(z.re:ℂ)+(r*z.im:ℝ)*I := by apply Complex.ext <;> simp
      let w := G (verticalScale r hr.1.ne' z)
      have hwT : verticalScale r hr.1.ne' z∈T := by rw [hw]; simpa using hseg 1 unitInterval.one_mem
      have hRmem : w.re∈R := ⟨_,hwT,rfl⟩
      have hb' : m*z₀.im≤r⁻¹*w.im ∧ r⁻¹*w.im≤M*z₁.im := by
        have hb0 : m*(r*z.im)≤w.im ∧ w.im≤M*(r*z.im) := by simpa only [w,hw] using hbounds
        constructor
        · have hh := mul_le_mul_of_nonneg_left hb0.1 (inv_nonneg.2 hr.1.le)
          have he : r⁻¹*(m*(r*z.im))=m*z.im := by field_simp [hr.1.ne']
          rw [he] at hh
          exact (mul_le_mul_of_nonneg_left (hzmin hz) hm.le).trans hh
        · have hh := mul_le_mul_of_nonneg_left hb0.2 (inv_nonneg.2 hr.1.le)
          have he : r⁻¹*(M*(r*z.im))=M*z.im := by field_simp [hr.1.ne']
          rw [he] at hh
          exact hh.trans (mul_le_mul_of_nonneg_left (hzmax hz) hM.le)
      refine ⟨(w.re,r⁻¹*w.im),⟨hRmem,hb'⟩,?_⟩
      change (w.re:ℂ)+(r⁻¹*w.im:ℝ)*I=verticalScale r⁻¹ (inv_ne_zero hr.1.ne') w
      apply Complex.ext <;> simp
  · refine ⟨1,zero_lt_one,∅,isCompact_empty,empty_subset _,by simp,?_⟩
    intro r hr z hz
    exact (hne ⟨z,hz⟩).elim

end IGBlueprint.Lib.N59_2
