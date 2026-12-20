import IGBlueprint.Lib.N4_1AmbientDiscrepancy
import IGBlueprint.Lib.N4_1AmbientNormalizedPk
import IGBlueprint.Lib.N4_1AmbientProtectedPoint
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry

/-! The full actual discrepancy is bounded on each protected chart,
uniformly over points, including points lost before observation. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt Classical

variable {Ω : Type} [MeasurableSpace Ω] {W V D : ℝ≥0 → Ω → ℝ}
    {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
variable {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1000000 in
theorem ambient_actual_coeff_bound (ω : Ω) (hW : Continuous (W · ω)) (hW0 : W 0 ω=0)
    (hV : Continuous (V · ω)) (hsm : StrictMono (s · ω)) (hs0 : s 0 ω=0)
    (p : ProtectedChartGeometry (Ito.rpath (W · ω)) (σ ω) a l r K φ)
    (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ) (d : ℝ)
    (hclock : ∀ t ≤ σ ω, (s t ω:ℝ)=p.s (p.C t))
    (hVp : ∀ u ≤ s (σ ω) ω, V u ω=p.U u-d)
    (hD : ∀ t ≤ σ ω, D t ω=(deriv (canonicalChart a K (W · ω) t) (W t ω)).re) :
    let J := H∩(Sec7.targetChange a) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a z)-(d:ℂ)
    ∃ C>0, ∀ z u, |ambientDiscrepancy W V D s σ J ψ ω z u|≤C := by
  intro J ψ
  let w := Ito.rpath (W · ω)
  have hw : Continuous w := hW.comp continuous_real_toNNReal
  have hwread (t : ℝ≥0) : w t=W t ω := by simp [w,Ito.rpath]
  have hw0 : w 0=0 := by simpa [w,Ito.rpath] using hW0
  obtain ⟨C,hC,hCbound⟩ := p.ambient_uniform_point_correction hw hw0 hl hr hra hK hφ
  refine ⟨2*C,by positivity,fun z u => ?_⟩
  let t := u.toNNReal
  have htime : ENNReal.ofReal u<(σ ω:ℝ≥0∞) ↔ t<σ ω := by
    rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
  have htime' : ENNReal.ofReal (s t ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) ↔ t<σ ω := by
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe,hsm.lt_iff_lt]
  by_cases hz : z∈J
  · by_cases ht : t<σ ω
    · have hzH : z∈H := hz.1
      have hzK : Sec7.targetChange a z∉K := hz.2
      have hyH : φ (Sec7.targetChange a z)∈H :=
        hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H p.pull.pos hzH,hzK⟩
      have hψH : ψ z∈H := by change 0<(φ (Sec7.targetChange a z)-(d:ℂ)).im; simpa using (show 0<(φ (Sec7.targetChange a z)).im from hyH)
      have ht' : t≤σ ω := ht.le
      have hc := hclock t ht'
      have htI : (t:ℝ)∈Icc 0 (σ ω:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht'⟩
      have hp : EqOn (Ito.rpath (V · ω)) (fun v => p.U v-d) (Icc 0 (s t ω:ℝ)) := by
        intro v hv
        change V v.toNNReal ω=p.U v-d
        rw [hVp _ ((Real.toNNReal_le_iff_le_coe.2 hv.2).trans (hsm.monotone ht')),Real.coe_toNNReal _ hv.1]
      have hpk : pk (Ito.rpath (V · ω)) (s t ω) (ψ z)=pk p.U (s t ω) (φ (Sec7.targetChange a z)) :=
        (ambient_pk_closed_congr (hV.comp continuous_real_toNNReal)
        (p.Ucont.sub continuous_const) hψH (s t ω).coe_nonneg le_rfl hp).trans
        (ambient_pk_translate p.U d hyH (s t ω).coe_nonneg)
      have he : ambientDiscrepancy W V D s σ J ψ ω z u =
          -pk w t z+pk p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))*D t ω := by
        unfold ambientDiscrepancy ambientProtectedCoeff pkW
        rw [if_pos hz]
        have h1 : ENNReal.ofReal u<(σ ω:ℝ≥0∞) := htime.2 ht
        have h2 : ENNReal.ofReal (s u.toNNReal ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) := htime'.2 ht
        have hmax : max u 0=(t:ℝ) := by
          by_cases h : 0≤u
          · rw [max_eq_left h,show (t:ℝ)=u from Real.coe_toNNReal _ h]
          · rw [max_eq_right (le_of_not_ge h),show t=0 from Real.toNNReal_of_nonpos (le_of_not_ge h),NNReal.coe_zero]
        simp only [mem_univ,true_and,h1,h2,if_true,ENNReal.ofReal_lt_top,hzH,hψH,hmax]
        change -pk w t z+pk (Ito.rpath (V · ω)) (max (s t ω:ℝ) 0) (ψ z)*D t ω = _
        rw [max_eq_left (s t ω).coe_nonneg,hpk,hc]
      rw [he]
      have hactive := p.ambient_active_iff hφ ht' hzH hzK
      by_cases hzlive : z∈H\fwdHull w t
      · have hylive := hactive.1 hzlive
        have hpz : ENNReal.ofReal (t:ℝ)<swallowTime w z := by
          exact (not_le.1 (fun hn => hzlive.2 ⟨hzH,hn⟩))
        have hpy : ENNReal.ofReal (p.s (p.C t))<swallowTime p.U (φ (Sec7.targetChange a z)) := by
          exact (not_le.1 (fun hn => hylive.2 ⟨hyH,hn⟩))
        rw [pk_eq_of_lt hpz,pk_eq_of_lt hpy]
        let F := canonicalChart a K (fun u => w u) t
        have hf : fwdMap p.U (p.s (p.C t)) (φ (Sec7.targetChange a z)) =
            F (gmap w t z)-F (W t ω:ℂ) := by
          have h := p.ambient_centered_read ht' hzlive hzK
          rw [←hwread t]
          change _ = canonicalChart a K (fun u => w u) t (gmap w t z)-canonicalChart a K (fun u => w u) t (w t:ℂ)
          rw [p.canonical_eq hw hK ht']
          exact h
        have hd := (p.clock_read hw hw0 hl hr hra hK hφ).2.2.2.1 t htI
        have hder : deriv F (W t ω:ℂ)=(D t ω:ℂ) := by
          rw [←hwread t]
          have he : (fun u : ℝ≥0 => w u)=(W · ω) := funext hwread
          rw [hD t ht']
          simpa only [F,Real.toNNReal_coe,hwread,he] using hd.2.2
        have hpos : 0<(fwdMap w t z).im := Ito.im_fwdMap_pos hw t.coe_nonneg hzlive ⟨t.coe_nonneg,le_rfl⟩
        have hnonneg : 0≤p.s (p.C t) := by rw [←hc]; exact (s t ω).coe_nonneg
        have hpos' : 0<(fwdMap p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im :=
          Ito.im_fwdMap_pos p.Ucont hnonneg hylive ⟨hnonneg,le_rfl⟩
        have hne : (W t ω:ℂ)≠gmap w t z := by
          intro h
          have hh := congrArg Complex.im h
          simp [gmap,w,Ito.rpath,Real.toNNReal_coe] at hh
          linarith
        have hne' : F (W t ω:ℂ)≠F (gmap w t z) := by
          intro h
          rw [h,sub_self] at hf
          rw [hf,zero_im] at hpos'
          exact (lt_irrefl _ hpos')
        have hnoise := shared_noise hne hne' (D t ω) hder
        have hcenter : gmap w t z-(W t ω:ℂ)=fwdMap w t z := by
          simp [gmap,w,Ito.rpath,Real.toNNReal_coe]
        rw [←hf,hcenter] at hnoise
        have hG : -(2/fwdMap w t z).im+(2/fwdMap p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im*D t ω =
            -2*(driverCorrection F (W t ω:ℂ) (gmap w t z)).im := by
          have hTwo (x : ℂ) : (2/x).im=2*(1/x).im := by
            rw [show (2:ℂ)/x=(2:ℝ)*(1/x) by push_cast; ring,im_ofReal_mul]
          rw [hTwo,hTwo]
          linarith only [hnoise]
        rw [hG,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (by simpa only [F,hwread] using hCbound t ht' z hzlive hzK)) (by norm_num)
      · have hzsw : swallowTime w z≤ENNReal.ofReal (t:ℝ) :=
          not_lt.1 (fun h => hzlive (mem_compl_hull hzH h))
        have hysw : swallowTime p.U (φ (Sec7.targetChange a z))≤ENNReal.ofReal (p.s (p.C t)) :=
          not_lt.1 (fun h => hzlive (hactive.2 (mem_compl_hull hyH h)))
        rw [pk_eq_zero_of_le hzsw,pk_eq_zero_of_le hysw]
        simp [hC.le]
    · have hcut1 : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := (not_congr htime).2 ht
      have hcut2 : ¬ ENNReal.ofReal (s t ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) := (not_congr htime').2 ht
      unfold ambientDiscrepancy ambientProtectedCoeff
      rw [if_pos hz,if_neg (fun h => hcut1 h.2),if_neg (fun h => hcut2 h.2)]
      simp [hC.le]
  · simp [ambientDiscrepancy,hz,hC.le]

end IGBlueprint.Lib.N4_1
