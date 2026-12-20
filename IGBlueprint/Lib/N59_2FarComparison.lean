import IGBlueprint.Lib.N59_2ComparisonDomain
import IGBlueprint.Lib.N59_2CoverFarAnchor
import IGBlueprint.Lib.N59_2FreeInverseCollar
import IGBlueprint.Lib.N59_2FiniteFarAccess

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- At arbitrarily large positive source and target real coordinates,
the actual comparison has a full reflected collar with literal lift
zero. -/
theorem joined_far_comparison {A B : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (hA : A.trace⊆closure half\{pole}) (hB : B.trace⊆closure half\{pole})
    {N : Set Sph} (hN : IsOpen N) (hN0 : pt 0∉N) (hNPole : pole∈N) (hNi : InjOn (coverOut u) N)
    (X Y : ℝ) :
    ∃ x y : ℝ,X<x ∧ Y<y ∧ ∃ ε>0,∃ G : ℂ→ℂ,
      ball (x:ℂ) ε∩H⊆joinedSourceDomain A B u N ∧
      G x=(y:ℂ) ∧ DifferentiableOn ℂ G (ball (x:ℂ) ε) ∧
      (∀ z∈ball (x:ℂ) ε,G (conj z)=conj (G z)) ∧
      MapsTo G (ball (x:ℂ) ε∩H) H ∧ InjOn G (ball (x:ℂ) ε∩H) ∧
      EqOn G (joinedHydroComparison A B u) (ball (x:ℂ) ε∩H) ∧
      (∃ d : ℝ,0<d ∧ deriv G x=(d:ℂ)) ∧
      Tendsto (fun z => coverArgument (localCoord A.hydroChart z)+A.hydroArg z-B.hydroArg (joinedHydroComparison A B u z)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let P := coverOut u
  let S := localCoord P
  let V := joinedPhysicalDomain A B u N
  let U := joinedSourceDomain A B u N
  let J := joinedHydroComparison A B u
  obtain ⟨R₁,hR₁,hAfree⟩ := finite_far_access hA0 hA X
  obtain ⟨R₂,hR₂,hBfree⟩ := finite_far_access hB0 hB Y
  obtain ⟨R₃,hR₃,hPfree⟩ := cover_far_positive_access hu hN hN0 hNPole hNi R₂
  obtain ⟨R₄,hR₄⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (show ∀ᶠ z : ℂ in cocompact ℂ,pt z∈N from by
      have ht := OnePoint.tendsto_coe_infty (X:=ℂ)
      rw [Filter.coclosedCompact_eq_cocompact] at ht
      exact ht.eventually (hN.mem_nhds hNPole)) (0:ℂ)
  let r := max (max R₁ R₃) (max R₄ 1)+1
  have hr1 : r∈Ici R₁ := by dsimp [r]; change R₁ ≤ max (max R₁ R₃) (max R₄ 1)+1; linarith [le_max_left R₁ R₃,le_max_left (max R₁ R₃) (max R₄ 1)]
  have hr3 : r∈Ici R₃ := by dsimp [r]; change R₃ ≤ max (max R₁ R₃) (max R₄ 1)+1; linarith [le_max_right R₁ R₃,le_max_left (max R₁ R₃) (max R₄ 1)]
  have hr0 : 0<r := hR₁.trans_le hr1
  have hrN : realPt r∈N := hR₄ (by rw [mem_compl_iff,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,not_le]; dsimp [r]; linarith [le_max_left R₄ 1,le_max_right (max R₁ R₃) (max R₄ 1)])
  obtain ⟨v,hv,hPv,hα⟩ := hPfree r hr3
  obtain ⟨x,hx,hAx,hAxarg,ρ,hρ,hAρ⟩ := hAfree r hr1
  obtain ⟨y,hy,hBy,hByarg,σ,hσ,hBσ⟩ := hBfree v hv.le
  obtain ⟨a,ha,F,hFd,hFE,hFx,hFr,hFm,hFi,d,hd,hder⟩ := free_inverse_hydro_collar hA0 hA hρ hAρ hAx
  obtain ⟨v',hv',b,hb,T,hTd,hTE,hTr,hTm,hTi,n,hn⟩ := cover_real_regular hu hN hN0 hNPole hNi hrN
  have hvv : v'=v := N4_5D.realPt_inj (hv'.symm.trans hPv)
  have hTrv : T r=(v:ℂ) := by
    rw [hTE ⟨by simp [Hbar],mem_ball_self hb⟩]
    exact Hydro.localCoord_pt hPv
  obtain ⟨hc,hc0,hcH⟩ := finite_halfCut_properties hB0 hB
  have hKB := Hydro.isHPHull_fillH_track (t:=1) hc.continuousOn hc0.le
  have hgB := finite_halfCut_mapOut hB0 hB
  obtain ⟨M,hM,hMv⟩ := ConformalImageFull.IsMapOut.exists_isRefl hKB hgB hσ hBσ
  have hMv' : M v=(y:ℂ) := by
    have hfB := finite_halfCut_hydro hB0 hB
    have hfB' : Hydro.IsHydro (H\fillH (B.halfCut.track 1)) (B.halfCut.cap 1) B.hydroChart := by
      change Hydro.IsHydro (B.halfCut.exterior 1) (B.halfCut.cap 1) B.hydroChart at hfB
      rwa [finite_halfCut_exterior hB0 hB] at hfB
    have hh := hydro_free_access_unique hKB hgB hfB' hσ hBσ (N4_5B.realPt_mem_frontier y).1 hBy
    have hh' := N4_5D.realPt_inj hh
    change M v=N29_3R.bv (B.halfCut.g 1) v at hMv
    rw [hMv,hh']
    apply Complex.ext <;> simp [N29_3R.im_bv hKB hgB hσ hBσ]
  have hTc : ContinuousAt T (r:ℂ) := (hTd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hb))).continuousAt
  have hFc : ContinuousAt F (x:ℂ) := (hFd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self ha))).continuousAt
  have hnear : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),
      F z∈ball (r:ℂ) b ∧ F z∈ball (r:ℂ) ρ ∧ pt (F z)∈N ∧ T (F z)∈ball (v:ℂ) (σ/2) := by
    have hT0 := ((show ContinuousAt T (F x) by rw [hFx]; exact hTc).comp (f := F) hFc).eventually_mem (by change ball (v:ℂ) (σ/2)∈𝓝 (T (F x)); rw [hFx,hTrv]; exact ball_mem_nhds _ (by positivity))
    exact (hFc.eventually_mem (by rw [hFx]; exact ball_mem_nhds _ hb)).and
      ((hFc.eventually_mem (by rw [hFx]; exact ball_mem_nhds _ hρ)).and
       (((OnePoint.continuous_coe.continuousAt.comp hFc).eventually_mem (by change N∈𝓝 (pt (F x)); rw [hFx]; exact hN.mem_nhds hrN)).and hT0))
  obtain ⟨e,he,hemap⟩ := Metric.eventually_nhds_iff.1 hnear
  let ε := min a e/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεa : ε<a := by dsimp [ε]; linarith [min_le_left a e]
  have hεe : ε<e := by dsimp [ε]; linarith [min_le_right a e]
  have hsub : ball (x:ℂ) ε⊆ball (x:ℂ) a := ball_subset_ball hεa.le
  have hmap (z : ℂ) (hz : z∈ball (x:ℂ) ε) := hemap (ball_subset_ball hεe.le hz)
  let G := M ∘ T ∘ F
  have hGd : DifferentiableOn ℂ G (ball (x:ℂ) ε) := hM.diff.comp (hTd.comp (hFd.mono hsub) (fun z hz => (hmap z hz).1)) (fun z hz => (hmap z hz).2.2.2)
  have hGx : G x=(y:ℂ) := by change M (T (F x))=_; rw [hFx,hTrv,hMv']
  have hGref (z : ℂ) (hz : z∈ball (x:ℂ) ε) : G (conj z)=conj (G z) := by
    change M (T (F (conj z)))=conj (M (T (F z)))
    rw [hFr z (hsub hz),hTr _ (hmap z hz).1,hM.symm _ (hmap z hz).2.2.2]
  have hactual (z : ℂ) (hz : z∈ball (x:ℂ) ε∩H) : z∈U ∧ G z=J z := by
    have hfz := hFE ⟨(show 0<z.im from hz.2).le,hsub hz.1⟩
    have hFH := hFm ⟨hsub hz.1,hz.2⟩
    have hTz := hTE ⟨(show 0<(F z).im from hFH).le,(hmap z hz.1).1⟩
    have hTH := hTm ⟨(hmap z hz.1).1,hFH⟩
    have hAex : F z∈A.halfCut.exterior 1 := by
      rw [finite_halfCut_exterior hA0 hA]
      exact ⟨hFH,fun hk => disjoint_left.1 hAρ (hmap z hz.1).2.1 hk⟩
    have hBex : T (F z)∈B.halfCut.exterior 1 := by
      rw [finite_halfCut_exterior hB0 hB]
      exact ⟨hTH,fun hk => disjoint_left.1 hBσ (ball_subset_ball (by linarith) (hmap z hz.1).2.2.2) hk⟩
    refine ⟨⟨hz.2,?_⟩,?_⟩
    · change localCoord A.hydroChart z∈V
      rw [←hfz]
      exact ⟨⟨hAex,(hmap z hz.1).2.2.1⟩,by change localCoord (coverOut u) (F z)∈B.halfCut.exterior 1; rw [←hTz]; exact hBex⟩
    · change M (T (F z))=B.halfCut.g 1 (S (localCoord A.hydroChart z))
      rw [hM.eqOn ⟨(hmap z hz.1).2.2.2,hTH⟩,hTz,hfz]
  obtain ⟨hVo,hUo,hfb,hgm,hJd,hJi,hJm,hJE,hL⟩ := joined_comparison_domain hu hA0 hB0 hA hB hN hNi
  have hGm : MapsTo G (ball (x:ℂ) ε∩H) H := fun z hz => (hactual z hz).2.symm ▸ hJm (hactual z hz).1
  have hGi : InjOn G (ball (x:ℂ) ε∩H) := fun z hz w hw hh => hJi (hactual z hz).1 (hactual w hw).1 ((hactual z hz).2.symm.trans (hh.trans (hactual w hw).2))
  have hGr (z : ℂ) (hz : z∈ball (x:ℂ) ε) (hz0 : z.im=0) : (G z).im=0 := by
    have he : conj z=z := by apply Complex.ext <;> simp [hz0]
    have hh := congrArg Complex.im (hGref z hz)
    rw [he,conj_im] at hh
    linarith
  obtain ⟨d',hd',hder'⟩ := N4_6PositiveReal.reflected_deriv_positive hε hGd hGr hGm hGi
  have hmem : ∀ᶠ z in 𝓝[H] (x:ℂ),z∈ball (x:ℂ) ε∩H := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
  have hfLim : Tendsto (localCoord A.hydroChart) (𝓝[H] (x:ℂ)) (𝓝[H] (r:ℂ)) := by
    have hF0 := hFc.tendsto.mono_left (show 𝓝[H] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
    rw [hFx] at hF0
    refine tendsto_nhdsWithin_iff.2 ⟨hF0.congr' (hmem.mono fun z hz => hFE ⟨(show 0<z.im from hz.2).le,hsub hz.1⟩),?_⟩
    filter_upwards [hmem] with z hz
    rw [←hFE ⟨(show 0<z.im from hz.2).le,hsub hz.1⟩]
    exact hFm ⟨hsub hz.1,hz.2⟩
  have hJlim : Tendsto J (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)) := by
    have hG0 := (hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))).continuousAt.tendsto.mono_left (show 𝓝[H] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
    rw [hGx] at hG0
    exact tendsto_nhdsWithin_iff.2 ⟨hG0.congr' (hmem.mono fun z hz => (hactual z hz).2),hmem.mono fun z hz => hJm (hactual z hz).1⟩
  have hlim := ((hα.comp hfLim).add hAxarg).sub (hByarg.comp hJlim)
  refine ⟨x,y,hx,hy,ε,hε,G,fun z hz => (hactual z hz).1,hGx,hGd,hGref,hGm,hGi,fun z hz => (hactual z hz).2,⟨d',hd',hder'⟩,?_⟩
  simpa only [zero_add,sub_zero,Function.comp_apply] using hlim

end IGBlueprint.Lib.N59_2
