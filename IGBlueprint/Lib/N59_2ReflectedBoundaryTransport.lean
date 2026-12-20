import IGBlueprint.Lib.N59_2ReflectedProfileNorm
import IGBlueprint.Lib.N59_2ReflectedCompactImage
import IGBlueprint.Lib.N59_2LiteralCorrection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open N28_3

/-- The frozen literal H³-family boundary reading transfers through a
regular real holomorphic chart and its local reflected inverse. -/
theorem reflected_boundary_value {U V : Window} {F G : ℂ→ℂ} {x y ε R : ℝ}
    (hε : 0<ε) (hV : points V=ball (y:ℂ) ε∩H)
    (hG : DifferentiableOn ℂ G (ball (y:ℂ) ε)) (hi : InjOn G (ball (y:ℂ) ε))
    (hm : MapsTo G (points V) (points U))
    (hF : DifferentiableOn ℂ F (ball (x:ℂ) R)) (hFi : InjOn F (ball (x:ℂ) R))
    (href : ∀ z∈ball (x:ℂ) R,F (conj z)=conj (F z))
    (hFG : ∀ z∈points V,F (G z)=z)
    (hGF : ∀ w∈ball (x:ℂ) R,F w∈points V → G (F w)=w)
    {I J : Set ℝ} (hI : IsOpen I) (hJ : J⊆Ioo (y-ε) (y+ε))
    (hreal : ∀ r∈J,(G r).im=0) (hpos : ∀ r∈J,0<(deriv G r).re)
    (hIJ : ∀ r∈J,(G r).re∈I∩Ioo (x-R) (x+R))
    {e : ℂ→ℝ} (he : ContinuousOn e (points V)) {h : Fld U}
    {b c : ℝ} (hb : boundaryValue h I b)
    (hc : ∀ r∈J,Tendsto e (𝓝[H] (r:ℂ)) (𝓝 c)) :
    boundaryValue (pullAdd V G e h) J (b+c) := by
  have hVb : points V⊆ball (y:ℂ) ε := by rw [hV]; exact inter_subset_left
  have hGd := hG.mono hVb
  have hGi := hi.mono hVb
  refine boundary_value_pullAdd hGd hGi hm he hb ?_ ?_
  · intro P hPs hPj K hK hKH hKJ Φ hΦ hB
    have hthin : ∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆points V := by
      rw [hV]
      exact thinTest_eventually_halfDisk hK hKH hε (hKJ.trans hJ) Φ hΦ
    have hbase (z : ℂ) (hz : z∈K) : (z.re:ℂ)∈ball (y:ℂ) ε := by
      have hh := hJ (hKJ (mem_image_of_mem _ hz))
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [hh.1,hh.2]
    obtain ⟨ρ,hρ,L,hL,hLH,hLI,hmap⟩ := reflected_chart_compact_image isOpen_ball hG hK hKH
      (hI.inter isOpen_Ioo) hbase (fun z hz => hreal _ (hKJ (mem_image_of_mem _ hz)))
      (fun z hz => hpos _ (hKJ (mem_image_of_mem _ hz))) (fun z hz => hIJ _ (hKJ (mem_image_of_mem _ hz)))
    have hLbase (z : ℂ) (hz : z∈L) : (z.re:ℂ)∈ball (x:ℂ) R := by
      have hh := (hLI (mem_image_of_mem _ hz)).2
      rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith [hh.1,hh.2]
    have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1)
    have hS : ∀ᶠ n in atTop,tsupport (thinTest (Φ n) n)⊆points V ∧
        tsupport (rescaleTest (P (asTest V (thinTest (Φ n) n))) (by positivity : 0<(2:ℝ)^n))⊆L := by
      filter_upwards [hthin,hlim.eventually (Iio_mem_nhds hρ)] with n hn hsmall
      refine ⟨hn,local_rescaled_push_support hPs hPj hGd hGi (Φ n) n hn (hΦ n) hL ?_⟩
      have hd : 0<(2:ℝ)^n := by positivity
      have ht : ((2:ℝ)^n)⁻¹∈Ioc 0 ρ := ⟨inv_pos.2 hd,hsmall.le⟩
      simpa only [inv_inv] using hmap _ ht
    obtain ⟨B,hB⟩ := hB
    obtain ⟨C,hC⟩ := reflected_profile_norm_uniform hF hFi href hGd hFG hGF hPs hPj hL hLbase Φ hB hS
    exact ⟨hthin,L,hL,hLH,hLI.trans inter_subset_left,C,(hS.and hC).mono (fun n hn => ⟨hn.1.2,hn.2⟩)⟩
  · intro K hK hKH hKJ Φ hΦ hB
    apply literal_correction_limit he hc hK hKH hKJ Φ hΦ hB
    rw [hV]
    exact thinTest_eventually_halfDisk hK hKH hε (hKJ.trans hJ) Φ hΦ

end IGBlueprint.Lib.N59_2
