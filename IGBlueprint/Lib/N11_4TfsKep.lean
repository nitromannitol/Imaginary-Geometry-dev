import IGBlueprint.Lib.N11_4RchSid
import IGBlueprint.Lib.N11_4ChartChange

/-! # Node 11.4, the two sides of a chord: two charts keep the sides of a boundary point

`keep`: let `φ`, `g` be charts of parts of the half plane. Near `0` the inside of `φ` goes into the domain of `g` and its line does not. Then
`φ x = g (h x)` near `0` on the line, where `h x` lies on the same side of `h 0` as `x` of `0`. This is `N11_4Rch.side_keep` without the clause that `g`
is one to one there: the change of charts is continuous at the line by `chart_change`. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rch

theorem half_fin {p : Sph} (h : p ∈ half) : p ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h)

theorem zero_cl : (pt 0 : Sph) ∈ closure half := StrongMarkov.pt_mem_closure_half' (by simp)

theorem keep {g φ : SphereMap} {U V : Region} (hg : Extended g half V) (hV : V ⊆ half) (hφ : Extended φ half U) (hU : U ⊆ half)
    (hp : g pole ≠ φ (pt 0)) (hin : ∀ᶠ u in 𝓝[half] (pt 0), φ u ∈ V) (hre : ∀ᶠ x : ℝ in 𝓝 0, φ (realPt x) ∉ V) :
    ∃ y₀ : ℝ, g (realPt y₀) = φ (pt 0) ∧ ∃ δ > 0, ∃ h : ℝ → ℝ, h 0 = y₀ ∧ ContinuousOn h (Ioo (-δ) δ) ∧
      (∀ x ∈ Ioo (-δ) δ, g (realPt (h x)) = φ (realPt x)) ∧ ∀ x ∈ Ioo (-δ) δ, (0 < x → y₀ < h x) ∧ (x < 0 → h x < y₀) := by
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ z ∈ ball (0 : ℂ) ρ, (0 < z.im → φ (pt z) ∈ V) ∧ (z.im = 0 → φ (pt z) ∉ V) := by
    rw [eventually_nhdsWithin_iff] at hin
    have e2 := (N11_4Rch.pt_cont.continuousAt (x := (0 : ℂ))).eventually hin
    have e3 : ∀ᶠ z : ℂ in 𝓝 0, φ (realPt z.re) ∉ V := (Complex.continuous_re.tendsto' 0 0 zero_re).eventually hre
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (e2.and e3)
    refine ⟨ρ, hρ, fun z hz => ⟨fun h1 => (h z hz).1 (pt_half.2 h1), fun h1 => ?_⟩⟩
    have h2 := (h z hz).2
    rwa [show realPt z.re = pt z from congrArg pt (Complex.ext rfl h1.symm)] at h2
  set S : Set Sph := closure half ∩ pt '' ball (0 : ℂ) ρ with hS
  have hO : IsOpen (pt '' ball (0 : ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨T, Tc, Te, Tm, TS, Td⟩ := chart_change hg hV hφ.2 (fun z hz => hφ.1.2.2.2.2 z hz.1 (half_fin (hU (hφ.1.2.2.1.mapsTo hz.1))))
    (S := S) inter_subset_left fun q hq => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hq.2), self_mem_nhdsWithin] with u hu hu'
      obtain ⟨z, hz, rfl⟩ := hu
      exact (hball z hz).1 (pt_half.1 hu')
  have hSm : ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → pt z ∈ S := fun z hz hi => ⟨StrongMarkov.pt_mem_closure_half' hi, z, hz, rfl⟩
  have hTe : ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im → g (T (pt z)) = φ (pt z) := fun z hz hi => Te (Or.inl (hSm z hz hi))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hTc : ContinuousOn (fun z => T (pt z)) (ball (0 : ℂ) ρ ∩ {z | 0 ≤ z.im}) :=
    (Tc.mono subset_union_left).comp N11_4Rch.pt_cont.continuousOn fun z hz => hSm z hz.1 hz.2
  obtain ⟨δ, hδ, hδρ, hfin⟩ : ∃ δ > 0, δ ≤ ρ ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → T (pt z) ≠ pole := by
    have h1 : ∀ᶠ z in 𝓝[ball (0 : ℂ) ρ ∩ {z | 0 ≤ z.im}] (0 : ℂ), T (pt z) ≠ pole :=
      (hTc 0 ⟨h0, (le_rfl : (0 : ℝ) ≤ 0)⟩).eventually (isOpen_ne.mem_nhds fun e => hp (by rw [← e]; exact hTe 0 h0 le_rfl))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun z hz hi =>
      h3 z (ball_subset_ball (min_le_left _ _) hz) ⟨ball_subset_ball (min_le_right _ _) hz, hi⟩⟩
  have hsub : ball (0 : ℂ) δ ⊆ ball (0 : ℂ) ρ := ball_subset_ball hδρ
  set F : ℂ → ℂ := fun z => value (T (pt z)) with hF
  have hv : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = T (pt z) := fun z hz hi => N17_2Chart.pt_value (hfin z hz hi)
  have hinV : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → pt z ∈ half ∩ φ ⁻¹' V := fun z hz hi => ⟨pt_half.2 hi, (hball z (hsub hz)).1 hi⟩
  have hrl : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → T (pt z) ∉ half := fun z hz hi k =>
    (hball z (hsub hz)).2 hi (hTe z (hsub hz) hi.ge ▸ hg.1.2.2.1.mapsTo k)
  have hFr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz hi => by
    refine le_antisymm (not_lt.1 fun h => hrl z hz hi (hv z hz hi.ge ▸ pt_half.2 h)) ?_
    exact N9_3.im_nonneg_of_mem_closure_half (hv z hz hi.ge ▸ TS (hSm z (hsub hz) hi.ge))
  have hFc : ContinuousOn F (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin z hz.1 hz.2))
      ((hTc z ⟨hsub hz.1, hz.2⟩).mono fun w hw => ⟨hsub hw.1, hw.2⟩)
  have hm := up_mono (f := F) (δ := δ) hFc (fun z hz => (Td z (hinV z hz.1 hz.2)).differentiableWithinAt) hFr
    fun z hz hi => pt_half.1 (hv z hz (le_of_lt hi) ▸ Tm (hinV z hz hi))
  have hb : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact ht
  have hr0 : ∀ t : ℝ, (0 : ℝ) ≤ (t : ℂ).im := fun t => (ofReal_im t).ge
  have h0I : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have key : ∀ t ∈ Ioo (-δ) δ, g (realPt (F t).re) = φ (realPt t) := fun t ht => by
    have : realPt (F t).re = T (pt t) := by
      rw [← hv _ (hb t ht) (hr0 t)]
      exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, hFr _ (hb t ht) (ofReal_im t)]))
    rw [this]; exact hTe _ (hsub (hb t ht)) (hr0 t)
  have k0 : g (realPt (F ((0 : ℝ) : ℂ)).re) = φ (pt 0) := by rw [key 0 h0I]; simp [realPt]
  refine ⟨(F ((0 : ℝ) : ℂ)).re, k0, δ, hδ, fun t => (F t).re, rfl, ?_, key, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Complex.continuous_re.comp_continuousOn (hFc.comp Complex.continuous_ofReal.continuousOn fun t ht => ⟨hb t ht, hr0 t⟩)
  · by_contra k
    refine N77_3Fin.Sup.ext_const hφ h (φ (pt 0)) fun t ht => ?_
    have ht' : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2.trans hx.2⟩
    have h3 : (F t).re = (F ((0 : ℝ) : ℂ)).re := le_antisymm ((hm ht' hx ht.2.le).trans (not_lt.1 k)) (hm h0I ht' ht.1.le)
    rw [← key t ht', h3, k0]
  · by_contra k
    refine N77_3Fin.Sup.ext_const hφ h (φ (pt 0)) fun t ht => ?_
    have ht' : t ∈ Ioo (-δ) δ := ⟨hx.1.trans ht.1, by linarith [ht.2]⟩
    have h3 : (F t).re = (F ((0 : ℝ) : ℂ)).re := le_antisymm (hm ht' h0I ht.2.le) ((not_lt.1 k).trans (hm hx ht' ht.1.le))
    rw [← key t ht', h3, k0]

end IGBlueprint.Lib.N11_4Tfs
