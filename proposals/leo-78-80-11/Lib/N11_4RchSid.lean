import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.S2_N11_4FrCTop
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.S2_N11_4Orient

/-!
# Node 11.4, `ChartStepR`: two charts which agree near a boundary point keep the two sides of the line

`side_keep`: let `f`, `φ` be charts of `U`, `W` with the same value `p` at `0`. Near `p` the chart `f` is one to one, the inside of `φ`
goes into `U` and its line does not. Then `φ (x) = f (h x)` near `0` on the line, where `h x` has the sign of `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4Rch

open IGBlueprint.Lib.N11_4FrC (on_line line_off line_cl pole_off)

/-- A map of a half disc which is holomorphic inside, sends it up and is real on the diameter does not decrease on the diameter. -/
theorem up_mono {f : ℂ → ℂ} {δ : ℝ} (hc : ContinuousOn f (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) δ ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (f z).im = 0)
    (hu : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → 0 < (f z).im) :
    MonotoneOn (fun t : ℝ => (f t).re) (Ioo (-δ) δ) := by
  obtain ⟨g, hg, hgf⟩ := N4_2.reflection f 0 δ (by simpa using hc) (by simpa using hd)
    (by simpa using hr)
  rw [ofReal_zero] at hg hgf
  have hmem : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := by
    intro t ht
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hgr : ∀ t ∈ Ioo (-δ) δ, g t = f t := fun t ht => hgf _ (hmem t ht) (by simp)
  have hder : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t : ℝ => (f t).re) (deriv g t).re t := by
    intro t ht
    have h1 : HasDerivAt g (deriv g t) t :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    refine h1.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu'
    exact congrArg re (hgr u hu').symm
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
  have ht := interior_subset ht
  rw [(hder t ht).deriv]
  by_contra hneg
  rw [not_le] at hneg
  have h1 : HasDerivAt g (deriv g t) t :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
  have h2 : HasDerivAt (fun e : ℝ => (t : ℂ) + e * I) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
    simpa using this
  have h3 : HasDerivAt (fun e : ℝ => (g ((t : ℂ) + e * I)).im) (deriv g t).re 0 := by
    have h1' : HasDerivAt g (deriv g t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by
      simpa using h1
    have h4 := h1'.comp (0 : ℝ) h2
    have h5 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    simpa [Function.comp_def, mul_im] using h5
  have hg0 : (g t).im = 0 := by
    rw [hgr t ht]
    exact hr _ (hmem t ht) (by simp)
  have h6 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (g ((t : ℂ) + e * I)).im < 0 := by
    have := h3.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with e he hpos
    have hpos' : (0 : ℝ) < e := hpos
    simp only [zero_add, ofReal_zero, zero_mul, add_zero, hg0, sub_zero, smul_eq_mul] at he
    by_contra hcon
    exact absurd he (not_lt.2 (mul_nonneg (inv_nonneg.2 hpos'.le) (not_lt.1 hcon)))
  have h7 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + e * I ∈ ball (0 : ℂ) δ := by
    have hct : Continuous fun e : ℝ => (t : ℂ) + e * I := by fun_prop
    refine nhdsWithin_le_nhds (hct.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
    simpa using hmem t ht
  obtain ⟨e, he1, he2, he3⟩ := (h6.and (h7.and self_mem_nhdsWithin)).exists
  have him : ((t : ℂ) + e * I).im = e := by simp
  have hpos : 0 < ((t : ℂ) + e * I).im := by
    rw [him]
    exact he3
  rw [hgf _ he2 hpos.le] at he1
  exact lt_asymm he1 (hu _ he2 hpos)

/-- **Two charts keep the two sides of the line.** -/
theorem side_keep {f φ : SphereMap} {U W : Region} (hf : Extended f half U) (hφ : Extended φ half W) (hU : pole ∉ U)
    (h0 : φ (pt 0) = f (pt 0))
    (huq : ∀ᶠ q in 𝓝 (f (pt 0)), ∀ u ∈ closure half, ∀ v ∈ closure half, f u = q → f v = q → v = u)
    (hin : ∀ᶠ u in 𝓝[half] (pt 0), φ u ∈ U) (hre : ∀ᶠ x : ℝ in 𝓝 0, φ (realPt x) ∉ U) :
    ∃ δ > 0, ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContinuousOn h (Ioo (-δ) δ) ∧ (∀ x ∈ Ioo (-δ) δ, f (realPt (h x)) = φ (realPt x)) ∧
      ∀ x ∈ Ioo (-δ) δ, (0 < x → 0 < h x) ∧ (x < 0 → h x < 0) := by
  have h0c : (pt 0 : Sph) ∈ closure half := N11_4.zero_mem_closure_half
  have hφ0 : ContinuousWithinAt φ (closure half) (pt 0) := hφ.2 _ h0c
  -- a first half disc
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ z ∈ ball (0 : ℂ) ρ, 0 ≤ z.im →
      (∀ u ∈ closure half, ∀ v ∈ closure half, f u = φ (pt z) → f v = φ (pt z) → v = u) ∧
      (0 < z.im → φ (pt z) ∈ U) ∧ (z.im = 0 → φ (pt z) ∉ U) := by
    have e1 : ∀ᶠ u in 𝓝[closure half] (pt 0), ∀ a ∈ closure half, ∀ v ∈ closure half, f a = φ u → f v = φ u → v = a :=
      hφ0.eventually (by rw [h0]; exact huq)
    rw [eventually_nhdsWithin_iff] at e1 hin
    have e2 := (pt_cont.continuousAt (x := (0 : ℂ))).eventually (e1.and hin)
    have e3 : ∀ᶠ z : ℂ in 𝓝 0, φ (realPt z.re) ∉ U := (Complex.continuous_re.tendsto' 0 0 zero_re).eventually hre
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (e2.and e3)
    refine ⟨ρ, hρ, fun z hz hi => ⟨(h z hz).1.1 (StrongMarkov.pt_mem_closure_half' hi), fun h1 => (h z hz).1.2 (pt_half.2 h1), fun h1 => ?_⟩⟩
    have h2 := (h z hz).2
    rwa [show realPt z.re = pt z from congrArg pt (Complex.ext rfl h1.symm)] at h2
  set D : Set ℂ := ball (0 : ℂ) ρ ∩ {z | 0 ≤ z.im} with hD
  have hDc : ∀ z ∈ D, pt z ∈ closure half := fun z hz => StrongMarkov.pt_mem_closure_half' hz.2
  have hφD : ContinuousOn (fun z => φ (pt z)) D := hφ.2.comp pt_cont.continuousOn hDc
  -- the preimages
  have hex : ∀ z ∈ D, ∃ u ∈ closure half, f u = φ (pt z) := by
    intro z hz
    have h1 : φ (pt z) ∈ closure U := by
      have h2 : z ∈ closure (ball (0 : ℂ) ρ ∩ {w | 0 < w.im}) := by
        refine isOpen_ball.inter_closure ⟨hz.1, ?_⟩
        rw [Complex.closure_setOfPred_lt_im]
        exact hz.2
      have h3 := ((hφD z hz).mono (fun w hw => ⟨hw.1, (show (0 : ℝ) < w.im from hw.2).le⟩ : ball (0 : ℂ) ρ ∩ {w | 0 < w.im} ⊆ D)).mem_closure_image h2
      refine closure_mono ?_ h3
      rintro _ ⟨w, hw, rfl⟩
      exact (hball w hw.1 (le_of_lt hw.2)).2.1 hw.2
    rwa [N77_3Fin.closure_eq hf] at h1
  choose! g hg1 hg2 using hex
  have huq' : ∀ z ∈ D, ∀ u ∈ closure half, f u = φ (pt z) → u = g z := fun z hz u hu e =>
    (hball z hz.1 hz.2).1 _ (hg1 z hz) u hu (hg2 z hz) e
  have hgc : ContinuousOn g D := by
    intro z hz
    refine (isClosed_closure (s := half)).isCompact.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using hg1 w hw
    intro y hy hc
    have h2 : MapClusterPt (f y) (𝓝[D] z) (f ∘ g) := by
      refine MapClusterPt.tendsto_comp' ?_ hc
      refine (hf.2 y hy).mono_left (inf_le_inf_left _ ?_)
      refine tendsto_principal.2 ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using hg1 w hw
    have h3 : Tendsto (f ∘ g) (𝓝[D] z) (𝓝 (φ (pt z))) := by
      refine (hφD z hz).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hg2 w hw).symm
    have h4 : f y = φ (pt z) := by
      have : (𝓝 (f y) ⊓ 𝓝 (φ (pt z))).NeBot := ClusterPt.mono h2 h3
      exact eq_of_nhds_neBot this
    exact huq' z hz y hy h4
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hρ, (le_rfl : (0 : ℝ) ≤ 0)⟩
  have g0 : g 0 = pt 0 := (huq' 0 h0D _ h0c h0.symm).symm
  -- a smaller one, where the preimages are finite
  obtain ⟨δ, hδ, hδρ, hfin⟩ : ∃ δ > 0, δ ≤ ρ ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → g z ≠ pole := by
    have h1 : ∀ᶠ z in 𝓝[D] (0 : ℂ), g z ≠ pole :=
      (hgc 0 h0D).eventually (isOpen_ne.mem_nhds (by rw [g0]; exact OnePoint.coe_ne_infty 0))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun z hz hi =>
      h3 z (ball_subset_ball (min_le_left _ _) hz) ⟨ball_subset_ball (min_le_right _ _) hz, hi⟩⟩
  have hDδ : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → z ∈ D := fun z hz hi => ⟨ball_subset_ball hδρ hz, hi⟩
  set F : ℂ → ℂ := fun z => value (g z) with hF
  have hv : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = g z := fun z hz hi => N17_2Chart.pt_value (hfin z hz hi)
  have hup : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → g z ∈ half := fun z hz hi => by
    by_contra k
    refine N77_3Fin.Sup.ext_out hf (hg1 z (hDδ z hz hi.le)) k ?_
    rw [hg2 z (hDδ z hz hi.le)]
    exact (hball z (hDδ z hz hi.le).1 hi.le).2.1 hi
  have hrl : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → g z ∉ half := fun z hz hi k =>
    (hball z (hDδ z hz hi.ge).1 hi.ge).2.2 hi (hg2 z (hDδ z hz hi.ge) ▸ hf.1.2.2.1.mapsTo k)
  have hFr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz hi => by
    refine le_antisymm (not_lt.1 fun h => hrl z hz hi (hv z hz hi.ge ▸ pt_half.2 h)) ?_
    exact N11_4.im_nonneg_of_mem_closure_half (hv z hz hi.ge ▸ hg1 z (hDδ z hz hi.ge))
  have hcf := N13_1Fin.cc_conformal (x := f (pt 0)) (y := f pole) hU ⟨hf, rfl, rfl⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcf
  have hm := up_mono (f := F) (δ := δ) (fun z hz => ?_) (fun z hz => ?_) hFr fun z hz hi => ?_
  rotate_left
  · refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin z hz.1 hz.2)) ?_
    exact (hgc z (hDδ z hz.1 hz.2)).mono fun w hw => hDδ w hw.1 hw.2
  · -- holomorphic inside
    have hφU : ∀ w ∈ ball (0 : ℂ) δ ∩ {z | 0 < z.im}, φ (pt w) ∈ U := fun w hw =>
      (hball w (hDδ w hw.1 (le_of_lt hw.2)).1 (le_of_lt hw.2)).2.1 hw.2
    have hφp : ∀ w ∈ ball (0 : ℂ) δ ∩ {z | 0 < z.im}, pt (localCoord φ w) = φ (pt w) := fun w hw =>
      N17_2Chart.pt_value fun e => hU (e ▸ hφU w hw)
    have hFe : ∀ w ∈ ball (0 : ℂ) δ ∩ {z | 0 < z.im},
        F w = Function.invFunOn (localCoord f) QuantumZipper.H (localCoord φ w) := fun w hw => by
      have hw0 : (0 : ℝ) ≤ w.im := le_of_lt hw.2
      have hFH : F w ∈ QuantumZipper.H := pt_half.1 (hv w hw.1 hw0 ▸ hup w hw.1 hw.2)
      have e1 : localCoord f (F w) = localCoord φ w := by
        show value (f (pt (F w))) = value (φ (pt w))
        rw [hv w hw.1 hw0, hg2 w (hDδ w hw.1 hw0)]
      have h1 : localCoord φ w ∈ localCoord f '' QuantumZipper.H := ⟨_, hFH, e1⟩
      exact hcf.2.injOn hFH (Function.invFunOn_mem h1) (e1.trans (Function.invFunOn_eq h1).symm)
    have hd1 : DifferentiableAt ℂ (localCoord φ) z :=
      hφ.1.2.2.2.2 z (pt_half.2 hz.2) fun e => hU (e ▸ hφU z hz)
    have hopen : IsOpen {w : ℂ | pt w ∈ U} := hf.1.2.1.1.preimage pt_cont
    have hd2 := (hinv.1 (localCoord φ z) (by show pt _ ∈ U; rw [hφp z hz]; exact hφU z hz)).differentiableAt
      (hopen.mem_nhds (by show pt _ ∈ U; rw [hφp z hz]; exact hφU z hz))
    refine (DifferentiableAt.differentiableWithinAt (hd2.comp z hd1)).congr hFe (hFe z hz)
  · exact pt_half.1 (hv z hz hi.le ▸ hup z hz hi)
  have hb : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hr0 : ∀ t : ℝ, (0 : ℝ) ≤ (t : ℂ).im := fun t => (ofReal_im t).ge
  have h0I : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have key : ∀ t ∈ Ioo (-δ) δ, realPt (F t).re = g t := fun t ht => by
    rw [← hv _ (hb t ht) (hr0 t)]
    exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, hFr _ (hb t ht) (ofReal_im t)]))
  have key2 : ∀ t ∈ Ioo (-δ) δ, f (realPt (F t).re) = φ (realPt t) := fun t ht => by
    rw [key t ht]; exact hg2 _ (hDδ _ (hb t ht) (hr0 t))
  have hF0 : (F ((0 : ℝ) : ℂ)).re = 0 := by
    show (value (g ((0 : ℝ) : ℂ))).re = 0
    rw [ofReal_zero, g0]; rfl
  refine ⟨δ, hδ, fun t => (F t).re, hF0, ?_, key2, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine Complex.continuous_re.comp_continuousOn ?_
    intro t ht
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin _ (hb t ht) (hr0 t))) ?_
    exact (hgc _ (hDδ _ (hb t ht) (hr0 t))).comp Complex.continuous_ofReal.continuousWithinAt fun w hw => hDδ _ (hb w hw) (hr0 w)
  · by_contra k
    refine N77_3Fin.Sup.ext_const hφ h (f (pt 0)) fun t ht => ?_
    have ht' : t ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2.trans hx.2⟩
    have h1 := hm h0I ht' ht.1.le
    have h2 := hm ht' hx ht.2.le
    have h3 : (F t).re = 0 := le_antisymm (h2.trans (not_lt.1 k)) (hF0 ▸ h1)
    rw [← key2 t ht', h3]; simp [realPt]
  · by_contra k
    refine N77_3Fin.Sup.ext_const hφ h (f (pt 0)) fun t ht => ?_
    have ht' : t ∈ Ioo (-δ) δ := ⟨hx.1.trans ht.1, by linarith [ht.2]⟩
    have h1 := hm ht' h0I ht.2.le
    have h2 := hm hx ht' ht.1.le
    have h3 : (F t).re = 0 := le_antisymm (hF0 ▸ h1) ((not_lt.1 k).trans h2)
    rw [← key2 t ht', h3]; simp [realPt]

end Lib.N11_4Rch
end IGBlueprint
