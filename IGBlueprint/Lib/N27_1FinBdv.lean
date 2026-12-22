import IGBlueprint.Lib.N27_1FinMy
import IGBlueprint.Lib.N27_1FinMatch

/-!
# Node 27.1: the conditional mean along the corridor

The physical corridor map is conformal, its boundary values at the tip lie on the hull and its
boundary values near the target lie on the wall. The harmonic mean of a grounded field, read along
the corridor, agrees with the exterior mean at the tip and with the wall mean at the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

section Phys

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
include C

theorem Corr.punc_mem {u : ℂ} (hu : u ∈ H) : o.f (G u) ∈ (N21_3.puncDisc : Set ℂ) := by
  have hz := C.hz
  have h1 : 0 < (G u).im := C.chart.maps hu
  exact mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz h1), C.ne u hu⟩

theorem Corr.f_diff : DifferentiableOn ℂ o.f H := fun w hw => by
  have hz := C.hz
  have hw' : 0 < w.im := hw
  have hd : w - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  unfold Opening.f
  fun_prop (disch := exact hd)

theorem Corr.phys_diff : DifferentiableOn ℂ (fun u => phys K o (G u)) H := by
  have h1 : DifferentiableOn ℂ (fun u => o.f (G u)) H := C.f_diff.comp C.chart.diff C.chart.maps
  exact C.hull.F_diff.comp h1 fun u hu => C.punc_mem hu

theorem Corr.phys_inj : InjOn (fun u => phys K o (G u)) H := fun u hu v hv h => by
  have hz := C.hz
  have h1 := C.hull.F_inj (C.punc_mem hu) (C.punc_mem hv) h
  have h2 : 0 < (G u).im := C.chart.maps hu
  have h3 : 0 < (G v).im := C.chart.maps hv
  have h4 : G u = G v := by
    rw [← N24_1Fin.inv_f hz h2.le, h1, N24_1Fin.inv_f hz h3.le]
  exact C.chart.inj hu hv h4

theorem Corr.phys_ext {u : ℂ} (hu : u ∈ H) : phys K o (G u) ∈ ext K := C.hull.F_mem (C.punc_mem hu)

/-- The corridor map at the tip. -/
theorem Corr.tip_tendsto {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    ∃ w ∈ K, Tendsto (fun u => phys K o (G u)) (𝓝[H] (x : ℂ)) (𝓝 w) := by
  have hz := C.hz
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) δ := C.chart.real_mem hx
  have hxS : (x : ℂ) ∈ S0 δ := Or.inr hxb
  set y := (hat G k₀ x).re with hy
  have hyx : hat G k₀ x = (y : ℂ) := C.chart.hat_real hx
  have hn : ‖o.f y‖ = 1 := N24_1Fin.norm_f_real hz y
  refine ⟨F K (o.f y), C.hull.F_circle hn, ?_⟩
  have h1 : Tendsto (hat G k₀) (𝓝 (x : ℂ)) (𝓝 (y : ℂ)) := by
    have := (C.chart.analyticAt (C.dom hxS)).continuousAt.tendsto
    rwa [hyx] at this
  have hd : (y : ℂ) - star o.z ≠ 0 := by rw [← hyx]; exact C.hat_pole hxS
  have hfc : ContinuousAt o.f (y : ℂ) := by
    unfold Opening.f
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hd)
  have h2 : Tendsto (fun u => o.f (G u)) (𝓝[H] (x : ℂ)) (𝓝[closedBall 0 1 \ {0}] (o.f y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine ((hfc.tendsto.comp h1).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show o.f (hat G k₀ u) = _
      rw [hat_up hu]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have := mem_punc.1 (C.punc_mem hu)
      exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
  have h3 := C.hull.F_cont (o.f y) ⟨mem_closedBall_zero_iff.2 hn.le, fun h => by
    rw [mem_singleton_iff] at h; rw [h, norm_zero] at hn; norm_num at hn⟩
  exact h3.tendsto.comp h2

/-- The corridor map at the wall. -/
theorem Corr.wall_tendsto {x : ℝ} (hx : x ∈ Ioo (s - δ) (s + δ)) :
    Tendsto (fun u => phys K o (G u)) (𝓝[H] (x : ℂ)) (𝓝 (((Q x).re : ℂ) - Complex.I)) := by
  have hxb : (x : ℂ) ∈ ball (s : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : Q x = ((Q x).re : ℂ) := Complex.ext rfl (C.flat1.real x hxb (Complex.ofReal_im x))
  have h1 : Tendsto (fun u => Q u - Complex.I) (𝓝 (x : ℂ)) (𝓝 (Q x - Complex.I)) :=
    ((C.flat1.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)).tendsto).sub_const _
  rw [h0] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb)] with u hu hu'
  have := C.eq1 ⟨hu, hu'⟩
  show Q u - Complex.I = _
  rw [← this, add_sub_cancel_right]

theorem Corr.leaves {U : Window} (hU : points U = {z | -1 < z.im}) {x : ℝ}
    (hx : x ∈ Ioo (-δ) δ ∪ Ioo (s - δ) (s + δ)) {L : Set ℂ} (hL : L ⊆ points U \ K) (hLc : IsCompact L) :
    ∀ᶠ u in 𝓝[H] (x : ℂ), phys K o (G u) ∉ L := by
  have hop : IsOpen Lᶜ := hLc.isClosed.isOpen_compl
  rcases hx with hx | hx
  · obtain ⟨w, hw, h1⟩ := C.tip_tendsto hx
    exact h1.eventually (hop.mem_nhds fun h => (hL h).2 hw)
  · refine (C.wall_tendsto hx).eventually (hop.mem_nhds fun h => ?_)
    have h2 := (hL h).1
    rw [hU] at h2
    have h3 : -1 < (((Q x).re : ℂ) - Complex.I).im := h2
    simp at h3

theorem Corr.phys_maps {U : Window} (hU : points U = {z | -1 < z.im}) :
    MapsTo (fun u => phys K o (G u)) H (points U \ K) := fun u hu => by
  refine ⟨?_, Hull.ext_disjoint (C.phys_ext hu)⟩
  rw [hU]; exact (C.conf u hu).1

theorem Corr.near_ball {x : ℝ} {O : Set ℂ} (h : ∀ᶠ u in 𝓝[H] (x : ℂ), phys K o (G u) ∈ O)
    {A : Set ℝ} (hA : A ∈ 𝓝 x) : ∃ r > 0, MapsTo (fun u => phys K o (G u)) (H ∩ ball (x : ℂ) r) O ∧
      Ioo (x - r) (x + r) ⊆ A := by
  obtain ⟨V, hV, h1⟩ := (mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h)
  obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨r₂, hr₂, h3⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu => h1 ⟨h2 (ball_subset_ball (min_le_left _ _) hu.2), hu.1⟩,
    fun t ht => h3 ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [ht.1, min_le_right r₁ r₂], by linarith [ht.2, min_le_right r₁ r₂]⟩

end Phys

section Mean

variable {e : PlaneRay} {T τ : ℝ} {p : Seed} {U : Window} {m : ℂ → ℝ} {o : Opening} {s : ℝ}
  {G k₀ Q : ℂ → ℂ} {δ : ℝ}

/-- **The boundary values of the conditional mean along the corridor.** -/
theorem exists_mean_bdry (hg : e.geometricTo T) (hτ : τ ≤ T)
    (hUp : points U = {z | -1 < z.im}) (hadm : ZBAdmissible U) (hKU : e.trace τ ⊆ points U)
    (hm : Harmonic (points U) m) {M : Fld U} (hM : e.grounded p m τ M) :
    ∃ g : ℂ → ℝ, Harmonic (points U \ e.trace τ) g ∧
      (∀ φ : Test U, tsupport φ ⊆ points U \ e.trace τ → M φ = ∫ z, g z * φ z) ∧
      ∀ {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}, Corr (e.trace τ) o s G k₀ Q δ →
      (∀ x ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        e.extMean p τ (phys (e.trace τ) o (G u))) (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      ∀ x ∈ Ioo (s - δ) (s + δ), Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        m (phys (e.trace τ) o (G u))) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hH : Hull (e.trace τ) := hull_trace hg hτ
  have hKc : IsCompact (e.trace τ) := hH.comp
  have hK := hKc.isClosed
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hKc hKU
  obtain ⟨g, S, hgh, hgM, hgS⟩ := exists_mean hK hm hadm hψ hM
  have hb := hM.1.1
  obtain ⟨O, hO, hKO, hO1⟩ := hψ.2.2.2
  have hψc : IsCompact (tsupport ψ) := hψ.2.1
  let A : Window := ⟨points U \ e.trace τ, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := fun z hz => hz.1
  refine ⟨g, hgh, hgM, fun {o s G k₀ Q δ} C => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · -- the tip
    obtain ⟨w, hw, h1⟩ := C.tip_tendsto hx
    have h2 : ∀ᶠ u in 𝓝[H] (x : ℂ), phys (e.trace τ) o (G u) ∈ (points U \ e.trace τ) ∩ O := by
      filter_upwards [h1.eventually (hO.mem_nhds (hKO hw)), self_mem_nhdsWithin] with u hu hu'
      exact ⟨C.phys_maps hUp hu', hu⟩
    obtain ⟨r, hr, h3, h4⟩ := C.near_ball h2 (Ioo_mem_nhds hx.1 hx.2)
    have h5 := bank_point (A := A) hadm hAU S (W := (points U \ e.trace τ) ∩ O)
      (d := fun z => g z - e.mean p τ z) inter_subset_left
      (fun z hz => (hgh z hz.1).sub (hb z hz.1.2)) (fun φ hφ => by
        refine Eq.trans ?_ (hgS φ (hφ.trans inter_subset_left))
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show (g z - e.mean p τ z) * φ z = (g z - (m z + ψ z * (e.mean p τ z - m z))) * φ z
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · rw [hO1 (hφ hz).2]; ring
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]) hr
      (C.phys_diff.mono inter_subset_left) (C.phys_inj.mono inter_subset_left) h3
      (fun t ht L hL hLc => C.leaves hUp (Or.inl (h4 ht)) hL hLc)
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h6 : phys (e.trace τ) o (G u) ∈ e.exterior τ := by
      rw [(ray_trace hg hτ).2.1]; exact C.phys_ext hu
    show g _ - e.mean p τ _ = _
    rw [show e.mean p τ (phys (e.trace τ) o (G u)) = e.extMean p τ (phys (e.trace τ) o (G u)) from
      ite_eq_left h6]
  · -- the wall
    have h1 := C.wall_tendsto hx
    have h2 : ∀ᶠ u in 𝓝[H] (x : ℂ), phys (e.trace τ) o (G u) ∈ (points U \ e.trace τ) ∩ (tsupport ψ)ᶜ := by
      have h3 : (((Q x).re : ℂ) - Complex.I) ∈ (tsupport ψ)ᶜ := fun h => by
        have h4 := hψ.2.2.1 h
        rw [hUp] at h4
        have h5 : -1 < (((Q x).re : ℂ) - Complex.I).im := h4
        simp at h5
      filter_upwards [h1.eventually (hψc.isClosed.isOpen_compl.mem_nhds h3), self_mem_nhdsWithin] with u hu hu'
      exact ⟨C.phys_maps hUp hu', hu⟩
    obtain ⟨r, hr, h3, h4⟩ := C.near_ball h2 (Ioo_mem_nhds hx.1 hx.2)
    exact bank_point (A := A) hadm hAU S (W := (points U \ e.trace τ) ∩ (tsupport ψ)ᶜ)
      (d := fun z => g z - m z) inter_subset_left
      (fun z hz => (hgh z hz.1).sub (hm z hz.1.1)) (fun φ hφ => by
        refine Eq.trans ?_ (hgS φ (hφ.trans inter_subset_left))
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show (g z - m z) * φ z = (g z - (m z + ψ z * (e.mean p τ z - m z))) * φ z
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · rw [image_eq_zero_of_notMem_tsupport (hφ hz).2]; ring
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]) hr
      (C.phys_diff.mono inter_subset_left) (C.phys_inj.mono inter_subset_left) h3
      (fun t ht L hL hLc => C.leaves hUp (Or.inr (h4 ht)) hL hLc)

end Mean

end IGBlueprint.Lib.N27_1Fin
