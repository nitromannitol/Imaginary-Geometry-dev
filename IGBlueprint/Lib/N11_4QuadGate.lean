import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N27_5ExitIdent

/-!
# Node 11.4: the gate of a conformal quadrilateral

A conformal rectangle `P` in the physical picture whose long sides lie on the boundary of the chord
gives a gate of the chord, with the derivative bound read off from `P` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

/-- The gate of the rectangle `P` in the chart `f`, with longitudinal scale `a`. -/
def quadGate (f : SphereMap) (P : ℂ → ℂ) (a : ℝ) : Gate := fun z =>
  invFunOn f (closure half) (pt (P ⟨a * z.re, z.im⟩))

theorem clearW_quadGate {d : ChordData} {Ω : Set Sph} (hf : Extended d.f half Ω)
    (hinj : InjOn d.f (closure half)) (hΩ : Ω ⊆ half) {P : ℂ → ℂ} {M δ : ℝ} (hM : 0 < M)
    (hPc : ContinuousOn P {z | |z.re| ≤ M ∧ z.im ∈ Icc 0 1})
    (hPi : InjOn P {z | |z.re| ≤ M ∧ z.im ∈ Icc 0 1})
    (hPd : DifferentiableOn ℂ P {z | |z.re| < M ∧ z.im ∈ Ioo 0 1})
    (hin : ∀ z : ℂ, |z.re| < M → z.im ∈ Ioo 0 1 → pt (P z) ∈ Ω)
    (hcl : ∀ z : ℂ, |z.re| < M → z.im ∈ Icc 0 1 → pt (P z) ∈ closure Ω)
    (hrail : ∀ z : ℂ, |z.re| < M → (z.im = 0 ∨ z.im = 1) →
      ∃ s : Side, ∃ x ∈ s.ray, d.f (realPt x) = pt (P z) ∧ x ∉ d.w.marks)
    (hδM : δ ≤ M / 4) (hδP : δ ≤ ‖deriv P rCenter‖ / ‖P rCenter‖) :
    clearW (quadGate d.f P (min 1 (M / 4))) d δ ∧
      ∀ z ∈ withRails, d.f (quadGate d.f P (min 1 (M / 4)) z) =
        pt (P ⟨min 1 (M / 4) * z.re, z.im⟩) := by
  set a := min 1 (M / 4) with ha
  have ha0 : 0 < a := lt_min one_pos (by linarith)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haM : 4 * a ≤ M := by
    have := min_le_right 1 (M / 4)
    rw [← ha] at this
    linarith
  set finv := invFunOn d.f (closure half) with hfinv
  have hcpt : IsCompact (closure half) := isClosed_closure.isCompact
  have himg : closure Ω ⊆ d.f '' closure half := by
    refine closure_minimal ?_ (hcpt.image_of_continuousOn hf.2).isClosed
    exact hf.1.2.2.1.surjOn.trans (image_mono subset_closure)
  have hfr : ∀ y ∈ d.f '' closure half, finv y ∈ closure half ∧ d.f (finv y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hleft : ∀ p ∈ closure half, finv (d.f p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hfc : ContinuousOn finv (d.f '' closure half) := by
    have : BorelSpace Sph := ⟨rfl⟩
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    refine ⟨d.f '' (t ∩ closure half),
      ((hcpt.inter_left ht).image_of_continuousOn (hf.2.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hyt, hy⟩
      exact ⟨⟨finv y, ⟨hyt, (hfr y hy).1⟩, (hfr y hy).2⟩, hy⟩
    · rintro ⟨⟨p, ⟨hpt, hp⟩, rfl⟩, hy⟩
      exact ⟨by rwa [mem_preimage, hleft p hp], hy⟩
  -- the scaled point
  set m : ℂ → ℂ := fun z => ⟨a * z.re, z.im⟩ with hm
  have hmc : Continuous m := by
    have e : m = fun z : ℂ => ((a * z.re : ℝ) : ℂ) + (z.im : ℂ) * I := by
      funext z
      exact (Complex.mk_eq_add_mul_I _ _)
    rw [e]
    fun_prop
  have hmre : ∀ z ∈ withRails, |(m z).re| < M := by
    intro z hz
    show |a * z.re| < M
    rw [abs_mul, abs_of_pos ha0]
    calc a * |z.re| < a * 4 := mul_lt_mul_of_pos_left hz.1 ha0
      _ ≤ M := by linarith
  have hQcl : ∀ z ∈ withRails, pt (P (m z)) ∈ d.f '' closure half := fun z hz =>
    himg (hcl _ (hmre z hz) hz.2)
  have hgf : ∀ z ∈ withRails, d.f (quadGate d.f P a z) = pt (P (m z)) := fun z hz =>
    (hfr _ (hQcl z hz)).2
  have hcont : ContinuousOn (quadGate d.f P a) withRails := by
    refine hfc.comp (t := d.f '' closure half) (f := fun z => pt (P (m z))) ?_ hQcl
    refine OnePoint.continuous_coe.comp_continuousOn (hPc.comp hmc.continuousOn fun z hz => ?_)
    exact ⟨(hmre z hz).le, hz.2⟩
  have hinjg : InjOn (quadGate d.f P a) withRails := by
    intro z hz w hw e
    have h1 : pt (P (m z)) = pt (P (m w)) := by rw [← hgf z hz, ← hgf w hw, e]
    have h2 := hPi ⟨(hmre z hz).le, hz.2⟩ ⟨(hmre w hw).le, hw.2⟩ (OnePoint.coe_injective h1)
    have h3 : a * z.re = a * w.re := by
      have e3 := congrArg Complex.re h2
      exact e3
    have h4 : z.im = w.im := by
      have e4 := congrArg Complex.im h2
      exact e4
    exact Complex.ext (mul_left_cancel₀ ha0.ne' h3) h4
  -- the inverse of the chart in the upper half plane
  set G : ℂ → ℂ := fun z => value (d.f (pt z)) with hG
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hmemH : ∀ z ∈ U, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hGf : ∀ z ∈ U, d.f (pt z) = pt (G z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hΩ (hf.1.2.2.1.mapsTo (hmemH z hz))
    rw [hG]
    dsimp only
    rw [← hw]
    rfl
  have hGd : DifferentiableOn ℂ G U := fun z hz => by
    refine (hf.1.2.2.2.2 z (hmemH z hz) fun h => ?_).differentiableWithinAt
    rw [hGf z hz] at h
    exact OnePoint.coe_ne_infty _ h
  have hGi : InjOn G U := fun z hz w hw e => by
    have : d.f (pt z) = d.f (pt w) := by rw [hGf z hz, hGf w hw, e]
    exact OnePoint.coe_injective
      (hinj (subset_closure (hmemH z hz)) (subset_closure (hmemH w hw)) this)
  have hGinv := Lib.N27_5.exit_differentiableOn_inv hUo hGd hGi
  have hpre : ∀ y : ℂ, pt y ∈ Ω → y ∈ G '' U ∧ finv (pt y) = pt (invFunOn G U y) := by
    intro y hy
    obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hf.1.2.2.1.surjOn hy
    have hGz : G z = y := by
      have := (hGf z hz).symm.trans hp
      exact OnePoint.coe_injective this
    have hyG : y ∈ G '' U := ⟨z, hz, hGz⟩
    refine ⟨hyG, ?_⟩
    have h1 : invFunOn G U y = z := by
      have h2 := invFunOn_eq (f := G) (s := U) (b := y) hyG
      exact hGi (invFunOn_mem (f := G) (s := U) (b := y) hyG) hz (h2.trans hGz.symm)
    rw [h1, ← hp]
    exact hleft _ (subset_closure (hmemH z hz))
  have hstr : ∀ z : ℂ, m (stretch a z) = z := fun z => by
    refine Complex.ext ?_ rfl
    show a * (z.re / a) = z.re
    field_simp
  set V : Set ℂ := {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} with hV
  have hVo : IsOpen V := (isOpen_lt (Complex.continuous_re.abs) continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hVM : ∀ z ∈ V, |z.re| < M := fun z hz => hz.1.trans_le haM
  have hPV : ∀ z ∈ V, pt (P z) ∈ Ω := fun z hz => hin z (hVM z hz) hz.2
  have hstrV : ∀ z ∈ V, stretch a z ∈ withRails := fun z hz => by
    refine ⟨?_, Ioo_subset_Icc_self hz.2⟩
    show |z.re / a| < 4
    rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]
    exact hz.1
  have hval : EqOn (value ∘ quadGate d.f P a ∘ stretch a) (invFunOn G U ∘ P) V := fun z hz => by
    show value (finv (pt (P (m (stretch a z))))) = invFunOn G U (P z)
    rw [hstr, (hpre _ (hPV z hz)).2]
    rfl
  have hF : EqOn (value ∘ d.f ∘ quadGate d.f P a ∘ stretch a) P V := fun z hz => by
    show value (d.f (quadGate d.f P a (stretch a z))) = P z
    rw [hgf _ (hstrV z hz), hstr]
    rfl
  have hcV : (rCenter : ℂ) ∈ V := by
    refine ⟨?_, ?_, ?_⟩
    · simp [rCenter, ha0]
    · simp [rCenter]
    · norm_num [rCenter]
  refine ⟨⟨hcont, hinjg, ?_, ?_, a, ⟨le_min (min_le_right _ _) ?_, ha1⟩, ?_, ?_⟩, hgf⟩
  · intro z hz
    have hzr : z ∈ withRails := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    have hy := hin _ (hmre z hzr) hz.2
    show finv (pt (P (m z))) ∈ half
    rw [(hpre _ hy).2]
    exact hmemH _ (invFunOn_mem (hpre _ hy).1)
  · intro z hz
    have hzr : z ∈ withRails := hz.1
    have him : z.im = 0 ∨ z.im = 1 := by
      by_contra h
      rw [not_or] at h
      exact hz.2 ⟨hz.1.1, lt_of_le_of_ne hz.1.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.1.2.2 h.2⟩
    obtain ⟨s, x, hx, hfx, hmark⟩ := hrail (m z) (hmre z hzr) him
    refine ⟨s, x, hx, ?_, hmark⟩
    show finv (pt (P (m z))) = realPt x
    rw [← hfx]
    refine hleft _ ?_
    show pt (x : ℂ) ∈ closure half
    have hx0 : (x : ℂ) ∈ closure U := by
      rw [hU, Complex.closure_setOfPred_lt_im]
      exact le_of_eq (Complex.ofReal_im x).symm
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hx0)
  · exact (min_le_left _ _).trans (by linarith)
  · refine DifferentiableOn.congr (hGinv.comp (hPd.mono fun z hz => ⟨hVM z hz, hz.2⟩) ?_) hval
    exact fun z hz => (hpre _ (hPV z hz)).1
  · have he := hF.eventuallyEq_of_mem (hVo.mem_nhds hcV)
    show δ ≤ ‖deriv (value ∘ d.f ∘ quadGate d.f P a ∘ stretch a) rCenter‖ /
      ‖(value ∘ d.f ∘ quadGate d.f P a ∘ stretch a) rCenter‖
    rw [he.deriv_eq, hF hcV]
    exact hδP

end Lib.N11_4F
end IGBlueprint
