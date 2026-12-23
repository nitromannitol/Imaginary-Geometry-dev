import IGBlueprint.Lib.N72_0FinTwl
import IGBlueprint.Lib.N24_3FinGround

/-!
# Node 72.0: grounded fields are transported by a chart, any seed

As `N24_3FinGround`: `banks_img`, `grounded_img`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin hiding chartTerm_eq extMean_eq extMean_harmonic DM DM_harmonic DM_eq DM_tendsto bank_tendsto DD mean_img DD_harmonic DD_small mean_img' banks_img green_DD grounded_img
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N22_1Fin (starts_exterior exterior_anti bddAbove_exterior loss_le ne_zero_of_outside)
open IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin

section Fld
variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a) {κ : ℂ → ℝ} (hκ : Harmonic (points V) κ)
include c hκ

omit c in
theorem kc : ContinuousOn κ (points V) := fun z hz => (HarmonicAt.analyticAt (hκ z hz)).continuousAt.continuousWithinAt

theorem fldI_ap1 (M : Fld U) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    fldI V g κ 1 M φ = M ψ + ∫ z, -1*κ z*φ z :=
  hp.apply c.gd c.gbij.injOn c.gbij.mapsTo (continuousOn_const.mul (kc hκ)) M

theorem meanI_harm1 {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) : Harmonic (points V) (meanI g κ 1 m₀) := fun z hz => by
  have h1 := (N4_1.harmonicAt_comp (hm _ (c.gmem hz)) (c.gd.analyticAt (c.oV.mem_nhds hz))).add
    (N21_3.harmonicAt_const_mul (hκ z hz) (-1))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h1
  show m₀ (g x) - 1*κ x = m₀ (g x) + -1*κ x
  ring

end Fld

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {ℓ : ℂ → ℂ}
  (R : Src (points U) (points V) f g a C O h C' O' h' ℓ)

variable {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
include R m

/-- The mean of the image ray, read in the image chart. -/
theorem mean_img' (p : Seed) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ} (hz : z ∈ points V)
    (hK : z ∉ f '' e.trace s) :
    g z ∈ points U \ e.trace s ∧ (imgRay f a h e T).mean p (clk f e s) z =
      e.mean p s (g z) - cor p a ℓ g z + DD f a (cor p a ℓ g) h e T p s (g z) := by
  have hgK : g z ∉ e.trace s := fun h1 => hK ⟨g z,h1,R.S.c.fg hz⟩
  refine ⟨⟨R.S.c.gmem hz,hgK⟩,?_⟩
  have h1 := mean_img R m p hs hb (R.S.c.gmem hz) hgK
  rwa [R.S.c.fg hz] at h1

theorem banks_img (p : Seed) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) :
    (imgRay f a h e T).hasBanks p (clk f e s) := by
  have hKI := hullI R.S m hs
  have htr := img_trace R.S m hs (a := a) (h := h)
  have hgeo := geo_img R.S m
  have hct := clk_le R.S m hs
  have hin : ∀ z ∈ (imgRay f a h e T).outside (clk f e s), z ∉ (imgRay f a h e T).exterior (clk f e s) → z ∈ points V := by
    intro z _ hx
    rw [(ray_trace hgeo hct).2.1,htr] at hx
    exact R.S.cl'.level.sub (R.S.cl'.level.compl_ext (m.sC' hs) hx)
  constructor
  · intro z hz
    by_cases hzV : z ∈ points V
    · have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
      have h0 := (mean_img' R m p hs hb hzV hzK).1
      have h1 := ((harm_g R.S hb.1 hzV h0.2).add (N21_3.harmonicAt_const_mul (R.cor_harmonic p z hzV) (-1))).add
        (harm_g R.S (DD_harmonic R m p hs) hzV h0)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
      filter_upwards [(R.S.c.oV.sdiff hKI.comp.isClosed).mem_nhds ⟨hzV,hzK⟩] with x hx
      rw [(mean_img' R m p hs hb hx.1 hx.2).2]
      show _ = e.mean p s (g x) + -1*cor p a ℓ g x + _
      ring
    · have hx : z ∈ (imgRay f a h e T).exterior (clk f e s) := by_contra fun h1 => hzV (hin z hz h1)
      rw [(ray_trace hgeo hct).2.1] at hx
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (extMean_harmonic hgeo hct p z hx)
      filter_upwards [(hull_trace hgeo hct).isOpen_ext.mem_nhds hx] with x hx'
      exact ite_eq_left (by rw [(ray_trace hgeo hct).2.1]; exact hx')
  · rintro z ⟨hz,hx⟩
    have hzV := hin z hz hx
    have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
    obtain ⟨h0,h1⟩ := mean_img' R m p hs hb hzV hzK
    have hgx : g z ∉ e.exterior s := fun h2 => hx (by
      have := (mem_img R.S m hs (R.S.c.gmem hzV) (a := a) (h := h)).2 h2
      rwa [R.S.c.fg hzV] at this)
    have h2 := bank_tendsto R m p hs (R.S.c.gmem hzV) h0.2 hgx (hb.2 (g z) ⟨h0.2,hgx⟩)
    rw [R.S.c.fg hzV] at h2
    rw [h1,DD,ite_eq_right hgx,add_zero]
    exact h2

/-- The potential of the harmonic correction. -/
theorem green_DD (hU : LQGMetric.ZBAdmissible U) (p : Seed) {s : ℝ} (hs : s ≤ T) {ψ : ℂ → ℝ}
    (hψ : plateau (e.trace s) U ψ 1) {S₂ : Test U}
    (hS₂ : ∀ z, S₂ z = (e.trace s)ᶜ.indicator (fun z => -negLap (ψ*DD f a (cor p a ℓ g) h e T p s) z) z)
    (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s) :
    greenCov (points U \ e.trace s) S₂ φ = -∫ z, ψ z*DD f a (cor p a ℓ g) h e T p s z*φ z := by
  have hK := (m.hull hs).comp
  have hD := DD_harmonic R m p hs
  set w : ℂ → ℝ := fun z => 0 + (-1)*(ψ*DD f a (cor p a ℓ g) h e T p s) z
  have hc0 : ∀ z ∉ e.trace s, ContDiffAt ℝ sm (ψ*DD f a (cor p a ℓ g) h e T p s) z := fun z hz => smooth_cut hD hψ hz
  have hw : ∀ z ∈ sv U (e.trace s) hK.isClosed, ContDiffAt ℝ sm w z := fun z hz =>
    contDiffAt_const.add (contDiffAt_const.mul (hc0 z hz.2))
  have hS : ∀ z ∈ sv U (e.trace s) hK.isClosed, S₂ z = negLap w z := fun z hz => by
    rw [hS₂,indicator_of_mem (show z ∈ (e.trace s)ᶜ from hz.2),
      negLap_add_smul (f := fun _ => 0) contDiffAt_const ((hc0 z hz.2).of_le (by simp)),
      negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z (mem_univ z))]
    ring
  obtain ⟨B,hB⟩ := hψ.2.1.exists_bound_of_continuousOn (f := ψ) hψ.1.continuous.continuousOn
  have hBψ : ∀ z, |ψ z| ≤ max B 1 := fun z => by
    by_cases hz : z ∈ tsupport ψ
    · exact (hB z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hB1 : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have hc : ∀ ε > 0, ∃ Q, IsCompact Q ∧ Q ⊆ (sv U (e.trace s) hK.isClosed : Set ℂ) ∧
      ∀ z ∈ sv U (e.trace s) hK.isClosed, ε ≤ |w z| → z ∈ Q := by
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := DD_small R m p hs (ε := ε/max B 1) (by positivity)
    refine ⟨tsupport ψ ∩ {z | δ ≤ Metric.infDist z (e.trace s)},
      hψ.2.1.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _)),fun z hz => ⟨hψ.2.2.1 hz.1,fun hzK => ?_⟩,
      fun z hz hzw => ⟨by_contra fun h1 => ?_,?_⟩⟩
    · have h1 : δ ≤ Metric.infDist z (e.trace s) := hz.2
      rw [Metric.infDist_zero_of_mem hzK] at h1; linarith
    · have h2 : w z = 0 := by
        show 0 + (-1)*(ψ z*_) = 0
        rw [image_eq_zero_of_notMem_tsupport h1]; ring
      rw [h2,abs_zero] at hzw; linarith
    · by_contra hcon
      obtain ⟨y,hy,hzy⟩ := (Metric.infDist_lt_iff ⟨0,mem_insert _ _⟩).1 (not_le.1 hcon)
      have h2 := hδ' z hz ⟨y,hy,hzy⟩
      have h3 : |w z| = |ψ z| * |DD f a (cor p a ℓ g) h e T p s z| := by
        show |0 + (-1)*(ψ z*DD f a (cor p a ℓ g) h e T p s z)| = _
        rw [zero_add,neg_one_mul,abs_neg,abs_mul]
      rw [h3] at hzw
      have h4 : |ψ z| * |DD f a (cor p a ℓ g) h e T p s z| ≤ max B 1 * |DD f a (cor p a ℓ g) h e T p s z| := mul_le_mul_of_nonneg_right (hBψ z) (abs_nonneg _)
      have h5 := (lt_div_iff₀ hB1).1 h2
      linarith [mul_comm (max B 1) |DD f a (cor p a ℓ g) h e T p s z|]
  have h1 := green_vanish hw hc hU (sv_le hK.isClosed) hS φ hφ
  refine h1.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (0 + (-1)*(ψ z*DD f a (cor p a ℓ g) h e T p s z))*φ z = -(ψ z*DD f a (cor p a ℓ g) h e T p s z*φ z)
  ring

/-- **Grounded fields are transported.** -/
theorem grounded_img (hU : LQGMetric.ZBAdmissible U) {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) (p : Seed)
    {s : ℝ} (hs : s ≤ T) {M : Fld U} (hM : e.grounded p m₀ s M) :
    (imgRay f a h e T).grounded p (meanI g (cor p a ℓ g) 1 m₀) (clk f e s) (fldI V g (cor p a ℓ g) 1 M) := by
  have hKU := R.S.cl.KU (m.sC hs)
  have hK := (m.hull hs).comp.isClosed
  have hK' := (hullI R.S m hs).comp.isClosed
  have htr := img_trace R.S m hs (a := a) (h := h)
  have hb := hM.1
  have hbI := banks_img R m p hs hb
  refine ⟨hbI,fun ψ' hψ' φ' hφ' => ?_⟩
  have hKK : ∀ z ∈ points V, g z ∈ e.trace s ↔ z ∈ f '' e.trace s := fun z hz =>
    ⟨fun h1 => ⟨g z,h1,R.S.c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,R.S.c.gf (hKU hy)]; exact hy⟩
  have hhI : Harmonic (points V \ f '' e.trace s) ((imgRay f a h e T).mean p (clk f e s) - meanI g (cor p a ℓ g) 1 m₀) := fun z hz =>
    (hbI.1 z (by show z ∉ PlaneRay.trace _ _; rw [htr]; exact hz.2)).sub (meanI_harm1 R.S.c (R.cor_harmonic p) hm z hz.1)
  rw [htr] at hψ'
  replace hφ' : tsupport (φ' : ℂ → ℝ) ⊆ points V \ f '' e.trace s := by rw [← htr]; exact hφ'
  show fldI V g (cor p a ℓ g) 1 M φ' = against _ φ' + greenCov (points V \ (imgRay f a h e T).trace (clk f e s))
    ((((imgRay f a h e T).trace (clk f e s))ᶜ).indicator _) φ'
  rw [htr]
  have hD := DD_harmonic R m p hs
  have hq : Harmonic (points U \ e.trace s) (e.mean p s - m₀) := fun z hz => (hb.1 z hz.2).sub (hm z hz.1)
  set ψ := (points U).indicator (fun z => ψ' (f z)) with hψd
  have hψ : plateau (e.trace s) U ψ 1 := plateau_pull R.S hKU hψ'
  have hψg : ∀ z ∈ points V, ψ (g z) = ψ' z := fun z hz => by
    rw [hψd,indicator_of_mem (R.S.c.gmem hz),R.S.c.fg hz]
  obtain ⟨φ,hφp,hφs⟩ := push_exists R.S φ'
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s := fun y hy => by
    obtain ⟨z,hz,rfl⟩ := hφs hy
    exact ⟨R.S.c.gmem (hφ' hz).1,mt (hKK z (hφ' hz).1).1 (hφ' hz).2⟩
  obtain ⟨S₁,hS₁⟩ := exists_src hK hq hψ
  obtain ⟨S₂,hS₂⟩ := exists_src hK hD hψ
  obtain ⟨S',hS'⟩ := exists_src hK' hhI hψ'
  have hmean : ∀ z ∈ points V \ f '' e.trace s, ((imgRay f a h e T).mean p (clk f e s) - meanI g (cor p a ℓ g) 1 m₀) z =
      (e.mean p s - m₀) (g z) + DD f a (cor p a ℓ g) h e T p s (g z) := fun z hz => by
    show (imgRay f a h e T).mean p (clk f e s) z - (m₀ (g z) - 1*cor p a ℓ g z) = e.mean p s (g z) - m₀ (g z) + _
    rw [(mean_img' R m p hs hb hz.1 hz.2).2]; ring
  have hpush : IsPush g V S' (S₁+S₂ : Test U) := by
    refine ⟨fun y hy => ?_,fun z hz => ?_⟩
    · rw [R.S.c.gbij.image_eq] at hy
      show S₁ y + S₂ y = 0
      rw [image_eq_zero_of_notMem_tsupport fun h1 => hy (S₁.tsupport_subset h1),
        image_eq_zero_of_notMem_tsupport fun h1 => hy (S₂.tsupport_subset h1),add_zero]
    · show (S₁ (g z) + S₂ (g z))*_ = _
      rw [hS₁,hS₂,hS']
      by_cases hzK : z ∈ f '' e.trace s
      · have h1 := (hKK z hz).2 hzK
        rw [indicator_of_notMem (show g z ∉ (e.trace s)ᶜ from not_not.2 h1),
          indicator_of_notMem (show g z ∉ (e.trace s)ᶜ from not_not.2 h1),
          indicator_of_notMem (show z ∉ (f '' e.trace s)ᶜ from not_not.2 hzK)]
        ring
      · have h1 := mt (hKK z hz).1 hzK
        rw [indicator_of_mem (show z ∈ (f '' e.trace s)ᶜ from hzK),indicator_of_mem (show g z ∈ (e.trace s)ᶜ from h1),
          indicator_of_mem (show g z ∈ (e.trace s)ᶜ from h1)]
        have h2 := negLap_comp (A := sv U _ hK) R.S.c.oV (w := fun x => (ψ*(e.mean p s - m₀)) x + 1*(ψ*DD f a (cor p a ℓ g) h e T p s) x)
          (fun x hx => (smooth_cut hq hψ hx.2).add (contDiffAt_const.mul (smooth_cut hD hψ hx.2))) R.S.c.gd hz ⟨R.S.c.gmem hz,h1⟩
        rw [negLap_add_smul ((smooth_cut hq hψ h1).of_le (by simp)) ((smooth_cut hD hψ h1).of_le (by simp))] at h2
        have h3 : ψ'*((imgRay f a h e T).mean p (clk f e s) - meanI g (cor p a ℓ g) 1 m₀) =ᶠ[𝓝 z]
            fun x => (ψ*(e.mean p s - m₀)) (g x) + 1*(ψ*DD f a (cor p a ℓ g) h e T p s) (g x) := by
          filter_upwards [(R.S.c.oV.sdiff hK').mem_nhds ⟨hz,hzK⟩] with x hx
          show ψ' x*_ = ψ (g x)*_ + 1*(ψ (g x)*_)
          rw [hmean x hx,hψg x hx.1]; ring
        rw [N22_1Fin.negLap_congr h3,h2]; ring
  have hgr : greenCov (points U \ e.trace s) (S₁+S₂ : Test U) φ = greenCov (points V \ f '' e.trace s) S' φ' :=
    green_push R.S.c.gd R.S.c.gbij hK hK' hKK hpush hφp
  have hadd := greenCov_add_left hU (sv_le hK) S₁ S₂ φ
  have hDD := green_DD R m hU p hs hψ hS₂ φ hφ
  have h1 := hM.2 ψ hψ φ hφ
  have e1 : (S₁ : ℂ → ℝ) = e.sourceTerm p s m₀ ψ := funext hS₁
  have e2 : (S' : ℂ → ℝ) = _ := funext hS'
  rw [← e2,← hgr,fldI_ap1 R.S.c (R.cor_harmonic p) M hφp,h1,← e1]
  change _ = _ + greenCov (points (sv U _ hK)) _ _
  rw [hadd]
  change _ + greenCov (points U \ e.trace s) _ _ + _ = _ + (greenCov (points U \ e.trace s) _ _ + greenCov (points U \ e.trace s) _ _)
  rw [hDD]
  have hI := hφp.integral R.S.c.gd R.S.c.gbij.injOn R.S.c.gbij.mapsTo
  unfold against
  rw [hI,hI]
  have c1 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have h3 : g z ∈ points U \ e.trace s := ⟨R.S.c.gmem h2,mt (hKK z h2).1 (hφ' hz).2⟩
    have hgc := (R.S.c.gd.differentiableAt (R.S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := m₀ + ψ*(e.mean p s - m₀)) (((HarmonicAt.analyticAt (hm _ h3.1)).continuousAt).add
      (smooth_cut hq hψ h3.2).continuousAt) hgc
  have c2 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => ψ (g z)*DD f a (cor p a ℓ g) h e T p s (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have hgc := (R.S.c.gd.differentiableAt (R.S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := ψ*DD f a (cor p a ℓ g) h e T p s) (smooth_cut hD hψ (mt (hKK z h2).1 (hφ' hz).2)).continuousAt hgc
  have c3 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => -1*cor p a ℓ g z) z := fun z hz =>
    continuousAt_const.mul (HarmonicAt.analyticAt (R.cor_harmonic p z (hφ' hz).1)).continuousAt
  have i1 := integrable_mul_test φ' c1
  have i2 := integrable_mul_test φ' c2
  have i3 := integrable_mul_test φ' c3
  have e3 : ∫ z, (meanI g (cor p a ℓ g) 1 m₀ + ψ'*((imgRay f a h e T).mean p (clk f e s) - meanI g (cor p a ℓ g) 1 m₀)) z*φ' z =
      (∫ z, (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z) + (∫ z, ψ (g z)*DD f a (cor p a ℓ g) h e T p s (g z)*φ' z) + ∫ z, -1*cor p a ℓ g z*φ' z := by
    have i12 : Integrable (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z + ψ (g z)*DD f a (cor p a ℓ g) h e T p s (g z)*φ' z) := i1.add i2
    rw [← integral_add i1 i2,← integral_add i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (φ' : ℂ → ℝ)
    · show (m₀ (g z) - 1*cor p a ℓ g z + ψ' z*_)*φ' z = (m₀ (g z) + ψ (g z)*_)*φ' z + ψ (g z)*_*φ' z + -1*cor p a ℓ g z*φ' z
      rw [hmean z (hφ' hz),hψg z (hφ' hz).1]; ring
    · have : φ' z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [this,mul_zero,Pi.add_apply,add_zero]
  rw [e3]; ring

end IGBlueprint.Lib.N72_0Fin.Cov
