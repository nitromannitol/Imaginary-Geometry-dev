import IGBlueprint.Lib.N24_3FinLoss
import IGBlueprint.Lib.N24_3FinSrc

/-! # Node 24.3: grounded fields are transported by the chart

If `M` is grounded at time `s` on the ray, its image in the chart is grounded at the image time on
the image ray (`grounded_img`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin (ne_zero_of_outside)

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The image field. -/
def fldI (V : Window) (g : ℂ → ℂ) (a : ℂ → ℝ) (σ : ℝ) {U : Window} (M : Fld U) : Fld V := pullAdd V g (fun z => -σ*a z) M
def meanI (g : ℂ → ℂ) (a : ℂ → ℝ) (σ : ℝ) (m₀ : ℂ → ℝ) (z : ℂ) : ℝ := m₀ (g z) - σ*a z

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup (points U) (points V) f g a C O h C' O' h')

include S in
theorem push_exists (φ : Test V) : ∃ ψ : Test U, IsPush g V φ ψ ∧ tsupport (ψ : ℂ → ℝ) ⊆ g '' tsupport (φ : ℂ → ℝ) :=
  exists_push S.c.gd S.c.gbij.injOn S.c.gbij.mapsTo φ

include S in
theorem fldI_apply {σ : ℝ} (M : Fld U) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    fldI V g a σ M φ = M ψ + ∫ z, -σ*a z*φ z :=
  hp.apply S.c.gd S.c.gbij.injOn S.c.gbij.mapsTo (continuousOn_const.mul S.c.acont) M

include S in
theorem harm_a : Harmonic (points V) a := N4_1.harmonicOnNhd_lift S.c.oV S.c.gd ⟨S.c.acont,S.c.arg⟩

include S in
theorem harm_g {Q : Set ℂ} {q : ℂ → ℝ} (hq : Harmonic Q q) {z : ℂ} (hz : z ∈ points V) (hgz : g z ∈ Q) :
    InnerProductSpace.HarmonicAt (fun z => q (g z)) z :=
  N4_1.harmonicAt_comp (hq _ hgz) (S.c.gd.analyticAt (S.c.oV.mem_nhds hz))

include S in
theorem meanI_harm {σ : ℝ} {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) : Harmonic (points V) (meanI g a σ m₀) := fun z hz => by
  have h1 := (harm_g S hm hz (S.c.gmem hz)).add (N21_3.harmonicAt_const_mul (harm_a S z hz) (-σ))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h1
  show m₀ (g x) - σ*a x = m₀ (g x) + -σ*a x
  ring

variable {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
include S m

/-- The mean of the image ray, read in the image chart. -/
theorem mean_img' {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ} (hz : z ∈ points V)
    (hK : z ∉ f '' e.trace s) :
    g z ∈ points U \ e.trace s ∧ (imgRay f a h e T).mean p (clk f e s) z =
      e.mean p s (g z) - p.σ*a z + DD f a h e T p s (g z) := by
  have hgK : g z ∉ e.trace s := fun h1 => hK ⟨g z,h1,S.c.fg hz⟩
  refine ⟨⟨S.c.gmem hz,hgK⟩,?_⟩
  have h1 := mean_img S m hp hs hb (S.c.gmem hz) hgK
  rwa [S.c.fg hz] at h1

theorem banks_img {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) :
    (imgRay f a h e T).hasBanks p (clk f e s) := by
  have hKI := hullI S m hs
  have htr := img_trace S m hs (a := a) (h := h)
  have hgeo := geo_img S m
  have hct := clk_le S m hs
  have hin : ∀ z ∈ (imgRay f a h e T).outside (clk f e s), z ∉ (imgRay f a h e T).exterior (clk f e s) → z ∈ points V := by
    intro z _ hx
    rw [(ray_trace hgeo hct).2.1,htr] at hx
    exact S.cl'.level.sub (S.cl'.level.compl_ext (m.sC' hs) hx)
  constructor
  · intro z hz
    by_cases hzV : z ∈ points V
    · have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
      have h0 := (mean_img' S m hp hs hb hzV hzK).1
      have h1 := ((harm_g S hb.1 hzV h0.2).add (N21_3.harmonicAt_const_mul (harm_a S z hzV) (-p.σ))).add
        (harm_g S (DD_harmonic S m hp hs) hzV h0)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
      filter_upwards [(S.c.oV.sdiff hKI.comp.isClosed).mem_nhds ⟨hzV,hzK⟩] with x hx
      rw [(mean_img' S m hp hs hb hx.1 hx.2).2]
      show _ = e.mean p s (g x) + -p.σ*a x + _
      ring
    · have hx : z ∈ (imgRay f a h e T).exterior (clk f e s) := by_contra fun h1 => hzV (hin z hz h1)
      rw [(ray_trace hgeo hct).2.1] at hx
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (extMean_harmonic hgeo hct hp z hx)
      filter_upwards [(hull_trace hgeo hct).isOpen_ext.mem_nhds hx] with x hx'
      exact ite_eq_left (by rw [(ray_trace hgeo hct).2.1]; exact hx')
  · rintro z ⟨hz,hx⟩
    have hzV := hin z hz hx
    have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
    obtain ⟨h0,h1⟩ := mean_img' S m hp hs hb hzV hzK
    have hgx : g z ∉ e.exterior s := fun h2 => hx (by
      have := (mem_img S m hs (S.c.gmem hzV) (a := a) (h := h)).2 h2
      rwa [S.c.fg hzV] at this)
    have h2 := bank_tendsto S m hp hs (S.c.gmem hzV) h0.2 hgx (hb.2 (g z) ⟨h0.2,hgx⟩)
    rw [S.c.fg hzV] at h2
    rw [h1,DD,ite_eq_right hgx,add_zero]
    exact h2

/-- The potential of the harmonic correction. -/
theorem green_DD (hU : LQGMetric.ZBAdmissible U) {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) {ψ : ℂ → ℝ}
    (hψ : plateau (e.trace s) U ψ 1) {S₂ : Test U}
    (hS₂ : ∀ z, S₂ z = (e.trace s)ᶜ.indicator (fun z => -negLap (ψ*DD f a h e T p s) z) z)
    (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s) :
    greenCov (points U \ e.trace s) S₂ φ = -∫ z, ψ z*DD f a h e T p s z*φ z := by
  have hK := (m.hull hs).comp
  have hD := DD_harmonic S m hp hs
  set w : ℂ → ℝ := fun z => 0 + (-1)*(ψ*DD f a h e T p s) z
  have hc0 : ∀ z ∉ e.trace s, ContDiffAt ℝ sm (ψ*DD f a h e T p s) z := fun z hz => smooth_cut hD hψ hz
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
    obtain ⟨δ,hδ,hδ'⟩ := DD_small S m hp hs (ε := ε/max B 1) (by positivity)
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
      have h3 : |w z| = |ψ z| * |DD f a h e T p s z| := by
        show |0 + (-1)*(ψ z*DD f a h e T p s z)| = _
        rw [zero_add,neg_one_mul,abs_neg,abs_mul]
      rw [h3] at hzw
      have h4 : |ψ z| * |DD f a h e T p s z| ≤ max B 1 * |DD f a h e T p s z| := mul_le_mul_of_nonneg_right (hBψ z) (abs_nonneg _)
      have h5 := (lt_div_iff₀ hB1).1 h2
      linarith [mul_comm (max B 1) |DD f a h e T p s z|]
  have h1 := green_vanish hw hc hU (sv_le hK.isClosed) hS φ hφ
  refine h1.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (0 + (-1)*(ψ z*DD f a h e T p s z))*φ z = -(ψ z*DD f a h e T p s z*φ z)
  ring

omit m in
/-- Plateaus are pulled back by the chart. -/
theorem plateau_pull {K : Set ℂ} (hKU : K ⊆ points U) {ψ' : ℂ → ℝ} (hψ' : plateau (f '' K) V ψ' 1) :
    plateau K U ((points U).indicator (fun z => ψ' (f z))) 1 := by
  have hQ : IsCompact (g '' tsupport ψ') := hψ'.2.1.isCompact.image_of_continuousOn (S.c.gd.continuousOn.mono hψ'.2.2.1)
  have hQU : g '' tsupport ψ' ⊆ points U := by rintro _ ⟨z,hz,rfl⟩; exact S.c.gmem (hψ'.2.2.1 hz)
  have hoff : ∀ z ∉ g '' tsupport ψ', (points U).indicator (fun z => ψ' (f z)) z = 0 := fun z hz => by
    by_cases hzU : z ∈ points U
    · rw [indicator_of_mem hzU]
      exact image_eq_zero_of_notMem_tsupport fun h1 => hz ⟨f z,h1,S.c.gf hzU⟩
    · exact indicator_of_notMem hzU _
  have hts : tsupport ((points U).indicator (fun z => ψ' (f z))) ⊆ g '' tsupport ψ' :=
    closure_minimal (fun z hz => by_contra fun h => hz (hoff z h)) hQ.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_,HasCompactSupport.intro hQ hoff,hts.trans hQU,?_⟩
  · by_cases hzU : z ∈ points U
    · have h1 : ContDiffAt ℝ sm (fun z => ψ' (f z)) z :=
        hψ'.1.contDiffAt.comp z (((S.c.fd.analyticAt (S.c.oU.mem_nhds hzU)).contDiffAt).restrict_scalars ℝ)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [S.c.oU.mem_nhds hzU] with x hx
      exact indicator_of_mem hx _
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds fun h => hzU (hQU h)] with x hx
      exact hoff x hx
  · obtain ⟨O₁,hO₁,hKO,hO1⟩ := hψ'.2.2.2
    refine ⟨points U ∩ f ⁻¹' O₁,S.c.fd.continuousOn.isOpen_inter_preimage S.c.oU hO₁,
      fun z hz => ⟨hKU hz,hKO ⟨z,hz,rfl⟩⟩,fun z hz => ?_⟩
    rw [indicator_of_mem hz.1]
    exact hO1 hz.2

/-- **Grounded fields are transported.** -/
theorem grounded_img (hU : LQGMetric.ZBAdmissible U) {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) {p : Seed} (hp : Flat p)
    {s : ℝ} (hs : s ≤ T) {M : Fld U} (hM : e.grounded p m₀ s M) :
    (imgRay f a h e T).grounded p (meanI g a p.σ m₀) (clk f e s) (fldI V g a p.σ M) := by
  have hKU := S.cl.KU (m.sC hs)
  have hK := (m.hull hs).comp.isClosed
  have hK' := (hullI S m hs).comp.isClosed
  have htr := img_trace S m hs (a := a) (h := h)
  have hb := hM.1
  have hbI := banks_img S m hp hs hb
  refine ⟨hbI,fun ψ' hψ' φ' hφ' => ?_⟩
  have hKK : ∀ z ∈ points V, g z ∈ e.trace s ↔ z ∈ f '' e.trace s := fun z hz =>
    ⟨fun h1 => ⟨g z,h1,S.c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,S.c.gf (hKU hy)]; exact hy⟩
  have hhI : Harmonic (points V \ f '' e.trace s) ((imgRay f a h e T).mean p (clk f e s) - meanI g a p.σ m₀) := fun z hz =>
    (hbI.1 z (by show z ∉ PlaneRay.trace _ _; rw [htr]; exact hz.2)).sub (meanI_harm S hm z hz.1)
  rw [htr] at hψ'
  replace hφ' : tsupport (φ' : ℂ → ℝ) ⊆ points V \ f '' e.trace s := by rw [← htr]; exact hφ'
  show fldI V g a p.σ M φ' = against _ φ' + greenCov (points V \ (imgRay f a h e T).trace (clk f e s))
    ((((imgRay f a h e T).trace (clk f e s))ᶜ).indicator _) φ'
  rw [htr]
  have hD := DD_harmonic S m hp hs
  have hq : Harmonic (points U \ e.trace s) (e.mean p s - m₀) := fun z hz => (hb.1 z hz.2).sub (hm z hz.1)
  set ψ := (points U).indicator (fun z => ψ' (f z)) with hψd
  have hψ : plateau (e.trace s) U ψ 1 := plateau_pull S hKU hψ'
  have hψg : ∀ z ∈ points V, ψ (g z) = ψ' z := fun z hz => by
    rw [hψd,indicator_of_mem (S.c.gmem hz),S.c.fg hz]
  obtain ⟨φ,hφp,hφs⟩ := push_exists S φ'
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s := fun y hy => by
    obtain ⟨z,hz,rfl⟩ := hφs hy
    exact ⟨S.c.gmem (hφ' hz).1,mt (hKK z (hφ' hz).1).1 (hφ' hz).2⟩
  obtain ⟨S₁,hS₁⟩ := exists_src hK hq hψ
  obtain ⟨S₂,hS₂⟩ := exists_src hK hD hψ
  obtain ⟨S',hS'⟩ := exists_src hK' hhI hψ'
  have hmean : ∀ z ∈ points V \ f '' e.trace s, ((imgRay f a h e T).mean p (clk f e s) - meanI g a p.σ m₀) z =
      (e.mean p s - m₀) (g z) + DD f a h e T p s (g z) := fun z hz => by
    show (imgRay f a h e T).mean p (clk f e s) z - (m₀ (g z) - p.σ*a z) = e.mean p s (g z) - m₀ (g z) + _
    rw [(mean_img' S m hp hs hb hz.1 hz.2).2]; ring
  have hpush : IsPush g V S' (S₁+S₂ : Test U) := by
    refine ⟨fun y hy => ?_,fun z hz => ?_⟩
    · rw [S.c.gbij.image_eq] at hy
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
        have h2 := negLap_comp (A := sv U _ hK) S.c.oV (w := fun x => (ψ*(e.mean p s - m₀)) x + 1*(ψ*DD f a h e T p s) x)
          (fun x hx => (smooth_cut hq hψ hx.2).add (contDiffAt_const.mul (smooth_cut hD hψ hx.2))) S.c.gd hz ⟨S.c.gmem hz,h1⟩
        rw [negLap_add_smul ((smooth_cut hq hψ h1).of_le (by simp)) ((smooth_cut hD hψ h1).of_le (by simp))] at h2
        have h3 : ψ'*((imgRay f a h e T).mean p (clk f e s) - meanI g a p.σ m₀) =ᶠ[𝓝 z]
            fun x => (ψ*(e.mean p s - m₀)) (g x) + 1*(ψ*DD f a h e T p s) (g x) := by
          filter_upwards [(S.c.oV.sdiff hK').mem_nhds ⟨hz,hzK⟩] with x hx
          show ψ' x*_ = ψ (g x)*_ + 1*(ψ (g x)*_)
          rw [hmean x hx,hψg x hx.1]; ring
        rw [N22_1Fin.negLap_congr h3,h2]; ring
  have hgr : greenCov (points U \ e.trace s) (S₁+S₂ : Test U) φ = greenCov (points V \ f '' e.trace s) S' φ' :=
    green_push S.c.gd S.c.gbij hK hK' hKK hpush hφp
  have hadd := greenCov_add_left hU (sv_le hK) S₁ S₂ φ
  have hDD := green_DD S m hU hp hs hψ hS₂ φ hφ
  have h1 := hM.2 ψ hψ φ hφ
  have e1 : (S₁ : ℂ → ℝ) = e.sourceTerm p s m₀ ψ := funext hS₁
  have e2 : (S' : ℂ → ℝ) = _ := funext hS'
  rw [← e2,← hgr,fldI_apply S M hφp,h1,← e1]
  change _ = _ + greenCov (points (sv U _ hK)) _ _
  rw [hadd]
  change _ + greenCov (points U \ e.trace s) _ _ + _ = _ + (greenCov (points U \ e.trace s) _ _ + greenCov (points U \ e.trace s) _ _)
  rw [hDD]
  have hI := hφp.integral S.c.gd S.c.gbij.injOn S.c.gbij.mapsTo
  unfold against
  rw [hI,hI]
  have c1 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have h3 : g z ∈ points U \ e.trace s := ⟨S.c.gmem h2,mt (hKK z h2).1 (hφ' hz).2⟩
    have hgc := (S.c.gd.differentiableAt (S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := m₀ + ψ*(e.mean p s - m₀)) (((HarmonicAt.analyticAt (hm _ h3.1)).continuousAt).add
      (smooth_cut hq hψ h3.2).continuousAt) hgc
  have c2 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => ψ (g z)*DD f a h e T p s (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have hgc := (S.c.gd.differentiableAt (S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := ψ*DD f a h e T p s) (smooth_cut hD hψ (mt (hKK z h2).1 (hφ' hz).2)).continuousAt hgc
  have c3 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => -p.σ*a z) z := fun z hz =>
    continuousAt_const.mul (S.c.acont.continuousAt (S.c.oV.mem_nhds (hφ' hz).1))
  have i1 := integrable_mul_test φ' c1
  have i2 := integrable_mul_test φ' c2
  have i3 := integrable_mul_test φ' c3
  have e3 : ∫ z, (meanI g a p.σ m₀ + ψ'*((imgRay f a h e T).mean p (clk f e s) - meanI g a p.σ m₀)) z*φ' z =
      (∫ z, (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z) + (∫ z, ψ (g z)*DD f a h e T p s (g z)*φ' z) + ∫ z, -p.σ*a z*φ' z := by
    have i12 : Integrable (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z + ψ (g z)*DD f a h e T p s (g z)*φ' z) := i1.add i2
    rw [← integral_add i1 i2,← integral_add i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (φ' : ℂ → ℝ)
    · show (m₀ (g z) - p.σ*a z + ψ' z*_)*φ' z = (m₀ (g z) + ψ (g z)*_)*φ' z + ψ (g z)*_*φ' z + -p.σ*a z*φ' z
      rw [hmean z (hφ' hz),hψg z (hφ' hz).1]; ring
    · have : φ' z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [this,mul_zero,Pi.add_apply,add_zero]
  rw [e3]; ring

end IGBlueprint.Lib.N24_3Fin
