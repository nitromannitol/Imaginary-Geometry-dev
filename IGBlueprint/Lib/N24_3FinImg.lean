import IGBlueprint.Lib.N24_3FinClock

/-! # Node 24.3: the image clock and the image transitions

For a ray in the level `C`, the capacity `clk f e` of the image trace is a continuous strictly
increasing clock with limit `-∞`; `PI` are the transitions of the image, continuous in their first
time and opening only boundary points near the image driver. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

theorem continuousOn_of_seq {X : Type*} [TopologicalSpace X] {φ : ℝ → X} {S : Set ℝ}
    (h : ∀ s ∈ S, ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 s) → Tendsto (fun n => φ (u n)) atTop (𝓝 (φ s))) :
    ContinuousOn φ S := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro s
  refine tendsto_of_seq_tendsto fun u hu => ?_
  exact h s s.2 (fun n => u n) (fun n => (u n).2) ((continuous_subtype_val.tendsto s).comp hu)

/-- The chart with collars on both sides. -/
structure Setup (U V : Set ℂ) (f g : ℂ → ℂ) (a : ℂ → ℝ) (C O : Set ℂ) (h : ℝ) (C' O' : Set ℂ) (h' : ℝ) : Prop where
  c : Ch U V f g a
  cl : Collar U C O h
  cl' : Collar V C' O' h'

/-- A ray inside the level. -/
structure Emb (f : ℂ → ℂ) (C C' : Set ℂ) (e : PlaneRay) (T : ℝ) : Prop where
  geo : e.geometricTo T
  sub : e.trace T ⊆ C
  sub' : f '' e.trace T ⊆ C'

theorem trace_mono (e : PlaneRay) {s t : ℝ} (h : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

def clk (f : ℂ → ℂ) (e : PlaneRay) (s : ℝ) : ℝ := capOf (f '' e.trace s)

def PI (f g : ℂ → ℂ) (a : ℂ → ℝ) (h h' : ℝ) (e : PlaneRay) (s t : ℝ) : ℂ → ℂ :=
  stepI f g a h h' (e.trace s) (e.trace t) (psi e s t)

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

section Seq
include S
/-- Joint continuity of the closed collar map. -/
theorem Bar_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (hKC : ∀ n, K n ⊆ C) (h₀ : Hull K₀)
    (h₀C : K₀ ⊆ C) (hc : HConv K K₀) {y₀ : ℂ} (hy₀ : y₀ ∈ Dom U K₀) {y : ℕ → ℂ} (hy : ∀ n, y n ∈ Dom U (K n))
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => Bar f a h (K n) (y n)) atTop (𝓝 (Bar f a h K₀ y₀)) := by
  rcases hy₀.1.lt_or_eq with h1 | h1
  · obtain ⟨h2,h3,-⟩ := Bar_lt S.c S.cl h₀ h₀C (a := a) hy₀ h1
    have hF := F_tendsto hK h₀ hc (mem_punc.2 ⟨h1,hy₀.2.1⟩) hlim
    have hf := ((S.c.fd.continuousOn _ hy₀.2.2).continuousAt (S.c.oU.mem_nhds hy₀.2.2)).tendsto.comp hF
    have hJ := (J_tendsto (fun n => S.c.hull (hK n) (S.cl.KU (hKC n))) (S.c.hull h₀ (S.cl.KU h₀C))
      (image_hconv S.c S.cl hKC h₀C hc) h2 hf).2
    rw [h3]
    refine Tendsto.congr' ?_ hJ
    filter_upwards [hlim.norm.eventually (Iio_mem_nhds h1)] with n hn
    exact (ite_eq_left hn).symm
  · set x₀ := y₀.arg
    have hyE : y₀ = E x₀ := circle_E h1
    have hlg : Tendsto (fun n => lg x₀ (y n)) atTop (𝓝 (x₀ : ℂ)) := by
      have h2 := (lg_cont x₀).tendsto
      rw [← hyE] at h2
      have h3 := h2.comp hlim
      rwa [hyE,lg_self] at h3
    have hL := Lam_tendsto S.c S.cl hK hKC h₀ h₀C hc (a := a) (ζ := (x₀ : ℂ)) (by simp) (by simpa using half_pos S.cl.pos) hlg
    have hE := (E_cont.tendsto _).comp hL
    rw [← Bar_E S.c S.cl h₀ h₀C (by simp) (by simpa using S.cl.pos),← hyE] at hE
    refine hE.congr' ?_
    have h4 : ∀ᶠ n in atTop, (lg x₀ (y n)).im < h := ((Complex.continuous_im.tendsto _).comp hlg).eventually
      (Iio_mem_nhds (by simpa using S.cl.pos))
    filter_upwards [h4] with n hn
    have h5 := lg_im x₀ (hy n).2.1
    have h6 : 0 ≤ (lg x₀ (y n)).im := by
      have : Real.exp (-(lg x₀ (y n)).im) ≤ 1 := by rw [h5]; exact (hy n).1
      linarith [Real.exp_le_one_iff.1 this]
    show E (Lam f a h (K n) (lg x₀ (y n))) = _
    rw [← Bar_E S.c S.cl (hK n) (hKC n) h6 hn,E_lg x₀ (hy n).2.1]
end Seq

include S in
theorem ell_surj {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) (y : ℝ) : ∃ x, ell f a h K x = y := by
  have hper : ∀ n : ℤ, ell f a h K (n*(2*π)) = ell f a h K 0 + n*(2*π) := fun n => by
    have h3 : Function.Periodic (fun x => ell f a h K x - x) (2*π) := fun x => by
      show ell f a h K (x+2*π) - (x+2*π) = ell f a h K x - x
      rw [ell_add S.c S.cl hK hKC]; ring
    have h4 : ell f a h K (0+n*(2*π)) - (0+n*(2*π)) = ell f a h K 0 - 0 := h3.int_mul n 0
    rw [zero_add] at h4; linarith
  have h2π := Real.two_pi_pos
  set n : ℤ := ⌊(y - ell f a h K 0)/(2*π)⌋
  have h1 := Int.floor_le ((y - ell f a h K 0)/(2*π))
  have h2 := (Int.lt_floor_add_one ((y - ell f a h K 0)/(2*π))).le
  rw [le_div_iff₀ h2π] at h1
  rw [div_le_iff₀ h2π] at h2
  have h3 := intermediate_value_Icc (a := (n : ℝ)*(2*π)) (b := ((n+1 : ℤ) : ℝ)*(2*π))
    (by push_cast; linarith) (ell_cont S.c S.cl hK hKC (a := a)).continuousOn
  obtain ⟨x,-,hx⟩ := h3 (show y ∈ _ by rw [hper,hper]; push_cast; constructor <;> linarith)
  exact ⟨x,hx⟩

theorem osc_two (hg : e.geometricTo T) {v : ℝ} (hv : v ≤ T) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ u r, |u-v| < δ → |r-v| < δ → u ≤ T → r ≤ T → |e.U r - e.U u| ≤ κ := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.1 (hg.2.1 v hv) (κ/2) (half_pos hκ)
  refine ⟨δ,hδ,fun u r h1 h2 h3 h4 => ?_⟩
  have h5 := dist_triangle_right (e.U r) (e.U u) (e.U v)
  rw [← Real.dist_eq]; linarith [h h4 h2,h h3 h1]

/-- The transitions are continuous in the first time. -/
theorem psi_tendsto (hg : e.geometricTo T) {w s : ℝ} (hs : s ≤ w) (hw : w ≤ T) {y : ℂ} (hy : ‖y‖ ≤ 1) {u : ℕ → ℝ}
    (hu : ∀ n, u n ≤ w) (hlim : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => psi e (u n) w y) atTop (𝓝 (psi e s w y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨κ,hκ,hκ4,hκε⟩ : ∃ κ > 0, κ ≤ 1/4 ∧ 20*κ < ε :=
    ⟨min (1/4) (ε/21),by positivity,min_le_left _ _,by have := min_le_right (1/4) (ε/21); linarith⟩
  obtain ⟨δ,hδ,hosc⟩ := osc_two hg (hs.trans hw) hκ
  filter_upwards [Metric.tendsto_nhds.1 hlim (min δ (κ^2)) (by positivity)] with n hn
  rw [Real.dist_eq] at hn
  have hd1 := hn.trans_le (min_le_left _ _)
  have hd2 := hn.trans_le (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  refine lt_of_le_of_lt ?_ hκε
  rcases le_total (u n) s with h1 | h1
  · rw [psi_comp hg h1 hs hw hy,dist_eq_norm]
    refine psi_near hg h1 (hs.trans hw) hκ hκ4 (by linarith) (fun r hr => ?_) ((trans_e hg hs hw).le hy)
    exact hosc _ _ (abs_lt.2 hd1) (abs_lt.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩) ((hu n).trans hw) (hr.2.trans (hs.trans hw))
  · rw [psi_comp hg h1 (hu n) hw hy,dist_comm,dist_eq_norm]
    refine psi_near hg h1 ((hu n).trans hw) hκ hκ4 (by linarith) (fun r hr => ?_) ((trans_e hg (hu n) hw).le hy)
    exact hosc _ _ (by simpa using hδ) (abs_lt.2 ⟨by linarith [hr.1],by linarith [hr.2]⟩) (hs.trans hw)
      (hr.2.trans ((hu n).trans hw))

include m
theorem Emb.hull {s : ℝ} (hs : s ≤ T) : Hull (e.trace s) := hull_trace m.geo hs
theorem Emb.sC {s : ℝ} (hs : s ≤ T) : e.trace s ⊆ C := (trace_mono e hs).trans m.sub
theorem Emb.sC' {s : ℝ} (hs : s ≤ T) : f '' e.trace s ⊆ C' := (image_mono (trace_mono e hs)).trans m.sub'

include S
theorem hullI {s : ℝ} (hs : s ≤ T) : Hull (f '' e.trace s) := S.c.hull (m.hull hs) (S.cl.KU (m.sC hs))

theorem trI {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    Trans (f '' e.trace s) (f '' e.trace t) (PI f g a h h' e s t) :=
  stepI_spec S.c S.cl S.cl' (m.hull (hst.trans ht)) (m.hull ht) (trace_mono e hst) (m.sC ht) (m.sC' ht)
    (trans_e m.geo hst ht)

theorem stepD {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : DiskStep (PI f g a h h' e s t) (clk f e t - clk f e s) :=
  (trI S m hst ht).diskStep (hullI S m (hst.trans ht)) (hullI S m ht)

theorem PI_self {s : ℝ} (hs : s ≤ T) {y : ℂ} (hy : ‖y‖ ≤ 1) : PI f g a h h' e s s y = y :=
  (trI S m le_rfl hs).unique (hullI S m hs) (Trans.refl _) hy

theorem PI_comp {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ T) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    PI f g a h h' e u w y = PI f g a h h' e u v (PI f g a h h' e v w y) :=
  (trI S m (huv.trans hvw) hw).unique (hullI S m (huv.trans (hvw.trans hw)))
    ((trI S m huv (hvw.trans hw)).comp (trI S m hvw hw)) hy

theorem clk_strict : StrictMonoOn (clk f e) (Iic T) := by
  intro s hs t ht hst
  have hd := stepD S m hst.le ht
  refine lt_of_le_of_ne (sub_nonneg.1 hd.nonneg) fun h1 => ?_
  have h2 := (trI S m hst.le ht).ext_eq (hullI S m hs) (hullI S m ht) h1.symm
  have key : ∀ {K K' : Set ℂ}, Hull K → Hull K' → K ⊆ C → K' ⊆ C → ext (f '' K) = ext (f '' K') → ext K ⊆ ext K' := by
    intro K K' hK hK' hKC hKC' he z hz
    by_cases hzU : z ∈ U
    · have h3 := (S.c.ext_iff hK (S.cl.KU hKC) hzU).2 hz
      rw [he] at h3
      exact (S.c.ext_iff hK' (S.cl.KU hKC') hzU).1 h3
    · by_contra h4
      exact hzU (S.cl.level.sub (S.cl.level.compl_ext hKC' h4))
  have h3 : ext (e.trace s) = ext (e.trace t) := (key (m.hull hs) (m.hull ht) (m.sC hs) (m.sC ht) h2.symm).antisymm
    (key (m.hull ht) (m.hull hs) (m.sC ht) (m.sC hs) h2)
  have h4 := capOf_congr h3
  rw [capOf_trace m.geo hs,capOf_trace m.geo ht] at h4
  exact hst.ne h4

theorem clk_cont : ContinuousOn (clk f e) (Iic T) := continuousOn_of_seq fun _ hs _ hu hlim =>
  cap_image_tendsto S.c S.cl (fun n => m.hull (hu n)) (fun n => m.sC (hu n)) (m.hull hs) (m.sC hs)
    (hconv_trace m.geo hs hu hlim)

theorem clk_bot : Tendsto (clk f e) atBot atBot := by
  rw [tendsto_atBot]
  intro b
  have hf0 : ContinuousAt f 0 := (S.c.fd.continuousOn 0 S.c.zU).continuousAt (S.c.oU.mem_nhds S.c.zU)
  have h1 : Tendsto (fun s => f (e.η s)) atBot (𝓝 0) := by
    have := hf0.tendsto.comp m.geo.1
    rwa [S.c.f0] at this
  obtain ⟨s₀,hs₀⟩ := (h1.eventually (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos b))).exists_forall_of_atBot
  filter_upwards [Iic_mem_atBot (min s₀ T)] with s hs
  have hs1 : s ≤ s₀ := (show s ≤ min s₀ T from hs).trans (min_le_left _ _)
  have hs2 : s ≤ T := (show s ≤ min s₀ T from hs).trans (min_le_right _ _)
  refine Real.exp_le_exp.1 ((hullI S m hs2).cap_le ?_)
  rintro _ ⟨z,rfl | ⟨r,hr,rfl⟩,rfl⟩
  · rw [S.c.f0]; exact mem_closedBall_self (Real.exp_pos b).le
  · exact hs₀ r ((show r ≤ s from hr).trans hs1)

theorem PI_tendsto {w s : ℝ} (hs : s ≤ w) (hw : w ≤ T) {y : ℂ} (hy : ‖y‖ ≤ 1) {u : ℕ → ℝ}
    (hu : ∀ n, u n ≤ w) (hlim : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => PI f g a h h' e (u n) w y) atTop (𝓝 (PI f g a h h' e s w y)) := by
  have hc := hconv_trace m.geo (hs.trans hw) (fun n => (hu n).trans hw) hlim
  have hcI := image_hconv S.c S.cl (fun n => m.sC ((hu n).trans hw)) (m.sC (hs.trans hw)) hc
  rcases eq_or_ne y 0 with rfl | h0
  · simp only [PI,stepI]; exact tendsto_const_nhds
  rcases hy.lt_or_eq with h1 | h1
  · have h2 : ∀ s, PI f g a h h' e s w y = J (f '' e.trace s) (F (f '' e.trace w) y) := fun s => by
      rw [PI,stepI,ite_eq_right h0,ite_eq_left h1]
    simp only [h2]
    exact (J_tendsto (fun n => hullI S m ((hu n).trans hw)) (hullI S m (hs.trans hw)) hcI
      (ext_anti (image_mono (trace_mono e hs)) ((hullI S m hw).F_mem (mem_punc.2 ⟨h1,h0⟩))) tendsto_const_nhds).2
  · have hyD := dom_circle S.cl' (hullI S m hw) (m.sC' hw) h1
    have h2 := fun s (hs : s ≤ w) => stepI_dom S.c S.cl S.cl' (m.hull (hs.trans hw)) (m.hull hw) (trace_mono e hs)
      (m.sC hw) (m.sC' hw) (trans_e m.geo hs hw) (a := a) hyD
    unfold PI
    rw [(h2 s hs).2.2.1]
    simp only [fun n => (h2 (u n) (hu n)).2.2.1]
    exact Bar_tendsto S (fun n => m.hull ((hu n).trans hw)) (fun n => m.sC ((hu n).trans hw)) (m.hull (hs.trans hw))
      (m.sC (hs.trans hw)) hc (h2 s hs).2.1 (fun n => (h2 (u n) (hu n)).2.1)
      (psi_tendsto m.geo hs hw (h2 s hs).1.1 hu hlim)

/-- The image driver in the lift. -/
theorem ell_path_cont {x : ℝ → ℝ} (hx : ContinuousOn x (Iic T)) :
    ContinuousOn (fun s => ell f a h (e.trace s) (x s)) (Iic T) := continuousOn_of_seq fun s hs u hu hlim => by
  have h1 : Tendsto (fun n => ((x (u n) : ℝ) : ℂ)) atTop (𝓝 (x s : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hx s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim,Eventually.of_forall hu⟩))
  have h2 := Lam_tendsto S.c S.cl (fun n => m.hull (hu n)) (fun n => m.sC (hu n)) (m.hull hs) (m.sC hs)
    (hconv_trace m.geo hs hu hlim) (a := a) (by simp) (by simpa using half_pos S.cl.pos) h1
  exact (Complex.continuous_re.tendsto _).comp h2

/-- Boundary points opened by a short image transition are near the image driver. -/
theorem loc_I {v : ℝ} (hv : v ≤ T) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u, u ≤ v → v-u < δ → ∀ x : ℂ, ‖x‖ = 1 →
    ‖PI f g a h h' e u v x‖ < 1 → ‖x-E (ell f a h (e.trace v) (-e.U v))‖ < ε := by
  have hvH := m.hull hv
  have hvC := m.sC hv
  have hcirc : ‖E ((-e.U v : ℝ) : ℂ)‖ = 1 := by simp [norm_E]
  obtain ⟨ε₁,hε₁,hc⟩ := Metric.continuousWithinAt_iff.1 (Bar_cont S.c S.cl hvH hvC (a := a) _
    (dom_circle S.cl hvH hvC hcirc)) ε hε
  obtain ⟨δ,hδ,hloc⟩ := loc_e m.geo hv hε₁
  refine ⟨δ,hδ,fun u huv hd x hx hlt => ?_⟩
  obtain ⟨x₁,hx₁⟩ := ell_surj S hvH hvC x.arg
  have hxE : x = E (ell f a h (e.trace v) x₁) := by rw [hx₁]; exact circle_E hx
  rw [hxE] at hlt ⊢
  have h1 := stepI_open S.c S.cl S.cl' (m.hull (huv.trans hv)) hvH (trace_mono e huv) hvC (m.sC' hv)
    (trans_e m.geo huv hv) hlt
  have hn : ‖E ((x₁ : ℝ) : ℂ)‖ = 1 := by simp [norm_E]
  have h2 := hloc u huv hd _ hn h1
  rw [cis_eq_E,← dist_eq_norm] at h2
  have h3 := hc (dom_circle S.cl hvH hvC hn) h2
  rwa [Bar_circle S.c S.cl hvH hvC,Bar_circle S.c S.cl hvH hvC,dist_eq_norm] at h3

end IGBlueprint.Lib.N24_3Fin
