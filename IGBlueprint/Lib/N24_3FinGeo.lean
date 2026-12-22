import IGBlueprint.Lib.N24_3FinImg
import IGBlueprint.Lib.N20_0ExteriorBoundary

/-! # Node 24.3: the image of a geometric ray is a geometric ray

`imgRay f a h e T` is the image ray, in the capacity clock of the image and with the lifted driver
and separator carried by the circle lifts `ell`. It is frozen after the image of time `T`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

def back (f : ℂ → ℂ) (e : PlaneRay) (T r : ℝ) : ℝ := Function.invFunOn (clk f e) (Iic T) (min r (clk f e T))

/-- The image ray. -/
def imgRay (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) : PlaneRay where
  U r := -ell f a h (e.trace (back f e T r)) (-e.U (back f e T r))
  X r := ell f a h (e.trace (back f e T r)) (-e.U (back f e T r)) -
    ell f a h (e.trace (back f e T r)) (-e.V (back f e T r))
  η r := f (e.η (back f e T r))

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
include S m

theorem exists_clk {r : ℝ} (hr : r ≤ clk f e T) : ∃ s ≤ T, clk f e s = r := by
  obtain ⟨s₀,h1,h2⟩ := (((clk_bot S m).eventually (Iic_mem_atBot r)).and (Iic_mem_atBot T)).exists
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc h2 ((clk_cont S m).mono Icc_subset_Iic_self) ⟨h1,hr⟩
  exact ⟨s,hs.2,hs'⟩

theorem back_le (r : ℝ) : back f e T r ≤ T := by
  obtain ⟨s,h1,h2⟩ := exists_clk S m (min_le_right r (clk f e T))
  exact Function.invFunOn_mem (s := Iic T) ⟨s,h1,h2⟩

theorem clk_back (r : ℝ) : clk f e (back f e T r) = min r (clk f e T) := by
  obtain ⟨s,h1,h2⟩ := exists_clk S m (min_le_right r (clk f e T))
  exact Function.invFunOn_eq (s := Iic T) ⟨s,h1,h2⟩

theorem clk_le {s : ℝ} (hs : s ≤ T) : clk f e s ≤ clk f e T := (clk_strict S m).monotoneOn hs self_mem_Iic hs

theorem back_clk {s : ℝ} (hs : s ≤ T) : back f e T (clk f e s) = s :=
  (clk_strict S m).injOn (back_le S m _) hs (by rw [clk_back S m,min_eq_left (clk_le S m hs)])

theorem back_mono : Monotone (back f e T) := fun r r' hr => by
  by_contra! h1
  have h2 := clk_strict S m (back_le S m r') (back_le S m r) h1
  rw [clk_back S m,clk_back S m] at h2
  exact absurd (min_le_min_right _ hr) (not_le.2 h2)

theorem back_cont : Continuous (back f e T) := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [Metric.continuousAt_iff']
  intro ε hε
  set s := back f e T r
  have hs : s ≤ T := back_le S m r
  have hsr := clk_back S m r
  have h1 : ∀ᶠ r' in 𝓝 r, s - ε < back f e T r' := by
    have h2 : clk f e (s-ε) < min r (clk f e T) := by
      rw [← hsr]; exact clk_strict S m (show s-ε ≤ T by linarith) hs (by linarith)
    filter_upwards [Ioi_mem_nhds (h2.trans_le (min_le_left _ _))] with r' hr'
    have h3 : clk f e (s-ε) < clk f e (back f e T r') := by
      rw [clk_back S m]; exact lt_min hr' (h2.trans_le (min_le_right _ _))
    by_contra! h4
    exact absurd ((clk_strict S m).monotoneOn (back_le S m r') (show s-ε ≤ T by linarith) h4) (not_le.2 h3)
  have h2 : ∀ᶠ r' in 𝓝 r, back f e T r' < s + ε := by
    rcases lt_or_ge T (s+ε) with h3 | h3
    · exact Eventually.of_forall fun r' => (back_le S m r').trans_lt h3
    · have h4 : clk f e s < clk f e (s+ε) := clk_strict S m hs h3 (by linarith)
      have h5 : r < clk f e (s+ε) := by
        rw [hsr] at h4
        rcases min_lt_iff.1 h4 with h6 | h6
        · exact h6
        · exact absurd (clk_le S m h3) (not_le.2 h6)
      filter_upwards [Iio_mem_nhds h5] with r' hr'
      by_contra! h6
      have h7 := (clk_strict S m).monotoneOn h3 (back_le S m r') h6
      rw [clk_back S m] at h7
      exact absurd (h7.trans (min_le_left _ _)) (not_le.2 hr')
  filter_upwards [h1,h2] with r' h3 h4
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

theorem back_bot : Tendsto (back f e T) atBot atBot := by
  rw [tendsto_atBot]
  intro b
  filter_upwards [Iic_mem_atBot (clk f e (min b T))] with r hr
  have h1 := back_mono S m (show r ≤ _ from hr)
  rw [back_clk S m (min_le_right _ _)] at h1
  exact h1.trans (min_le_left _ _)

theorem img_trace {s : ℝ} (hs : s ≤ T) : (imgRay f a h e T).trace (clk f e s) = f '' e.trace s := by
  unfold PlaneRay.trace
  rw [image_insert_eq,S.c.f0]
  congr 1
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    have h1 := back_mono S m (show r ≤ _ from hr)
    rw [back_clk S m hs] at h1
    exact ⟨_,⟨_,h1,rfl⟩,rfl⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    have hr' : r ≤ s := hr
    refine ⟨clk f e r,(clk_strict S m).monotoneOn (hr'.trans hs) hs hr',?_⟩
    show f (e.η (back f e T (clk f e r))) = _
    rw [back_clk S m (hr'.trans hs)]

theorem img_eta {s : ℝ} (hs : s ≤ T) : (imgRay f a h e T).η (clk f e s) = f (e.η s) := by
  show f (e.η (back f e T (clk f e s))) = _
  rw [back_clk S m hs]

theorem img_U {s : ℝ} (hs : s ≤ T) : (imgRay f a h e T).U (clk f e s) = -ell f a h (e.trace s) (-e.U s) := by
  show -ell f a h (e.trace (back f e T (clk f e s))) (-e.U (back f e T (clk f e s))) = _
  rw [back_clk S m hs]

omit S m in
theorem img_V (r : ℝ) : (imgRay f a h e T).V r =
    -ell f a h (e.trace (back f e T r)) (-e.V (back f e T r)) := by
  show -ell f a h _ _ + (ell f a h _ _ - ell f a h _ _) = _
  ring

theorem img_inv {s : ℝ} (hs : s ≤ T) : (imgRay f a h e T).inv (clk f e s) = mapOf (f '' e.trace s) := by
  show exteriorInverse _ _ = exteriorInverse _ _
  rw [img_trace S m hs]; rfl

theorem img_U_cont : Continuous (imgRay f a h e T).U := by
  have h1 := (ell_path_cont S m (x := fun s => -e.U s) m.geo.2.1.neg)
  exact (h1.comp_continuous (back_cont S m) (back_le S m)).neg

/-- The image tip. -/
def tipI (f g : ℂ → ℂ) (a : ℂ → ℝ) (h h' : ℝ) (e : PlaneRay) (s t : ℝ) : ℂ :=
  PI f g a h h' e s t (E (ell f a h (e.trace t) (-e.U t)))

theorem tipI_eq {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : psi e s t (cis (-e.U t)) ∈ Dom U (e.trace s) ∧
    tipI f g a h h' e s t = Bar f a h (e.trace s) (psi e s t (cis (-e.U t))) := by
  have tr := trans_e m.geo hst ht
  have hn := norm_cis' (-e.U t)
  have h0 : cis (-e.U t) ≠ 0 := by intro h; simp [h] at hn
  constructor
  · refine ⟨tr.le hn.le,tr.ne _ hn.le h0,?_⟩
    rw [tip_e m.geo hst ht]
    exact S.cl.KU (m.sC ht) (mem_insert_of_mem _ ⟨t,self_mem_Iic,rfl⟩)
  · rw [cis_eq_E]
    exact stepI_circle S.c S.cl S.cl' (m.hull (hst.trans ht)) (m.hull ht) (trace_mono e hst) (m.sC ht) (m.sC' ht)
      (trans_e m.geo hst ht) _

theorem F_tipI {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : F (f '' e.trace s) (tipI f g a h h' e s t) = f (e.η t) := by
  obtain ⟨h1,h2⟩ := tipI_eq S m hst ht
  rw [h2,F_Bar S.c S.cl (m.hull (hst.trans ht)) (m.sC (hst.trans ht)) h1,tip_e m.geo hst ht]

theorem tipI_cont {s : ℝ} (hs : s ≤ T) : ContinuousOn (tipI f g a h h' e s) (Icc s T) := by
  have h1 : ContinuousOn (fun t => psi e s t (cis (-e.U t))) (Icc s T) := by
    have h2 := (m.geo.2.2.2 s hs).2.2.1
    have h3 : ContinuousOn (fun t : ℝ => (e.inward s).tip (t-s).toNNReal) (Icc s T) :=
      h2.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).continuousOn fun t ht => by
        show s + ((t-s).toNNReal : ℝ) ≤ T
        rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1)]; linarith [ht.2]
    refine h3.congr fun t ht => ?_
    show _ = radialInv _ _ (cis _)
    rw [cis_inward,show s + ((t-s).toNNReal : ℝ) = t by rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1)]; ring]
    rfl
  exact ((Bar_cont S.c S.cl (m.hull hs) (m.sC hs)).comp h1 fun t ht => (tipI_eq S m ht.1 ht.2).1).congr
    fun t ht => (tipI_eq S m ht.1 ht.2).2

/-- The image transitions fill the complement of the image tips. -/
theorem comp_I {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    PI f g a h h' e s t '' D = connectedComponentIn (D \ tipI f g a h h' e s '' Icc s t) 0 := by
  have tr := trI S m hst ht
  have hs' := hst.trans ht
  have hHs := hullI S m hs'
  have hHt := hullI S m ht
  have hd := tr.diff hHs hHt
  have hinj : InjOn (PI f g a h h' e s t) D := by
    intro x hx y hy hxy
    have hx1 : ‖x‖ < 1 := by simpa [D] using hx
    have hy1 : ‖y‖ < 1 := by simpa [D] using hy
    rcases eq_or_ne x 0 with rfl | hx0
    · by_contra h1
      rw [tr.zero] at hxy
      exact tr.ne y hy1.le (Ne.symm h1) hxy.symm
    · have hy0 : y ≠ 0 := by
        rintro rfl; rw [tr.zero] at hxy; exact tr.ne x hx1.le hx0 hxy
      refine hHt.F_inj (mem_punc.2 ⟨hx1,hx0⟩) (mem_punc.2 ⟨hy1,hy0⟩) ?_
      rw [← tr.rel x hx1.le hx0,← tr.rel y hy1.le hy0,hxy]
  have hopen : IsOpen (PI f g a h h' e s t '' D) := isOpen_image isOpen_D hd hinj
  have hTc : (Dᶜ ∪ tipI f g a h h' e s '' Icc s t)ᶜ = D \ tipI f g a h h' e s '' Icc s t := by
    rw [compl_union,compl_compl]; rfl
  rw [← hTc]
  have hK : ∀ r ∈ Icc s t, f (e.η r) ∈ f '' e.trace t := fun r hr => ⟨_,mem_insert_of_mem _ ⟨r,hr.2,rfl⟩,rfl⟩
  have hT0 : ∀ r ∈ Icc s t, tipI f g a h h' e s r ≠ 0 ∧ ‖tipI f g a h h' e s r‖ ≤ 1 := fun r hr => by
    have tr' := trI S m hr.1 (hr.2.trans ht)
    have hn : ‖E ((ell f a h (e.trace r) (-e.U r) : ℝ) : ℂ)‖ = 1 := by simp [norm_E]
    exact ⟨tr'.ne _ hn.le (E_ne _),tr'.le hn.le⟩
  refine IGBlueprint.Lib.N20_0.component_eq_of_frontier hopen ?_ ⟨0,mem_ball_self one_pos,tr.zero⟩ ?_ ?_
  · exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hd.continuousOn
  · rintro _ ⟨x,hx,rfl⟩ h1
    have hx1 : ‖x‖ < 1 := by simpa [D] using hx
    rcases h1 with h1 | ⟨r,hr,hr'⟩
    · exact h1 (by show _ ∈ ball _ _; simpa using tr.maps x hx1)
    · have hx0 : x ≠ 0 := by
        rintro rfl; rw [tr.zero] at hr'; exact (hT0 r hr).1 hr'
      have h2 := F_tipI S m hr.1 (hr.2.trans ht) (a := a) (g := g) (h := h) (h' := h')
      rw [hr',tr.rel x hx1.le hx0] at h2
      exact Hull.ext_disjoint (hHt.F_mem (mem_punc.2 ⟨hx1,hx0⟩)) (h2 ▸ hK r hr)
  · intro z hz
    rw [hopen.frontier_eq] at hz
    have h1 : closure (PI f g a h h' e s t '' D) ⊆ PI f g a h h' e s t '' closedBall 0 1 :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn tr.cont).isClosed
    obtain ⟨x,hx,rfl⟩ := h1 hz.1
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have hx2 : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 fun h => hz.2 ⟨x,by show x ∈ ball _ _; simpa using h,rfl⟩)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx2
    by_cases hz1 : ‖PI f g a h h' e s t x‖ < 1
    · right
      have hp := mem_punc.2 ⟨hz1,tr.ne x hx1 hx0⟩
      have h2 : F (f '' e.trace s) (PI f g a h h' e s t x) ∈ f '' e.trace t := by
        rw [tr.rel x hx1 hx0]; exact hHt.F_circle hx2
      have h3 := Hull.ext_disjoint (hHs.F_mem hp)
      obtain ⟨_,rfl | ⟨r,hr,rfl⟩,hr'⟩ := h2
      · exact absurd (hr' ▸ mem_image_of_mem f (mem_insert _ _)) h3
      · have hsr : s ≤ r := by
          by_contra! h4
          exact h3 (hr' ▸ mem_image_of_mem f (mem_insert_of_mem _ ⟨r,h4.le,rfl⟩))
        have hr'' : r ≤ t := hr
        refine ⟨r,⟨hsr,hr⟩,?_⟩
        have h4 := F_tipI S m hsr (hr''.trans ht) (a := a) (g := g) (h := h) (h' := h')
        have h5 := hT0 r ⟨hsr,hr⟩
        refine hHs.F_inj (mem_punc.2 ⟨lt_of_le_of_ne h5.2 fun h6 => ?_,h5.1⟩) hp (by rw [h4,hr'])
        have h7 := hHs.F_circle h6
        rw [h4,hr'] at h7
        exact h3 h7
    · left; intro h2; exact hz1 (by simpa [D] using h2)

end IGBlueprint.Lib.N24_3Fin
