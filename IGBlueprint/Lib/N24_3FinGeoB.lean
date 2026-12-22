import IGBlueprint.Lib.N24_3FinGeo

/-! # Node 24.3: `imgRay` satisfies `geometricTo`

The image transitions, read in the image clock, form a family `Fam`, so they are the radial maps
of the inward driver of the image ray (`fam_I`, `radial_I`). This gives `geo_img`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N24_5Scale (cis_add cis_fracTurn)
open IGBlueprint.Lib.RadGen

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

/-- The inward driver of the image ray at the image of time `s`. -/
def drvI (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T s r : ℝ) : ℝ :=
  let e' := imgRay f a h e T
  e'.w (clk f e s) - (e'.U (clk f e s+r) - e'.U (clk f e s))

theorem ang_drvI (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T s : ℝ) :
    ang (drvI f a h e T s) = ((imgRay f a h e T).inward (clk f e s)).W := rfl

theorem cis_drvI (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T s r : ℝ) :
    cis (drvI f a h e T s r) = E (ell f a h (e.trace (back f e T (clk f e s+r))) (-e.U (back f e T (clk f e s+r)))) := by
  rw [← cis_eq_E]
  show cis (-fracTurn _ - (_ - _)) = _
  rw [sub_eq_add_neg,cis_add,cis_neg_frac,← cis_add]
  congr 1
  show -(-ell f a h _ _) + -(-ell f a h _ _ - -ell f a h _ _) = _
  ring

include S m

theorem back_add {s r : ℝ} (hs : s ≤ T) (hr : r ∈ Icc 0 (clk f e T - clk f e s)) :
    back f e T (clk f e s+r) ∈ Icc s T ∧ clk f e (back f e T (clk f e s+r)) = clk f e s+r := by
  have h1 := back_mono S m (show clk f e s ≤ clk f e s+r by linarith [hr.1])
  rw [back_clk S m hs] at h1
  exact ⟨⟨h1,back_le S m _⟩,by rw [clk_back S m,min_eq_left (by linarith [hr.2])]⟩

theorem fam_I {s : ℝ} (hs : s ≤ T) : Fam (clk f e T - clk f e s)
    (fun u v => PI f g a h h' e (back f e T (clk f e s+u)) (back f e T (clk f e s+v))) (drvI f a h e T s) := by
  set A := clk f e T - clk f e s
  set b : ℝ → ℝ := fun r => back f e T (clk f e s+r)
  have hbc : Continuous b := (back_cont S m).comp (continuous_const.add continuous_id)
  have hbm : Monotone b := fun u v huv => back_mono S m (by linarith)
  have hbT : ∀ r, b r ≤ T := fun r => back_le S m _
  refine ⟨fun u v hu huv hv => ?_,fun v hv hvA y hy => PI_self S m (hbT v) hy,
    fun u v w hu huv hvw hw y hy => PI_comp S m (hbm huv) (hbm hvw) (hbT w) hy,fun w hw hwA y hy => ?_,?_,?_⟩
  · have h1 := stepD S m (hbm huv) (hbT v)
    rw [(back_add S m hs ⟨hu,huv.trans hv⟩).2,(back_add S m hs ⟨hu.trans huv,hv⟩).2] at h1
    convert h1 using 1; ring
  · exact continuousOn_of_seq fun r hr u hu hlim => PI_tendsto S m (hbm hr.2) (hbT w) hy (fun n => hbm (hu n).2)
      ((hbc.tendsto r).comp hlim)
  · refine (continuous_const.sub (((img_U_cont S m).comp (continuous_const.add continuous_id)).sub
      continuous_const)).continuousOn
  · intro v hv hvA ε hε
    obtain ⟨δ,hδ,hloc⟩ := loc_I S m (hbT v) (a := a) (h := h) (g := g) (h' := h') hε
    obtain ⟨δ',hδ',hc⟩ := Metric.continuousAt_iff.1 hbc.continuousAt δ hδ
    refine ⟨δ',hδ',fun u hu huv hd x hx hlt => ?_⟩
    rw [cis_drvI]
    refine hloc (b u) (hbm huv) ?_ x hx hlt
    have h1 := hc (x := u) (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.2 huv)]; exact hd)
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (hbm huv))] at h1
    exact h1

theorem radial_I {s : ℝ} (hs : s ≤ T) {r : ℝ≥0} (hr : (r : ℝ) ≤ clk f e T - clk f e s) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ((imgRay f a h e T).inward (clk f e s)).inv r y = PI f g a h h' e s (back f e T (clk f e s+r)) y := by
  have h1 := (fam_I S m (a := a) (h := h) (g := g) (h' := h') hs).radialInv_eq hr hy
  simp only [add_zero,back_clk S m hs] at h1
  exact h1

theorem tip_I {s : ℝ} (hs : s ≤ T) {r : ℝ≥0} (hr : (r : ℝ) ≤ clk f e T - clk f e s) :
    ((imgRay f a h e T).inward (clk f e s)).tip r = tipI f g a h h' e s (back f e T (clk f e s+r)) := by
  show ((imgRay f a h e T).inward (clk f e s)).inv r (cis (((imgRay f a h e T).inward (clk f e s)).W r)) = _
  rw [radial_I S m hs hr (norm_cis' _).le]
  have h1 := cis_drvI f a h e T s r
  rw [show cis (((imgRay f a h e T).inward (clk f e s)).W r) = _ from h1]
  rfl

theorem gen_I {s : ℝ} (hs : s ≤ T) {r : ℝ≥0} (hr : (r : ℝ) ≤ clk f e T - clk f e s) :
    diskGenerated ((imgRay f a h e T).inward (clk f e s)).W r := by
  have hW := (fam_I S m (a := a) (h := h) (g := g) (h' := h') hs).ang_cont hr
  rw [ang_drvI] at hW
  obtain ⟨hb,-⟩ := back_add S m hs ⟨r.coe_nonneg,hr⟩
  set t := back f e T (clk f e s+r)
  have tr := trI S m (a := a) (h := h) (g := g) (h' := h') hb.1 hb.2
  have hrad : ∀ y ∈ closure D, radialInv ((imgRay f a h e T).inward (clk f e s)).W r y = PI f g a h h' e s t y :=
    fun y hy => radial_I S m hs hr (by rw [closure_D] at hy; simpa using hy)
  refine ⟨?_,radialInv_differentiableOn hW,bijOn_radialInv hW,invOn_radial hW,deriv_radialMap_zero hW,?_⟩
  · refine ContinuousOn.congr ?_ hrad
    rw [closure_D]; exact tr.cont
  · rw [← (bijOn_radialInv hW).image_eq,image_congr fun y hy => hrad y (subset_closure hy),comp_I S m hb.1 hb.2]
    congr 2
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨p,hp,hpq⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := r) r.coe_nonneg
        ((back_cont S m).comp (continuous_const.add continuous_id)).continuousOn
        (show q ∈ Icc (back f e T (clk f e s+0)) (back f e T (clk f e s+r)) by
          rw [add_zero,back_clk S m hs]; exact hq)
      have hpq' : back f e T (clk f e s+p) = q := hpq
      refine ⟨⟨p,hp.1⟩,⟨bot_le,hp.2⟩,?_⟩
      have h1 := tip_I S m (a := a) (h := h) (g := g) (h' := h') hs (r := ⟨p,hp.1⟩) (hp.2.trans hr)
      rw [← hpq']; exact h1
    · rintro ⟨p,hp,rfl⟩
      have hpr : (p : ℝ) ≤ r := hp.2
      have h1 := tip_I S m (a := a) (h := h) (g := g) (h' := h') hs (r := p) (hpr.trans hr)
      refine ⟨back f e T (clk f e s+p),⟨(back_add S m hs ⟨p.coe_nonneg,hpr.trans hr⟩).1.1,
        back_mono S m (by linarith)⟩,h1.symm⟩

/-- **The image of a geometric ray is a geometric ray.** -/
theorem geo_img : (imgRay f a h e T).geometricTo (clk f e T) := by
  have hf : ∀ s ≤ T, ContinuousAt f (e.η s) := fun s hs => by
    have h1 := S.cl.KU (m.sC hs) (mem_insert_of_mem _ ⟨s,self_mem_Iic,rfl⟩)
    exact (S.c.fd.continuousOn _ h1).continuousAt (S.c.oU.mem_nhds h1)
  refine ⟨?_,(img_U_cont S m).continuousOn,?_,fun r hr => ?_⟩
  · have hf0 : ContinuousAt f 0 := (S.c.fd.continuousOn 0 S.c.zU).continuousAt (S.c.oU.mem_nhds S.c.zU)
    have h1 := hf0.tendsto.comp (m.geo.1.comp (back_bot S m))
    rwa [S.c.f0] at h1
  · have h1 : ContinuousOn (fun s => f (e.η s)) (Iic T) := fun s hs =>
      (hf s hs).comp_continuousWithinAt (m.geo.2.2.1 s hs)
    exact (h1.comp_continuous (back_cont S m) (back_le S m)).continuousOn
  · obtain ⟨s,hs,rfl⟩ := exists_clk S m hr
    have hHs := hullI S m hs
    refine ⟨?_,⟨?_,?_⟩,?_,fun t ht => ?_⟩
    · show ell f a h _ _ - ell f a h _ _ ∈ _
      rw [back_clk S m hs]
      have hX := (m.geo.2.2.2 s hs).1
      have hmono := (ell_strictMono S.c S.cl (m.hull hs) (m.sC hs) (a := a)).monotone
      have h1 := hmono (show -e.V s ≤ -e.U s by unfold PlaneRay.V; linarith [hX.1])
      have h2 := hmono (show -e.U s ≤ -e.V s + 2*π by
        have := hX.2; unfold fullTurn at this; unfold PlaneRay.V; linarith)
      rw [ell_add S.c S.cl (m.hull hs) (m.sC hs)] at h2
      unfold fullTurn
      constructor <;> linarith
    · rw [img_trace S m hs,img_inv S m hs]; exact hHs.spec
    · rw [img_inv S m hs,img_eta S m hs]
      show mapOf _ (pt (cis (-fracTurn _))) = _
      rw [cis_neg_frac,img_U S m hs,neg_neg,hHs.mapOf_eq (norm_cis' _).le (by
        intro h0; have := norm_cis' (ell f a h (e.trace s) (-e.U s)); rw [h0] at this; simp at this),cis_eq_E,
        ← Bar_circle S.c S.cl (m.hull hs) (m.sC hs),
        F_Bar S.c S.cl (m.hull hs) (m.sC hs) (dom_circle S.cl (m.hull hs) (m.sC hs) (by simp [norm_E])),
        ← cis_eq_E,F_driver m.geo hs]
    · have h1 : ContinuousOn (fun t : ℝ≥0 => tipI f g a h h' e s (back f e T (clk f e s+t)))
          {t : ℝ≥0 | clk f e s+t ≤ clk f e T} := by
        refine (tipI_cont S m hs).comp ((back_cont S m).comp (continuous_const.add NNReal.continuous_coe)).continuousOn
          fun t ht => ?_
        have ht' : clk f e s+t ≤ clk f e T := ht
        exact (back_add S m hs ⟨t.coe_nonneg,by linarith⟩).1
      refine h1.congr fun t ht => ?_
      have ht' : clk f e s+t ≤ clk f e T := ht
      exact tip_I S m hs (by linarith)
    · have ht' : (t : ℝ) ≤ clk f e T - clk f e s := by linarith
      obtain ⟨hb,hb'⟩ := back_add S m hs ⟨t.coe_nonneg,ht'⟩
      set q := back f e T (clk f e s+t)
      have tr := trI S m (a := a) (h := h) (g := g) (h' := h') hb.1 hb.2
      have hn : ‖E ((ell f a h (e.trace q) (-e.U q) : ℝ) : ℂ)‖ = 1 := by simp [norm_E]
      refine ⟨gen_I S m hs ht',?_,fun z hz => ?_⟩
      · have he := img_eta S m (a := a) (h := h) hb.2
        rw [hb'] at he
        rw [tip_I S m (g := g) (h' := h') hs ht',img_inv S m hs,he]
        have h5 : mapOf (f '' e.trace s) (pt (tipI f g a h h' e s q)) = pt (F (f '' e.trace s) (tipI f g a h h' e s q)) :=
          hHs.mapOf_eq (tr.le hn.le) (tr.ne _ hn.le (E_ne _))
        refine h5.trans ?_
        exact congrArg pt (F_tipI S m hb.1 hb.2)
      · have hz1 : ‖z‖ ≤ 1 := by rw [closure_D] at hz; simpa using hz
        have he := img_inv S m (a := a) (h := h) hb.2
        rw [hb'] at he
        rw [radial_I S m (g := g) (h' := h') hs ht' hz1,img_inv S m hs,he]
        show mapOf _ (pt z) = mapOf _ (pt (PI f g a h h' e s q z))
        rcases eq_or_ne z 0 with rfl | h0
        · rw [tr.zero,hHs.spec.2.1,(hullI S m hb.2).spec.2.1]
        · rw [hHs.mapOf_eq (tr.le hz1) (tr.ne z hz1 h0),(hullI S m hb.2).mapOf_eq hz1 h0,tr.rel z hz1 h0]

end IGBlueprint.Lib.N24_3Fin
