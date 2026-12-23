import IGBlueprint.Lib.N24_3FinGeoB
import IGBlueprint.Lib.N20_2Flow
import IGBlueprint.Lib.N22_1FinCongr

/-! # Node 24.3: old boundary points, labels, and the inverse image

The image of the image under the inverse chart is the original ray (`img_img`). Old boundary
points and the marks are transported by the circle lifts, so `coherentTo` and `passiveTo` pass to
the image ray (`coherent_img`, `passive_img`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N24_5Scale (cis_add cis_fracTurn)
open IGBlueprint.Lib.N22_1Fin (SamePast)

theorem Fam.congr_drv {A : ℝ} {P : ℝ → ℝ → ℂ → ℂ} {W W₂ : ℝ → ℝ} (F : Fam A P W) (hc : ContinuousOn W₂ (Icc 0 A))
    (h : ∀ r ∈ Icc 0 A, cis (W r) = cis (W₂ r)) : Fam A P W₂ :=
  ⟨F.step,F.self,F.comp,F.cts,hc,fun v hv hvA ε hε => by
    rw [← h v ⟨hv.le,hvA⟩]; exact F.loc v hv hvA ε hε⟩

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

section Symm
include S
theorem Setup.symm : Setup V U g f (fun z => -a (f z)) C' O' h' C O h := ⟨S.c.symm,S.cl',S.cl⟩

include m
theorem Emb.img : Emb g C' C (imgRay f a h e T) (clk f e T) :=
  ⟨geo_img S m,by rw [img_trace S m le_rfl]; exact m.sub',by
    rw [img_trace S m le_rfl,S.c.image_image (S.cl.KU m.sub)]; exact m.sub⟩

theorem clk_img {s : ℝ} (hs : s ≤ T) : clk g (imgRay f a h e T) (clk f e s) = s := by
  rw [clk,img_trace S m hs,S.c.image_image (S.cl.KU (m.sC hs)),capOf_trace m.geo hs]

/-- **The image of the image is the ray, up to time `T`.** -/
theorem img_img : SamePast (imgRay g (fun z => -a (f z)) h' (imgRay f a h e T) (clk f e T)) e T := by
  have m' := m.img S (a := a) (h := h)
  have key : ∀ s ≤ T, back g (imgRay f a h e T) (clk f e T) s = clk f e s := fun s hs => by
    have h1 := back_clk S.symm m' (clk_le S m hs)
    rwa [clk_img S m hs] at h1
  have hU : ∀ s ≤ T, (imgRay g (fun z => -a (f z)) h' (imgRay f a h e T) (clk f e T)).U s = e.U s := fun s hs => by
    show -ell g _ h' _ _ = _
    rw [key s hs,img_trace S m hs,img_U S m hs,neg_neg,ell_symm S.c S.cl (m.hull hs) (m.sC hs) S.cl' (m.sC' hs),neg_neg]
  refine ⟨hU,fun s hs => ?_,fun s hs => ?_⟩
  · have h1 := img_V (f := g) (a := fun z => -a (f z)) (h := h') (e := imgRay f a h e T) (T := clk f e T) s
    rw [key s hs,img_trace S m hs,img_V (f := f) (a := a) (h := h) (e := e) (T := T),neg_neg,back_clk S m hs,
      ell_symm S.c S.cl (m.hull hs) (m.sC hs) S.cl' (m.sC' hs),neg_neg] at h1
    have h2 := hU s hs
    unfold PlaneRay.V at h1
    linarith
  · show g ((imgRay f a h e T).η _) = _
    rw [key s hs,img_eta S m hs,S.c.gf (S.cl.KU (m.sC hs) (mem_insert_of_mem _ ⟨s,self_mem_Iic,rfl⟩))]

end Symm

/-- Transport of relative boundary angles. -/
def phiI (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (s x : ℝ) : ℝ :=
  ell f a h (e.trace s) (x - e.U s) - ell f a h (e.trace s) (-e.U s)

include S m

theorem phi_strict {s : ℝ} (hs : s ≤ T) : StrictMono (phiI f a h e s) := fun x y hxy =>
  sub_lt_sub_right (ell_strictMono S.c S.cl (m.hull hs) (m.sC hs) (by linarith)) _

theorem phi_cont {s : ℝ} (hs : s ≤ T) : Continuous (phiI f a h e s) :=
  ((ell_cont S.c S.cl (m.hull hs) (m.sC hs)).comp (continuous_id.sub continuous_const)).sub continuous_const

theorem phi_cut {s : ℝ} (hs : s ≤ T) : phiI f a h e s (e.cut s) = (imgRay f a h e T).cut (clk f e s) := by
  show ell f a h _ _ - _ = fullTurn - (ell f a h _ _ - ell f a h _ _)
  rw [back_clk S m hs,show e.cut s - e.U s = -e.V s + 2*π by unfold PlaneRay.cut PlaneRay.V fullTurn; ring,
    ell_add S.c S.cl (m.hull hs) (m.sC hs)]
  unfold fullTurn; ring

theorem ell_ell {s : ℝ} (hs : s ≤ T) (x : ℝ) :
    ell f a h (e.trace s) (ell g (fun z => -a (f z)) h' (f '' e.trace s) x) = x := by
  obtain ⟨y,rfl⟩ := ell_surj S (m.hull hs) (m.sC hs) x
  rw [ell_symm S.c S.cl (m.hull hs) (m.sC hs) S.cl' (m.sC' hs)]

theorem phi_phi {s : ℝ} (hs : s ≤ T) (x : ℝ) :
    phiI f a h e s (phiI g (fun z => -a (f z)) h' (imgRay f a h e T) (clk f e s) x) = x := by
  unfold phiI
  rw [img_trace S m hs,img_U S m hs,neg_neg,ell_symm S.c S.cl (m.hull hs) (m.sC hs) S.cl' (m.sC' hs),
    show ∀ y : ℝ, y - -e.U s - e.U s = y by intro y; ring,ell_ell S m hs]
  ring

omit S in
/-- Boundary points of the ray are carried back by its transitions. -/
theorem psi_flow {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) {γ : ℝ → ℝ}
    (hγ : ∀ u ∈ Icc s t, γ u + e.U u ∈ Ioo 0 fullTurn ∧
      HasDerivWithinAt γ (Real.cot ((γ u + e.U u)/2)) (Icc s t) u) : psi e s t (E (γ t)) = E (γ s) := by
  set c := e.U s + e.w s
  have hcis : cis c = 1 := by
    show cis (e.U s + -fracTurn (e.U s)) = 1
    rw [cis_add,cis_neg_frac,cis_mul_neg]
  have hT : (((t-s).toNNReal : ℝ≥0) : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have hWr : ∀ r : ℝ, 0 ≤ r → (e.inward s).W r.toNNReal = -e.U (s+r) + c := fun r hr => by
    show e.w s - (e.U (s+(r.toNNReal : ℝ)) - e.U s) = _
    rw [Real.coe_toNNReal _ hr]; simp only [c]; ring
  have hmap : MapsTo (fun r : ℝ => s+r) (Icc 0 (t-s)) (Icc s t) := fun r hr => ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h1 := N20_2.radialInv_cis_of_flow (W := (e.inward s).W) (T := (t-s).toNNReal) (inward_cont m.geo hst ht)
    (step_e m.geo hst ht).1.1 (Θ := fun r => γ (s+r) + c) (fun r hr => by
      rw [hT] at hr ⊢
      have h2 := (hγ (s+r) (hmap hr)).2
      have h3 := (h2.comp r (((hasDerivAt_id r).const_add s).hasDerivWithinAt) hmap).add_const c
      refine h3.congr_deriv ?_
      rw [mul_one,hWr r hr.1,← N20_2.cot_neg]; congr 1; ring) (fun r hr => by
      rw [hT] at hr
      rw [hWr r hr.1]
      have h2 := (hγ (s+r) (hmap hr)).1
      unfold fullTurn at h2
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1]) (by linarith [h2.2])).ne')
  simp only [hT,add_sub_cancel,add_zero,cis_add,hcis,mul_one] at h1
  rw [← cis_eq_E,← cis_eq_E]
  exact h1

/-- **Old boundary points of the ray pass to the image ray.** -/
theorem old_img {s t : ℝ} (hst : s < t) (ht : t ≤ T) {x y : ℝ} (ho : e.oldPoint s t x y) :
    (imgRay f a h e T).oldPoint (clk f e s) (clk f e t) (phiI f a h e s x) (phiI f a h e t y) := by
  obtain ⟨γ,rfl,rfl,hγ⟩ := ho
  have hs := hst.le.trans ht
  set e' := imgRay f a h e T
  set A := clk f e T - clk f e s
  set w := clk f e t - clk f e s
  have hw0 : 0 ≤ w := sub_nonneg.2 ((clk_strict S m).monotoneOn hs ht hst.le)
  have hwA : w ≤ A := sub_le_sub_right (clk_le S m ht) _
  set b : ℝ → ℝ := fun r => back f e T (clk f e s+r)
  have hbw : b w = t := by show back f e T (clk f e s + (clk f e t - clk f e s)) = t; rw [add_sub_cancel,back_clk S m ht]
  have hb : ∀ u ∈ Icc 0 w, b u ∈ Icc s t := fun u hu => by
    refine ⟨(back_add S m hs ⟨hu.1,hu.2.trans hwA⟩).1.1,?_⟩
    rw [← hbw]; exact back_mono S m (by linarith [hu.2])
  have hbc : Continuous b := (back_cont S m).comp (continuous_const.add continuous_id)
  have fam := (fam_I S m (a := a) (h := h) (g := g) (h' := h') hs).congr_drv (W₂ := fun r => -e'.U (clk f e s+r))
    (((img_U_cont S m).comp (continuous_const.add continuous_id)).neg).continuousOn (fun r _ => by
      rw [cis_drvI,cis_eq_E]
      show _ = E ((-(-ell f a h _ _) : ℝ) : ℂ)
      rw [neg_neg])
  have hγc : ContinuousOn γ (Icc s t) := fun u hu => (hγ u hu).2.continuousWithinAt
  let G : ℝ → ℝ := fun u => ell f a h (e.trace (b u)) (γ (b u))
  have hG : ContinuousOn G (Icc 0 w) := by
    -- extend the boundary path before `s` by a constant
    have h1 : ContinuousOn (fun r => ell f a h (e.trace r) (γ (projIcc s t hst.le r))) (Iic T) :=
      ell_path_cont S m ((hγc.domRestrict.comp continuous_projIcc).continuousOn)
    refine (h1.comp hbc.continuousOn fun u _ => back_le S m _).congr fun u hu => ?_
    show ell f a h _ _ = ell f a h _ _
    rw [projIcc_of_mem _ (hb u hu)]
  have hE : ∀ u ∈ Icc 0 w, E (G u) = PI f g a h h' e (b u) (b w) (E (G w)) := fun u hu => by
    have hbu := hb u hu
    show E ((ell f a h _ _ : ℝ) : ℂ) = PI f g a h h' e (b u) (b w) (E ((ell f a h (e.trace (b w)) (γ (b w)) : ℝ) : ℂ))
    rw [hbw,← Bar_circle S.c S.cl (m.hull (hbu.2.trans ht)) (m.sC (hbu.2.trans ht)),
      ← psi_flow m hbu.2 ht (γ := γ) fun v hv => ⟨(hγ v ⟨hbu.1.trans hv.1,hv.2⟩).1,
        (hγ v ⟨hbu.1.trans hv.1,hv.2⟩).2.mono (Icc_subset_Icc_left hbu.1)⟩]
    exact (stepI_circle S.c S.cl S.cl' (m.hull (hbu.2.trans ht)) (m.hull ht) (trace_mono e hbu.2) (m.sC ht) (m.sC' ht)
      (trans_e m.geo hbu.2 ht) _).symm
  have hrange : ∀ u ∈ Icc 0 w, G u - -e'.U (clk f e s+u) ∈ Ioo 0 (2*π) := fun u hu => by
    have hbu := hb u hu
    have hbT := hbu.2.trans ht
    have h1 := (hγ _ hbu).1
    unfold fullTurn at h1
    show ell f a h (e.trace (b u)) (γ (b u)) - -(-ell f a h (e.trace (b u)) (-e.U (b u))) ∈ _
    have hmono := ell_strictMono S.c S.cl (m.hull hbT) (m.sC hbT) (a := a)
    have h2 := hmono (show -e.U (b u) < γ (b u) by linarith [h1.1])
    have h3 := hmono (show γ (b u) < -e.U (b u) + 2*π by linarith [h1.2])
    rw [ell_add S.c S.cl (m.hull hbT) (m.sC hbT)] at h3
    constructor <;> linarith
  have hode := fam.real_ode hw0 hwA hG hE hrange
  have hmap : MapsTo (fun r => r - clk f e s) (Icc (clk f e s) (clk f e t)) (Icc 0 w) := fun r hr =>
    ⟨sub_nonneg.2 hr.1,sub_le_sub_right hr.2 _⟩
  refine ⟨fun r => G (r - clk f e s),?_,?_,fun r hr => ⟨?_,?_⟩⟩
  · show ell f a h (e.trace (back f e T (clk f e s + (clk f e s - clk f e s)))) (γ (back f e T _)) + _ = _
    rw [sub_self,add_zero,back_clk S m hs,img_U S m hs]
    unfold phiI; rw [add_sub_cancel_right]; ring
  · show ell f a h (e.trace (b w)) (γ (b w)) + _ = _
    rw [hbw,img_U S m ht]
    unfold phiI; rw [add_sub_cancel_right]; ring
  · have h1 := hrange _ (hmap hr)
    rw [add_sub_cancel,sub_neg_eq_add] at h1; exact h1
  · have h1 := (hode _ (hmap hr)).comp r (((hasDerivAt_id r).sub_const (clk f e s)).hasDerivWithinAt) hmap
    refine h1.congr_deriv ?_
    rw [mul_one,add_sub_cancel,sub_neg_eq_add]

/-- Old boundary points of the image ray come from those of the ray. -/
theorem old_back {s t : ℝ} (hst : s < t) (ht : t ≤ T) {x y : ℝ}
    (ho : (imgRay f a h e T).oldPoint (clk f e s) (clk f e t) x y) :
    ∃ x₁ y₁, e.oldPoint s t x₁ y₁ ∧ phiI f a h e s x₁ = x ∧ phiI f a h e t y₁ = y := by
  have hs := hst.le.trans ht
  have h1 := old_img S.symm (m.img S (a := a) (h := h)) (clk_strict S m hs ht hst) (clk_le S m ht) ho
  rw [clk_img S m hs,clk_img S m ht] at h1
  exact ⟨_,_,(img_img S m).oldPoint ht h1 hst.le,phi_phi S m hs x,phi_phi S m ht y⟩

theorem coherent_img (hc : e.coherentTo T) : (imgRay f a h e T).coherentTo (clk f e T) := by
  intro s' t' hst' ht' x y ho
  obtain ⟨s,hs,rfl⟩ := exists_clk S m (hst'.le.trans ht')
  obtain ⟨t,ht,rfl⟩ := exists_clk S m ht'
  have hst : s < t := by
    by_contra! h1
    exact absurd ((clk_strict S m).monotoneOn ht hs h1) (not_le.2 hst')
  obtain ⟨x₁,y₁,h1,rfl,rfl⟩ := old_back S m hst ht ho
  obtain ⟨h2,h3⟩ := hc s t hst ht x₁ y₁ h1
  rw [← phi_cut S m hs,← phi_cut S m ht,(phi_strict S m hs).lt_iff_lt,(phi_strict S m ht).lt_iff_lt,
    (phi_strict S m hs).lt_iff_lt,(phi_strict S m ht).lt_iff_lt]
  exact ⟨h2,h3⟩

theorem passive_img (hc : e.passiveTo T) : (imgRay f a h e T).passiveTo (clk f e T) := by
  refine ⟨coherent_img S m hc.1,fun s' t' hst' ht' => ?_⟩
  intro S' hne
  obtain ⟨s,hs,rfl⟩ := exists_clk S m (hst'.le.trans ht')
  obtain ⟨t,ht,rfl⟩ := exists_clk S m ht'
  have hst : s < t := by
    by_contra! h1
    exact absurd ((clk_strict S m).monotoneOn ht hs h1) (not_le.2 hst')
  have hS : S' = phiI f a h e t '' {y | ∃ x, e.oldPoint s t x y} := by
    ext y
    constructor
    · rintro ⟨x,ho⟩
      obtain ⟨x₁,y₁,h1,-,h2⟩ := old_back S m hst ht ho
      exact ⟨y₁,⟨x₁,h1⟩,h2⟩
    · rintro ⟨y,⟨x,ho⟩,rfl⟩
      exact ⟨_,old_img S m hst ht ho⟩
  rw [hS] at hne ⊢
  obtain ⟨h1,h2⟩ := hc.2 s t hst ht hne.of_image
  refine ⟨?_,fun y ho => ?_⟩
  · rw [← phi_cut S m ht]
    exact image_closure_subset_closure_image (phi_cont S m ht) ⟨_,h1,rfl⟩
  · obtain ⟨x₁,y₁,h3,h4,rfl⟩ := old_back S m hst ht ho
    rw [← phi_cut S m hs] at h4
    rw [(phi_strict S m hs).injective h4] at h3
    rw [← phi_cut S m ht,h2 _ h3]

end IGBlueprint.Lib.N24_3Fin
