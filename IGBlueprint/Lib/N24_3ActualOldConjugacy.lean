import IGBlueprint.Lib.N24_3OldTrackConjugacy
import IGBlueprint.Lib.N24_3LabelCoherence

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The conjugacy used for the interior solutions is precisely the
nested inverse identity in the frozen geometric ray definition. -/
theorem actual_radial_inverse_conjugacy {e e' : PlaneRay} {s t s' t' : ℝ}
    (hst : s< t) (hst' : s'< t') (he : e.geometricTo t) (he' : e'.geometricTo t')
    (σ : ℝ ≃o ℝ) (hσ₀ : σ 0=0) (hσT : σ (t-s)=t'-s')
    {A : ℝ→ℂ→ℂ} (hA : ∀ u∈Icc 0 (t-s),MapsTo (A u) D D)
    {F : Sph→ Sph}
    (hchart : ∀ u∈Icc 0 (t-s),∀ w∈D,
      e'.inv (s'+σ u) (pt (A u w))=F (e.inv (s+u) (pt w))) :
    ∀ u∈Icc 0 (t-s),∀ w∈D,
      radialInv (e'.inward s').W (σ u).toNNReal (A u w)=
        A 0 (radialInv (e.inward s).W u.toNNReal w) := by
  intro u hu w hw
  have h0 : 0∈Icc (0:ℝ) (t-s) := ⟨le_rfl,sub_nonneg.2 hst.le⟩
  have hu' : σ u∈Icc 0 (t'-s') := by
    constructor
    · rw [←hσ₀];exact σ.monotone hu.1
    · rw [←hσT];exact σ.monotone hu.2
  have hstp := (he.2.2.2 s hst.le).2.2.2 u.toNNReal (by rw [Real.coe_toNNReal _ hu.1];linarith [hu.2])
  have hstp' := (he'.2.2.2 s' hst'.le).2.2.2 (σ u).toNNReal
    (by rw [Real.coe_toNNReal _ hu'.1];linarith [hu'.2])
  have hr := N20_2.radialInv_mem hstp.1 hw
  have hrD := N20_2.mem_D_of_mem hr
  have hr' := N20_2.radialInv_mem hstp'.1 (hA u hu hw)
  have hrD' := N20_2.mem_D_of_mem hr'
  have hrec : reciprocalDisk (e'.trace s') s' (e'.inv s') := ((he'.2.2.2 s' hst'.le).2.1).1
  have hInj := hrec.1.1.2.2.1.injOn
  apply OnePoint.coe_injective
  apply hInj (mem_image_of_mem pt hrD') (mem_image_of_mem pt (hA 0 h0 hrD))
  have h₁ := hstp.2.2 w (subset_closure hw)
  have h₂ := hstp'.2.2 (A u w) (subset_closure (hA u hu hw))
  have hbase := hchart 0 h0 (radialInv (e.inward s).W u.toNNReal w) hrD
  rw [hσ₀,add_zero,add_zero] at hbase
  rw [Real.coe_toNNReal _ hu.1] at h₁
  rw [Real.coe_toNNReal _ hu'.1] at h₂
  change e.inv (s+u) (pt w)=e.inv s (pt (radialInv (e.inward s).W u.toNNReal w)) at h₁
  change e'.inv (s'+σ u) (pt (A u w))=
    e'.inv s' (pt (radialInv (e'.inward s').W (σ u).toNNReal (A u w))) at h₂
  rw [←h₂,hchart u hu w hw,h₁,←hbase]

/-- A continuous family of absolute increasing circle lifts maps
each genuinely surviving old point to a surviving old point in the
physical image ray. This is the exact cut-angle transport formula. -/
theorem actual_oldPoint_chart {e e' : PlaneRay} {s t s' t' x y : ℝ}
    (hst : s< t) (hst' : s'< t') (he : e.geometricTo t) (he' : e'.geometricTo t')
    (σ : ℝ ≃o ℝ) (hσ₀ : σ 0=0) (hσT : σ (t-s)=t'-s')
    {A : ℝ→ℂ→ℂ} (hA : ∀ u∈Icc 0 (t-s),MapsTo (A u) D D)
    {F : Sph→ Sph}
    (hchart : ∀ u∈Icc 0 (t-s),∀ w∈D,
      e'.inv (s'+σ u) (pt (A u w))=F (e.inv (s+u) (pt w)))
    (hAc : ContinuousOn (fun z : ℝ× ℂ=>A z.1 z.2) (Icc 0 (t-s)×ˢclosure D))
    (ell : ℝ→ℝ→ℝ) (hell : ContinuousOn (fun z : ℝ×ℝ=>ell z.1 z.2) (Icc 0 (t-s)×ˢuniv))
    (hm : ∀ u∈Icc 0 (t-s),StrictMono (ell u))
    (hturn : ∀ u∈Icc 0 (t-s),∀ a,ell u (a+fullTurn)=ell u a+fullTurn)
    (hphase : ∀ u∈Icc 0 (t-s),∀ a,A u (cis a)=cis (ell u a))
    (hdriver : ∀ u∈Icc 0 (t-s),e'.U (s'+σ u)= -ell u (-e.U (s+u)))
    (hold : e.oldPoint s t x y) :
    e'.oldPoint s' t'
      (ell 0 (x-e.U s)-ell 0 (-e.U s))
      (ell (t-s) (y-e.U t)-ell (t-s) (-e.U t)) := by
  obtain ⟨g,hgx,hgy,hg⟩ := hold
  let g' := fun v=>ell (σ.symm (v-s')) (g (s+σ.symm (v-s')))
  have hinv0 : σ.symm 0=0 := by rw [OrderIso.symm_apply_eq,hσ₀]
  have hinvT : σ.symm (t'-s')=t-s := by rw [←hσT,σ.symm_apply_apply]
  have hmaps (v : ℝ) (hv : v∈Icc s' t') : σ.symm (v-s')∈Icc (0:ℝ) (t-s) := by
    constructor
    · rw [←hinv0];exact σ.symm.monotone (sub_nonneg.2 hv.1)
    · rw [←hinvT];exact σ.symm.monotone (sub_le_sub_right hv.2 _)
  have hgm : MapsTo (fun v=>s+σ.symm (v-s')) (Icc s' t') (Icc s t) := by
    intro v hv
    have h := hmaps v hv
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have htime : Continuous (fun v : ℝ=>σ.symm (v-s')) :=
    σ.symm.continuous.comp (continuous_id.sub continuous_const)
  have hg' : ContinuousOn g' (Icc s' t') := hell.comp
    (htime.continuousOn.prodMk (hgc.comp (continuous_const.add htime).continuousOn hgm))
    (fun v hv=>⟨hmaps v hv,mem_univ _⟩)
  have hgap' (v : ℝ) (hv : v∈Icc s' t') : g' v+e'.U v∈Ioo 0 fullTurn := by
    let u := σ.symm (v-s')
    have hu := hmaps v hv
    have huv : s'+σ u=v := by dsimp [u];rw [σ.apply_symm_apply];ring
    have h := (hg _ (hgm hv)).1
    have h₁ := hm u hu (show -e.U (s+u)< g (s+u) by linarith [h.1])
    have h₂ := hm u hu (show g (s+u)< -e.U (s+u)+fullTurn by linarith [h.2])
    rw [hturn u hu] at h₂
    have hd := hdriver u hu
    rw [huv] at hd
    change ell u (g (s+u))+e'.U v∈Ioo 0 fullTurn
    rw [hd]
    exact ⟨by linarith,by linarith⟩
  have hU : ContinuousOn e.U (Icc s t) := he.2.1.mono fun u hu=>hu.2
  have hU' : ContinuousOn e'.U (Icc s' t') := he'.2.1.mono fun u hu=>hu.2
  have hturncis (a U : ℝ) : cis (a+U-fracTurn U)=cis a := by
    rw [sub_eq_add_neg,N21_2.cis_add,N21_2.cis_add,SW.cis_neg,N21_3.cis_fracTurn']
    exact mul_inv_cancel_right₀ (show cis U≠0 from Complex.exp_ne_zero _) _
  have hangle (u : ℝ) (hu : u∈Icc 0 (t-s)) :
      A u (cis (g (s+u)+e.U s-fracTurn (e.U s)))=
        cis (g' (s'+σ u)+e'.U s'-fracTurn (e'.U s')) := by
    rw [hturncis,hturncis,hphase u hu]
    dsimp [g']
    rw [show s'+σ u-s'=σ u by ring,σ.symm_apply_apply]
  have hgen (v : ℝ≥0) (hv : v≤(t'-s').toNNReal) : diskGenerated (e'.inward s').W v := by
    have heq : ((t'-s').toNNReal:ℝ)=t'-s' := Real.coe_toNNReal _ (sub_nonneg.2 hst'.le)
    have hv' := NNReal.coe_le_coe.2 hv
    rw [heq] at hv'
    exact ((he'.2.2.2 s' hst'.le).2.2.2 v (by linarith)).1
  have h := old_track_chart_transport hst hst' hU hg hU' hg' hgap' σ hσ₀ hσT hA hgen
    (actual_radial_inverse_conjugacy hst hst' he he' σ hσ₀ hσT hA hchart) hAc hangle
  have h0 : (0:ℝ)∈Icc 0 (t-s) := ⟨le_rfl,sub_nonneg.2 hst.le⟩
  have hT : t-s∈Icc 0 (t-s) := ⟨sub_nonneg.2 hst.le,le_rfl⟩
  have hd₀ := hdriver 0 h0
  rw [hσ₀,add_zero,add_zero] at hd₀
  have hdT := hdriver (t-s) hT
  rw [hσT,show s'+(t'-s')=t' by ring,show s+(t-s)=t by ring] at hdT
  have he₀ : g' s'+e'.U s'=ell 0 (x-e.U s)-ell 0 (-e.U s) := by
    dsimp [g']
    rw [sub_self,hinv0,add_zero,hd₀,show g s=x-e.U s by linarith]
    ring
  have heT : g' t'+e'.U t'=ell (t-s) (y-e.U t)-ell (t-s) (-e.U t) := by
    dsimp [g']
    rw [hinvT,show s+(t-s)=t by ring,hdT,show g t=y-e.U t by linarith]
    ring
  rwa [he₀,heT] at h

end IGBlueprint.Lib.N24_3
