import IGBlueprint.Lib.N59_2DeckLift
import IGBlueprint.Lib.N59_2HydroFreeAccess
import IGBlueprint.Lib.N59_2FreeRayOrder
import IGBlueprint.Lib.N59_2SlitFree

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- A finite real access of an extended hydro chart gives the ordinary
upper-half-plane limit of its local coordinate. -/
theorem hydroCoord_tendsto_real {E : Set ℂ} {f : SphereMap} {cap : NNReal}
    (hf : Hydro.IsHydro E cap f) (hEH : E⊆H) {x p : ℝ}
    (he : f (realPt x)=realPt p) :
    Tendsto (localCoord f) (𝓝[H] (x:ℂ)) (𝓝[H] (p:ℂ)) := by
  have hmem : ∀ᶠ z in 𝓝[H] (x:ℂ),z∈H := self_mem_nhdsWithin
  have hpt : Tendsto pt (𝓝[H] (x:ℂ)) (𝓝[closure half] (realPt x)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨N1_1.continuous_pt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hmem.mono (fun z hz => subset_closure ⟨z,hz,rfl⟩)⟩
  have hc := (hf.1.2 _ (N4_5B.realPt_mem_frontier x).1).tendsto.comp hpt
  rw [he] at hc
  have hcval := (N4_5.continuousAt_value (p:=realPt p) (by simp [realPt,pt,pole])).tendsto.comp hc
  have hm := (Hydro.isConformalBijection_localCoord hf.1.1).2.mapsTo
  exact tendsto_nhdsWithin_iff.2 ⟨hcval,hmem.mono (fun z hz => hEH (hm hz))⟩

/-- Real normalization on the untouched ray between the starting point
and the deck pole fixes the same branch at the fresh driver. -/
theorem deck_anchor {A : Curve} {u : ℂ} (hu : u∈H) (ha : A.liftedStem u)
    (hopen : A.openTrace⊆half) (hx : A.freshChart A.driver)
    {n : ℤ} (hn : n≠0) {a b c d : ℝ} (hdet : 0<a*d-b*c)
    (he : EqOn ((A.map (coverShift n)).hydroChart ∘ mobiusSphere a b c d)
      (coverShift n ∘ A.hydroChart) (closure half)) :
    ∃ w : ℝ, c*w+d≠0 ∧ 0<(c*A.driver+d)/(c*w+d) ∧
      Tendsto (fun z => (A.map (coverShift n)).hydroArg (realMobius a b c d z) -
        2*(((c:ℂ)*z+d)/((c*w+d:ℝ):ℂ)).arg) (𝓝[H] (w:ℂ)) (𝓝 0) ∧
      Tendsto (fun z => deckShiftArg n (localCoord A.hydroChart z)+A.hydroArg z)
        (𝓝[H] (w:ℂ)) (𝓝 0) := by
  let B := A.map (coverShift n)
  let M := mobiusSphere a b c d
  let T := coverShift n
  let t := fullTurn*(n:ℝ)
  have ht : t≠0 := mul_ne_zero (by unfold fullTurn; positivity) (by exact_mod_cast hn)
  let q := t⁻¹
  let p := q/2
  have hq : q≠0 := inv_ne_zero ht
  have hp : p≠0 := div_ne_zero hq (by norm_num)
  obtain ⟨hb,ho⟩ := coverShift_liftedStem hu ha hopen n
  have hstart : ∃ x : ℝ,A.start=realPt x := ⟨0,ha.2.1⟩
  have htr := ha.2.2.1.1
  obtain ⟨hc,h0,him⟩ := finite_halfCut_properties hstart htr
  have hK : IsHPHull (fillH (A.halfCut.track 1)) := Hydro.isHPHull_fillH_track hc.continuousOn h0.le
  have hg := finite_halfCut_mapOut hstart htr
  have hf := finite_halfCut_hydro hstart htr
  have hE := finite_halfCut_exterior hstart htr
  have hf' : Hydro.IsHydro (H\fillH (A.halfCut.track 1)) (A.halfCut.cap 1) A.hydroChart := by
    rw [←hE]
    exact hf
  have hfree (r : ℝ) (hr : r≠0) : ∃ ρ>0,Disjoint (ball (r:ℂ) ρ) (fillH (A.halfCut.track 1)) :=
    simple_slit_free_nonzero ha.1 ha.2.1 hopen ha.2.2.1.2.1 hr
  let g := A.halfCut.g 1
  let wq := (N29_3R.bv g q).re
  let w := (N29_3R.bv g p).re
  obtain ⟨ρq,hρq,hfreeq⟩ := hfree q hq
  obtain ⟨ρp,hρp,hfreep⟩ := hfree p hp
  have hwq : A.hydroChart (realPt wq)=realPt q := hydro_free_access hK hg hf' hρq hfreeq
  have hw : A.hydroChart (realPt w)=realPt p := hydro_free_access hK hg hf' hρp hfreep
  have hTpole : T (realPt q)=pole := coverShift_real_pole n hn
  have hTp : T (realPt p)=realPt q := by
    have hden : 1-fullTurn*(n:ℝ)*p≠0 := by
      change 1-t*p≠0
      dsimp [p,q]
      rw [←mul_div_assoc,mul_inv_cancel₀ ht]
      norm_num
    rw [show T (realPt p)=coverShift n (realPt p) from rfl,coverShift_real_regular n hden]
    congr 1
    change p/(1-t*p)=q
    dsimp [p,q]
    rw [←mul_div_assoc,mul_inv_cancel₀ ht]
    ring
  have hfront : pole∈frontier half := N17_2Far.pole_mem_frontier
  obtain ⟨z,hz,hMz⟩ := (mobiusSphere_bijOn_frontier hdet).surjOn hfront
  change M z=pole at hMz
  have hzC : z∈closure half := by rw [N1_1.isOpen_half.frontier_eq] at hz; exact hz.1
  have hAz := he hzC
  change B.hydroChart (M z)=T (A.hydroChart z) at hAz
  have hBhydro := finite_halfCut_hydro ⟨0,hb.2.1⟩ hb.2.2.1.1
  rw [hMz,hBhydro.2.1,←hTpole] at hAz
  have hAz' : A.hydroChart z=realPt q := (coverShift_injective n hAz).symm
  have hzq := hydro_free_access_unique hK hg hf' hρq hfreeq hzC hAz'
  change z=realPt wq at hzq
  rw [hzq] at hMz
  have hdenq : c*wq+d=0 := by
    by_contra hh
    have hhC : (c:ℂ)*wq+d≠0 := by exact_mod_cast hh
    have h := mobiusSphere_pt hdet hhC
    change M (realPt wq)=_ at h
    rw [hMz] at h
    exact OnePoint.coe_ne_infty _ h.symm
  have hc0 : c≠0 := by
    intro hc
    have hd : d=0 := by simpa [hc] using hdenq
    simp [hc,hd] at hdet
  have hside : (w<wq ∧ A.driver<wq) ∨ (wq<w ∧ wq<A.driver) := by
    rcases lt_or_gt_of_ne hq with hq'|hq'
    · right
      have hp' : q<p := by dsimp [p]; linarith
      have hmono := N29_3R.strictMonoOn_bv hK hg (convex_Iio 0) (fun r hr => hfree r (ne_of_lt hr))
      refine ⟨hmono hq' (by change p<0; dsimp [p]; linarith) hp',?_⟩
      exact hydro_driver_after_free_left hK hg hf' (by rw [hx.2.2.1]; exact ha.2.2.1.2.1)
        (fun r hr => hfree r (ne_of_lt (lt_of_le_of_lt hr hq')))
    · left
      have hp' : p<q := by dsimp [p]; linarith
      have hmono := N29_3R.strictMonoOn_bv hK hg (convex_Ioi 0) (fun r hr => hfree r (ne_of_gt hr))
      refine ⟨hmono (by change 0<p; dsimp [p]; positivity) hq' hp',?_⟩
      exact hydro_driver_before_free_right hK hg hf' (by rw [hx.2.2.1]; exact ha.2.2.1.2.1)
        (fun r hr => hfree r (ne_of_gt (lt_of_lt_of_le hq' hr)))
  have heqden (v : ℝ) : c*v+d=c*(v-wq) := by nlinarith [hdenq]
  have hwden : c*w+d≠0 := by
    rw [heqden]
    exact mul_ne_zero hc0 (sub_ne_zero.2 (hside.elim (fun h => h.1.ne) (fun h => h.1.ne')))
  have hratio : 0<(c*A.driver+d)/(c*w+d) := by
    rw [heqden A.driver,heqden w,mul_div_mul_left _ _ hc0]
    rcases hside with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.2 h.2) (sub_neg.2 h.1)
    · exact div_pos (sub_pos.2 h.2) (sub_pos.2 h.1)
  let y := (a*w+b)/(c*w+d)
  have hMw : M (realPt w)=realPt y := by
    have h := mobiusSphere_pt hdet (by exact_mod_cast hwden : (c:ℂ)*w+d≠0)
    change M (realPt w)=_ at h
    rw [h]
    congr 1
    unfold y realMobius
    push_cast
    rfl
  have hBw : B.hydroChart (realPt y)=realPt q := by
    have h := he (N4_5B.realPt_mem_frontier w).1
    change B.hydroChart (M (realPt w))=T (A.hydroChart (realPt w)) at h
    rwa [hMw,hw,hTp] at h
  have hArgA := slit_hydroArg_free_zero ha.1 ha.2.1 hopen ha.2.2.1.2.1 hp hw
  have hArgB := slit_hydroArg_free_zero hb.1 hb.2.1 ho hb.2.2.1.2.1 hq hBw
  have hMlim : Tendsto (realMobius a b c d) (𝓝[H] (w:ℂ)) (𝓝[H] (y:ℂ)) := by
    have hMc := (N28_3.hasDerivAt_realMobius (a:=a) (b:=b) (by exact_mod_cast hwden : (c:ℂ)*w+d≠0)).continuousAt
    have hEq : realMobius a b c d (w:ℂ)=(y:ℂ) := by unfold y realMobius; push_cast; rfl
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · rw [←hEq]
      exact hMc.tendsto.mono_left nhdsWithin_le_nhds
    · have h : ∀ᶠ z in 𝓝[H] (w:ℂ),z∈H := self_mem_nhdsWithin
      exact h.mono (fun z hz => realMobius_mem_H hdet hz)
  have hAlim := hydroCoord_tendsto_real hf' (fun z hz => hz.1) hw
  have hpden : 0<1-fullTurn*(n:ℝ)*p := by
    change 0<1-t*p
    dsimp [p,q]
    rw [←mul_div_assoc,mul_inv_cancel₀ ht]
    norm_num
  have hβ := (mobius_normalized_argument (a:=a) (b:=b) hdet hwden).2 w (by rw [div_self hwden]; norm_num)
  refine ⟨w,hwden,hratio,?_,?_⟩
  · have h := (hArgB.comp hMlim).add hβ
    simpa only [zero_add,Function.comp_apply,sub_eq_add_neg,neg_mul] using h
  · simpa only [zero_add,Function.comp_apply] using (((deckShiftArg_zero_at_real n hpden).comp hAlim).add hArgA)

end IGBlueprint.Lib.N59_2
