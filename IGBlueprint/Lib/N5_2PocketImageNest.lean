import IGBlueprint.Lib.N5_2PocketImageCap
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N4_6FlaredChoice

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N4_6FlaredNest

/-- Three flared caps under one pocket coordinate give a buffered
physical nest, with the outer closure in the genuine safe region. -/
theorem pocket_image_nest {p : Pocket} {C : Curve} (hp : p.ofChord C) {x y : ℝ}
    (h0 : p.chart (realPt x)=realPt y) {c m h ρ R S : ℝ}
    (hm : 0 ≤ m) (hh : 0<h) (hl : c-ρ<0) (hr : 0<c+ρ) (hR : ρ<R) (hS : R<S)
    (hflat : ∀ t∈Icc (c-S) (c+S),t+x∈p.side.ray) :
    let N := flaredNest c m h ρ R S hm hh
    let F := embedAt p.chart x y
    ∃ D : Nest,D.valid ∧ closure (onSphere D.inner.inside)=F '' closure (onSphere N.inner.inside) ∧
      D.inner.edge.trace=F '' N.inner.edge.trace ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere D.outer.inside)) (onSphere p.dom∪p.base) := by
  intro N F
  have hN := flaredNest_valid hm hh hl hr hR hS
  have hflat' (r : ℝ) (h : r ≤ S) : ∀ t∈Icc (c-r) (c+r),t+x∈p.side.ray := by
    intro t ht
    exact hflat t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hi,hiV,hiCl,hiCont,hiInj,hiI,hiE,hiSafe⟩ := pocket_image_flared_cap hp h0 hm hh hl hr (hflat' ρ (hR.trans hS).le)
  obtain ⟨hj,hjV,hjCl,hjCont,hjInj,hjI,hjE,hjSafe⟩ := pocket_image_flared_cap hp h0 hm hh (ρ := R) (by linarith) (by linarith) (hflat' R hS.le)
  obtain ⟨hk,hkV,hkCl,hkCont,hkInj,hkI,hkE,hkSafe⟩ := pocket_image_flared_cap hp h0 hm hh (ρ := S) (by linarith) (by linarith) hflat
  let g := pocketForward p x y
  let D : Nest := ⟨imageCap N.inner g hi,imageCap N.middle g hj,imageCap N.outer g hk⟩
  have hmono : StrictMonoOn (fun t : ℝ=>(g t).re) (Icc (c-S) (c+S)) := by
    intro a ha b hb hab
    have he (t : ℝ) (ht : t∈Icc (c-S) (c+S)) : g t=((p.atReal (t+x)-y:ℝ):ℂ) := by
      apply OnePoint.coe_injective
      change pt (pocketForward p x y (t:ℂ))=realPt (p.atReal (t+x)-y)
      rw [pocketForward_eq hp x y (z := (t:ℂ)) (Or.inr ⟨by simp,by simpa using hflat t ht⟩)]
      change embedAt p.chart x y (realPt t)=realPt (p.atReal (t+x)-y)
      rw [embedAt_real (fun z hz=>(N4_5ZE.base_pt hp hz).1) (hflat t ht)]
      rfl
    change (g (a:ℂ)).re<(g (b:ℂ)).re
    rw [he a ha,he b hb,Complex.ofReal_re,Complex.ofReal_re]
    exact sub_lt_sub_right (N5_3.pocket_atReal_strictMono hp (hflat a ha) (hflat b hb) (by linarith)) _
  have hmonoL {a b : ℝ} (ha : 0<a) (hab : a<b) (hbS : b ≤ S) : (g ((c-b:ℝ):ℂ)).re<(g ((c-a:ℝ):ℂ)).re := by
    exact hmono ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have hmonoR {a b : ℝ} (ha : 0<a) (hab : a<b) (hbS : b ≤ S) : (g ((c+a:ℝ):ℂ)).re<(g ((c+b:ℝ):ℂ)).re := by
    exact hmono ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have hρ : 0<ρ := by linarith
  have hD : D.valid := ⟨hiV,hjV,hkV,
    mapped_cap_within hN.2.1 hN.2.2.2.1 hjCont hjInj hiI hjI hjE (hmonoL hρ hR hS.le) (hmonoR hρ hR hS.le),
    mapped_cap_within hN.2.2.1 hN.2.2.2.2 hkCont hkInj hjI hkI hkE (hmonoL (hρ.trans hR) hS le_rfl) (hmonoR (hρ.trans hR) hS le_rfl)⟩
  exact ⟨D,hD,hiCl,hiE,hkSafe⟩

end IGBlueprint.Lib.N5_2
