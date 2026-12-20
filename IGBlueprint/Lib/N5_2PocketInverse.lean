import IGBlueprint.Lib.N5_2RestrictedLaunch
import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N4_1

/-- The pocket inverse is holomorphic on the actual pocket domain and
its real argument lift is the negative forward lift at the inverse point. -/
theorem pocket_inverse_facts {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    let f := localCoord p.chart
    let g := localCoord (InverseOn p.chart (closure half))
    MapsTo g (points p.dom) H ∧ LeftInvOn g f H ∧ RightInvOn g f (points p.dom) ∧
      DifferentiableOn ℂ g (points p.dom) ∧ Lift (points p.dom) g (fun z=> -p.arg (g z)) := by
  intro f g
  obtain ⟨hf,hm,hi,himg,_⟩ := N4_5J.pocket_facts hp
  have hgf : LeftInvOn g f H := by
    intro z hz
    have hpt : pt (f z)=p.chart (pt z) := by
      apply N17_2Chart.pt_value
      obtain ⟨w,_,he⟩ := (pocket_chart hp).2.2.1 (show pt z∈half from ⟨_,hz,rfl⟩)
      change p.chart (pt z)≠pole
      rw [←he]
      exact OnePoint.coe_ne_infty _
    change value (InverseOn p.chart (closure half) (pt (f z)))=z
    rw [hpt,N6_6Branch.inverse_at hp (N4_5.pt_mem_closure_half hz.le)]
    rfl
  have hgm : MapsTo g (points p.dom) H := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := himg.symm ▸ hz
    rw [hgf hu]
    exact hu
  have hfg : RightInvOn g f (points p.dom) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := himg.symm ▸ hz
    rw [hgf hu]
  exact ⟨hgm,hgf,hfg,inverse_lift N5_2L.isOpen_H p.dom.isOpen hf hp.2.2.2.2.2.2.2.2.2.1 hgf hfg hgm⟩

/-- The inverse chart on the actual base is finite and strictly order
preserving in the real coordinate. -/
theorem pocket_inverse_base {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    let S := {y : ℝ | realPt y∈p.base}
    (∀ y∈S,InverseOn p.chart (closure half) (realPt y)=realPt (p.realInv y)) ∧
    StrictMonoOn p.realInv S ∧
    ∀ y∈S,p.realInv y∈p.side.ray ∧ p.atReal (p.realInv y)=y := by
  intro S
  have h (y : ℝ) (hy : y∈S) : ∃ x∈p.side.ray,p.chart (realPt x)=realPt y := by
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hy
    exact ⟨x,hx,he⟩
  have hread (y : ℝ) (hy : y∈S) : p.realInv y∈p.side.ray ∧ p.atReal (p.realInv y)=y := by
    obtain ⟨x,hx,he⟩ := h y hy
    rw [N6_6.realInv_of_chart hp he]
    exact ⟨hx,by rw [Pocket.atReal,he]; rfl⟩
  refine ⟨?_,?_,hread⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := h y hy
    rw [N6_6.realInv_of_chart hp he,←he,N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half x)]
  · intro y hy z hz hyz
    have hr := hread y hy
    have hr' := hread z hz
    by_contra hn
    have h := (N5_3.pocket_atReal_strictMono hp).monotoneOn hr'.1 hr.1 (le_of_not_gt hn)
    rw [hr.2,hr'.2] at h
    exact hyz.not_ge h

/-- Any fixed physical nest with closed outer cap inside the holder
pocket and its genuine base admits the actual inverse pocket launch. -/
theorem pocket_inverse_launch {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) {x y : ℝ}
    (h0 : p.chart (realPt x)=realPt y)
    (hsafe : MapsTo (translate (y:ℂ)) (closure (onSphere N.outer.inside)) (onSphere p.dom∪p.base)) :
    let f := InverseOn p.chart (closure half)
    let A : Launch := ⟨w,embedAt f y x,fun z=> -p.arg (localCoord f (z+y))⟩
    A.valid N := by
  intro f A
  obtain ⟨hgm,hgf,hfg,hgd,hga⟩ := pocket_inverse_facts hp
  obtain ⟨hbase,hm,hbr⟩ := pocket_inverse_base hp
  have hcl : MapsTo (translate (y:ℂ)) (closure (onSphere N.outer.inside)) (closure (onSphere p.dom)) :=
    hsafe.mono_right (union_subset subset_closure (base_closure hp))
  have hfi : InjOn f (closure (onSphere p.dom)) := by
    intro a ha b hb he
    rw [←N6_6Branch.closed_image hp] at ha hb
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    rw [show f (p.chart u)=u from N6_6Branch.inverse_at hp hu,show f (p.chart v)=v from N6_6Branch.inverse_at hp hv] at he
    rw [he]
  have hF : MapsTo f (onSphere p.dom) half := by
    intro z hz
    rw [←N9_8.image_half hp] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    rw [show f (p.chart u)=u from N6_6Branch.inverse_at hp (subset_closure hu)]
    exact hu
  have hOpen (z : ℂ) (hz : z∈points N.outer.inside) : z+y∈points p.dom := by
    have hn := hsafe (subset_closure (show pt z∈onSphere N.outer.inside from ⟨_,hz,rfl⟩))
    change pt (z+y)∈onSphere p.dom∪p.base at hn
    rcases hn with hn|hn
    · obtain ⟨a,ha,he⟩ := hn
      exact (OnePoint.coe_injective he) ▸ ha
    · obtain ⟨u,_,he⟩ := hp.2.2.2.2.2.1 hn
      have hH : 0<(z+y).im := add_real_mem (inside_le_hWin hN.2.2.1 hz) y
      rw [←OnePoint.coe_injective he] at hH
      simp at hH
  have hfin (z : Sph) (hz : z∈closure (onSphere N.outer.inside)) : f (translate (y:ℂ) z)≠pole := by
    rcases hsafe hz with hd|hb
    · intro he
      obtain ⟨a,ha,hae⟩ := hF hd
      exact OnePoint.coe_ne_infty a (hae.trans he)
    · obtain ⟨r,_,he⟩ := hp.2.2.2.2.2.1 hb
      have hrb : realPt r∈p.base := by rw [he]; exact hb
      rw [←he]
      change InverseOn p.chart (closure half) (realPt r)≠pole
      rw [hbase r hrb]
      exact OnePoint.coe_ne_infty (p.realInv r:ℂ)
  have hflat (r : ℝ) (hr : r∈N.outer.flat) : realPt (r+y)∈p.base := by
    have hn := hsafe (IGBlueprint.Lib.N4_1.realPt_mem_closure hN.2.2.1 hr)
    have he : translate (y:ℂ) (realPt r)=realPt (r+y) := by
      change pt ((r:ℂ)+y)=pt ((r+y:ℝ):ℂ)
      rw [ofReal_add]
    rw [he] at hn
    rcases hn with hd|hb
    · exact ((N4_5B.realPt_mem_frontier (r+y)).2 (dom_in hp hd).1).elim
    · exact hb
  have h0' : f (realPt y)=realPt x := by
    rw [←h0]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half x)
  exact launch_valid_restricted hN hw (N6_6Branch.inverse_continuous hp) hfi hF hgd hga hcl hOpen hfin hbase hm h0' hflat

end IGBlueprint.Lib.N5_2
