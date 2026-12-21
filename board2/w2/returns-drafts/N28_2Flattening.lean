import IGBlueprint.Lib.N28_2OrientedFlatten

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every actual simple local passage can be straightened in its
forward traversal direction by a plane homeomorphism admitting the
required symmetric divided-difference lift. -/
theorem exists_flattening_of_localArc {a : Passage} {s : ℝ} (ha : a.localArc s) :
    ∃ F : Flattening,F.straight a s := by
  obtain ⟨d,hd,_,hac,hai,_⟩ := ha
  let w (t : ℝ) := a.pos (s-d+2*d*t)
  have hmaps : MapsTo (fun t : ℝ=>s-d+2*d*t) (Icc 0 1) (Icc (s-d) (s+d)) := by
    intro t ht
    exact ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have hwc : ContinuousOn w (Icc 0 1) := hac.comp (by fun_prop) hmaps
  have hwi : InjOn w (Icc 0 1) := by
    intro t ht u hu he
    have hh := hai (hmaps ht) (hmaps hu) he
    have hmul : (2*d)*t=(2*d)*u := by linarith
    exact mul_left_cancel₀ (show 2*d≠0 from by positivity) hmul
  have hmid : a.pos s∈arcInt w := by
    refine ⟨1/2,by norm_num,?_⟩
    dsimp [w]
    congr 1
    ring
  obtain ⟨E,hE0,hE⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi hmid
  let G := E.symm
  let N := Ioo (s-d) (s+d)
  have hN : N∈𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hG0 : G (a.pos s)=0 := by rw [←hE0];exact E.symm_apply_apply 0
  have hReal (t : ℝ) (ht : t∈N) : (G (a.pos t)).im=0 := by
    have hw : a.pos t∈arcInt w := by
      let v := (t-(s-d))/(2*d)
      have hv : v∈Ioo 0 1 := ⟨div_pos (sub_pos.2 ht.1) (by positivity),
        (div_lt_one (by positivity)).2 (by linarith [ht.2])⟩
      refine ⟨v,hv,?_⟩
      dsimp [w,v]
      congr 1
      field_simp
      ring
    rw [←hE] at hw
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := hw
    rw [←he]
    change (E.symm (E (u:ℂ))).im=0
    rw [E.symm_apply_apply,Complex.ofReal_im]
  have hGc : ContinuousOn (fun t=>(G (a.pos t)).re) N :=
    (Complex.continuous_re.comp G.continuous).comp_continuousOn (hac.mono Ioo_subset_Icc_self)
  have hGi : InjOn (fun t=>(G (a.pos t)).re) N := by
    intro t ht u hu he
    apply hai (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu)
    apply G.injective
    exact Complex.ext he ((hReal t ht).trans (hReal u hu).symm)
  have hDirected : ∃ H : ℂ ≃ₜ ℂ,H (a.pos s)=0 ∧
      StrictMonoOn (fun t=>(H (a.pos t)).re) N ∧ ∀ t∈N,(H (a.pos t)).im=0 := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith : s-d<s+d) hGc hGi with h | h
    · exact ⟨G,hG0,h,hReal⟩
    · let H := G.trans (Homeomorph.neg ℂ)
      refine ⟨H,by simp [H,hG0],?_,?_⟩
      · intro t ht u hu htu
        change -(G (a.pos t)).re< -(G (a.pos u)).re
        exact neg_lt_neg (h ht hu htu)
      · intro t ht
        change (-(G (a.pos t))).im=0
        rw [Complex.neg_im,hReal t ht,neg_zero]
  obtain ⟨H,hH0,hHmono,hHreal⟩ := hDirected
  obtain ⟨F,hF,L,hL⟩ := orient_homeomorph H
  have hs : s∈N := ⟨by linarith,by linarith⟩
  refine ⟨⟨F,L⟩,hL,(hF _ (hHreal s hs)).trans hH0,N,hN,?_,?_⟩
  · intro t ht u hu htu
    rw [hF _ (hHreal t ht),hF _ (hHreal u hu)]
    exact hHmono ht hu htu
  · intro t ht
    rw [hF _ (hHreal t ht)]
    exact hHreal t ht

end IGBlueprint.Lib.N28_2
