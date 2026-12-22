import IGBlueprint.Lib.N25_6ExteriorStrips

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper ConformalImage

/-- A common protected real endpoint pins the pre/post logarithm
difference on the residual cap using the far-normalized low strip. -/
theorem post_cap_anchor {E C U : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hFk : ∀ z∈H\E,F (k z)=z)
    (hCH : C⊆H)
    (hFace : ∀ w∈H,F w∈C↔w∈U)
    {a : ℂ} (ha : a∈H\E)
    {L P Q : ℂ→ℂ}
    (hP : ContinuousOn P (closure U)) (hPe : ∀ z∈closure U,Complex.exp (P z)=I*(z-k a))
    (hQ : ContinuousOn Q (closure C)) (hQe : ∀ z∈closure C,Complex.exp (Q z)=I*(z-a))
    {x c ε r : ℝ} (hx : (x:ℂ)∈closure C) (hcx : c<x) (hε : 0<ε)
    (hr : 0<r) (hprotect : Disjoint (ball (x:ℂ) r) E)
    (hStripD : {z : ℂ | c<z.re∧0<z.im∧z.im<ε}⊆H\E)
    (hStrip : EqOn L (fun z=>Complex.log (I*(k z-k a))-Complex.log (I*(z-a)))
      {z : ℂ | c<z.re∧0<z.im∧z.im<ε})
    (hPost : reflectMapOut k (x:ℂ)∈frontier U)
    (hP0 : P (reflectMapOut k (x:ℂ))=Complex.log (I*(reflectMapOut k (x:ℂ)-k a)))
    (hQ0 : Q x=Complex.log (I*((x:ℂ)-a))) :
    ∃ z ∈ C∩(H\E),L z=P (k z)-Q z := by
  let G := reflectMapOut k
  have hG := N4_1.reflectMapOut_protected hE hk hr hprotect
  have hGc : ContinuousAt G (x:ℂ) :=
    hG.1.continuousOn.continuousAt (ball_mem_nhds (x:ℂ) (half_pos hr))
  have hGr : (G x).im=0 := hG.2.2.2.2 _ (mem_ball_self (half_pos hr)) (by simp)
  have hPpos : 0<(I*(G x-k a)).re := by
    apply re_I_mul_sub_pos
    rw [hGr]
    exact hk.1.2.mapsTo ha
  have hQpos : 0<(I*((x:ℂ)-a)).re := re_I_mul_sub_pos (show 0<a.im from ha.1)
  have hPnear := eventually_nhdsWithin_iff.1 (log_eq_near_anchor hP
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) hPe
    (frontier_subset_closure hPost) hPpos hP0)
  have hQnear := eventually_nhdsWithin_iff.1 (log_eq_near_anchor hQ
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) hQe hx hQpos hQ0)
  have hSnear : ∀ᶠ z in 𝓝[C] (x:ℂ),z∈{z : ℂ | c<z.re∧0<z.im∧z.im<ε} := by
    have h1 : ∀ᶠ z in 𝓝 (x:ℂ),c<z.re :=
      continuous_re.continuousAt (Ioi_mem_nhds (by simpa using hcx))
    have h2 : ∀ᶠ z in 𝓝 (x:ℂ),z.im<ε :=
      continuous_im.continuousAt (Iio_mem_nhds (by simpa using hε))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1,mem_nhdsWithin_of_mem_nhds h2,self_mem_nhdsWithin]
      with z h1 h2 hC
    exact ⟨h1,hCH hC,h2⟩
  haveI : (𝓝[C] (x:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hGood : ∀ᶠ z in 𝓝[C] (x:ℂ),z∈C∩(H\E) ∧ L z=P (k z)-Q z := by
    filter_upwards [hSnear,mem_nhdsWithin_of_mem_nhds hQnear,
      mem_nhdsWithin_of_mem_nhds (hGc.eventually hPnear),self_mem_nhdsWithin] with z hz hq hp hzC
    have hzD := hStripD hz
    have hzG : G z=k z := reflectMapOut_of_pos k hzD.1
    have hku : k z∈U := (hFace (k z) (hk.1.2.mapsTo hzD)).1 (by rw [hFk z hzD];exact hzC)
    have hp' : P (k z)=Complex.log (I*(k z-k a)) := by
      rw [←hzG];exact hp (hzG.symm ▸ subset_closure hku)
    exact ⟨⟨hzC,hzD⟩,by
      rw [hStrip hz,hp',hq (subset_closure hzC)]
      simp only [Pi.mul_apply,Pi.sub_apply,id_eq]⟩
  obtain ⟨z,hz,hEq⟩ := hGood.exists
  exact ⟨z,hz,hEq⟩

end IGBlueprint.Lib.N25_6
