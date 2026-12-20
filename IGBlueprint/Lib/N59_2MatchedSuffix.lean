import IGBlueprint.Lib.N30_1RawClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
namespace IGBlueprint.Lib.N59_2
open N4_3Rep

/-- The suffix of a nonconstant raw traversal is the image of its
canonical suffix, with the initial time converted by the actual clock. -/
theorem raw_suffix_clock_image {p : RawCurve} (hp : 0<Curve.clock p 1)
    (a : unitInterval) :
    p '' Icc a 1=(Curve.ofRaw p).rep '' Icc (Phi p a) 1 := by
  have he : (fun t : unitInterval => p t)=(Curve.ofRaw p).rep ∘ Phi p := by
    funext t
    exact (N1_1.rep_ofRaw_Phi hp t).symm
  change (fun t : unitInterval => p t) '' Icc a 1=(Curve.ofRaw p).rep '' Icc (Phi p a) 1
  rw [he]
  change (fun t : unitInterval => (Curve.ofRaw p).rep (Phi p t)) '' Icc a 1=_
  rw [←image_image (⇑(Curve.ofRaw p).rep) (Phi p) (Icc a 1)]
  have him : Phi p '' Icc a 1=Icc (Phi p a) 1 := by
    have hh := ((Phi_mono p).image_Icc_subset (a:=a) (b:=1)).antisymm
      (intermediate_value_Icc (show a≤(1:unitInterval) from a.property.2) (Phi_continuous p).continuousOn)
    simpa only [Phi_one p hp] using hh
  rw [him]

/-- Equal canonical traversals have matching final raw suffixes
arbitrarily late in both parametrizations, when the terminal point is
visited only at the end of the second and the first clock is strict. -/
theorem matched_raw_suffixes {p q : RawCurve} (he : Curve.ofRaw p=Curve.ofRaw q)
    (hp : 0<Curve.clock p 1) (hq : 0<Curve.clock q 1)
    (hstrict : StrictMono (Phi p))
    (hunique : ∀ t : unitInterval,q t=q 1 → t=1)
    (a₀ b₀ : unitInterval) (ha₀ : a₀<1) (hb₀ : b₀<1) :
    ∃ a b : unitInterval,a₀<a ∧ a<1 ∧ b₀<b ∧ b<1 ∧ p '' Icc a 1=q '' Icc b 1 := by
  have ha : Phi p a₀<1 := by simpa [Phi_one p hp] using hstrict ha₀
  have hb : Phi q b₀<1 := by
    refine lt_of_le_of_ne (Phi q b₀).property.2 ?_
    intro e
    have he' : Phi q b₀=Phi q 1 := e.trans (Phi_one q hq).symm
    exact hb₀.ne (hunique b₀ (eq_of_Phi_eq q hq he'))
  let v : ℝ := max (Phi p a₀ : ℝ) (Phi q b₀ : ℝ)
  have hv0 : 0≤v := (Phi p a₀).property.1.trans (le_max_left _ _)
  have hv1 : v<1 := max_lt ha hb
  let m : unitInterval := ⟨(v+1)/2,⟨by linarith,by linarith⟩⟩
  have hm1 : m<1 := by change (v+1)/2<1; linarith
  have hma : Phi p a₀< m := by change (Phi p a₀:ℝ)<(v+1)/2; have hh : (Phi p a₀:ℝ)≤v := le_max_left _ _; linarith
  have hmb : Phi q b₀< m := by change (Phi q b₀:ℝ)<(v+1)/2; have hh : (Phi q b₀:ℝ)≤v := le_max_right _ _; linarith
  obtain ⟨a,haa⟩ := Phi_surj p hp m
  obtain ⟨b,hbb⟩ := Phi_surj q hq m
  have hlate (r : RawCurve) (hr : 0<Curve.clock r 1) {t₀ t : unitInterval}
      (ht₀ : Phi r t₀< m) (ht : Phi r t=m) : t₀<t ∧ t<1 := by
    constructor
    · by_contra! h
      exact ht₀.not_ge (ht ▸ Phi_mono r h)
    · refine lt_of_le_of_ne t.property.2 ?_
      intro he
      rw [he,Phi_one r hr] at ht
      exact hm1.ne' ht
  have hA := hlate p hp hma haa
  have hB := hlate q hq hmb hbb
  refine ⟨a,b,hA.1,hA.2,hB.1,hB.2,?_⟩
  rw [raw_suffix_clock_image hp,raw_suffix_clock_image hq,haa,hbb,he]

end IGBlueprint.Lib.N59_2

namespace IGBlueprint.Lib.N59_2
open Set Topology Function

/-- An increasing continuous parametrization ending at one maps a raw
suffix onto the entire corresponding real-time suffix. -/
theorem raw_suffix_reparam_image {p : RawCurve} {W : ℝ→Sph}
    {G : unitInterval→unitInterval} (hG : Continuous G) (hm : Monotone G)
    (h1 : G 1=1) (he : ∀ t : unitInterval,p t=W (G t)) (a : unitInterval) :
    p '' Icc a 1=W '' Icc (G a:ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨G t,⟨hm ht.1,(G t).property.2⟩,(he t).symm⟩
  · rintro ⟨s,hs,rfl⟩
    let v : unitInterval := ⟨s,⟨(G a).property.1.trans hs.1,hs.2⟩⟩
    have hv : v∈Icc (G a) (G 1) := by rw [h1]; exact hs
    obtain ⟨t,ht,htv⟩ := intermediate_value_Icc (show a≤(1:unitInterval) from a.property.2) hG.continuousOn hv
    exact ⟨t,ht,by rw [he,htv]⟩

end IGBlueprint.Lib.N59_2
