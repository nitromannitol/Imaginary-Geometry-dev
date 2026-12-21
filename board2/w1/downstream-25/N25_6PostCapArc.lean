import IGBlueprint.Lib.N25_6ProtectedInverse
import IGBlueprint.Lib.N25_6PostCap
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- The two protected exterior real rays preserve their order across
an arbitrary compact hull. -/
theorem protected_endpoints_order {E : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hFk : ∀ z∈H\E,F (k z)=z)
    {l r : ℝ} (hlr : l<r)
    (hProtect : ∀ x : ℝ,x≤l∨r≤x→∃ ρ>0,Disjoint (ball (x:ℂ) ρ) E)
    {R : ℝ} (hER : E⊆closedBall (0:ℂ) R) :
    (reflectMapOut k (l:ℂ)).re<(reflectMapOut k (r:ℂ)).re := by
  let G := reflectMapOut k
  have hReal (x : ℝ) (hx : x≤l∨r≤x) : (G x).im=0 := by
    obtain ⟨ρ,hρ,hd⟩ := hProtect x hx
    exact (N4_1.reflectMapOut_protected hE hk hρ hd).2.2.2.2 _
      (mem_ball_self (half_pos hρ)) (by simp)
  have hCont : ContinuousOn (fun x : ℝ=>(G x).re) (Iic l) := by
    intro x hx
    obtain ⟨ρ,hρ,hd⟩ := hProtect x (Or.inl hx)
    have hGc := (N4_1.reflectMapOut_protected hE hk hρ hd).1.continuousOn.continuousAt
      (ball_mem_nhds (x:ℂ) (half_pos hρ))
    exact (Complex.continuous_re.continuousAt.comp (hGc.comp continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨B,hB⟩ := ConformalImage.exists_norm_reflectMapOut_sub_le hE hk (x:=0)
    (by simpa using hER) zero_lt_one
  let a := -(|B|+|l|+|(G r).re|+2)
  have hal : a<l := by dsimp [a];linarith [neg_abs_le l,abs_nonneg B,abs_nonneg ((G r).re)]
  have han : a<0 := by dsimp [a];linarith [abs_nonneg B,abs_nonneg l,abs_nonneg ((G r).re)]
  have haB : B≤‖(a:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg han]
    dsimp [a];linarith [le_abs_self B,abs_nonneg l,abs_nonneg ((G r).re)]
  have hGa : (G a).re<(G r).re := by
    have h := (Complex.abs_re_le_norm (G a-(a:ℂ))).trans (hB _ haB)
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at h
    dsimp [a] at h
    linarith [neg_abs_le ((G r).re),abs_nonneg B,abs_nonneg l]
  by_contra! hbad
  have hm : (G r).re∈Icc (G a).re (G l).re := ⟨hGa.le,hbad⟩
  obtain ⟨x,hx,hxG⟩ := intermediate_value_Icc hal.le
    (hCont.mono (show Icc a l⊆Iic l from fun _ h=>h.2)) hm
  have hG : G x=G r := Complex.ext hxG (by rw [hReal x (Or.inl hx.2),hReal r (Or.inr le_rfl)])
  obtain ⟨ρ,hρ,hρD⟩ := hProtect x (Or.inl hx.2)
  obtain ⟨σ,hσ,hσD⟩ := hProtect r (Or.inr le_rfl)
  have he := protected_real_injective hE hk hFk hρ hσ hρD hσD hG
  exact hlr.not_ge (he ▸ hx.2)

/-- The reflected map sends an untouched genuine crosscut to a genuine
ordered crosscut. The endpoints may be arbitrarily close to the hull,
provided the two exterior real rays still have protected neighborhoods. -/
theorem mapped_protected_arc {E : Set ℂ} (hE : IsHPHull E) {k F : ℂ→ℂ}
    (hk : IsMapOut E k) (hFk : ∀ z∈H\E,F (k z)=z)
    {γ : ℝ→ℂ} (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    {l r : ℝ} (hlr : l<r) (hγ0 : γ 0=(l:ℂ)) (hγ1 : γ 1=(r:ℂ))
    (hγD : ∀ t∈Ioo 0 1,γ t∈H\E)
    (hProtect : ∀ x : ℝ,x≤l∨r≤x→∃ ρ>0,Disjoint (ball (x:ℂ) ρ) E)
    {R : ℝ} (hER : E⊆closedBall (0:ℂ) R) :
    let G := reflectMapOut k
    let u := G∘γ
    let a := (G l).re
    let b := (G r).re
    a<b∧ContinuousOn u (Icc 0 1)∧InjOn u (Icc 0 1)∧
      u 0=(a:ℂ)∧u 1=(b:ℂ)∧(∀ t∈Ioo 0 1,u t∈H)∧
      u '' Ioo (0:ℝ) 1=k '' (γ '' Ioo (0:ℝ) 1) := by
  intro G u a b
  obtain ⟨ρ,hρ,hd⟩ := hProtect l (Or.inl le_rfl)
  obtain ⟨σ,hσ,hd'⟩ := hProtect r (Or.inr le_rfl)
  have hL := N4_1.reflectMapOut_protected hE hk hρ hd
  have hR := N4_1.reflectMapOut_protected hE hk hσ hd'
  have hu0 : u 0=(a:ℂ) := by
    change G (γ 0)=_
    rw [hγ0]
    exact Complex.ext rfl (by simpa using hL.2.2.2.2 _ (mem_ball_self (half_pos hρ)) (by simp))
  have hu1 : u 1=(b:ℂ) := by
    change G (γ 1)=_
    rw [hγ1]
    exact Complex.ext rfl (by simpa using hR.2.2.2.2 _ (mem_ball_self (half_pos hσ)) (by simp))
  have huH : ∀ t∈Ioo (0:ℝ) 1,u t∈H := by
    intro t ht
    change reflectMapOut k (γ t)∈H
    rw [reflectMapOut_of_pos k (hγD t ht).1]
    exact hk.1.2.mapsTo (hγD t ht)
  have huc : ContinuousOn u (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      have hGc : ContinuousAt G (γ 0) := by
        rw [hγ0]
        exact hL.1.continuousOn.continuousAt (ball_mem_nhds _ (half_pos hρ))
      exact hGc.comp_continuousWithinAt (hγc 0 ht)
    rcases ht.2.eq_or_lt with h'|h'
    · subst t
      have hGc : ContinuousAt G (γ 1) := by
        rw [hγ1]
        exact hR.1.continuousOn.continuousAt (ball_mem_nhds _ (half_pos hσ))
      exact hGc.comp_continuousWithinAt (hγc 1 ht)
    · have hz := hγD t ⟨h,h'⟩
      have he : G=ᶠ[𝓝 (γ t)] k :=
        (isOpen_H.mem_nhds hz.1).mono fun z hz=>reflectMapOut_of_pos k hz
      have hGc := ((hk.1.1.continuousOn.continuousAt (hE.isOpen.mem_nhds hz))).congr_of_eventuallyEq he
      exact hGc.comp_continuousWithinAt (hγc t ht)
  have hab := protected_endpoints_order hE hk hFk hlr hProtect hER
  have hui : InjOn u (Icc 0 1) := by
    intro s hs t ht he
    have hcases (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : v=0∨v=1∨v∈Ioo 0 1 := by
      rcases hv.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      rcases hv.2.eq_or_lt with h'|h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h,h'⟩)
    rcases hcases s hs with rfl|rfl|hs'
    · rcases hcases t ht with rfl|rfl|ht'
      · rfl
      · exact False.elim (hab.ne (ofReal_injective (hu0.symm.trans (he.trans hu1))))
      · have h := huH t ht';rw [←he,hu0] at h;exact False.elim (by simpa [QuantumZipper.H] using h)
    · rcases hcases t ht with rfl|rfl|ht'
      · exact False.elim (hab.ne (ofReal_injective (hu0.symm.trans (he.symm.trans hu1))))
      · rfl
      · have h := huH t ht';rw [←he,hu1] at h;exact False.elim (by simpa [QuantumZipper.H] using h)
    · rcases hcases t ht with rfl|rfl|ht'
      · have h := huH s hs';rw [he,hu0] at h;exact False.elim (by simpa [QuantumZipper.H] using h)
      · have h := huH s hs';rw [he,hu1] at h;exact False.elim (by simpa [QuantumZipper.H] using h)
      · change G (γ s)=G (γ t) at he
        rw [reflectMapOut_of_pos k (hγD s hs').1,reflectMapOut_of_pos k (hγD t ht').1] at he
        exact hγi hs ht (hk.1.2.injOn (hγD s hs') (hγD t ht') he)
  refine ⟨hab,huc,hui,hu0,hu1,huH,?_⟩
  rw [image_image]
  exact EqOn.image_eq (fun t ht=>reflectMapOut_of_pos k (hγD t ht).1)

end IGBlueprint.Lib.N25_6
