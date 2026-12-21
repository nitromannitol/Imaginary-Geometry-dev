import IGBlueprint.Lib.N3_2ZhanSmooth

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- The extended Euler density is continuous on the actual
protected parameter region, including its two collapsed seed gaps.
This is the form used on each stopped rectangle. -/
theorem intermediateDensityExt_continuousOn {X : Type} [TopologicalSpace X]
    {S : Set X} {k ρ s : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {r₁ r₂ D R N F E L₁ L₂ : X→ℝ}
    (hr₁ : ContinuousOn r₁ S) (hr₂ : ContinuousOn r₂ S)
    (hD : ContinuousOn D S) (hR : ContinuousOn R S)
    (hN : ContinuousOn N S) (hF : ContinuousOn F S)
    (hE : ContinuousOn E S) (hL₁ : ContinuousOn L₁ S) (hL₂ : ContinuousOn L₂ S)
    (hDp : ∀ x∈S,0<D x) (hRp : MapsTo R S (Ico 0 1))
    (hNp : ∀ x∈S,0<N x) (hFp : ∀ x∈S,0<F x)
    (hEp : ∀ x∈S,0<E x) (hL₁p : ∀ x∈S,0<L₁ x) (hL₂p : ∀ x∈S,0<L₂ x) :
    ContinuousOn (fun x=>intermediateDensityExt k ρ s (r₁ x) (r₂ x) (D x)
      (R x) (N x) (F x) (E x) (L₁ x) (L₂ x)) S := by
  have hU := (intermediateU_smooth_positive hk hk4 hρ).1.continuousOn.comp hR
    (fun x hx=>⟨by linarith [(hRp hx).1],(hRp hx).2⟩)
  have hp {f : X→ℝ} (hf : ContinuousOn f S) (hfp : ∀ x∈S,0<f x) (p : ℝ) :
      ContinuousOn (fun x=>f x^p) S := hf.rpow_const (fun x hx=>Or.inl (hfp x hx).ne')
  unfold intermediateDensityExt
  exact (((((((((continuousOn_const.mul hr₁).mul hr₂).mul (hp hD hDp _)).mul
    (hp hE hEp _)).mul hU).mul (hp hN hNp _)).mul (hp hF hFp _)).mul
      (hp hL₁ hL₁p _)).mul (hp hL₂ hL₂p _))

/-- The protected positive-parameter density has deterministic
strict positive lower and finite upper bounds on every nonempty
compact parameter record. In particular no axis denominator can
invalidate the stopped density. -/
theorem intermediateDensityExt_compact_bounds {X : Type} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) (hne : S.Nonempty)
    {k ρ s : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hs : 0<s)
    {r₁ r₂ D R N F E L₁ L₂ : X→ℝ}
    (hr₁ : ContinuousOn r₁ S) (hr₂ : ContinuousOn r₂ S)
    (hD : ContinuousOn D S) (hR : ContinuousOn R S)
    (hN : ContinuousOn N S) (hF : ContinuousOn F S)
    (hE : ContinuousOn E S) (hL₁ : ContinuousOn L₁ S) (hL₂ : ContinuousOn L₂ S)
    (hr₁p : ∀ x∈S,0<r₁ x) (hr₂p : ∀ x∈S,0<r₂ x)
    (hDp : ∀ x∈S,0<D x) (hRp : MapsTo R S (Ico 0 1))
    (hNp : ∀ x∈S,0<N x) (hFp : ∀ x∈S,0<F x)
    (hEp : ∀ x∈S,0<E x) (hL₁p : ∀ x∈S,0<L₁ x) (hL₂p : ∀ x∈S,0<L₂ x) :
    let M := fun x=>intermediateDensityExt k ρ s (r₁ x) (r₂ x) (D x)
      (R x) (N x) (F x) (E x) (L₁ x) (L₂ x)
    ∃ l u : ℝ,0<l ∧ ∀ x∈S,l≤M x ∧ M x≤u := by
  intro M
  have hMc : ContinuousOn M S := intermediateDensityExt_continuousOn hk hk4 hρ
    hr₁ hr₂ hD hR hN hF hE hL₁ hL₂ hDp hRp hNp hFp hEp hL₁p hL₂p
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hne hMc
  obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn hne hMc
  have hpos (z : X) (hz : z∈S) : 0<M z :=
    intermediateDensityExt_pos hk hk4 hρ hs (hr₁p z hz) (hr₂p z hz)
      (hDp z hz) ⟨(hRp hz).1,(hRp hz).2.le⟩ (hNp z hz) (hFp z hz) (hEp z hz)
      (hL₁p z hz) (hL₂p z hz)
  exact ⟨M x,M y,hpos x hx,fun z hz=>⟨hmin hz,hmax hz⟩⟩

end IGBlueprint.Lib.N3_2
