import IGBlueprint.Lib.N29_8PropCross

/-!
# Node 42.4: a curve that follows an arc

`core`: a continuous path `X` which stays in a simple arc `Γ`, starts in the first part of it, and leaves this part without
coming back to earlier points for a dense set of times, runs along the arc in its order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib

theorem invFun_cont {Z : ℝ → Sph} {K : Set ℝ} (hK : IsCompact K) (hZ : ContinuousOn Z K) (hinj : InjOn Z K) :
    ContinuousOn (Function.invFunOn Z K) (Z '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨Z '' (K ∩ s),
    ((hK.inter_right hs).image_of_continuousOn (hZ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hys, x, hx, rfl⟩
    have e : Function.invFunOn Z K (Z x) = x := hinj.leftInvOn_invFunOn hx
    rw [e] at hys
    exact ⟨⟨x, ⟨hx, hys⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, -⟩
    have e : Function.invFunOn Z K (Z x) = x := hinj.leftInvOn_invFunOn hx
    exact ⟨by rw [e]; exact hxs, x, hx, rfl⟩

theorem core {Γ : ℝ → Sph} {S S' s₀ : ℝ} (hΓ : ContinuousOn Γ (Icc S S')) (hi : InjOn Γ (Icc S S')) (h0 : s₀ ∈ Icc S S')
    {X : ℝ → Sph} {T : ℝ} (hT : 0 ≤ T) (hX : ContinuousOn X (Icc 0 T)) (hm : ∀ r ∈ Icc 0 T, X r ∈ Γ '' Icc S S') {G : Set ℝ}
    (hd : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ T → ∃ r ∈ Ioo r₁ r₂, r ∈ G)
    (hG : ∀ r ∈ G, r ∈ Icc 0 T → ∀ r' ∈ Icc 0 T, r' ≠ r → X r' ≠ X r)
    (hP : ∀ r ∈ G, r ∈ Icc 0 T → X r ∉ Γ '' Icc S s₀) (hs : X 0 ∈ Γ '' Icc S s₀) :
    ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Icc 0 T) ∧ ContinuousOn ρ (Icc 0 T) ∧ (∀ r ∈ Icc 0 T, ρ r ∈ Icc S S' ∧ Γ (ρ r) = X r) ∧
      ρ 0 ≤ s₀ ∧ ∀ r ∈ Ioc 0 T, s₀ < ρ r ∧ Γ '' Icc S s₀ ∪ X '' Icc 0 r = Γ '' Icc S (ρ r) := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set ρ : ℝ → ℝ := fun r => Function.invFunOn Γ (Icc S S') (X r) with hρ
  have hρc : ContinuousOn ρ (Icc 0 T) := (invFun_cont isCompact_Icc hΓ hi).comp hX hm
  have hρm : ∀ r ∈ Icc 0 T, ρ r ∈ Icc S S' ∧ Γ (ρ r) = X r := fun r hr =>
    ⟨Function.invFunOn_mem (hm r hr), Function.invFunOn_eq (hm r hr)⟩
  have hin : ∀ {U}, U ∈ Icc S S' → Γ U ∈ Γ '' Icc S s₀ → U ≤ s₀ := by
    rintro U hU ⟨V, hV, he⟩
    rw [← hi ⟨hV.1, hV.2.trans h0.2⟩ hU he]; exact hV.2
  have hρ0 : ρ 0 ≤ s₀ := hin (hρm 0 hz).1 (by rw [(hρm 0 hz).2]; exact hs)
  have hne : ∀ r ∈ G, r ∈ Icc 0 T → ∀ r' ∈ Icc 0 T, r' ≠ r → ρ r' ≠ ρ r := fun r hr hrT r' hr' hn he =>
    hG r hr hrT r' hr' hn (by rw [← (hρm r' hr').2, ← (hρm r hrT).2, he])
  have hgt : ∀ r ∈ G, r ∈ Icc 0 T → s₀ < ρ r := fun r hr hrT => by
    by_contra h
    exact hP r hr hrT ⟨ρ r, ⟨(hρm r hrT).1.1, not_lt.1 h⟩, (hρm r hrT).2⟩
  have hlow : ∀ r ∈ G, r ∈ Icc 0 T → ∀ r' ∈ Ico 0 r, ρ r' < ρ r := fun r hr hrT r' hr' => by
    have hr'T : r' ∈ Icc 0 T := ⟨hr'.1, hr'.2.le.trans hrT.2⟩
    by_contra h
    have h1 : ρ r < ρ r' := lt_of_le_of_ne (not_lt.1 h) (hne r hr hrT r' hr'T hr'.2.ne).symm
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc hr'.1 (hρc.mono (Icc_subset_Icc_right hr'T.2))
      ⟨(hρ0.trans_lt (hgt r hr hrT)).le, h1.le⟩
    exact hne r hr hrT v ⟨hv.1, hv.2.trans hr'T.2⟩ (hv.2.trans_lt hr'.2).ne hve
  have hhigh : ∀ r ∈ G, r ∈ Icc 0 T → ∀ r' ∈ Ioc r T, ρ r < ρ r' := fun r hr hrT r' hr' => by
    have hr'T : r' ∈ Icc 0 T := ⟨hrT.1.trans hr'.1.le, hr'.2⟩
    by_contra h
    have h1 : ρ r' < ρ r := lt_of_le_of_ne (not_lt.1 h) (hne r hr hrT r' hr'T hr'.1.ne')
    obtain ⟨r₁, h2, h3⟩ := hd r r' hrT.1 hr'.1 hr'.2
    have h4 : r₁ ∈ Icc 0 T := ⟨hrT.1.trans h2.1.le, h2.2.le.trans hr'.2⟩
    have h5 := hlow r₁ h3 h4 r ⟨hrT.1, h2.1⟩
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc' h2.2.le (hρc.mono (Icc_subset_Icc h4.1 hr'.2)) ⟨h1.le, h5.le⟩
    exact hne r hr hrT v ⟨h4.1.trans hv.1, hv.2.trans hr'.2⟩ (h2.1.trans_le hv.1).ne' hve
  have hmono : StrictMonoOn ρ (Icc 0 T) := fun r₁ h1 r₂ h2 h12 => by
    obtain ⟨r, hr, hrG⟩ := hd r₁ r₂ h1.1 h12 h2.2
    have hrT : r ∈ Icc 0 T := ⟨h1.1.trans hr.1.le, hr.2.le.trans h2.2⟩
    exact (hlow r hrG hrT r₁ ⟨h1.1, hr.1⟩).trans (hhigh r hrG hrT r₂ ⟨hr.2, h2.2⟩)
  refine ⟨ρ, hmono, hρc, hρm, hρ0, fun r hr => ?_⟩
  have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
  have hs1 : s₀ < ρ r := by
    obtain ⟨r₁, h1, h2⟩ := hd 0 r le_rfl hr.1 hr.2
    have h3 : r₁ ∈ Icc 0 T := ⟨h1.1.le, h1.2.le.trans hr.2⟩
    exact (hgt r₁ h2 h3).trans (hmono h3 hrT h1.2)
  refine ⟨hs1, subset_antisymm ?_ ?_⟩
  · rintro _ (⟨U, hU, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨U, ⟨hU.1, hU.2.trans hs1.le⟩, rfl⟩
    · have hvT : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans hr.2⟩
      exact ⟨ρ v, ⟨(hρm v hvT).1.1, hmono.monotoneOn hvT hrT hv.2⟩, (hρm v hvT).2⟩
  · rintro _ ⟨U, hU, rfl⟩
    rcases le_or_gt U s₀ with h | h
    · exact Or.inl ⟨U, ⟨hU.1, h⟩, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hr.1.le (hρc.mono (Icc_subset_Icc_right hr.2)) ⟨(hρ0.trans_lt h).le, hU.2⟩
      exact Or.inr ⟨v, hv, ((hρm v ⟨hv.1, hv.2.trans hr.2⟩).2).symm⟩

end IGBlueprint.Lib.N42_4Fin
