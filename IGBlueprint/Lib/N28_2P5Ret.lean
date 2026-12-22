import IGBlueprint.Lib.N28_2P5Past

/-!
# Node 28.2, the landing chart: the landing at a later contact with the loop

`Frame`: a landing `τ` shortly before the contact `s`, the contact `g` before it, their times `yg < yτ` on the loop,
and a small region `D`. `Frame.site`: the corner in the face `E` of the crosscut `[g, τ]` of the outside of the loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve

variable {a : Passage} {u t S : ℝ}

/-- A landing shortly before a contact with the loop. -/
structure Frame (a : Passage) (u t S s y δ : ℝ) (D : Set ℂ) (g w τ yg yτ η l r : ℝ) : Prop where
  Dr : D ∈ regions
  Do : IsOpen D
  Dc : IsPreconnected Dᶜ
  Db : IsBounded D
  LD : ∀ v ∈ Icc u t, a.pos v ∈ D → v ∈ Ioo (y - δ) (y + δ)
  AD : ∀ v ∈ Icc t s, a.pos v ∈ D → s - δ < v
  uD : a.pos u ∉ D
  tg : t ≤ g
  gw : g < w
  wτ : w < τ
  τs : τ ≤ s
  sw : s - δ < w
  uy : u ≤ yg
  yy : yg < yτ
  yt : yτ < t
  eg : a.pos g = a.pos yg
  eτ : a.pos τ = a.pos yτ
  free : ∀ v ∈ Ioo g τ, a.pos v ∉ a.pos '' Icc u t
  gS : t < g → g ∈ Ioc t S
  ηp : 0 < η
  ηS : s + η ≤ S
  pD : ∀ v ∈ Icc w (s + η), a.pos v ∈ D
  gl : yg < l
  lτ : l < yτ
  lD : ∀ v ∈ Icc l yτ, a.pos v ∈ D
  τr : yτ < r
  rt : r < t
  rD : ∀ v ∈ Icc yτ r, a.pos v ∈ D
  con : ∀ v ∈ Ioc τ (s + η), ∀ y' ∈ Icc u t, a.pos v = a.pos y' → yτ < y' ∧ y' < r

/-- **A frame at every contact after the base.** -/
theorem Past.exists_frame (h : Past a u t S) {s y : ℝ} (hs : s ∈ Ioo t S) (hy : y ∈ Icc u t)
    (hsy : a.pos s = a.pos y) {B : Set ℂ} (hB : B ∈ 𝓝 (a.pos s)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D g w τ yg yτ η l r, Frame a u t S s y δ D g w τ yg yτ η l r ∧ D ⊆ B := by
  have hsI : s ∈ Ioc t S := ⟨hs.1, hs.2.le⟩
  obtain ⟨hy1, hy2, -⟩ := h.order s hsI s hsI y hy y hy hsy hsy
  have hinjL : ∀ v ∈ Icc u t, a.pos v = a.pos s → v = y := fun v hv h1 => by
    rcases hv.2.eq_or_lt with h2 | h2
    · have := h.inj ⟨le_rfl, h.ut⟩ ⟨hy1.le, hy2⟩ (by rw [h.base, ← h2, h1, hsy])
      exact absurd this hy1.ne
    · exact h.inj ⟨hv.1, h2⟩ ⟨hy1.le, hy2⟩ (h1.trans hsy)
  have hcS : ContinuousOn a.pos (Icc t S) := h.cont.mono (Icc_subset_Icc_left h.ut.le)
  -- the compact set which the region avoids
  have hK : IsCompact (a.pos '' (Icc u t \ Ioo (y - δ) (y + δ)) ∪ a.pos '' Icc t (min s (s - δ)) ∪ {a.pos u}) :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (h.contL.mono sdiff_subset)).union
      (isCompact_Icc.image_of_continuousOn (hcS.mono (Icc_subset_Icc_right ((min_le_left _ _).trans hs.2.le)))) |>.union
      isCompact_singleton
  have hx : a.pos s ∉ a.pos '' (Icc u t \ Ioo (y - δ) (y + δ)) ∪ a.pos '' Icc t (min s (s - δ)) ∪ {a.pos u} := by
    rintro ((⟨v, hv, h1⟩ | ⟨v, hv, h1⟩) | h1)
    · rw [hinjL v hv.1 h1] at hv
      exact hv.2 ⟨by linarith, by linarith⟩
    · have := h.inj' ⟨hv.1, hv.2.trans ((min_le_left _ _).trans hs.2.le)⟩ ⟨hs.1.le, hs.2.le⟩ h1
      linarith [hv.2, min_le_right s (s - δ)]
    · exact absurd (hinjL u ⟨le_rfl, h.ut.le⟩ h1.symm) hy1.ne
  obtain ⟨D, hDr, hxD, hDB, hDb, hDK, hDo, hDc⟩ := exists_small hB hK hx
  -- the arc of the loop around `y`
  obtain ⟨ε₁, hε₁, n1⟩ := exists_near hDo h.contL hy (hsy ▸ hxD) (lt_min (sub_pos.2 hy1) (sub_pos.2 hy2))
  have e1 : ε₁ < y - u := hε₁.2.trans_le (min_le_left _ _)
  have e2 : ε₁ < t - y := hε₁.2.trans_le (min_le_right _ _)
  have hK' : IsCompact (a.pos '' (Icc u t \ Ioo (y - ε₁) (y + ε₁))) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (h.contL.mono sdiff_subset)
  have hx' : a.pos s ∉ a.pos '' (Icc u t \ Ioo (y - ε₁) (y + ε₁)) := by
    rintro ⟨v, hv, h1⟩
    rw [hinjL v hv.1 h1] at hv
    exact hv.2 ⟨by linarith [hε₁.1], by linarith [hε₁.1]⟩
  obtain ⟨ε₂, hε₂, n2⟩ := exists_near (hDo.inter hK'.isClosed.isOpen_compl) hcS ⟨hs.1.le, hs.2.le⟩ ⟨hxD, hx'⟩
    (lt_min hδ (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2)))
  have e3 : ε₂ < δ := hε₂.2.trans_le (min_le_left _ _)
  have e4 : ε₂ < s - t := hε₂.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ε₂ < S - s := hε₂.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnear : ∀ v ∈ Icc (s - ε₂) (s + ε₂), a.pos v ∈ D ∧ ∀ y' ∈ Icc u t, a.pos v = a.pos y' →
      y' ∈ Ioo (y - ε₁) (y + ε₁) := fun v hv => by
    have h1 := n2 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
    refine ⟨h1.1, fun y' hy' h2 => ?_⟩
    by_contra h3
    exact h1.2 ⟨y', ⟨hy', h3⟩, h2.symm⟩
  obtain ⟨g, w, τ, yg, yτ, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ :=
    h.exists_gap hsI ⟨y, hy, hsy.symm⟩ (show t ≤ s - ε₂ by linarith) (show s - ε₂ < s by linarith [hε₂.1])
  have hyτ := (hnear τ ⟨by linarith, by linarith [hε₂.1]⟩).2 yτ ⟨by linarith, g8.le⟩ g10
  obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt g7 hyτ.1)
  refine ⟨D, g, w, τ, yg, yτ, ε₂, l, y + ε₁, ?_, hDB⟩
  constructor
  · exact hDr
  · exact hDo
  · exact hDc
  · exact hDb
  · intro v hv hvD
    by_contra h1
    exact disjoint_left.1 hDK hvD (Or.inl (Or.inl ⟨v, ⟨hv, h1⟩, rfl⟩))
  · intro v hv hvD
    by_contra h1
    exact disjoint_left.1 hDK hvD (Or.inl (Or.inr ⟨v, ⟨hv.1, le_min hv.2 (not_lt.1 h1)⟩, rfl⟩))
  · exact fun h1 => disjoint_left.1 hDK h1 (Or.inr rfl)
  · exact g1
  · exact g2
  · exact g4
  · exact g5
  · linarith
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact hε₂.1
  · linarith
  · exact fun v hv => (hnear v ⟨by linarith [hv.1], hv.2⟩).1
  · exact (le_max_left _ _).trans_lt hl1
  · exact hl2
  · intro v hv
    have : y - ε₁ < v := (le_max_right yg (y - ε₁)).trans_lt (hl1.trans_le hv.1)
    exact n1 v ⟨by linarith, by linarith [hv.2]⟩ (by rw [abs_le]; constructor <;> linarith [hv.2, hyτ.2])
  · exact hyτ.2
  · linarith
  · intro v hv
    exact n1 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hyτ.1])
  · intro v hv y' hy' h1
    have hτI : τ ∈ Ioc t S := ⟨by linarith, by linarith [hs.2]⟩
    exact ⟨(h.order τ hτI v ⟨by linarith [hv.1], by linarith [hv.2]⟩ yτ ⟨by linarith, g8.le⟩ y' hy' g10 h1).2.2 hv.1,
      ((hnear v ⟨by linarith [hv.1], hv.2⟩).2 y' hy' h1).2⟩

end IGBlueprint.Lib.N28_2P5
