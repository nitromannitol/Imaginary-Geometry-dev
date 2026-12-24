import IGBlueprint.Lib.N11_4TglOrd
import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N7_3Fin

/-! # Node 11.4, `LaneAgree`: the middle line of a chart cuts

`chord_split`: let `ψ` be a chart of `V`, and `N` a closed connected set off `V` which holds the points over `0` and over infinity. A connected open set off `N` and
off the image of the imaginary half line does not contain points of `V` on both sides of this line. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgk

/-- A closed set of the plane with infinity. -/
theorem cl_inf {F : Set ℂ} (hF : IsClosed F) : IsClosed (insert pole (pt '' F)) := by
  have e : (insert pole (pt '' F))ᶜ = pt '' Fᶜ := by
    ext w
    induction w using OnePoint.rec with
    | infty => exact ⟨fun h => absurd (Or.inl rfl) h, fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z)⟩
    | coe z =>
      constructor
      · exact fun h => ⟨z, fun k => h (Or.inr ⟨z, k, rfl⟩), rfl⟩
      · rintro ⟨y, hy, k⟩ (h | ⟨x, hx, h⟩)
        · exact OnePoint.coe_ne_infty z h
        · exact hy (OnePoint.coe_injective (h.trans k.symm) ▸ hx)
  exact isOpen_compl_iff.1 (e ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ hF.isOpen_compl)

theorem pt_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hu, e⟩ => OnePoint.coe_injective e ▸ hu, fun h => mem_image_of_mem pt h⟩

/-- The middle line, the right side of the line, the closed quadrant; with infinity. -/
def mid : Set Sph := insert pole (pt '' {z | z.re = 0 ∧ 0 ≤ z.im})
def rgt : Set Sph := insert pole (pt '' {z | 0 ≤ z.re ∧ z.im = 0})
def quad : Set Sph := insert pole (pt '' {z | 0 ≤ z.re ∧ 0 ≤ z.im})

theorem mid_cl : IsClosed mid := cl_inf ((isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im))
theorem rgt_cl : IsClosed rgt := cl_inf ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const))
theorem quad_cl : IsClosed quad := cl_inf ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le continuous_const Complex.continuous_im))

theorem quad_sub : quad ⊆ closure half := by
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact pole_mem_closure_half
  · exact N6_1.pt_mem_closure_half' hz.2

theorem mid_sub : mid ⊆ quad := insert_subset_insert (image_mono fun _ h => ⟨h.1.ge, h.2⟩)
theorem rgt_sub : rgt ⊆ quad := insert_subset_insert (image_mono fun _ h => ⟨h.1, h.2.ge⟩)

variable {ψ : SphereMap} {V N O : Set Sph}

theorem chord_split (hψ : Extended ψ half V) (hVh : V ⊆ half) (hb : ∀ x : ℝ, ψ (realPt x) ∉ V) (hN : IsClosed N) (Nc : IsPreconnected N) (hd : Disjoint N V)
    (h0 : ψ (pt 0) ∈ N) (h1 : ψ pole ∈ N) {z₁ z₂ : ℂ} (i₁ : 0 < z₁.im) (i₂ : 0 < z₂.im) (r₁ : z₁.re < 0) (r₂ : 0 < z₂.re) (oO : IsOpen O) (cO : IsPreconnected O)
    (dO : Disjoint O N) (hO : ∀ z : ℂ, z.re = 0 → 0 < z.im → ψ (pt z) ∉ O) (m₁ : ψ (pt z₁) ∈ O) (m₂ : ψ (pt z₂) ∈ O) : False := by
  have hin : ∀ z : ℂ, 0 < z.im → ψ (pt z) ∈ V := fun z hz => hψ.1.2.2.1.mapsTo (pt_half.2 hz)
  have cim : ∀ {S : Set Sph}, IsClosed S → S ⊆ closure half → IsClosed (ψ '' S) := fun hS hs => (hS.isCompact.image_of_continuousOn (hψ.2.mono hs)).isClosed
  obtain ⟨P₁, p1, e1⟩ := hVh (hin z₁ i₁)
  obtain ⟨P₂, p2, e2⟩ := hVh (hin z₂ i₂)
  have oV : IsOpen V := hψ.1.2.1.1
  have cV : IsPreconnected V := by rw [← hψ.1.2.2.1.image_eq]; exact ((convex_halfSpace_im_gt 0).isPreconnected.image pt (OnePoint.continuous_coe : Continuous pt).continuousOn).image _ (hψ.2.mono subset_closure)
  have Ms : ψ '' mid ⊆ N ∪ {w | ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧ ψ (pt z) = w} := by
    rintro _ ⟨_, (rfl | ⟨z, hz, rfl⟩), rfl⟩
    · exact Or.inl h1
    · rcases hz.2.eq_or_lt with k | k
      · have : z = 0 := Complex.ext hz.1 k.symm
        subst this; exact Or.inl h0
      · exact Or.inr ⟨z, hz.1, k, rfl⟩
  have dM : Disjoint O (ψ '' mid) := disjoint_left.2 fun w hw k => by
    rcases Ms k with h | ⟨z, h2, h3, rfl⟩
    · exact disjoint_left.1 dO hw h
    · exact hO z h2 h3 hw
  have Rs : ψ '' rgt ⊆ Vᶜ := by
    rintro _ ⟨_, (rfl | ⟨z, hz, rfl⟩), rfl⟩
    · exact fun k => disjoint_left.1 hd h1 k
    · have : pt z = realPt z.re := congrArg pt (Complex.ext rfl hz.2)
      rw [this]; exact hb _
  have MR : ψ '' mid ∩ ψ '' rgt ⊆ N := by
    rintro w ⟨k1, k2⟩
    rcases Ms k1 with h | ⟨z, h2, h3, rfl⟩
    · exact h
    · exact absurd (hin z h3) (Rs k2)
  have cM := cim mid_cl (mid_sub.trans quad_sub)
  have cR := cim rgt_cl (rgt_sub.trans quad_sub)
  obtain ⟨l, l1, l2⟩ := sep_log (hN.union cM) oO cO (disjoint_union_right.2 ⟨dO, dM⟩) (P := P₁) (Q := P₂) (e1 ▸ m₁) (e2 ▸ m₂)
  obtain ⟨l', k1, k2⟩ := sep_log (hN.union cR) oV cV (disjoint_union_right.2 ⟨hd.symm, disjoint_left.2 fun w hw k => Rs k hw⟩) (P := P₁) (Q := P₂) (e1 ▸ hin z₁ i₁) (e2 ▸ hin z₂ i₂)
  have offN : ∀ w ∈ N, rat P₁ P₂ w ≠ 0 := fun w hw => rat_ne (fun e => disjoint_left.1 hd hw (e ▸ e1 ▸ hin z₁ i₁)) fun e => disjoint_left.1 hd hw (e ▸ e2 ▸ hin z₂ i₂)
  have ex : ∀ w ∈ N, Complex.exp (l w - l' w) = 1 := fun w hw => by
    rw [Complex.exp_sub, l2 w (Or.inl hw), k2 w (Or.inl hw), div_self (offN w hw)]
  set c := l (ψ (pt 0)) - l' (ψ (pt 0)) with hc
  have con : ∀ w ∈ N, l w = l' w + c := fun w hw => by
    have := int_const Nc ((l1.mono subset_union_left).sub (k1.mono subset_union_left)) ex hw h0
    have h3 : l w - l' w = c := this
    rw [← h3]; ring
  classical
  set g : Sph → ℂ := fun w => if w ∈ ψ '' mid then l w else l' w + c with hg
  have g1 : EqOn g l (ψ '' mid) := fun w hw => ite_eq_left hw
  have g2 : EqOn g (fun w => l' w + c) (ψ '' rgt) := fun w hw => by
    by_cases h : w ∈ ψ '' mid
    · exact (g1 h).trans (con w (MR ⟨h, hw⟩))
    · exact ite_eq_right h
  have offY : ∀ z : ℂ, 0 < z.im → z.re ≠ 0 → ψ (pt z) ∉ ψ '' mid ∪ ψ '' rgt := by
    rintro z hz hr (k | k)
    · rcases Ms k with h | ⟨y, h2, h3, e⟩
      · exact disjoint_left.1 hd h (hin z hz)
      · have := OnePoint.coe_injective (hψ.1.2.2.1.injOn (pt_half.2 h3) (pt_half.2 hz) e)
        exact hr (this ▸ h2)
    · exact Rs k (hin z hz)
  obtain ⟨C, c1, c2, c3, c4⟩ := log_sep (cM.union cR) (P := P₁) (Q := P₂) (e1 ▸ offY z₁ i₁ r₁.ne) (e2 ▸ offY z₂ i₂ r₂.ne') (l := g)
    (((l1.mono subset_union_right).congr g1).union_of_isClosed (((k1.mono subset_union_right).add continuousOn_const).congr g2) cM cR) (by
      rintro w (h | h)
      · rw [g1 h]; exact l2 w (Or.inr h)
      · rw [g2 h]
        show Complex.exp (l' w + c) = _
        rw [Complex.exp_add, k2 w (Or.inr h), hc, ex _ h0, mul_one])
  -- the open quadrant
  set Qd : Set Sph := ψ '' (pt '' {z | 0 < z.re ∧ 0 < z.im}) with hQ
  have oQ : IsOpen Qd := isOpen_image_uniform hψ hVh (by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 hz.2)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)))
  have cQ := cim quad_cl quad_sub
  have Qs : ψ '' quad ⊆ Qd ∪ (ψ '' mid ∪ ψ '' rgt) := by
    rintro _ ⟨_, (rfl | ⟨z, hz, rfl⟩), rfl⟩
    · exact Or.inr (Or.inl ⟨_, Or.inl rfl, rfl⟩)
    · rcases hz.1.eq_or_lt with k | k
      · exact Or.inr (Or.inl ⟨_, Or.inr ⟨z, ⟨k.symm, hz.2⟩, rfl⟩, rfl⟩)
      · rcases hz.2.eq_or_lt with k' | k'
        · exact Or.inr (Or.inr ⟨_, Or.inr ⟨z, ⟨hz.1, k'.symm⟩, rfl⟩, rfl⟩)
        · exact Or.inl ⟨_, ⟨z, ⟨k, k'⟩, rfl⟩, rfl⟩
  have hs : C ⊆ Qd ∪ (ψ '' quad)ᶜ := fun w hw => by
    by_cases h : w ∈ ψ '' quad
    · exact Or.inl ((Qs h).resolve_right (disjoint_left.1 c4 hw))
    · exact Or.inr h
  have hdis : C ∩ (Qd ∩ (ψ '' quad)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨-, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h⟩
    exact h ⟨_, Or.inr ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, rfl⟩
  have q1 : pt P₁ ∈ (ψ '' quad)ᶜ := by
    intro h
    rcases Qs h with ⟨_, ⟨z, hz, rfl⟩, e⟩ | h
    · have := OnePoint.coe_injective (hψ.1.2.2.1.injOn (pt_half.2 hz.2) (pt_half.2 i₁) (e.trans e1))
      exact absurd hz.1 (this ▸ r₁.not_gt)
    · exact disjoint_left.1 c4 c2 h
  have q2 : pt P₂ ∈ Qd := ⟨_, ⟨z₂, ⟨r₂, i₂⟩, rfl⟩, e2.symm⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 c1 _ _ oQ cQ.isOpen_compl hs hdis with h | h
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h c2
    exact q1 ⟨_, Or.inr ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, e⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := q2
    exact h c3 ⟨_, Or.inr ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, e⟩

end IGBlueprint.Lib.N11_4Tgl
