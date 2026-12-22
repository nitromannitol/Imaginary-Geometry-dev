import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N6_4FinPow
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N7_3FinBuf
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N59_2FinBase

/-!
# Node 47.2: thin sectors at one shore

`exists_wedge`: near the closed shore of a side `s` there is a chart of a sector of the half-plane with the full shore `s` as its bank,
which misses a given closed set; and off a closed set which misses the open shore, the closed sector is all of the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_4Fin (pw pw_pt pw_pole pw_injOn pw_half pw_closure continuousOn_pw exists_cpow arg_cpow)

theorem strip_pw {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : StripChart (pw α) (pw α '' half) (pt 0) pole := by
  have hinj := pw_injOn h0 h1
  have hc := continuousOn_pw h0
  have hd : DifferentiableOn ℂ (fun z : ℂ => z ^ (α : ℂ)) H := N6_4Fin.diff_cpow
  have hrh : IsRegion half := N1_2.isRegion_half
  refine ⟨⟨⟨⟨hrh, ⟨?_, hrh.2.image _ (hc.mono subset_closure)⟩, (hinj.mono subset_closure).bijOn_image, hc.mono subset_closure, ?_⟩, hc⟩, ?_, rfl⟩, hinj⟩
  · have e : pw α '' half = pt '' ((fun z : ℂ => z ^ (α : ℂ)) '' H) := by
      unfold half
      rw [image_image, image_image]; rfl
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' N1_1.isOpen_H hd fun z hz w hw h => ?_)
    exact N6_4Fin.cpow_injOn h0 h1 (le_of_lt hz) (le_of_lt hw) h
  · rintro z hz -
    have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
    exact (hd z hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')
  · rw [pw_pt, Complex.zero_cpow (by exact_mod_cast h0.ne')]

/-- The sector at the shore `s` of opening `α π`. -/
def wedge (s : Side) (α : ℝ) : SphereMap := if s = .right then pw α else exchange ∘ pw α ∘ exchange

theorem wedge_right (α : ℝ) : wedge .right α = pw α := ite_eq_left rfl
theorem wedge_left (α : ℝ) : wedge .left α = exchange ∘ pw α ∘ exchange := ite_eq_right (by decide)

theorem strip_wedge (s : Side) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ∃ V ⊆ half, StripChart (wedge s α) V (pt 0) pole := by
  have hp := strip_pw h0 h1
  have hV : pw α '' half ⊆ half := image_subset_iff.2 (pw_half h0 h1)
  cases s
  · rw [wedge_left]
    have hid : StripChart id half (pt 0) pole := by
      have hrh : IsRegion half := N1_2.isRegion_half
      refine ⟨⟨⟨⟨hrh, hrh, bijOn_id _, continuousOn_id, fun z _ _ => ?_⟩, continuousOn_id⟩, rfl, rfl⟩, injOn_id _⟩
      exact differentiableAt_id
    have he : StripChart exchange half pole (pt 0) := N15_7Fin.chart_exchange hid
    have h2 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half he (N15_7Fin.chart_exchange hp) hV
    refine ⟨exchange '' (pw α '' half), image_subset_iff.2 (hV.trans N17_2Raw.mapsTo_exchange_half), ?_⟩
    have e1 : exchange pole = pt 0 := N59_2Fin.exchange_pole
    have e2 : exchange (pt 0) = pole := N59_2Fin.exchange_zero
    rwa [e1, e2] at h2
  · rw [wedge_right]
    exact ⟨_, hV, hp⟩

theorem ray_ne {t : ℝ} (ht : 0 < t) : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'

theorem right_iff {z : Sph} : z ∈ Side.right.physicalRay ↔ ∃ t : ℝ, 0 < t ∧ realPt t = z := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by simpa [Side.ray, Side.sign] using ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by simpa [Side.ray, Side.sign] using ht, rfl⟩

theorem ex_ray {s : Side} : exchange '' s.physicalRay = s.opp.physicalRay := by
  refine Subset.antisymm ?_ fun x hx => ⟨exchange x, ?_, N3_2.exchange_exchange x⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := N7_3Fin.exchange_ray (s := s) (z := exchange x) (by rwa [N3_2.exchange_exchange])
    exact this
  · have := N7_3Fin.exchange_ray (s := s.opp) (z := exchange x) (by rwa [N3_2.exchange_exchange])
    cases s <;> exact this

theorem pw_ray {α : ℝ} (h0 : 0 < α) : pw α '' Side.right.physicalRay = Side.right.physicalRay := by
  ext x
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨t, ht, rfl⟩ := right_iff.1 h
    refine right_iff.2 ⟨t ^ α, Real.rpow_pos_of_pos ht _, ?_⟩
    exact congrArg pt (N6_4Fin.cpow_real ht.le).symm
  · intro h
    obtain ⟨t, ht, rfl⟩ := right_iff.1 h
    refine ⟨realPt (t ^ α⁻¹), right_iff.2 ⟨_, Real.rpow_pos_of_pos ht _, rfl⟩, ?_⟩
    refine congrArg pt ((N6_4Fin.cpow_real (Real.rpow_nonneg ht.le _)).trans ?_)
    rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ h0.ne', Real.rpow_one]

theorem bank_wedge (s : Side) {α : ℝ} (h0 : 0 < α) : bank (wedge s α) s = s.physicalRay := by
  unfold bank
  cases s
  · rw [wedge_left, image_comp, image_comp, ex_ray]
    show exchange '' (pw α '' Side.right.physicalRay) = _
    rw [pw_ray h0, ex_ray]; rfl
  · rw [wedge_right, pw_ray h0]

/-- The points of the closed sector at the right shore. -/
theorem mem_pw {α : ℝ} (h0 : 0 < α) {z : ℂ} (hz : 0 ≤ z.im) (hn : z ≠ 0) (ha : z.arg ≤ α * π) : pt z ∈ pw α '' closure half := by
  obtain ⟨w, -, h2, -, h4⟩ := exists_cpow h0 hn hz ha
  exact ⟨pt w, N4_5.pt_mem_closure_half h2, congrArg pt h4⟩

/-- Both closed sectors cover the closed half-plane. -/
theorem cover_right {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {x : Sph} (hx : x ∈ closure half) :
    x ∈ pw α '' closure half ∨ exchange x ∈ pw (1 - α) '' closure half := by
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨z, hz, rfl⟩
  · exact Or.inl ⟨pole, hx, rfl⟩
  by_cases hn : z = 0
  · subst hn
    refine Or.inl ⟨pt 0, hx, ?_⟩
    rw [pw_pt, Complex.zero_cpow (by exact_mod_cast h0.ne')]
  by_cases ha : z.arg ≤ α * π
  · exact Or.inl (mem_pw h0 hz hn ha)
  · right
    push Not at ha
    rw [N59_2Fin.exchange_of_ne hn]
    have h2 : 0 < z.arg := (mul_pos h0 Real.pi_pos).trans ha
    have h3 : 0 ≤ (-z⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hz (Complex.normSq_nonneg z)
    refine mem_pw (by linarith) h3 (neg_ne_zero.2 (inv_ne_zero hn)) ?_
    have h4 : (-z⁻¹).arg = π - z.arg := by
      by_cases h5 : z.arg = π
      · obtain ⟨h6, h7⟩ := Complex.arg_eq_pi_iff.1 h5
        rw [h5, sub_self, Complex.arg_eq_zero_iff]
        refine ⟨?_, by rw [Complex.neg_im, Complex.inv_im, h7]; simp⟩
        rw [Complex.neg_re, Complex.inv_re, neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg h6.le (Complex.normSq_nonneg z)
      · have h6 : (z⁻¹).arg = -z.arg := by rw [Complex.arg_inv, ite_eq_right h5]
        have h7 : 0 < z.im := hz.lt_of_ne fun e => by
          rcases le_or_gt 0 z.re with h | h
          · exact h2.ne' (Complex.arg_eq_zero_iff.2 ⟨h, e.symm⟩)
          · exact h5 (Complex.arg_eq_pi_iff.2 ⟨h, e.symm⟩)
        have h8 : (z⁻¹).im < 0 := by
          rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 hn)
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h8, h6]; ring
    rw [h4]; linarith

theorem miss_right {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {x : Sph} (hx : x ∈ Side.right.physicalRay) :
    exchange x ∉ pw (1 - α) '' closure half := by
  obtain ⟨t, ht, rfl⟩ := right_iff.1 hx
  rintro ⟨y, hy, he⟩
  have e1 : exchange (realPt t) = pt (-(t : ℂ)⁻¹) := N59_2Fin.exchange_of_ne (ray_ne ht)
  rw [e1] at he
  rcases N5_2Fin.closure_half_cases hy with rfl | ⟨w, hw, rfl⟩
  · exact OnePoint.coe_ne_infty _ he.symm
  have h2 : w ^ (((1 - α : ℝ)) : ℂ) = -(t : ℂ)⁻¹ := OnePoint.coe_injective he
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Complex.zero_cpow (by exact_mod_cast (by linarith : (1 - α) ≠ 0))] at h2
    exact neg_ne_zero.2 (inv_ne_zero (ray_ne ht)) h2.symm
  have h3 := arg_cpow (by linarith) (by linarith : 1 - α ≤ 1) hw0 hw
  have h4 : (-(t : ℂ)⁻¹).arg = π := by
    rw [Complex.arg_eq_pi_iff, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    exact ⟨by rw [Complex.ofReal_re]; exact neg_neg_iff_pos.2 (inv_pos.2 ht), Complex.ofReal_im _⟩
  rw [h2, h4] at h3
  have h5 := Complex.arg_le_pi w
  nlinarith [Real.pi_pos]

/-- A closed set off the right shore is missed by a thin sector. -/
theorem thin_right {K : Set Sph} (hK : IsClosed K) (hc : K ⊆ closure half) (h0 : pt 0 ∉ K) (h1 : pole ∉ K)
    (hr : Disjoint K Side.right.physicalRay) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ Disjoint K (pw α '' closure half) := by
  set K' : Set ℂ := pt ⁻¹' K with hK'
  have hcomp : IsCompact K' := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK.isCompact fun x hx => by
    rcases N5_2Fin.closure_half_cases (hc hx) with rfl | ⟨z, -, rfl⟩
    · exact absurd hx h1
    · exact mem_range_self z
  have him : ∀ z ∈ K', 0 ≤ z.im := fun z hz => N6_4Fin.im_of_closure (hc hz)
  have hne : ∀ z ∈ K', z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hpos : ∀ z ∈ K', 0 < z.arg := fun z hz => (Complex.arg_nonneg_iff.2 (him z hz)).lt_of_ne fun e => by
    obtain ⟨h2, h3⟩ := Complex.arg_eq_zero_iff.1 e.symm
    refine disjoint_left.1 hr hz (right_iff.2 ⟨z.re, h2.lt_of_ne fun e => hne z hz (Complex.ext e.symm h3), ?_⟩)
    exact congrArg pt (Complex.ext (by simp) (by simp [h3]))
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ z ∈ K', m ≤ z.arg := by
    rcases K'.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z, hz, h2⟩ := hcomp.exists_isMinOn h fun z hz =>
        (N6_4Fin.continuousWithinAt_arg (hne z hz)).mono fun w hw => him w hw
      exact ⟨z.arg, hpos z hz, h2⟩
  refine ⟨min (m / (2 * π)) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  set α := min (m / (2 * π)) (1 / 2) with hα
  have hα0 : 0 < α := by positivity
  refine disjoint_left.2 ?_
  rintro _ hx ⟨y, hy, rfl⟩
  rcases N5_2Fin.closure_half_cases hy with rfl | ⟨w, hw, rfl⟩
  · exact h1 hx
  by_cases hw0 : w = 0
  · subst hw0
    rw [pw_pt, Complex.zero_cpow (by exact_mod_cast hα0.ne')] at hx
    exact h0 hx
  have h3 := hmK _ (show w ^ (α : ℂ) ∈ K' from hx)
  rw [arg_cpow hα0 ((min_le_right _ _).trans (by norm_num)) hw0 hw] at h3
  have h4 : α * w.arg ≤ m / (2 * π) * π :=
    mul_le_mul (min_le_left _ _) (Complex.arg_le_pi w) (Complex.arg_nonneg_iff.2 hw) (by positivity)
  have h5 : m / (2 * π) * π = m / 2 := by field_simp
  linarith

/-- **A thin sector at a shore.** -/
theorem exists_wedge (s : Side) {K : Set Sph} (hK : IsClosed K) (hc : K ⊆ closure half) (h0 : pt 0 ∉ K) (h1 : pole ∉ K)
    (hr : Disjoint K s.physicalRay) :
    ∃ g V, StripChart g V (pt 0) pole ∧ V ⊆ half ∧ bank g s = s.physicalRay ∧ Disjoint K (g '' closure half) ∧
      ∃ M : Set Sph, IsClosed M ∧ M ⊆ closure half ∧ closure half ⊆ g '' closure half ∪ M ∧ Disjoint M s.physicalRay := by
  have hcl : ∀ {α : ℝ}, 0 < α → IsClosed (pw α '' closure half) := fun h =>
    (isClosed_closure.isCompact.image_of_continuousOn (continuousOn_pw h)).isClosed
  have hE := N17_2Rev.continuous_exchange
  cases s
  · obtain ⟨α, h2, h3, h4⟩ := thin_right (K := exchange ⁻¹' K) (hK.preimage hE)
      (fun x hx => by rw [← N3_2.exchange_exchange x]; exact N17_2Raw.mapsTo_exchange (hc hx))
      (fun h => h1 (by rw [← N59_2Fin.exchange_zero]; exact h)) (fun h => h0 (by rw [← N59_2Fin.exchange_pole]; exact h))
      (disjoint_left.2 fun x hx hx' => disjoint_left.1 hr hx (ex_ray (s := .right) ▸ mem_image_of_mem _ hx'))
    obtain ⟨V, hV, hg⟩ := strip_wedge .left h2 h3.le
    refine ⟨_, V, hg, hV, bank_wedge _ h2, ?_, pw (1 - α) '' closure half, hcl (by linarith), ?_, fun x hx => ?_, ?_⟩
    · rw [wedge_left]
      refine disjoint_left.2 ?_
      rintro _ hx ⟨y, hy, rfl⟩
      exact disjoint_left.1 h4 hx ⟨exchange y, N17_2Raw.mapsTo_exchange hy, rfl⟩
    · exact image_subset_iff.2 (pw_closure (by linarith) (by linarith))
    · rw [wedge_left]
      rcases cover_right h2 h3 (N17_2Raw.mapsTo_exchange hx) with ⟨y, hy, he⟩ | h
      · refine Or.inl ⟨exchange y, N17_2Raw.mapsTo_exchange hy, ?_⟩
        show exchange (pw α (exchange (exchange y))) = x
        rw [N3_2.exchange_exchange, he, N3_2.exchange_exchange]
      · right
        rwa [N3_2.exchange_exchange] at h
    · refine disjoint_left.2 fun x hx hx' => ?_
      rw [show Side.left.physicalRay = exchange '' Side.right.physicalRay from (ex_ray (s := .right)).symm] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      exact miss_right h2 h3 hy hx
  · obtain ⟨α, h2, h3, h4⟩ := thin_right hK hc h0 h1 hr
    obtain ⟨V, hV, hg⟩ := strip_wedge .right h2 h3.le
    refine ⟨_, V, hg, hV, bank_wedge _ h2, by rwa [wedge_right], exchange ⁻¹' (pw (1 - α) '' closure half),
      (hcl (by linarith)).preimage hE, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, he⟩ := hx
      rw [← N3_2.exchange_exchange x, ← he]
      exact N17_2Raw.mapsTo_exchange (pw_closure (by linarith) (by linarith) hy)
    · rw [wedge_right]
      exact cover_right h2 h3 hx
    · exact disjoint_left.2 fun x hx hx' => miss_right h2 h3 hx' hx

end IGBlueprint.Lib.N47_2Fin
