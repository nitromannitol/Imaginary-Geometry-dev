import IGBlueprint.Lib.N6_4CapBank
import IGBlueprint.Lib.N6_4MissJ

/-! Node 6.4, the buffered window is covered by fitting caps. Every point of the
half-plane off a closed rectangle over a negative interval lies in a sheared
half-disk cap whose flat is a short mark-free interval of one ray off the
rectangle and whose closure stays off the rectangle. Beside the rectangle a
fixed shear lets the flat sit just off the point; above it a large shear lets a
cap based to the right of the rectangle reach over it. A countable subfamily
covers by Lindelöf. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N37_3Mu

theorem tCap_flat (ε k ρ x : ℝ) :
    Icc (ρ * (tCap 0 ε k 1).l + x) (ρ * (tCap 0 ε k 1).r + x) = Icc (x - ρ * ε) (x + ρ * ε) := by
  show Icc (ρ * (0 - ε * 1) + x) (ρ * (0 + ε * 1) + x) = _
  congr 1 <;> ring

theorem tCap_points {ε : ℝ} (hε : ε ≠ 0) (k : ℝ) :
    points (tCap 0 ε k 1).inside = shF 0 ε k '' halfDisk 1 :=
  (isOpen_shF_image hε (N26_2.isOpen_halfDisk 1)).interior_eq

theorem tCap_closed {ε k : ℝ} (hε : ε ≠ 0) {z : ℂ}
    (hz : pt z ∈ closure (onSphere (tCap 0 ε k 1).inside)) :
    ∃ w ∈ N6_3Nest.cdisk 1, z = shF 0 ε k w := by
  rw [tCap_inside hε 1, ← (shS (m := 0) (k := k) hε).image_closure, N6_3Nest.onSphere_hCap,
    N6_3Nest.closure_semi one_pos] at hz
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hz
  rw [shS_pt] at he
  exact ⟨w, hw, (OnePoint.coe_injective he).symm⟩

theorem aff_shF_re (x ρ ε k : ℝ) (w : ℂ) :
    (aff x ρ (shF 0 ε k w)).re = x + ρ * ε * w.re * Real.exp (k * w.im) := by
  unfold aff
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, shF_re]
  ring

theorem aff_shF_im (x ρ ε k : ℝ) (w : ℂ) : (aff x ρ (shF 0 ε k w)).im = ρ * w.im := by
  unfold aff
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, shF_im]
  ring

theorem exists_gap {S : Set ℝ} (hS : S.Finite) (x : ℝ) : ∃ η > 0, ∀ s ∈ S, s ≠ x → η ≤ |s - x| := by
  have hc : IsClosed (S \ {x}) := (hS.subset sdiff_subset).isClosed
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x (fun h => h.2 rfl)
  refine ⟨η, hη, fun s hs hsx => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (show s ∈ ball x η by rw [mem_ball, Real.dist_eq]; exact hlt) ⟨hs, hsx⟩

theorem norm_lt_one_of {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 < 1) : ‖w‖ < 1 := by
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg w]

theorem cdisk_bounds {w : ℂ} (hw : w ∈ N6_3Nest.cdisk 1) : |w.re| ≤ 1 ∧ w.im ≤ 1 := by
  have hn : ‖w‖ ≤ 1 := hw.2
  exact ⟨(Complex.abs_re_le_norm w).trans hn, (le_abs_self _).trans ((Complex.abs_im_le_norm w).trans hn)⟩

theorem not_mem_rect {p q h : ℝ} {z : ℂ} (hz : z.re ∉ Icc p q ∨ h < z.im) : z ∉ rect p q h := by
  rintro ⟨h1, h2⟩
  rcases hz with hz | hz
  · exact hz h1
  · linarith [h2.2]

/-- **A fitting cap beside the rectangle.** -/
theorem fit_beside {v w : Word} (M : MatchChart v w) {p q h : ℝ}
    (hW : ∀ z ∈ QuantumZipper.H, z ∉ rect p q h → z ∈ points M.W)
    (hI : ∀ x : ℝ, x ∉ Icc p q → x ∈ M.I) {z : ℂ} (hz : 0 < z.im) {D : ℝ} (hD : 0 < D)
    (hDz : ∀ r : ℝ, |r - z.re| < D → r ∉ Icc p q) :
    ∃ x ρ ε k : ℝ, ∃ s : Side, 0 < ε ∧ CapFitsOn M s (tCap 0 ε k 1) x ρ ∧
      z ∈ aff x ρ '' points (tCap 0 ε k 1).inside := by
  obtain ⟨η, hη, hgap⟩ := exists_gap (N4_1.marks_finite v) z.re
  set t := min (η / 4) (D / 10) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htη : t ≤ η / 4 := min_le_left _ _
  have htD : t ≤ D / 10 := min_le_right _ _
  set ρ := 2 * z.im with hρ
  have hρ0 : 0 < ρ := by linarith
  set ε := t / ρ with hε
  have hε0 : 0 < ε := div_pos ht0 hρ0
  have hρε : ρ * ε = t := by rw [hε]; field_simp
  set x := z.re + 21 / 10 * t with hx
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hE2 : Real.exp 2 < 79 / 10 := by rw [hexp2]; nlinarith
  have hflat : Icc (ρ * (tCap 0 ε 2 1).l + x) (ρ * (tCap 0 ε 2 1).r + x) = Icc (x - t) (x + t) := by
    rw [tCap_flat, hρε]
  have hsub : Icc (x - t) (x + t) ⊆ Ioo z.re (z.re + η) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hfree : Disjoint (Ioo z.re (z.re + η)) v.marks := by
    rw [Set.disjoint_left]
    intro r hr hrm
    have h1 := hgap r hrm (ne_of_gt hr.1)
    rw [abs_of_pos (by linarith [hr.1])] at h1
    linarith [hr.2]
  have h0 : (0 : ℝ) ∉ Ioo z.re (z.re + η) := fun h0 =>
    Set.disjoint_left.1 hfree h0 (mem_insert _ _)
  obtain ⟨s, hs⟩ : ∃ s : Side, Ioo z.re (z.re + η) ⊆ s.ray := by
    by_cases hx0 : 0 ≤ z.re
    · exact ⟨.right, fun r hr => show (0 : ℝ) < 1 * r by linarith [hr.1]⟩
    · refine ⟨.left, fun r hr => show (0 : ℝ) < -1 * r from ?_⟩
      have : z.re + η ≤ 0 := by
        by_contra hc
        push Not at hc
        exact h0 ⟨by linarith, hc⟩
      linarith [hr.2]
  refine ⟨x, ρ, ε, 2, s, hε0, ⟨hρ0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hflat]
    exact hsub.trans hs
  · rw [hflat]
    exact Disjoint.mono_left hsub hfree
  · rw [hflat]
    intro r hr
    exact hI r (hDz r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩))
  · intro z' hz' hz'im
    obtain ⟨w', hw', rfl⟩ := tCap_closed hε0.ne' hz'
    rw [shF_im] at hz'im
    obtain ⟨hre, him⟩ := cdisk_bounds hw'
    refine hW _ (show 0 < (aff x ρ (shF 0 ε 2 w')).im by rw [aff_shF_im]; exact mul_pos hρ0 hz'im)
      (not_mem_rect (Or.inl ?_))
    rw [aff_shF_re, hρε]
    have hexp : Real.exp (2 * w'.im) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have hpos : 0 < Real.exp (2 * w'.im) := Real.exp_pos _
    have hb : |t * w'.re * Real.exp (2 * w'.im)| < 79 / 10 * t := by
      rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos hpos]
      calc t * |w'.re| * Real.exp (2 * w'.im) ≤ t * 1 * Real.exp 2 := by
            gcongr
        _ < 79 / 10 * t := by nlinarith
    apply hDz
    rw [abs_lt] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · rw [tCap_points hε0.ne']
    set u : ℝ := -(21 / 10) / Real.exp 1 with hu
    refine ⟨shF 0 ε 2 ⟨u, 1 / 2⟩, ⟨⟨u, 1 / 2⟩, ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      apply norm_lt_one_of
      show u ^ 2 + (1 / 2) ^ 2 < 1
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      have hu2 : u ^ 2 = (21 / 10) ^ 2 / Real.exp 1 ^ 2 := by rw [hu]; ring
      rw [hu2, div_add' _ _ _ (by positivity), div_lt_one (by positivity)]
      nlinarith
    · apply Complex.ext
      · rw [aff_shF_re, hρε]
        show x + t * u * Real.exp (2 * (1 / 2)) = z.re
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, hu, hx]
        field_simp
        ring
      · rw [aff_shF_im]
        show ρ * (1 / 2) = z.im
        rw [hρ]
        ring

/-- **A fitting cap reaching over the rectangle.** -/
theorem fit_above {v w : Word} (M : MatchChart v w) {p q h : ℝ} (hq : q < 0) (hh : 0 < h)
    (hW : ∀ z ∈ QuantumZipper.H, z ∉ rect p q h → z ∈ points M.W)
    (hI : ∀ x : ℝ, x ∉ Icc p q → x ∈ M.I) {z : ℂ} (hzh : h < z.im) :
    ∃ x ρ ε k : ℝ, ∃ s : Side, 0 < ε ∧ CapFitsOn M s (tCap 0 ε k 1) x ρ ∧
      z ∈ aff x ρ '' points (tCap 0 ε k 1).inside := by
  obtain ⟨xb, ⟨hxbq, hxb0⟩, hxbS⟩ := ((Set.Ioo_infinite hq).diff (N4_1.marks_finite v)).nonempty
  obtain ⟨η, hη, hgap⟩ := exists_gap (N4_1.marks_finite v) xb
  set c := min (η / 2) (min ((xb - q) / 2) (-xb / 2)) with hc
  have hc0 : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hcη : c ≤ η / 2 := min_le_left _ _
  have hcq : c ≤ (xb - q) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc0' : c ≤ -xb / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set ρ := 2 * z.im with hρ
  have hρ0 : 0 < ρ := by linarith
  have hhρ : h / ρ < 1 / 2 := by rw [div_lt_iff₀ hρ0]; linarith
  set γ := 1 / 2 - h / ρ with hγ
  have hγ0 : 0 < γ := by linarith
  set kk := 2 * |z.re - xb| / (c * γ) with hkk
  have hkk0 : 0 ≤ kk := by positivity
  set t := c * Real.exp (-(kk * (h / ρ))) with ht
  have ht0 : 0 < t := mul_pos hc0 (Real.exp_pos _)
  have htc : t ≤ c := by
    rw [ht]
    have : Real.exp (-(kk * (h / ρ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ kk * (h / ρ) := by positivity
      linarith)
    nlinarith
  have htE : t * Real.exp (kk * (h / ρ)) = c := by
    rw [ht, mul_assoc, ← Real.exp_add]
    simp
  set ε := t / ρ with hε
  have hε0 : 0 < ε := div_pos ht0 hρ0
  have hρε : ρ * ε = t := by rw [hε]; field_simp
  have hflat : Icc (ρ * (tCap 0 ε kk 1).l + xb) (ρ * (tCap 0 ε kk 1).r + xb) = Icc (xb - t) (xb + t) := by
    rw [tCap_flat, hρε]
  refine ⟨xb, ρ, ε, kk, .left, hε0, ⟨hρ0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hflat]
    intro r hr
    show (0 : ℝ) < -1 * r
    linarith [hr.2]
  · rw [hflat, Set.disjoint_left]
    intro r hr hrm
    have hrne : r ≠ xb := fun he => hxbS (he ▸ hrm)
    have h1 := hgap r hrm hrne
    have h2 : |r - xb| ≤ t := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    linarith
  · rw [hflat]
    intro r hr
    exact hI r fun hm => by linarith [hm.2, hr.1]
  · intro z' hz' hz'im
    obtain ⟨w', hw', rfl⟩ := tCap_closed hε0.ne' hz'
    rw [shF_im] at hz'im
    obtain ⟨hre, -⟩ := cdisk_bounds hw'
    refine hW _ (show 0 < (aff xb ρ (shF 0 ε kk w')).im by rw [aff_shF_im]; exact mul_pos hρ0 hz'im) ?_
    by_cases hhi : h < ρ * w'.im
    · exact not_mem_rect (Or.inr (by rw [aff_shF_im]; exact hhi))
    · push Not at hhi
      have hwh : w'.im ≤ h / ρ := by rw [le_div_iff₀ hρ0]; linarith
      refine not_mem_rect (Or.inl fun hm => ?_)
      rw [aff_shF_re, hρε] at hm
      have hexp : Real.exp (kk * w'.im) ≤ Real.exp (kk * (h / ρ)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hwh hkk0)
      have hb : |t * w'.re * Real.exp (kk * w'.im)| ≤ c := by
        rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (Real.exp_pos _), ← htE]
        calc t * |w'.re| * Real.exp (kk * w'.im) ≤ t * 1 * Real.exp (kk * (h / ρ)) := by
              gcongr
          _ = t * Real.exp (kk * (h / ρ)) := by ring
      have := (abs_le.1 hb).1
      linarith [hm.2]
  · rw [tCap_points hε0.ne']
    have hexpγ : c * Real.exp (kk * γ) = t * Real.exp (kk * (1 / 2)) := by
      rw [ht, mul_assoc, ← Real.exp_add, hγ]
      ring_nf
    have hbig : 2 * |z.re - xb| < t * Real.exp (kk * (1 / 2)) := by
      rw [← hexpγ]
      have h1 := Real.add_one_le_exp (kk * γ)
      have h2 : c * (kk * γ) = 2 * |z.re - xb| := by
        rw [hkk]
        field_simp
      nlinarith
    have hT0 : 0 < t * Real.exp (kk * (1 / 2)) := mul_pos ht0 (Real.exp_pos _)
    set u : ℝ := (z.re - xb) / (t * Real.exp (kk * (1 / 2))) with hu
    have hu2 : |u| < 1 / 2 := by
      rw [hu, abs_div, abs_of_pos hT0, div_lt_iff₀ hT0]
      linarith
    refine ⟨shF 0 ε kk ⟨u, 1 / 2⟩, ⟨⟨u, 1 / 2⟩, ⟨show (0 : ℝ) < 1 / 2 by norm_num, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      apply norm_lt_one_of
      show u ^ 2 + (1 / 2) ^ 2 < 1
      have : u ^ 2 < 1 / 4 := by
        have := abs_lt.1 hu2
        nlinarith
      linarith
    · apply Complex.ext
      · rw [aff_shF_re, hρε]
        show xb + t * u * Real.exp (kk * (1 / 2)) = z.re
        rw [hu]
        field_simp
        ring
      · rw [aff_shF_im]
        show ρ * (1 / 2) = z.im
        rw [hρ]
        ring

/-- **Every point off the rectangle lies in a fitting cap.** -/
theorem exists_fit_cap {v w : Word} (M : MatchChart v w) {p q h : ℝ} (hq : q < 0) (hh : 0 < h)
    (hW : ∀ z ∈ QuantumZipper.H, z ∉ rect p q h → z ∈ points M.W)
    (hI : ∀ x : ℝ, x ∉ Icc p q → x ∈ M.I) {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (hzE : z ∉ rect p q h) :
    ∃ x ρ ε k : ℝ, ∃ s : Side, 0 < ε ∧ CapFitsOn M s (tCap 0 ε k 1) x ρ ∧
      z ∈ aff x ρ '' points (tCap 0 ε k 1).inside := by
  have hz0 : 0 < z.im := hz
  by_cases hre : z.re ∈ Icc p q
  · have hzh : h < z.im := by
      by_contra hc
      push Not at hc
      exact hzE ⟨hre, ⟨by linarith, hc⟩⟩
    exact fit_above M hq hh hW hI hzh
  · rcases not_and_or.1 hre with hlt | hgt
    · push Not at hlt
      refine fit_beside M hW hI hz0 (D := p - z.re) (by linarith) fun r hr hm => ?_
      have := (abs_lt.1 hr).2
      linarith [hm.1]
    · push Not at hgt
      refine fit_beside M hW hI hz0 (D := z.re - q) (by linarith) fun r hr hm => ?_
      have := (abs_lt.1 hr).1
      linarith [hm.2]

theorem isOpen_aff_image {x ρ : ℝ} (hρ : 0 < ρ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (aff x ρ '' U) := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h1 := (Homeomorph.mulLeft₀ (ρ : ℂ) hρ').isOpenMap U hU
  have h2 := (Homeomorph.addRight (x : ℂ)).isOpenMap _ h1
  have e : aff x ρ '' U = (fun z => z + (x : ℂ)) '' ((fun z => (ρ : ℂ) * z) '' U) := by
    rw [image_image]
    rfl
  rw [e]
  exact h2

/-- **A countable family of fitting caps covers the buffered window.** -/
theorem exists_cap_cover {v w : Word} (M : MatchChart v w) {p q h : ℝ} (hq : q < 0) (hh : 0 < h)
    (hW : ∀ z ∈ QuantumZipper.H, z ∉ rect p q h → z ∈ points M.W)
    (hI : ∀ x : ℝ, x ∉ Icc p q → x ∈ M.I) :
    ∃ (ι : Type) (_ : Countable ι) (Cs : ι → Cap) (xs ρs : ι → ℝ) (ss : ι → Side),
      (∀ i, (Cs i).valid) ∧ (∀ i, CapFitsOn M (ss i) (Cs i) (xs i) (ρs i)) ∧
      ∀ z ∈ QuantumZipper.H, z ∉ rect p q h →
        ∃ i, ∃ q' ∈ points (Cs i).inside, z = aff (xs i) (ρs i) q' := by
  let S := {c : ℝ × ℝ × ℝ × ℝ × Side //
    0 < c.2.2.1 ∧ CapFitsOn M c.2.2.2.2 (tCap 0 c.2.2.1 c.2.2.2.1 1) c.1 c.2.1}
  let U : S → Set ℂ := fun c => aff c.1.1 c.1.2.1 '' points (tCap 0 c.1.2.2.1 c.1.2.2.2.1 1).inside
  have hU : ∀ c, IsOpen (U c) := fun c =>
    isOpen_aff_image c.2.2.pos (tCap 0 c.1.2.2.1 c.1.2.2.2.1 1).inside.isOpen
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  haveI := hTc.to_subtype
  refine ⟨T, inferInstance, fun i => tCap 0 i.1.1.2.2.1 i.1.1.2.2.2.1 1, fun i => i.1.1.1,
    fun i => i.1.1.2.1, fun i => i.1.1.2.2.2.2,
    fun i => tCap_valid i.1.2.1 one_pos (by simpa using i.1.2.1), fun i => i.1.2.2, ?_⟩
  intro z hz hzE
  obtain ⟨x, ρ, ε, k, s, hε, hfit, hmem⟩ := exists_fit_cap M hq hh hW hI hz hzE
  have hzU : z ∈ ⋃ c, U c := mem_iUnion.2 ⟨⟨(x, ρ, ε, k, s), hε, hfit⟩, hmem⟩
  rw [← hTU, mem_iUnion₂] at hzU
  obtain ⟨c, hcT, q', hq', hzq⟩ := hzU
  exact ⟨⟨c, hcT⟩, q', hq', hzq.symm⟩

end IGBlueprint.Lib.N6_4
