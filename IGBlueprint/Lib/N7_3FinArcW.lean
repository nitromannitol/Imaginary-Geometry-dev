import IGBlueprint.Lib.N7_3FinRem
import IGBlueprint.Lib.N7_3FinDone

/-!
# Node 7.3: the wall behind a completed curve

`arc_end`: the analysis of the end of a pass, for any last piece in any state.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N8_1Fin (bk)

theorem arc_end {k : ℝ} {s : Side} {u : Wall} (hk : 0 < k) {f θ : SphereMap} {P c : Curve}
    (h : Trav s f P) (hl : Last s θ c)
    {B : ℝ → ℝ} {J : Finset ℝ} (hJ : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, B z = B y)
    (hB : Hgt k s u (f ∘ θ) B)
    (hneg : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (f ∘ θ) (realPt y) ∉ s.opp.physicalRay →
      seen s u (f ∘ θ) y ≤ 0) {A : Curve} (hA : A = P.join (c.map f)) {R : Pocket}
    (hR : R = incident A s.opp.sign) :
      N9_8.ispec A s.opp.sign R ∧ Side1 s A R ∧ (rem s (u, bk R.chart)).valid ∧
      ∃ a c : ℝ, 0 < a ∧
        EqOn R.chart (f ∘ θ ∘ aff a c) (closure half) ∧
        ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
          (passWord k s (rem s (u, bk R.chart))).heights k y = B (a * y + c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.ext hl.walk hl.simple
  rw [hl.fin, h.emb.inf] at h3
  rw [← hA] at h1 h2 h3 h4
  obtain ⟨hsp, hr⟩ := side1_incident h2 h1 h3
  rw [← hR] at hsp hr
  have hr' : Side1 s (P.join (c.map f)) R := hA ▸ hr
  obtain ⟨a, d, ha, hd, he⟩ := retained_chart h hl hr'
  have hF : Hgt k s u ((f ∘ θ) ∘ aff a d) fun y => B (a * y + d) := by
    obtain ⟨S, hS, hS'⟩ := hneg
    exact hB.aff ha ⟨S, hS, fun z hz _ _ hn => hS' z hz hn⟩
  obtain ⟨S, hS, hSB⟩ := hF
  have hse : ∀ y, seen s u R.chart y = seen s u ((f ∘ θ) ∘ aff a d) y := fun y => seen_congr he y
  have hla : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne _) (lam_pos hk).ne'
  -- the exposed values
  have hexp : ∀ r, 0 < r → s.sign * r ∉ S →
      B (a * (s.sign * r) + d) = s.sign * lam k * (seen s u R.chart (s.sign * r) - 1) := by
    intro r hr0 hrS
    have h5 : ((f ∘ θ) ∘ aff a d) (realPt (s.sign * r)) ∉ s.opp.physicalRay := by
      intro hm
      have h6 : 0 ≤ s.sign * (s.sign * r) := by
        rw [← mul_assoc, sign_sq, one_mul]
        exact hr0.le
      have h7 := hr.right h6
      rw [he (realPt_mem _)] at h7
      exact disjoint_left.1 hr.walk.off h7 hm
    rw [hse]
    exact (hSB _ hrS).2.1 h5
  -- the wall
  set G : ℝ → ℝ := fun r => 1 + B (a * (s.sign * r) + d) / (s.sign * lam k) with hG
  set e : ℝ → ℝ := fun r => a * (s.sign * r) + d with hedef
  have hei : Function.Injective e := fun x y hxy => by
    simp only [hedef] at hxy
    exact mul_left_cancel₀ (sign_ne s) (mul_left_cancel₀ ha.ne' (add_right_cancel hxy))
  have hec : Continuous e := by fun_prop
  have hJf : (e ⁻¹' (J : Set ℝ)).Finite := J.finite_toSet.preimage hei.injOn
  have hGe : ∀ r, 0 < r → s.sign * r ∉ S → G r = seen s u R.chart (s.sign * r) := by
    intro r hr0 hrS
    simp only [hG]
    rw [hexp r hr0 hrS, mul_div_cancel_left₀ _ hla]
    ring
  obtain ⟨w, hw1, hw2, -, hw4⟩ := exists_wall hJf.toFinset G (by
    intro y _ hy
    have h5 : e y ∉ J := by simpa using hy
    have h6 := hec.continuousAt.eventually (hJ (e y) h5)
    filter_upwards [h6] with z hz
    simp only [hG]
    rw [show a * (s.sign * z) + d = e z from rfl, hz])
  have hSf : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
    hS.preimage fun x _ y _ hxy => mul_left_cancel₀ (sign_ne s) hxy
  have hdes : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), w.val r = seen s u R.chart (s.sign * r) := by
    have h5 : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ e ⁻¹' (J : Set ℝ) ∪
        (fun r : ℝ => s.sign * r) ⁻¹' S :=
      measure_eq_zero_iff_ae_notMem.1 ((hJf.union hSf).measure_zero _)
    filter_upwards [ae_restrict_of_ae h5, ae_restrict_mem measurableSet_Ioi] with r hr1 hr2
    rw [mem_union, not_or] at hr1
    rw [hw4 r hr2 (by simpa using hr1.1), hGe r hr2 hr1.2]
  rw [← rem_of hr.emb hw1 hw2 hdes]
  refine ⟨hsp, hr, hw1, a, d, ha, he, ?_⟩
  -- the word of the wall
  refine ⟨insert 0 (({y | ∃ m ∈ w.steps, m.1 = |y|} ∪ S) ∪ (fun y => a * y + d) ⁻¹' (J : Set ℝ)),
    (((finite_steps _).union hS).union (finite_aff ha J.finite_toSet)).insert 0, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_union, not_or] at hy
  obtain ⟨hy0, ⟨hy1, hy2⟩, hy4⟩ := hy
  obtain ⟨h5, h6⟩ := passWord_heights (k := k) (s := s) hw1 hy0 fun m hm e => hy1 ⟨m, hm, e⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne s) hy0) with hs | hs
  · rw [h6 hs]
    refine ((hSB y hy2).1 ?_).symm
    rw [show ((f ∘ θ) ∘ aff a d) (realPt y) = R.chart (realPt y) from (he (realPt_mem y)).symm]
    have h7 : R.chart (realPt y) ∈ R.base :=
      ⟨_, ⟨y, by rw [hr.side]; show 0 < s.opp.sign * y; rw [sign_opp]; linarith, rfl⟩, rfl⟩
    rwa [hr.base] at h7
  · have h7 : s.sign * |y| = y := by
      cases hside : s
      · rw [hside] at hs
        simp only [Side.sign, neg_mul, one_mul] at hs ⊢
        rw [abs_of_neg (by linarith), neg_neg]
      · rw [hside] at hs
        simp only [Side.sign, one_mul] at hs ⊢
        exact abs_of_pos hs
    have h8 : 0 < |y| := abs_pos.2 hy0
    have h10 : w.val |y| = G |y| := hw4 _ h8 (by simpa [hedef, h7] using hy4)
    rw [h5 hs, h10, hGe _ h8 (by rwa [h7])]
    have h11 := hexp |y| h8 (by rwa [h7])
    rw [h7] at h11 ⊢
    exact h11.symm

/-! ### The chart of a factor -/

end IGBlueprint.Lib.N7_3Fin
