import IGBlueprint.Lib.N11_4SqqPln
import IGBlueprint.Lib.N11_4TfrLft
import IGBlueprint.Lib.N11_4ScwFrt

/-! # Node 11.4, the middle of a walk, `SealStep`: a gate at the wall below the path (plane topology)

`Sit.off`: a rectangle off the wall and the path with one rail on the wall, below a point of the path, does not meet the domain `R`, if the path does not run along the
wall on the boundary of `R` (`thin`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqq
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_4Scw (long inner_conn withRails_sub_long)
open IGBlueprint.Lib.N11_4Tfr (exists_lift lifts_closure)

variable {t : Side} {φ f : SphereMap} {V R : Region} {W X P Z : Set Sph} {g : ℂ → Sph}

/-- The small copy of the strip at the point `x` of the rail `c`. -/
def sm (x ε : ℝ) (up : Bool) (z : ℂ) : ℂ := ⟨x + ε * z.re, if up then 1 - ε * z.im else ε * z.im⟩

theorem sm_cont (x ε : ℝ) (b : Bool) : Continuous (sm x ε b) := by
  have h : sm x ε b = fun z => ((x + ε * z.re : ℝ) : ℂ) + ((if b then 1 - ε * z.im else ε * z.im : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [sm]
  rw [h]
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem sm_inj {x ε : ℝ} (h : ε ≠ 0) (b : Bool) : Function.Injective (sm x ε b) := fun z w e => by
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp only [sm] at h1 h2
  refine Complex.ext (mul_left_cancel₀ h (by linarith)) (mul_left_cancel₀ h ?_)
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 <;> linarith

theorem rect_sub : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- **The gate does not meet the domain.** -/
theorem Sit.off (S : Sit t φ V W X P R) (hf : Extended f half R) (hZ : IsOpen Z) (hX : IsClosed X) (hfar : f pole ∉ Z)
    (thin : ∀ v w : ℝ, v < w → (∀ r ∈ Ioo v w, f (realPt r) ∈ Z) → ∃ r ∈ Ioo v w, f (realPt r) ∉ P ∩ W)
    (hW : W ⊆ closure V) (line : ∀ p ∈ W ∩ Z, p ∉ half) (apart : ∀ p ∈ W ∩ X, p = pt 0 ∨ p = pole)
    (low : ∀ p ∈ W ∩ Z, p ∉ P → ∃ r l : ℝ, 0 < t.sign * r ∧ t.sign * r < t.sign * l ∧ φ (realPt r) = p ∧ φ (realPt l) ∈ P)
    (gc : ContinuousOn g long) (gi : InjOn g long) (b : Bool) (rail : ∀ x ∈ Icc (-4 : ℝ) 4, g ⟨x, if b then 1 else 0⟩ ∈ W ∩ Z)
    (ins : ∀ p ∈ N11_4Scw.inner, g p ∈ half \ (W ∪ P)) : Disjoint (g '' N11_4Scw.inner) R := by
  by_contra hne
  obtain ⟨e, he, heR⟩ := not_disjoint_iff.1 hne
  have hRo : IsOpen R := hf.1.2.1.1
  have hRV : R ⊆ half \ (W ∪ X ∪ P) := N11_4Ssn.comp_sub S.region
  have hRh : R ⊆ half := fun p hp => (hRV hp).1
  have hVo : IsOpen V := S.chart.1.2.1.1
  -- a rail point which is no end
  let c : ℝ → ℂ := fun x => ⟨x, if b then 1 else 0⟩
  have cl : ∀ x ∈ Icc (-4 : ℝ) 4, c x ∈ long := fun x hx => ⟨abs_le.2 hx, by cases b <;> simp [c]⟩
  have ci : ∀ {x y : ℝ}, x ∈ Icc (-4 : ℝ) 4 → y ∈ Icc (-4 : ℝ) 4 → g (c x) = g (c y) → x = y := fun hx hy e =>
    congrArg Complex.re (gi (cl _ hx) (cl _ hy) e)
  obtain ⟨x, hx, h0, h1⟩ : ∃ x ∈ Ioo (-4 : ℝ) 4, g (c x) ≠ pt 0 ∧ g (c x) ≠ pole := by
    by_contra hn
    push Not at hn
    have k : ∀ x ∈ Ioo (-4 : ℝ) 4, g (c x) = pt 0 ∨ g (c x) = pole := fun x hx => or_iff_not_imp_left.2 (hn x hx)
    have m0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
    have m1 : (1 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
    have m2 : (2 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
    have d : ∀ {x y : ℝ}, x ∈ Ioo (-4 : ℝ) 4 → y ∈ Ioo (-4 : ℝ) 4 → g (c x) = g (c y) → x = y := fun hx hy =>
      ci (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    rcases k 0 m0 with a0 | a0 <;> rcases k 1 m1 with a1 | a1 <;> rcases k 2 m2 with a2 | a2 <;>
      first
      | exact absurd (d m0 m1 (a0.trans a1.symm)) (by norm_num)
      | exact absurd (d m0 m2 (a0.trans a2.symm)) (by norm_num)
      | exact absurd (d m1 m2 (a1.trans a2.symm)) (by norm_num)
  have hxl := cl x (Ioo_subset_Icc_self hx)
  have hp := rail x (Ioo_subset_Icc_self hx)
  -- a half disc there in the lane
  have hO : IsOpen (Z ∩ Xᶜ) := hZ.inter hX.isOpen_compl
  have hpO : g (c x) ∈ Z ∩ Xᶜ := ⟨hp.2, fun h => (apart _ ⟨hp.1, h⟩).elim h0 h1⟩
  obtain ⟨T, hT, hT', hc, hh⟩ := N11_4.half_local (q := g (c x)) (s := Z ∩ Xᶜ) (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO))
  have hTV : T ⊆ V := by
    obtain ⟨O, hO, hqO, hs⟩ := mem_nhdsWithin.1 hT'
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 (hW hp.1) O hO hqO
    refine N11_4Ssn.comp_max S.comp hc (fun p hp => ⟨hh hp, fun h => h.elim (fun h => line p ⟨h, (hT hp).1⟩ (hh hp)) (hT hp).2⟩) ⟨r, hs ⟨hr, S.sub hr'⟩, hr'⟩
  -- a small copy of the strip goes there
  obtain ⟨U, hU, hUT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hT'
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, Metric.ball (c x) ε ∩ long ⊆ g ⁻¹' U := Metric.mem_nhdsWithin_iff.1 ((gc _ hxl).preimage_mem_nhdsWithin hU)
  obtain ⟨η, hη, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 5 * η < ε ∧ 4 * η < 4 - x ∧ 4 * η < x + 4 := by
    refine ⟨min (1/2) (min (ε / 6) (min ((4 - x) / 5) ((x + 4) / 5))), ?_, ?_, ?_, ?_, ?_⟩
    · have := hx.1; have := hx.2
      exact lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · have := (min_le_right (1/2 : ℝ) (min (ε / 6) (min ((4 - x) / 5) ((x + 4) / 5)))).trans (min_le_left _ _)
      linarith
    · have := ((min_le_right (1/2 : ℝ) (min (ε / 6) (min ((4 - x) / 5) ((x + 4) / 5)))).trans (min_le_right _ _)).trans (min_le_left _ _)
      have := hx.2; linarith
    · have := ((min_le_right (1/2 : ℝ) (min (ε / 6) (min ((4 - x) / 5) ((x + 4) / 5)))).trans (min_le_right _ _)).trans (min_le_right _ _)
      have := hx.1; linarith
  have sl : ∀ z ∈ withRails, sm x η b z ∈ long := fun z hz => by
    obtain ⟨a1, a2⟩ := abs_lt.1 hz.1
    have b1 := mul_lt_mul_of_pos_left a1 hη
    have b2 := mul_lt_mul_of_pos_left a2 hη
    have b3 := mul_le_mul_of_nonneg_left hz.2.2 hη.le
    have b4 := mul_nonneg hη.le hz.2.1
    refine ⟨abs_le.2 ⟨by simp only [sm]; linarith, by simp only [sm]; linarith⟩, ?_⟩
    cases b <;> simp only [sm, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith
  have si : ∀ z ∈ rect, sm x η b z ∈ N11_4Scw.inner := fun z hz => by
    refine ⟨sl z (rect_sub hz), ?_⟩
    have b3 := mul_lt_mul_of_pos_left hz.2.2 hη
    have b4 := mul_pos hη hz.2.1
    cases b <;> simp only [sm, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith
  have sb : ∀ z ∈ withRails, sm x η b z ∈ Metric.ball (c x) ε := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(sm x η b z - c x).re| = η * |z.re| := by
      rw [Complex.sub_re]; show |x + η * z.re - x| = _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
    have e2 : |(sm x η b z - c x).im| = η * z.im := by
      rw [Complex.sub_im]
      cases b <;> simp only [sm, c, Bool.false_eq_true, ite_true, ite_false]
      · rw [sub_zero, abs_of_nonneg (mul_nonneg hη.le hz.2.1)]
      · rw [show 1 - η * z.im - 1 = -(η * z.im) by ring, abs_neg, abs_of_nonneg (mul_nonneg hη.le hz.2.1)]
    rw [e1, e2]
    have := mul_lt_mul_of_pos_left hz.1 hη
    have := mul_le_mul_of_nonneg_left hz.2.2 hη.le
    linarith
  set q : ℂ → Sph := g ∘ sm x η b with hq
  have qc : ContinuousOn q withRails := gc.comp (sm_cont _ _ _).continuousOn sl
  have qT : MapsTo q rect T := fun z hz => hUT ⟨hε' ⟨sb z (rect_sub hz), sl z (rect_sub hz)⟩, (ins _ (si z hz)).1⟩
  have rc : IsPreconnected rect := by
    have : rect = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
      ext z; exact ⟨fun h => ⟨abs_lt.1 h.1, h.2⟩, fun h => ⟨abs_lt.2 h.1, h.2⟩⟩
    rw [this]
    exact (((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected
  -- so it goes into the domain
  have qR : MapsTo q rect R := by
    have := S.meets_sub (inner_conn.image g (gc.mono fun _ h => h.1)) (by rintro _ ⟨p, hp, rfl⟩; exact ins p hp) ⟨e, he, heR⟩
      (rc.image q (qc.mono rect_sub)) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, si z hz, rfl⟩) (by rintro _ ⟨z, hz, rfl⟩; exact hTV (qT hz))
    exact fun z hz => this ⟨z, hz, rfl⟩
  obtain ⟨G, LG⟩ := exists_lift hf hRh qc qR
  -- its rail lies on the line
  have rw_ : ∀ y ∈ Ioo (-4 : ℝ) 4, (⟨y, 0⟩ : ℂ) ∈ withRails := fun y hy => ⟨abs_lt.2 hy, le_rfl, zero_le_one⟩
  have qr : ∀ y ∈ Ioo (-4 : ℝ) 4, q ⟨y, 0⟩ ∈ W ∩ Z := fun y hy => by
    have h2 := sl _ (rw_ y hy)
    have h3 := rail (x + η * y) (abs_le.1 h2.1)
    have : sm x η b ⟨y, 0⟩ = ⟨x + η * y, if b then 1 else 0⟩ := by cases b <;> simp [sm]
    show g (sm x η b ⟨y, 0⟩) ∈ _
    rw [this]; exact h3
  have Ge : ∀ y ∈ Ioo (-4 : ℝ) 4, f (G ⟨y, 0⟩) = q ⟨y, 0⟩ := fun y hy => LG.eq (rw_ y hy)
  have fm : ∀ p ∈ half, f p ∈ R := fun p hp => hf.1.2.2.1.mapsTo hp
  have Gl : ∀ y ∈ Ioo (-4 : ℝ) 4, G ⟨y, 0⟩ ≠ pole ∧ G ⟨y, 0⟩ = realPt (value (G ⟨y, 0⟩)).re := fun y hy => by
    have h2 := lifts_closure LG (rw_ y hy)
    have h3 : G ⟨y, 0⟩ ∉ half := fun h => (hRV (fm _ h)).2 (Or.inl (Or.inl (by rw [Ge y hy]; exact (qr y hy).1)))
    have h4 : G ⟨y, 0⟩ ≠ pole := fun h => hfar (by rw [← h, Ge y hy]; exact (qr y hy).2)
    obtain ⟨r, hr⟩ := (two_cases h2 h3).resolve_left h4
    exact ⟨h4, by rw [hr]; rfl⟩
  set ρ : ℝ → ℝ := fun y => (value (G ⟨y, 0⟩)).re with hρ
  have kc : Continuous fun y : ℝ => (⟨y, 0⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨y, 0⟩ : ℂ)) = Complex.ofReal := by funext y; rfl
    rw [this]; exact Complex.continuous_ofReal
  have ρc : ContinuousOn ρ (Ioo (-4) 4) := Complex.continuous_re.comp_continuousOn
    (value_cont.comp (LG.cont.comp kc.continuousOn rw_) fun y hy => (Gl y hy).1)
  have m0 : (0 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  have m1 : (1 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
  have ne : ρ 0 ≠ ρ 1 := fun h => by
    have h2 : q ⟨0, 0⟩ = q ⟨1, 0⟩ := by
      rw [← Ge 0 m0, ← Ge 1 m1, (Gl 0 m0).2, (Gl 1 m1).2]; exact congrArg (fun r => f (realPt r)) h
    have h3 := sm_inj hη.ne' b (gi (sl _ (rw_ 0 m0)) (sl _ (rw_ 1 m1)) h2)
    exact zero_ne_one (congrArg Complex.re h3)
  have sub01 : uIcc (0 : ℝ) 1 ⊆ Ioo (-4) 4 := by
    rw [uIcc_of_le zero_le_one]; exact fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have cov : ∀ r ∈ uIcc (ρ 0) (ρ 1), ∃ y ∈ Ioo (-4 : ℝ) 4, f (realPt r) = q ⟨y, 0⟩ := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := intermediate_value_uIcc (ρc.mono sub01) hr
    exact ⟨y, sub01 hy, by rw [← Ge y (sub01 hy), (Gl y (sub01 hy)).2]⟩
  -- a point of it is off the path
  obtain ⟨r, hr, hn⟩ := thin (min (ρ 0) (ρ 1)) (max (ρ 0) (ρ 1)) (min_lt_max.2 ne) fun r hr => by
    obtain ⟨y, hy, e⟩ := cov r (Ioo_subset_Icc_self hr)
    rw [e]; exact (qr y hy).2
  obtain ⟨y, hy, e'⟩ := cov r (Ioo_subset_Icc_self hr)
  have hw : f (realPt r) ∈ W ∩ Z := e' ▸ qr y hy
  obtain ⟨r', l, a1, a2, a3, a4⟩ := low _ hw fun h => hn ⟨h, hw.1⟩
  refine S.no_link a1 a2 a4 (by rw [a3]; exact fun h => hn ⟨h, hw.1⟩) ?_
  rw [a3]
  exact ((hf.2 _ (realPt_mem r)).mono subset_closure).mem_closure (realPt_mem r) fm

end IGBlueprint.Lib.N11_4Sqq
