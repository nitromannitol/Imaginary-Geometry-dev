import IGBlueprint.Lib.N14_1FinTrcFwdBrg
import IGBlueprint.Lib.N14_1FinTrcTrfArc
import IGBlueprint.Lib.N67_2FinSep
import IGBlueprint.Lib.N48_2FinIvl

/-!
# Charts of the half plane which fix `0` and `∞`

`Och φ C`: `φ` is an embedding of the closed half plane, it fixes `0` and `∞`, and the points of the real line which it takes into the open half plane go to the
closed set `C`, which does not contain `0`, `∞`. Then `φ` keeps the two rays (`Och.sign`) and is increasing on the line, at all points with real values (`Och.mono`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

variable {φ : SphereMap} {C : Set Sph}

/-- A chart of the half plane, with some cuts in the closed set `C`, which fixes `0` and `∞`. -/
structure Och (φ : SphereMap) (C : Set Sph) : Prop where
  cht : Cht φ
  zero : φ (pt 0) = pt 0
  top : φ pole = pole
  cl : IsClosed C
  n0 : pt 0 ∉ C
  np : pole ∉ C
  bd : ∀ y : ℝ, φ (realPt y) ∈ half → φ (realPt y) ∈ C

namespace Och

theorem ne_pole (h : Och φ C) {p : Sph} (hp : p ∈ closure half) (hn : p ≠ pole) : φ p ≠ pole := fun e =>
  hn (h.cht.inj hp N17_2Chart.pole_mem (e.trans h.top.symm))

/-- A point of the line goes to a real point or to `C`. -/
theorem real_or (h : Och φ C) (y : ℝ) : (∃ r, φ (realPt y) = realPt r) ∨ φ (realPt y) ∈ C := by
  rcases half_cases (h.cht.maps (real_closed y)) with h1 | h1 | h1
  · exact .inr (h.bd y h1)
  · exact absurd h1 (h.ne_pole (real_closed y) (OnePoint.coe_ne_infty _))
  · exact .inl h1

theorem near_real (h : Och φ C) : ∃ ε > 0, ∀ y : ℝ, |y| < ε → ∃ r, φ (realPt y) = realPt r := by
  have h1 : ContinuousAt (fun y : ℝ => φ (realPt y)) 0 := by
    refine ContinuousWithinAt.continuousAt (s := univ) ?_ univ_mem
    exact (h.cht.cont _ (real_closed 0)).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt fun y _ => real_closed y
  have h2 : ∀ᶠ y : ℝ in 𝓝 0, φ (realPt y) ∈ Cᶜ := h1.eventually (h.cl.isOpen_compl.mem_nhds (by
    show φ (realPt 0) ∉ C
    rw [realPt_zero, h.zero]; exact h.n0))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  exact ⟨ε, hε, fun y hy => (h.real_or y).resolve_right (h3 (by rwa [Real.dist_eq, sub_zero]))⟩

/-- **The chart is increasing near `0`** (reflection principle). -/
theorem ref (h : Och φ C) : ∃ y r : ℝ, 0 < y ∧ 0 < r ∧ φ (realPt y) = realPt r := by
  obtain ⟨ε, hε, h1⟩ := h.near_real
  have hlim : ∀ x ∈ Ioo (-ε) ε, ∀ r : ℝ, φ (realPt x) = realPt r → Tendsto (localCoord φ) (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := fun x _ r e => by
    have h2 : Tendsto (fun z : ℂ => φ (pt z)) (𝓝[H] (x : ℂ)) (𝓝 (φ (realPt x))) :=
      (h.cht.cont _ (real_closed x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩⟩)
    rw [e] at h2
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp h2
  have hal : N48_2Fin.Along (localCoord φ) (Ioo (-ε) ε) := by
    refine ⟨h.cht.diff, h.cht.injH, h.cht.mapsH, fun x hx => ?_, fun x hx h2 => ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
      have hsh : ∀ {w : ℂ}, w ∈ halfDisk r → w + (x : ℂ) ∈ H := fun hw => N43_5Fin.shift_mem hw.1 x
      refine ⟨r, hr, hr, h.cht.diff.comp (differentiableOn_id.add_const _) fun w hw => hsh hw,
        fun w hw v hv e => add_right_cancel (h.cht.injH (hsh hw) (hsh hv) e), fun w hw => h.cht.mapsH (hsh hw), fun y hy K hC hCc => ?_⟩
      have hy' : y + x ∈ Ioo (-ε) ε := hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hy)
      obtain ⟨r', hr'⟩ := h1 _ (abs_lt.2 hy')
      have h3 : Tendsto (fun w : ℂ => w + (x : ℂ)) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hsh hw⟩
        have h2 : Continuous fun w : ℂ => w + (x : ℂ) := by fun_prop
        rw [Complex.ofReal_add]
        exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
      refine ((hlim _ hy' r' hr').comp h3).eventually (hCc.isClosed.isOpen_compl.mem_nhds fun h4 => ?_)
      have h5 : (0 : ℝ) < (r' : ℂ).im := hC h4
      rw [Complex.ofReal_im] at h5; exact lt_irrefl _ h5
    · have := N43_5Fin.Two.neBot x
      obtain ⟨r, hr⟩ := h1 x (abs_lt.2 hx)
      exact not_tendsto_nhds_of_tendsto_atTop h2 _ (hlim x hx r hr).norm
  obtain ⟨p, α, -, -, hpm, hp⟩ := N48_2Fin.exists_ivl hal
  have hv : ∀ x ∈ Ioo (-ε) ε, φ (realPt x) = realPt (p x) := fun x hx => by
    have := N43_5Fin.Two.neBot x
    obtain ⟨r, hr⟩ := h1 x (abs_lt.2 hx)
    have h2 := tendsto_nhds_unique (hlim x hx r hr) ((hp x hx).1.mono_right nhdsWithin_le_nhds)
    rw [hr]; exact congrArg pt h2
  have i0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have i1 : ε / 2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have p0 : p 0 = 0 := by
    have h2 := hv 0 i0
    rw [realPt_zero, h.zero, ← realPt_zero] at h2
    exact (realPt_inj h2).symm
  exact ⟨ε / 2, p (ε / 2), by linarith, by rw [← p0]; exact hpm i0 i1 (by linarith), hv _ i1⟩

/-- A stretch of the line and a disjoint half line: the images do not interlace. -/
theorem icross (h : Och φ C) {u v w σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : ∀ x ∈ Icc u v, ∀ t, w ≤ t → σ * t ≠ x) {x₁ x₂ t a y b : ℝ}
    (h1 : x₁ ∈ Icc u v) (h2 : x₂ ∈ Icc u v) (h3 : w ≤ t) (e1 : φ (realPt x₁) = realPt a) (e2 : φ (realPt x₂) = realPt b)
    (e3 : φ (realPt (σ * t)) = realPt y) (hay : a < y) (hyb : y < b) : False := by
  have cr : Continuous fun x : ℝ => realPt x := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have c1 : ContinuousOn (fun x : ℝ => φ (realPt x)) univ := h.cht.cont.comp cr.continuousOn fun x _ => real_closed x
  have np : ∀ x : ℝ, φ (realPt x) ≠ pole := fun x => h.ne_pole (real_closed x) (OnePoint.coe_ne_infty _)
  have c2 : Continuous fun t : ℝ => σ * t := by fun_prop
  refine N67_2Fin.no_cross (M := (fun x : ℝ => φ (realPt x)) '' Icc u v) (S := (fun t : ℝ => φ (realPt (σ * t))) '' Ici w)
    (isCompact_Icc.image_of_continuousOn (c1.mono (subset_univ _))).isClosed (isPreconnected_Icc.image _ (c1.mono (subset_univ _)))
    ?_ ?_ (isPreconnected_Ici.image _ (c1.comp c2.continuousOn fun _ _ => mem_univ _)) ?_ ?_ ?_ ?_ ⟨x₁, h1, e1⟩ ⟨x₂, h2, e2⟩ ⟨t, h3, e3⟩ hay hyb
  · rintro _ ⟨x, _, rfl⟩; exact h.cht.maps (real_closed x)
  · rintro ⟨x, _, e⟩; exact np x e
  · rintro _ ⟨x, _, rfl⟩; exact h.cht.maps (real_closed _)
  · rintro ⟨x, _, e⟩; exact np _ e
  · have h4 : Tendsto (fun x : ℝ => realPt (σ * x)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => real_closed _⟩
      refine tendsto_map'_iff.1 (OnePoint.tendsto_coe_infty.mono_left ?_)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      refine tendsto_atTop_mono (fun x => ?_) tendsto_id
      rcases hσ with rfl | rfl <;> simp [le_abs_self]
    have h5 := (h.cht.cont _ N17_2Chart.pole_mem).tendsto.comp h4
    rw [h.top] at h5
    exact mem_closure_of_tendsto h5 (eventually_ge_atTop w |>.mono fun x hx => ⟨x, hx, rfl⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨x, hx, e⟩
    exact hd x hx s hs (realPt_inj (h.cht.inj (real_closed _) (real_closed _) e)).symm

theorem inj_real (h : Och φ C) {x y r : ℝ} (h1 : φ (realPt x) = realPt r) (h2 : φ (realPt y) = realPt r) : x = y :=
  realPt_inj (h.cht.inj (real_closed _) (real_closed _) (h1.trans h2.symm))

theorem zero' (h : Och φ C) : φ (realPt 0) = realPt 0 := by rw [realPt_zero, h.zero]

theorem pos_iff (h : Och φ C) {y r : ℝ} (e : φ (realPt y) = realPt r) : (0 < y → 0 < r) ∧ (y < 0 → r < 0) := by
  obtain ⟨y', r', a1, a2, a3⟩ := h.ref
  have h0 : y ≠ 0 → r ≠ 0 := fun hy hr => hy (h.inj_real (hr ▸ e) h.zero')
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hr : r < 0 := lt_of_le_of_ne (not_lt.1 hn) (h0 hy.ne')
    rcases le_total y' y with h1 | h1
    · exact h.icross (σ := -1) (u := y') (v := y) (w := 0) (.inr rfl) (fun x hx t ht => by have := hx.1; intro h; linarith) ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩
        (le_refl (0 : ℝ)) e a3 (by rw [mul_zero]; exact h.zero') hr a2
    · exact h.icross (σ := -1) (u := y) (v := y') (w := 0) (.inr rfl) (fun x hx t ht => by have := hx.1; intro h; linarith) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩
        (le_refl (0 : ℝ)) e a3 (by rw [mul_zero]; exact h.zero') hr a2
  · by_contra hn
    have hr : 0 < r := lt_of_le_of_ne (not_lt.1 hn) (h0 hy.ne).symm
    rcases lt_trichotomy r r' with h1 | h1 | h1
    · exact h.icross (σ := -1) (u := 0) (v := y') (w := -y) (.inr rfl) (fun x hx t ht => by have := hx.1; intro h; linarith) ⟨le_rfl, a1.le⟩ ⟨a1.le, le_rfl⟩
        (le_refl (-y)) h.zero' a3 (by rw [show -1 * -y = y by ring]; exact e) hr h1
    · subst h1; have := h.inj_real e a3; linarith
    · exact h.icross (σ := 1) (u := y) (v := 0) (w := y') (.inl rfl) (fun x hx t ht => by have := hx.2; intro h; linarith) ⟨hy.le, le_rfl⟩ ⟨le_rfl, hy.le⟩
        (le_refl y') h.zero' e (by rw [one_mul]; exact a3) a2 h1

/-- **The chart keeps the two rays.** -/
theorem sign (h : Och φ C) {j : Side} {y r : ℝ} (hy : y ∈ j.ray) (e : φ (realPt y) = realPt r) : r ∈ j.ray := by
  cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
  · have := (h.pos_iff e).2 (by linarith); linarith
  · have := (h.pos_iff e).1 (by linarith); linarith

/-- **The chart is increasing on each ray**, at the points with real values. -/
theorem mono (h : Och φ C) {j : Side} {y y' r r' : ℝ} (hy : y ∈ j.ray) (hy' : y' ∈ j.ray) (e : φ (realPt y) = realPt r) (e' : φ (realPt y') = realPt r')
    (hlt : |y| < |y'|) : |r| < |r'| := by
  have hr := h.sign hy e
  have hr' := h.sign hy' e'
  by_contra hn
  have hne : r ≠ r' := fun h1 => by subst h1; rw [h.inj_real e e'] at hlt; exact lt_irrefl _ hlt
  cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy hy' hr hr'
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt hn
    have h1 : r < r' := lt_of_le_of_ne (by linarith) hne
    exact h.icross (σ := -1) (u := y) (v := 0) (w := -y') (.inr rfl) (fun x hx t ht => by have := hx.1; intro h; linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (le_refl (-y')) e h.zero' (by rw [show -1 * -y' = y' by ring]; exact e') h1 (by linarith)
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hlt hn
    have h1 : r' < r := lt_of_le_of_ne (by linarith) hne.symm
    exact h.icross (σ := 1) (u := 0) (v := y) (w := y') (.inl rfl) (fun x hx t ht => by have := hx.2; intro h; linarith) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (le_refl y') h.zero' e (by rw [one_mul]; exact e') (by linarith) h1

theorem mono_iff (h : Och φ C) {j : Side} {y y' r r' : ℝ} (hy : y ∈ j.ray) (hy' : y' ∈ j.ray) (e : φ (realPt y) = realPt r) (e' : φ (realPt y') = realPt r') :
    |r| ≤ |r'| ↔ |y| ≤ |y'| :=
  ⟨fun h1 => not_lt.1 fun h2 => (h.mono hy' hy e' e h2).not_ge h1, fun h1 => by
    rcases h1.eq_or_lt with h2 | h2
    · have : y = y' := by
        cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy hy'
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h2; linarith
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h2; linarith
      subst this
      rw [realPt_inj (e.symm.trans e')]
    · exact (h.mono hy hy' e e' h2).le⟩

end Och
end IGBlueprint.Lib.N14_1FinTrcPok
