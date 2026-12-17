import IGBlueprint.Lib.N4_5D

/-!
# Node 6.6, part 1: a simple half chord has record order

`rec_of_simple`: a simple curve in `closure half` from `0` to `pole` visits the real line in record
order (`N4_5D.Rec`): later real visits on one side are farther out.

Proof. If `c` visits `a` at time `u` and then `b` at time `v > u`, on the same side with
`|b| < |a|`, the part of `c` before `u` has an excursion in `ℍ` over `b`: from a real point `x₁`
on the side of `0` to a real point `x₂` on the side of `a`, off the real line in between. With its
reflection and the real segment `[x₁, x₂]` it is a θ-curve, and the open segment, which contains
`b`, lies inside the reflected Jordan curve (`exists_arcInt_subset_jordanIn`; the other two cases
are excluded by the half-planes). The part of `c` after `v` misses that Jordan curve and is
unbounded, so `b` lies outside: a contradiction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N6_6Rec

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- A Jordan curve in the closed upper half plane has the open lower half plane outside. -/
theorem lower_out {K : Set ℂ} (hsub : ∀ z ∈ K, 0 ≤ z.im) :
    {z : ℂ | z.im < 0} ⊆ jordanOut K := by
  refine subset_jordanOut_of_not_isBounded (convex_halfSpace_im_lt 0).isPreconnected
    (fun z hz hzK => absurd hz (not_lt.2 (hsub z hzK))) ?_
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hm : ((-(|R| + 1) : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | z.im < 0} := by
    show ((((-(|R| + 1)) : ℝ) : ℂ) * Complex.I).im < 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [abs_nonneg R]
  have := mem_closedBall_zero_iff.1 (hR hm)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith [abs_nonneg R])] at this
  linarith [le_abs_self R]

/-- A Jordan curve in the closed lower half plane has the open upper half plane outside. -/
theorem upper_out {K : Set ℂ} (hsub : ∀ z ∈ K, z.im ≤ 0) :
    {z : ℂ | 0 < z.im} ⊆ jordanOut K := by
  refine subset_jordanOut_of_not_isBounded (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz hzK => absurd hz (not_lt.2 (hsub z hzK))) ?_
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hm : (((|R| + 1) : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | 0 < z.im} := by
    show (((((|R| + 1)) : ℝ) : ℂ) * Complex.I).im > 0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith [abs_nonneg R]
  have := mem_closedBall_zero_iff.1 (hR hm)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [abs_nonneg R])] at this
  linarith [le_abs_self R]

variable {c : Curve}

section Chord

variable (hs : c.Simple) (h1 : c.run 1 = pole) (hin : c.trace ⊆ closure half)

include hs h1 in
theorem run_ne_pole {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : c.run t ≠ pole := fun he =>
  ht.2.ne (hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (he.trans h1.symm))

include hs h1 in
theorem continuousOn_g : ContinuousOn (N4_5B.g c) (Ico 0 1) := fun _ ht =>
  ((N4_5.continuousAt_value (run_ne_pole hs h1 ht)).comp
    (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

include hs h1 in
theorem pt_g {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pt (N4_5B.g c t) = c.run t :=
  N4_5.pt_value' (run_ne_pole hs h1 ht)

include hs h1 in
theorem g_inj : InjOn (N4_5B.g c) (Ico 0 1) := fun t ht t' ht' he => by
  have : c.run t = c.run t' := by rw [← pt_g hs h1 ht, ← pt_g hs h1 ht', he]
  exact hs ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ this

include hs h1 hin in
theorem im_g_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ (N4_5B.g c t).im := by
  have h := hin ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  rw [← pt_g hs h1 ht] at h
  exact N1_1.mem_closure_half h

theorem g_real {t x : ℝ} (ht : c.run t = realPt x) : N4_5B.g c t = x := by
  unfold N4_5B.g; rw [ht]; rfl

include hs h1 in
/-- The values after time `v` are unbounded. -/
theorem not_bounded_after {v : ℝ} (hv : v < 1) : ¬ IsBounded (N4_5B.g c '' Ico v 1) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hC : IsClosed (pt '' closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
  have hlim : Tendsto c.run (𝓝[<] 1) (𝓝 (c.run 1)) :=
    ((N17_2Window.continuous_run c).tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), c.run t ∈ pt '' closedBall (0 : ℂ) R := by
    filter_upwards [Ioo_mem_nhdsLT (max_lt (show (0 : ℝ) < 1 by norm_num) hv)] with t ht
    have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
    exact ⟨N4_5B.g c t, hR ⟨t, ⟨(le_max_right _ _).trans ht.1.le, ht.2⟩, rfl⟩, pt_g hs h1 ht0⟩
  obtain ⟨w, -, hw⟩ := hC.mem_of_tendsto hlim hev
  rw [h1] at hw
  exact OnePoint.coe_ne_infty w hw

end Chord

/-- **A simple chord in `closure half` from `0` to `pole` has record order.** -/
theorem rec_of_simple (hsc : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) : N4_5D.Rec c := by
  intro u v a b hu huv hv hra hrb hab
  by_contra hle
  push Not at hle
  have hu1 : u < 1 := huv.trans hv
  have hIu : Icc 0 u ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hu1⟩
  have hgc : ContinuousOn (N4_5B.g c) (Icc 0 u) := (continuousOn_g hsc h1).mono hIu
  have hab' : a ≠ b := by
    rintro rfl
    have := hsc ⟨hu.le, hu1.le⟩ ⟨(hu.trans huv).le, hv.le⟩ (hra.trans hrb.symm)
    exact huv.ne this
  set κ := a - b
  have hκ : κ ≠ 0 := sub_ne_zero.2 hab'
  -- `0` and `a` lie on opposite sides of `b`
  have h0side : (0 - b) * κ < 0 := by
    simp only [κ]
    rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hab) with ha | ha
    · have hb : b < 0 := by nlinarith
      rw [abs_of_neg ha, abs_of_neg hb] at hle
      have : a < b := lt_of_le_of_ne (by linarith) hab'
      nlinarith
    · have hb : 0 < b := by nlinarith
      rw [abs_of_pos ha, abs_of_pos hb] at hle
      have : b < a := lt_of_le_of_ne hle (Ne.symm hab')
      nlinarith
  -- `b` is not visited before `v`
  have hnb : ∀ t ∈ Icc 0 u, (N4_5B.g c) t ≠ b := by
    intro t ht he
    have : c.run t = c.run v := by
      rw [← pt_g hsc h1 (hIu ht), he, hrb]; rfl
    have := hsc ⟨ht.1, (ht.2.trans hu1.le)⟩ ⟨(hu.trans huv).le, hv.le⟩ this
    linarith [ht.2]
  have hreal : ∀ t, ((N4_5B.g c) t).im = 0 → (N4_5B.g c) t = (((N4_5B.g c) t).re : ℂ) := fun t h =>
    Complex.ext (by simp) (by simp [h])
  -- the first real visit on the side of `a`
  set TR := Icc 0 u ∩ (N4_5B.g c) ⁻¹' {z : ℂ | z.im = 0 ∧ 0 ≤ (z.re - b) * κ}
  have hTRc : IsClosed TR := hgc.preimage_isClosed_of_isClosed isClosed_Icc
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const ((Complex.continuous_re.sub continuous_const).mul continuous_const)))
  have hga : (N4_5B.g c) u = a := g_real hra
  have huTR : u ∈ TR := ⟨⟨hu.le, le_rfl⟩, by show _ ∧ _; rw [hga]; simp [κ, mul_self_nonneg]⟩
  have hTRne : TR.Nonempty := ⟨u, huTR⟩
  have hTRb : BddBelow TR := ⟨0, fun t ht => ht.1.1⟩
  set t₂ := sInf TR
  have ht₂ : t₂ ∈ TR := hTRc.csInf_mem hTRne hTRb
  have hg0 : (N4_5B.g c) 0 = 0 := by rw [g_real (x := 0) (by rw [h0]; simp [realPt])]; simp
  have ht₂u : t₂ ≤ u := csInf_le hTRb huTR
  set x₂ := ((N4_5B.g c) t₂).re
  have hx₂ : 0 < (x₂ - b) * κ := by
    refine lt_of_le_of_ne ht₂.2.2 fun he => ?_
    rcases mul_eq_zero.1 he.symm with h | h
    · exact hnb t₂ ht₂.1 (by rw [hreal t₂ ht₂.2.1]; simp [x₂, sub_eq_zero.1 h])
    · exact hκ h
  have ht₂0 : 0 < t₂ := by
    refine lt_of_le_of_ne ht₂.1.1 fun he => ?_
    have := hx₂
    simp only [x₂, ← he, hg0, Complex.zero_re] at this
    linarith
  -- the last real visit on the side of `0` before `t₂`
  have hgc₂ : ContinuousOn (N4_5B.g c) (Icc 0 t₂) := hgc.mono (Icc_subset_Icc le_rfl ht₂u)
  set TL := Icc 0 t₂ ∩ (N4_5B.g c) ⁻¹' {z : ℂ | z.im = 0 ∧ (z.re - b) * κ ≤ 0}
  have hTLc : IsClosed TL := hgc₂.preimage_isClosed_of_isClosed isClosed_Icc
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le ((Complex.continuous_re.sub continuous_const).mul continuous_const) continuous_const))
  have h0TL : (0 : ℝ) ∈ TL := ⟨⟨le_rfl, ht₂0.le⟩, by show _ ∧ _; rw [hg0]; simpa using h0side.le⟩
  have hTLb : BddAbove TL := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup TL
  have ht₁ : t₁ ∈ TL := hTLc.csSup_mem ⟨0, h0TL⟩ hTLb
  set x₁ := ((N4_5B.g c) t₁).re
  have hx₁ : (x₁ - b) * κ < 0 := by
    refine lt_of_le_of_ne ht₁.2.2 fun he => ?_
    rcases mul_eq_zero.1 he with h | h
    · exact hnb t₁ ⟨ht₁.1.1, ht₁.1.2.trans ht₂u⟩ (by rw [hreal t₁ ht₁.2.1]; simp [x₁, sub_eq_zero.1 h])
    · exact hκ h
  have ht₁₂ : t₁ < t₂ := by
    refine lt_of_le_of_ne ht₁.1.2 fun he => ?_
    have : (x₁ - b) * κ = (x₂ - b) * κ := by simp only [x₁, x₂, he]
    linarith
  have ht₁0 : 0 ≤ t₁ := ht₁.1.1
  -- off the real line between the two visits
  have hmid : ∀ s ∈ Ioo t₁ t₂, 0 < ((N4_5B.g c) s).im := by
    intro s hs
    have hsI : s ∈ Icc 0 u := ⟨ht₁0.trans hs.1.le, hs.2.le.trans ht₂u⟩
    refine lt_of_le_of_ne (im_g_nonneg hsc h1 hin (hIu hsI)) fun he => ?_
    rcases le_or_gt 0 ((((N4_5B.g c) s).re - b) * κ) with hp | hn
    · have : s ∈ TR := ⟨hsI, he.symm, hp⟩
      exact absurd (csInf_le hTRb this) (not_le.2 hs.2)
    · have : s ∈ TL := ⟨⟨hsI.1, hs.2.le⟩, he.symm, hn.le⟩
      exact absurd (le_csSup hTLb this) (not_le.2 hs.1)
  -- the three arcs
  set α : ℝ → ℂ := fun s => (N4_5B.g c) (t₁ + (t₂ - t₁) * s)
  set β : ℝ → ℂ := fun s => conj (α s)
  set ω : ℝ → ℂ := fun s => ((x₁ + (x₂ - x₁) * s : ℝ) : ℂ)
  have haff : ∀ s ∈ Icc (0 : ℝ) 1, t₁ + (t₂ - t₁) * s ∈ Icc t₁ t₂ := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have haffI : ∀ s ∈ Icc (0 : ℝ) 1, t₁ + (t₂ - t₁) * s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    hIu ⟨ht₁0.trans (haff s hs).1, (haff s hs).2.trans ht₂u⟩
  have hα0 : α 0 = x₁ := by simp only [α, mul_zero, add_zero]; exact hreal t₁ ht₁.2.1
  have hα1 : α 1 = x₂ := by simp only [α, mul_one, add_sub_cancel]; exact hreal t₂ ht₂.2.1
  have hαc : ContinuousOn α (Icc 0 1) :=
    (continuousOn_g hsc h1).comp (by fun_prop : Continuous fun s : ℝ => t₁ + (t₂ - t₁) * s).continuousOn
      haffI
  have hαi : InjOn α (Icc 0 1) := fun s hs s' hs' he => by
    have := g_inj hsc h1 (haffI s hs) (haffI s' hs') he
    exact mul_left_cancel₀ (sub_ne_zero.2 ht₁₂.ne') (add_left_cancel this)
  have hA : IsArcFrom α x₁ x₂ := ⟨hαc, hαi, hα0, hα1⟩
  have hB : IsArcFrom β x₁ x₂ := by
    refine ⟨(Complex.continuous_conj.comp_continuousOn hαc), fun s hs s' hs' he => hαi hs hs'
      (by simpa [β] using congrArg conj he), ?_, ?_⟩
    · simp only [β, hα0, Complex.conj_ofReal]
    · simp only [β, hα1, Complex.conj_ofReal]
  have hx₁₂ : x₁ ≠ x₂ := fun he => by rw [he] at hx₁; linarith
  have hW : IsArcFrom ω x₁ x₂ := by
    refine ⟨by fun_prop, fun s _ s' _ he => ?_, by simp [ω], by simp [ω]⟩
    have he' : x₁ + (x₂ - x₁) * s = x₁ + (x₂ - x₁) * s' := by simp only [ω] at he; exact_mod_cast he
    exact mul_left_cancel₀ (sub_ne_zero.2 hx₁₂.symm) (add_left_cancel he')
  have hαim : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (α s).im := fun s hs => im_g_nonneg hsc h1 hin (haffI s hs)
  have hαend : ∀ s ∈ Icc (0 : ℝ) 1, (α s).im = 0 → s = 0 ∨ s = 1 := by
    intro s hs he
    by_contra hne
    push Not at hne
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
    have : t₁ + (t₂ - t₁) * s ∈ Ioo t₁ t₂ :=
      ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
    exact (hmid _ this).ne' he
  have hreal_end : ∀ s ∈ Icc (0 : ℝ) 1, (α s).im = 0 → α s = x₁ ∨ α s = x₂ := by
    intro s hs he
    rcases hαend s hs he with rfl | rfl
    · exact Or.inl hα0
    · exact Or.inr hα1
  have huv' : arc α ∩ arc β ⊆ {(x₁ : ℂ), (x₂ : ℂ)} := by
    rintro z ⟨⟨s, hs, rfl⟩, ⟨s', hs', he⟩⟩
    have h1' : (α s).im = -(α s').im := by rw [← he]; simp [β]
    have := hαim s hs
    have := hαim s' hs'
    exact hreal_end s hs (by linarith)
  have huw : arc α ∩ arc ω ⊆ {(x₁ : ℂ), (x₂ : ℂ)} := by
    rintro z ⟨⟨s, hs, rfl⟩, ⟨s', -, he⟩⟩
    exact hreal_end s hs (by rw [← he]; simp [ω])
  have hvw : arc β ∩ arc ω ⊆ {(x₁ : ℂ), (x₂ : ℂ)} := by
    rintro z ⟨⟨s, hs, rfl⟩, ⟨s', -, he⟩⟩
    have him : (α s).im = 0 := by
      have : (β s).im = 0 := by rw [← he]; simp [ω]
      simpa [β] using this
    rcases hreal_end s hs him with h | h <;> [left; right] <;> simp [β, h]
  have hJ := isJordanCurve_arc_union hA hB huv'
  -- `b` lies on the open segment
  have hbω : (b : ℂ) ∈ arcInt ω := by
    have hden : 0 < (x₂ - x₁) * κ := by linarith
    have hnum : 0 < (b - x₁) * κ := by linarith
    refine ⟨(b - x₁) * κ / ((x₂ - x₁) * κ), ⟨div_pos hnum hden, (div_lt_one hden).2 (by linarith)⟩, ?_⟩
    simp only [ω]
    congr 1
    field_simp
    ring
  have hbin : (b : ℂ) ∈ jordanIn (arc α ∪ arc β) := by
    rcases exists_arcInt_subset_jordanIn hA hB hW huv' huw hvw with hin' | hin' | hin'
    · exact hin' hbω
    · exfalso
      have hmem : α (1 / 2) ∈ arcInt α := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hup : 0 < (α (1 / 2)).im :=
        hmid _ ⟨by nlinarith, by nlinarith⟩
      have hout := upper_out (K := arc β ∪ arc ω) (by
        rintro z (⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩)
        · simp only [β, Complex.conj_im]; linarith [hαim s hs]
        · simp [ω]) hup
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin' hmem) hout
    · exfalso
      have hmem : β (1 / 2) ∈ arcInt β := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hlow : (β (1 / 2)).im < 0 := by
        simp only [β, Complex.conj_im, neg_lt_zero]
        exact hmid _ ⟨by nlinarith, by nlinarith⟩
      have hout := lower_out (K := arc α ∪ arc ω) (by
        rintro z (⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩)
        · exact hαim s hs
        · simp [ω]) hlow
      exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin' hmem) hout
  -- the part after `v` lies outside
  have hS : (N4_5B.g c) '' Ico v 1 ⊆ (arc α ∪ arc β)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have htI : t ∈ Ico (0 : ℝ) 1 := ⟨(hu.trans huv).le.trans ht.1, ht.2⟩
    have key : ∀ s ∈ Icc (0 : ℝ) 1, (N4_5B.g c) t ≠ α s := fun s hs he => by
      have := g_inj hsc h1 htI (haffI s hs) he
      have h2 := (haff s hs).2
      linarith [ht.1]
    rcases hmem with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · exact key s hs he.symm
    · have him : (α s).im = 0 := by
        have h1' : ((N4_5B.g c) t).im = -(α s).im := by rw [← he]; simp [β]
        linarith [im_g_nonneg hsc h1 hin htI, hαim s hs]
      have : β s = α s := by
        simp only [β]
        rcases hreal_end s hs him with h | h <;> rw [h] <;> exact Complex.conj_ofReal _
      exact key s hs (he.symm.trans this)
  have hSc : IsPreconnected ((N4_5B.g c) '' Ico v 1) :=
    isPreconnected_Ico.image _ ((continuousOn_g hsc h1).mono fun t ht =>
      ⟨(hu.trans huv).le.trans ht.1, ht.2⟩)
  have hout := subset_jordanOut_of_not_isBounded hSc hS (not_bounded_after hsc h1 hv)
    ⟨v, ⟨le_rfl, hv⟩, rfl⟩
  rw [g_real hrb] at hout
  exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hbin hout

end IGBlueprint.Lib.N6_6Rec
