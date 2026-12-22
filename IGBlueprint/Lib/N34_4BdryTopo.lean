import QuantumZipper.Proofs.Complex.TopoJaniszewski
import QuantumZipper.Proofs.Complex.BasicsReflection
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Planar topology for the chart at a late contact (node 34.4)

* `late_dom_subset`: adding a small connected set to a compact obstacle changes the
  complementary component of a far point only inside a small disk (Janiszewski).
* `bdry_inj`: a conformal map of the half plane, continuous up to the line, does not identify
  two points of the line when each boundary value in between escapes to infinity outside the
  domain without passing through the common value.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N34_4

theorem isPreconnected_compl_closedBall (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (closedBall c R)ᶜ := by
  have e : (closedBall c R)ᶜ
      = (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
      refine ⟨(‖z - c‖, arg (z - c)), ⟨hz, mem_univ _⟩, ?_⟩
      show c + (‖z - c‖ : ℂ) * Complex.exp ((arg (z - c) : ℂ) * I) = z
      rw [norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : 0 ≤ r := hR.trans (le_of_lt hr)
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0, not_le]
      exact hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- **Janiszewski inclusion.** `K1` is the obstacle at the late time and `K2` the small set that
is added up to the contact time. -/
theorem late_dom_subset {K1 K2 : Set ℂ} {z0 c : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : IsCompact K1) (h2 : IsCompact K2) (h12 : IsPreconnected (K1 ∩ K2))
    (hK2 : K2 ⊆ closedBall c ε) (hz0 : z0 ∉ closedBall c ε) (hz01 : z0 ∉ K1) :
    connectedComponentIn K1ᶜ z0 ⊆ connectedComponentIn (K1 ∪ K2)ᶜ z0 ∪ closedBall c ε := by
  intro z hz
  by_cases hzc : z ∈ closedBall c ε
  · exact Or.inr hzc
  refine Or.inl (QuantumZipper.CA.Topo.janiszewski h1 h2 h12 ?_ ?_ hz ?_)
  · rintro (h | h)
    exacts [hz01 h, hz0 (hK2 h)]
  · rintro (h | h)
    exacts [connectedComponentIn_subset _ _ hz h, hzc (hK2 h)]
  · exact (isPreconnected_compl_closedBall c hε).subset_connectedComponentIn hz0
      (compl_subset_compl.2 hK2) hzc

/-- A conformal map of the half plane, continuous up to the line, takes different values at two
points of the line when every other boundary value between them reaches infinity outside the
domain without meeting the common value. -/
theorem bdry_inj {h : ℂ → ℂ} (hc : ContinuousOn h Hbar) (hd : DifferentiableOn ℂ h H)
    (hi : InjOn h H) (hout : ∀ x : ℝ, h x ∉ h '' H)
    (hinf : Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ))
    {x1 x2 : ℝ} (hlt : x1 < x2) (he : h x1 = h x2)
    (hpath : ∀ x ∈ Ioo x1 x2, h x ≠ h x1 → ∃ S : Set ℂ, IsPreconnected S ∧ h x ∈ S ∧
      ¬ Bornology.IsBounded S ∧ Disjoint S (h '' H) ∧ h x1 ∉ S) : False := by
  set p := h x1 with hp
  set m : ℝ := (x1 + x2) / 2 with hm
  set ρ : ℝ := (x2 - x1) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hHbar : ∀ z ∈ H, z ∈ Hbar := fun z hz => le_of_lt (show (0:ℝ) < z.im from hz)
  have hreal : ∀ x : ℝ, (x:ℂ) ∈ Hbar := fun x => show (0:ℝ) ≤ (x:ℂ).im by simp
  -- the boundary values are not constant
  have hx0 : ∃ x0 ∈ Ioo x1 x2, h x0 ≠ p := by
    by_contra hcon
    push Not at hcon
    have hmem : ∀ t ∈ Ioo x1 x2, (t:ℂ) ∈ ball (m:ℂ) ρ := fun t ht => by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt, hm, hρ]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hre : ∀ z ∈ ball (m:ℂ) ρ, z.im = 0 → (h z - p).im = 0 := by
      intro z hz hz0
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
      rw [ez, mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at hz
      have : z.re ∈ Ioo x1 x2 := by
        rw [hm, hρ] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [ez, hcon _ this, sub_self, zero_im]
    have key := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (g := fun z => h z - p)
      (x := m) (r := ρ) (c := 0) ((hd.mono inter_subset_left).sub_const _)
      ((hc.mono inter_subset_left).sub continuousOn_const) hre hlt
      (fun t ht => ⟨hmem t ht, by rw [hcon t ht, sub_self]⟩)
    have hw : ∀ s ∈ Ioo (0:ℝ) ρ, h ((m:ℂ) + (s:ℂ) * I) = p := by
      intro s hs
      have h1 : (m:ℂ) + (s:ℂ) * I ∈ Hbar := show (0:ℝ) ≤ _ by simpa using hs.1.le
      have h2 : (m:ℂ) + (s:ℂ) * I ∈ ball (m:ℂ) ρ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg hs.1.le]
        exact hs.2
      exact sub_eq_zero.1 (key _ ⟨h1, h2⟩)
    have hH : ∀ s : ℝ, 0 < s → (m:ℂ) + (s:ℂ) * I ∈ H := fun s hs =>
      show (0:ℝ) < _ by simpa using hs
    have := hi (hH (ρ/2) (by positivity)) (hH (ρ/3) (by positivity))
      ((hw _ ⟨by positivity, by linarith⟩).trans (hw _ ⟨by positivity, by linarith⟩).symm)
    have := congrArg Complex.im this
    simp at this
    linarith
  obtain ⟨x0, hx0, hqp⟩ := hx0
  obtain ⟨S, hSc, hqS, hSb, hSd, hpS⟩ := hpath x0 hx0 hqp
  set q := h x0 with hq
  -- the semicircle and its image
  set σ : Set ℂ := Hbar ∩ sphere (m:ℂ) ρ with hσ
  have hHbc : IsClosed Hbar := isClosed_le continuous_const continuous_im
  have hσc : IsCompact σ := (isCompact_sphere _ _).inter_left hHbc
  set Γ := h '' σ with hΓ
  have hΓc : IsCompact Γ := hσc.image_of_continuousOn (hc.mono inter_subset_left)
  have hend : ∀ z ∈ σ, z.im = 0 → h z = p := by
    intro z hz hz0
    have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have h2 := hz.2
    rw [ez, mem_sphere, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h2
    rcases (abs_eq hρ0.le).1 h2 with h3 | h3
    · have : z.re = x2 := by rw [hm, hρ] at h3; linarith
      rw [ez, this, ← he]
    · have : z.re = x1 := by rw [hm, hρ] at h3; linarith
      rw [ez, this]
  have hΓV : ∀ w ∈ Γ, w ∈ h '' H ∨ w = p := by
    rintro w ⟨z, hz, rfl⟩
    rcases (show (0:ℝ) ≤ z.im from hz.1).lt_or_eq with h0 | h0
    · exact Or.inl ⟨z, h0, rfl⟩
    · exact Or.inr (hend z hz h0.symm)
  have hpΓ : p ∈ Γ := by
    refine ⟨(x1:ℂ), ⟨hreal _, ?_⟩, rfl⟩
    rw [mem_sphere, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      show x1 - m = -ρ by rw [hm, hρ]; ring, abs_neg, abs_of_pos hρ0]
  have hqΓ : q ∉ Γ := fun h' => by
    rcases hΓV q h' with h1 | h1
    exacts [hout x0 h1, hqp h1]
  have hSΓ : S ⊆ Γᶜ := fun s hs h' => by
    rcases hΓV s h' with h1 | h1
    exacts [hSd.le_bot ⟨hs, h1⟩, hpS (h1 ▸ hs)]
  obtain ⟨R, hR⟩ := hΓc.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ R := by
    have := hR hpΓ
    rw [mem_closedBall] at this
    exact dist_nonneg.trans this
  obtain ⟨ε, hε, hεΓ⟩ := Metric.isOpen_iff.1 hΓc.isClosed.isOpen_compl q hqΓ
  -- a point under the semicircle near `x0`
  have hz0 : ∃ z0 ∈ H, z0 ∈ ball (m:ℂ) ρ ∧ h z0 ∈ ball q ε := by
    have h1 : ContinuousWithinAt h Hbar (x0:ℂ) := hc _ (hreal x0)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 h1 ε hε
    have h2 : (x0:ℂ) ∈ ball (m:ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt, hm, hρ]
      exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    obtain ⟨δ2, hδ2, h3⟩ := Metric.isOpen_iff.1 isOpen_ball _ h2
    set t := min δ δ2 / 2 with ht
    have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min hδ hδ2)
    have htn : dist ((x0:ℂ) + (t:ℂ) * I) x0 = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht0.le]
    have htH : (x0:ℂ) + (t:ℂ) * I ∈ H := show (0:ℝ) < _ by simpa using ht0
    refine ⟨(x0:ℂ) + (t:ℂ) * I, htH, h3 ?_, hδ' (hHbar _ htH) ?_⟩
    · rw [mem_ball, htn, ht]; linarith [min_le_right δ δ2]
    · rw [htn, ht]; linarith [min_le_left δ δ2]
  obtain ⟨z0, hz0H, hz0b, hz0q⟩ := hz0
  -- a far point above the semicircle
  have hz1 : ∃ z1 ∈ H, z1 ∉ closedBall (m:ℂ) ρ ∧ R < ‖h z1‖ := by
    have hseq : Tendsto (fun n : ℕ => (n:ℂ) * I) atTop (cocompact ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_natCast_atTop_atTop.congr fun n => ?_
        rw [norm_mul, norm_I, mul_one, Complex.norm_natCast]
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact show (0:ℝ) < _ by simpa using hn
    have h1 := hinf.comp hseq
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h1
    have h2 : Tendsto (fun n : ℕ => ‖(n:ℂ) * I‖) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.congr fun n => ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_natCast]
    obtain ⟨n, hn1, hn2, hn3⟩ := ((h1.eventually_gt_atTop R).and
      ((h2.eventually_gt_atTop (‖(m:ℂ)‖ + ρ)).and (eventually_gt_atTop 0))).exists
    refine ⟨(n:ℂ) * I, show (0:ℝ) < _ by simpa using hn3, fun h' => ?_, hn1⟩
    rw [mem_closedBall, dist_eq_norm] at h'
    have := norm_sub_norm_le ((n:ℂ) * I) (m:ℂ)
    linarith
  obtain ⟨z1, hz1H, hz1b, hz1R⟩ := hz1
  -- a compact path from the first point to the second
  have hHc : Convex ℝ H := convex_halfSpace_im_gt 0
  set L := h '' segment ℝ z0 z1 with hL
  have hsegH : segment ℝ z0 z1 ⊆ H := hHc.segment_subset hz0H hz1H
  have hLc : IsCompact L := by
    refine IsCompact.image_of_continuousOn ?_ (hd.continuousOn.mono hsegH)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨R2, hR2⟩ := (hLc.union hΓc).isBounded.subset_ball 0
  have hRR2 : closedBall (0:ℂ) R ⊆ closedBall 0 R2 := by
    refine closedBall_subset_closedBall ?_
    have h1 := hR2 (Or.inl ⟨z1, right_mem_segment ℝ z0 z1, rfl⟩)
    rw [mem_ball, dist_zero_right] at h1
    linarith
  set V := h '' H with hV
  have hAn : AnalyticOnNhd ℂ h H := hd.analyticOnNhd hHo
  have hopen : ∀ s ⊆ H, IsOpen s → IsOpen (h '' s) := by
    rcases hAn.is_constant_or_isOpen hHc.isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have hI : (I:ℂ) ∈ H := show (0:ℝ) < _ by simp
      have h2I : (2*I:ℂ) ∈ H := show (0:ℝ) < _ by simp
      have := congrArg Complex.im (hi hI h2I ((hw _ hI).trans (hw _ h2I).symm))
      simp at this
    · exact ho
  have hVo : IsOpen V := hopen H Subset.rfl hHo
  set A : Set ℂ := (closedBall 0 R2 \ V) ∪ sphere 0 R2 with hA
  have hAc : IsCompact A := ((isCompact_closedBall _ _).diff hVo).union (isCompact_sphere _ _)
  have hΓball : ∀ w ∈ Γ, w ∈ ball (0:ℂ) R2 := fun w hw => hR2 (Or.inr hw)
  have hLball : ∀ w ∈ L, w ∈ ball (0:ℂ) R2 := fun w hw => hR2 (Or.inl hw)
  have hLV : L ⊆ V := image_mono hsegH
  have hLA : L ⊆ Aᶜ := by
    rintro w hw (h1 | h1)
    · exact h1.2 (hLV hw)
    · exact (ne_of_lt (mem_ball.1 (hLball w hw))) (mem_sphere.1 h1)
  have hAB : A ∩ Γ = {p} := by
    ext w
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact (hΓV w h2).resolve_left h1.2
      · exact absurd (mem_sphere.1 h1) (ne_of_lt (mem_ball.1 (hΓball w h2)))
    · rintro rfl
      exact ⟨Or.inl ⟨ball_subset_closedBall (hΓball _ hpΓ), hout x1⟩, hpΓ⟩
  set a := h z0 with ha
  set b := h z1 with hb
  have haL : a ∈ L := ⟨z0, left_mem_segment ℝ z0 z1, rfl⟩
  have hbL : b ∈ L := ⟨z1, right_mem_segment ℝ z0 z1, rfl⟩
  have haΓ : a ∉ Γ := hεΓ hz0q
  have hbR : b ∈ (closedBall (0:ℂ) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hz1R
  have hext : (closedBall (0:ℂ) R)ᶜ ⊆ Γᶜ := compl_subset_compl.2 hR
  have h1 : b ∈ connectedComponentIn Aᶜ a :=
    ((convex_segment z0 z1).isPreconnected.image h (hd.continuousOn.mono hsegH)).subset_connectedComponentIn
      haL hLA hbL
  have h2 : b ∈ connectedComponentIn Γᶜ a := by
    have h3 : IsPreconnected (ball q ε ∪ S) :=
      (convex_ball q ε).isPreconnected.union q (mem_ball_self hε) hqS hSc
    obtain ⟨s, hsS, hsR⟩ : ∃ s ∈ S, s ∈ (closedBall (0:ℂ) R)ᶜ := by
      by_contra hcon
      push Not at hcon
      exact hSb (isBounded_closedBall.subset fun s hs => not_not.1 (hcon s hs))
    have h4 : IsPreconnected (ball q ε ∪ S ∪ (closedBall (0:ℂ) R)ᶜ) :=
      h3.union s (Or.inr hsS) hsR (isPreconnected_compl_closedBall 0 hR0)
    exact h4.subset_connectedComponentIn (Or.inl (Or.inl hz0q))
      (union_subset (union_subset hεΓ hSΓ) hext) (Or.inr hbR)
  have haA : a ∉ A := hLA haL
  have hbA : b ∉ A := hLA hbL
  have h5 := QuantumZipper.CA.Topo.janiszewski hAc hΓc (hAB ▸ isPreconnected_singleton)
    (fun h' => h'.elim haA haΓ) (fun h' => h'.elim hbA (hext hbR)) h1 h2
  set C := connectedComponentIn (A ∪ Γ)ᶜ a with hC
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn fun h' => h'.elim haA haΓ
  have hCsub : C ⊆ (A ∪ Γ)ᶜ := connectedComponentIn_subset _ _
  have hCball : C ⊆ ball 0 R2 := by
    refine hCp.subset_left_of_subset_union (v := (closedBall 0 R2)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl ?_ ?_ ⟨a, haC, hLball a haL⟩
    · exact disjoint_compl_right.mono_left ball_subset_closedBall
    · intro w hw
      rcases lt_trichotomy (dist w 0) R2 with h' | h' | h'
      · exact Or.inl h'
      · exact absurd (Or.inl (Or.inr (mem_sphere.2 h'))) (hCsub hw)
      · exact Or.inr (not_le.2 h')
  set U := H ∩ ball (m:ℂ) ρ with hU
  set W := H ∩ (closedBall (m:ℂ) ρ)ᶜ with hW
  have hCUW : C ⊆ h '' U ∪ h '' W := by
    intro w hw
    have hwV : w ∈ V := by
      by_contra h'
      exact hCsub hw (Or.inl (Or.inl ⟨ball_subset_closedBall (hCball hw), h'⟩))
    obtain ⟨z, hz, rfl⟩ := hwV
    rcases lt_trichotomy (dist z (m:ℂ)) ρ with h' | h' | h'
    · exact Or.inl ⟨z, ⟨hz, h'⟩, rfl⟩
    · exact absurd (Or.inr ⟨z, ⟨hHbar z hz, h'⟩, rfl⟩) (hCsub hw)
    · exact Or.inr ⟨z, ⟨hz, not_le.2 h'⟩, rfl⟩
  have hUW : Disjoint (h '' U) (h '' W) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have := hi hv.1 hu.1 e
    subst this
    exact hv.2 (ball_subset_closedBall hu.2)
  have hCU : C ⊆ h '' U :=
    hCp.subset_left_of_subset_union (hopen U inter_subset_left (hHo.inter isOpen_ball))
      (hopen W inter_subset_left (hHo.inter isClosed_closedBall.isOpen_compl)) hUW hCUW
      ⟨a, haC, z0, ⟨hz0H, hz0b⟩, rfl⟩
  exact hUW.le_bot ⟨hCU h5, z1, ⟨hz1H, hz1b⟩, rfl⟩

end IGBlueprint.Lib.N34_4
