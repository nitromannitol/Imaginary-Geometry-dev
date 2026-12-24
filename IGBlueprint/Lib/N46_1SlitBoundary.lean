import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N19_2Geo

/-! A slit chart is injective on the positive boundary of the half plane: two positive reals with
one value would cut off a Jordan loop, and the chart would be constant between them. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt)

theorem cayley_ofReal (t : ℝ) : QuantumZipper.CA.cayley (t : ℂ) = cis (π + 2 * Real.arctan t) := by
  have hne : (t : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  show ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) = _
  rw [div_eq_iff hne]
  set θ := Real.arctan t with hθ
  have hcos : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast (Real.cos_arctan_pos t).ne'
  have ht : (t : ℂ) = (Real.sin θ : ℂ) / Real.cos θ := by
    have : Real.sin θ / Real.cos θ = t := by
      rw [← Real.tan_eq_sin_div_cos, hθ, Real.tan_arctan]
    exact_mod_cast this.symm
  have h1 : cis (π + 2 * θ) = -((Real.cos θ : ℂ) + Real.sin θ * Complex.I) ^ 2 := by
    unfold cis
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, mul_assoc]
  have h2 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have key : (Real.sin θ : ℂ) - Complex.I * Real.cos θ
      = -((Real.cos θ : ℂ) + Real.sin θ * Complex.I) ^ 2
        * ((Real.sin θ : ℂ) + Complex.I * Real.cos θ) := by
    linear_combination (((Real.cos θ : ℂ) * Complex.I + Real.sin θ * Complex.I ^ 2)) * h2 +
      ((Real.sin θ : ℂ) + (Real.cos θ : ℂ) ^ 2 * Real.sin θ
        + (Real.cos θ : ℂ) * (Real.sin θ : ℂ) ^ 2 * Complex.I) * Complex.I_sq
  have e1 : (Real.sin θ : ℂ) / Real.cos θ - Complex.I
      = ((Real.sin θ : ℂ) - Complex.I * Real.cos θ) / Real.cos θ := by
    rw [sub_div, mul_div_assoc, div_self hcos, mul_one]
  have e2 : (Real.sin θ : ℂ) / Real.cos θ + Complex.I
      = ((Real.sin θ : ℂ) + Complex.I * Real.cos θ) / Real.cos θ := by
    rw [add_div, mul_div_assoc, div_self hcos, mul_one]
  rw [h1, ht, e1, e2, key, mul_div_assoc]

theorem pole_mem_closure_of {S : Set ℂ} {z : ℕ → ℂ} (hz : ∀ n, z n ∈ S)
    (ht : Tendsto (fun n => ‖z n‖) atTop atTop) : pole ∈ closure (pt '' S) := by
  have h : Tendsto z atTop (cocompact ℂ) := tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ)
    (by simpa only [dist_zero_right] using ht)
  refine mem_closure_of_tendsto (f := fun n => pt (z n)) (b := atTop) ?_
    (Eventually.of_forall fun n => mem_image_of_mem pt (hz n))
  refine OnePoint.tendsto_coe_infty.comp ?_
  rwa [coclosedCompact_eq_cocompact]

/-- A real point is a limit of the points just above it. -/
theorem pt_mem_closure_of_up {S : Set ℂ} (t : ℝ)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (t : ℂ) + (ε : ℂ) * Complex.I ∈ S) : pt (t : ℂ) ∈ closure (pt '' S) := by
  have h1 : Tendsto (fun ε : ℝ => (t : ℂ) + ε * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (t : ℂ)) := by
    have : Continuous (fun ε : ℝ => (t : ℂ) + ε * Complex.I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact image_closure_subset_closure_image OnePoint.continuous_coe
    (mem_image_of_mem pt (mem_closure_of_tendsto h1 h))

/-- A Jordan loop in the sphere given on an interval has two complementary sides. -/
theorem loop_sides {u : ℝ → Sph} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1))
    (h01 : u 0 = u 1) {z : Sph} (hz : z ∉ u '' Icc 0 1) :
    ∃ A B : Set Sph, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (u '' Icc 0 1)ᶜ = A ∪ B ∧
      u '' Icc 0 1 ⊆ closure A ∧ u '' Icc 0 1 ⊆ closure B := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set v : AddCircle (1 : ℝ) → Sph := AddCircle.liftIco 1 0 u with hv
  have hvc : Continuous v := AddCircle.liftIco_zero_continuous h01 hu
  have hvu : ∀ s ∈ Ico (0 : ℝ) 1, v (s : AddCircle (1 : ℝ)) = u s := fun s hs =>
    AddCircle.liftIco_zero_coe_apply hs
  have hrep : ∀ x : AddCircle (1 : ℝ), ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = x := by
    intro x
    refine ⟨AddCircle.equivIco 1 0 x, by simpa using (AddCircle.equivIco 1 0 x).2, ?_⟩
    exact (AddCircle.equivIco 1 0).symm_apply_apply x
  have hvi : Function.Injective v := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := hrep x
    obtain ⟨t, ht, rfl⟩ := hrep y
    rw [hvu s hs, hvu t ht] at hxy
    rw [hi hs ht hxy]
  have hvr : range v = u '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hrep x
      exact ⟨s, Ico_subset_Icc_self hs, (hvu s hs).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.lt_or_eq with h | h
      · exact ⟨_, hvu s ⟨hs.1, h⟩⟩
      · exact ⟨_, (hvu 0 ⟨le_rfl, one_pos⟩).trans (by rw [h, h01])⟩
  set e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero with he
  set γ : ℂ → Sph := fun w => if h : w ∈ sphere (0 : ℂ) 1 then v (e.symm ⟨w, h⟩) else u 0 with hγ
  have hγv : ∀ w (hw : w ∈ sphere (0 : ℂ) 1), γ w = v (e.symm ⟨w, hw⟩) := fun w hw => by
    simp only [hγ]
    exact dif_pos hw
  have hres : (sphere (0 : ℂ) 1).domRestrict γ = fun w : Circle => v (e.symm w) := by
    funext w
    exact hγv _ w.2
  have hγc : ContinuousOn γ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact hvc.comp e.symm.continuous
  have hγi : InjOn γ (sphere 0 1) := by
    intro a ha b hb hab
    rw [hγv a ha, hγv b hb] at hab
    exact congrArg Subtype.val (e.symm.injective (hvi hab))
  have hγr : γ '' sphere 0 1 = u '' Icc 0 1 := by
    rw [← hvr]
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [hγv w hw]
      exact mem_range_self _
    · rintro _ ⟨x, rfl⟩
      refine ⟨e x, (e x).2, ?_⟩
      have h2 : ((e x : Circle) : ℂ) ∈ sphere (0 : ℂ) 1 := (e x).2
      rw [hγv _ h2]
      exact congrArg v (e.symm_apply_apply x)
  have := SectorSeparation.sph_jordan hγc hγi (z := z) (hγr ▸ hz)
  rwa [hγr] at this

theorem slit_injOn_reals {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) : c.slitChart (pt (x : ℂ)) ≠ c.slitChart (pt (y : ℂ)) := by
  intro he
  have hS := N46_2Fin.slit_spec hs hp
  set f := c.slitChart with hf
  set K := c.trace with hK
  have hext : Extended f half Kᶜ := hS.1
  have h0 : f (pt 0) = c.start := hS.2.1
  have h1 : f pole = c.finish := hS.2.2.1
  obtain ⟨⟨-, -, hbij, -, -⟩, hfc⟩ := id hext
  have hKcl : IsClosed K := (N19_2.isCompact_trace c).isClosed
  have hg := N46_2Fin.disc_ext hext
  have hgf : ∀ t : ℝ, (f ∘ T.symm) (cpt (π + 2 * Real.arctan t)) = f (pt (t : ℂ)) := by
    intro t
    have hne : (t : ℂ) + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    have : T (pt (t : ℂ)) = cpt (π + 2 * Real.arctan t) := by
      rw [T_pt hne, cayley_ofReal]
      rfl
    rw [← this]
    show f (T.symm (T (pt (t : ℂ)))) = _
    rw [T.symm_apply_apply]
  have hbdry : ∀ t : ℝ, f (pt (t : ℂ)) ∈ K := by
    intro t
    have hc : cpt (π + 2 * Real.arctan t) ∈ unitCircle :=
      ⟨cis (π + 2 * Real.arctan t), by
        show cis (π + 2 * Real.arctan t) ∈ circle
        exact mem_sphere_zero_iff_norm.2 (ArcNonconstancy.norm_cis _), rfl⟩
    have := ArcNonconstancy.mapsTo_frontier hg hc
    rw [hgf, frontier_compl] at this
    exact hKcl.frontier_subset this
  set p := f (pt (x : ℂ)) with hpdef
  have hpK : p ∈ K := hbdry x
  set c0 : ℝ := (x + y) / 2 with hc0
  set R : ℝ := (y - x) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  set w : ℝ → ℂ := fun s => (c0 : ℂ) + R * cis (π * s) with hw
  have hwim : ∀ s, (w s).im = R * Real.sin (π * s) := fun s => by
    simp only [hw, cis, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  have hwre : ∀ s, (w s).re = c0 + R * Real.cos (π * s) := fun s => by
    simp only [hw, cis, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hwnorm : ∀ s, ‖w s - c0‖ = R := fun s => by
    simp only [hw, add_sub_cancel_left, norm_mul, ArcNonconstancy.norm_cis, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  have hw0 : w 0 = (y : ℂ) := by
    simp only [hw, mul_zero, cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_add]; congr 1; rw [hc0, hR]; ring
  have hw1 : w 1 = (x : ℂ) := by
    simp only [hw, mul_one, cis, Complex.exp_pi_mul_I, mul_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_add]; congr 1; rw [hc0, hR]; ring
  have hwH : ∀ s ∈ Ioo (0 : ℝ) 1, w s ∈ H := fun s hs' => by
    show 0 < (w s).im
    rw [hwim]
    exact mul_pos hR0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs'.1)
      (by nlinarith [Real.pi_pos, hs'.2]))
  have hwcl : ∀ s ∈ Icc (0 : ℝ) 1, pt (w s) ∈ closure half := fun s hs' => by
    refine N46_2Fin.pt_mem_closure ?_
    rw [hwim]
    exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs'.1)
      (by nlinarith [Real.pi_pos, hs'.2]))
  set u : ℝ → Sph := fun s => f (pt (w s)) with hu
  have hwc : Continuous w := by
    simp only [hw, cis]; fun_prop
  have huc : ContinuousOn u (Icc 0 1) :=
    hfc.comp (OnePoint.continuous_coe.comp hwc).continuousOn hwcl
  have hu0 : u 0 = p := by simp only [hu, hw0, ← he]
  have hu1 : u 1 = p := by simp only [hu, hw1, ← hpdef]
  have hhalf : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hout : ∀ z ∈ H, f (pt z) ∉ K := fun z hz => hbij.mapsTo (hhalf z hz)
  have hinj : ∀ z ∈ H, ∀ z' ∈ H, f (pt z) = f (pt z') → z = z' := fun z hz z' hz' h =>
    OnePoint.coe_injective (hbij.injOn (hhalf z hz) (hhalf z' hz') h)
  have hIoo : ∀ s ∈ Ico (0 : ℝ) 1, s ≠ 0 → s ∈ Ioo (0 : ℝ) 1 := fun s hs' h =>
    ⟨lt_of_le_of_ne hs'.1 (Ne.symm h), hs'.2⟩
  have hui : InjOn u (Ico 0 1) := by
    intro a ha b hb hab
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · rw [ha0, hb0]
      · rw [ha0, hu0] at hab
        exact absurd (hab ▸ hpK : u b ∈ K) (hout _ (hwH b (hIoo b hb hb0)))
    · by_cases hb0 : b = 0
      · rw [hb0, hu0] at hab
        exact absurd (hab.symm ▸ hpK : u a ∈ K) (hout _ (hwH a (hIoo a ha ha0)))
      · have h2 := hinj _ (hwH a (hIoo a ha ha0)) _ (hwH b (hIoo b hb hb0)) hab
        have h3 : Real.cos (π * a) = Real.cos (π * b) := by
          have := congrArg Complex.re h2
          rw [hwre, hwre] at this
          exact mul_left_cancel₀ hR0.ne' (by linarith)
        have hm : ∀ s ∈ Ico (0 : ℝ) 1, π * s ∈ Icc 0 π := fun s hs' =>
          ⟨mul_nonneg Real.pi_pos.le hs'.1, by nlinarith [Real.pi_pos, hs'.2]⟩
        exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hm a ha) (hm b hb) h3)
  set Γ := u '' Icc (0 : ℝ) 1 with hΓ
  have hΓK : ∀ q ∈ Γ, q ∈ K → q = p := by
    rintro _ ⟨s, hs', rfl⟩ hq
    by_cases hs0 : s = 0
    · rw [hs0, hu0]
    by_cases hs1 : s = 1
    · rw [hs1, hu1]
    exact absurd hq (hout _ (hwH s ⟨lt_of_le_of_ne hs'.1 (Ne.symm hs0), lt_of_le_of_ne hs'.2 hs1⟩))
  -- the two pieces of the half plane
  set D0 : Set ℂ := H ∩ ball (c0 : ℂ) R with hD0
  set E : Set ℂ := H ∩ (closedBall (c0 : ℂ) R)ᶜ with hE
  have hD0c : IsPreconnected D0 :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hEc : IsPreconnected E := by
    have himg : E = (fun q : ℝ × ℝ => (c0 : ℂ) + q.1 * cis q.2) '' (Ioi R ×ˢ Ioo 0 π) := by
      apply Subset.antisymm
      · rintro z ⟨hzH, hzb⟩
        have him : 0 < (z - c0).im := by simpa using (show 0 < z.im from hzH)
        refine ⟨(‖z - c0‖, (z - c0).arg), ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hzb; exact hzb
        · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le)
            fun h => him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
        · exact lt_of_le_of_ne (Complex.arg_le_pi _)
            fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2
        · show (c0 : ℂ) + ‖z - c0‖ * Complex.exp ((z - c0).arg * Complex.I) = z
          rw [Complex.norm_mul_exp_arg_mul_I]; ring
      · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have hr0 : 0 < r := hR0.trans hr
        constructor
        · show 0 < ((c0 : ℂ) + r * cis θ).im
          simp only [cis, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
            Complex.exp_ofReal_mul_I_im]
          exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
        · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, add_sub_cancel_left, norm_mul,
            ArcNonconstancy.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr0]
          exact hr
    rw [himg]
    refine ((convex_Ioi R).prod (convex_Ioo 0 π)).isPreconnected.image _ (Continuous.continuousOn ?_)
    simp only [cis]; fun_prop
  have hsub : ∀ S : Set ℂ, S ⊆ H → pt '' S ⊆ half := fun S hS' => image_mono hS'
  have himc : ∀ S : Set ℂ, S ⊆ H → IsPreconnected S → IsPreconnected (f '' (pt '' S)) :=
    fun S hS' h => (h.image _ OnePoint.continuous_coe.continuousOn).image _
      (hfc.mono ((hsub S hS').trans subset_closure))
  have hD0H : D0 ⊆ H := inter_subset_left
  have hEH : E ⊆ H := inter_subset_left
  have hdisj : ∀ S : Set ℂ, S ⊆ H → (∀ z ∈ S, ‖z - c0‖ ≠ R) → f '' (pt '' S) ⊆ Γᶜ := by
    rintro S hS' hn _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨s, hs', h⟩
    have hzH := hS' hz
    by_cases hs0 : s = 0
    · rw [hs0, hu0] at h; exact hout z hzH (h ▸ hpK)
    by_cases hs1 : s = 1
    · rw [hs1, hu1] at h; exact hout z hzH (h ▸ hpK)
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs'.1 (Ne.symm hs0), lt_of_le_of_ne hs'.2 hs1⟩
    exact hn z hz ((hinj _ (hwH s hsI) _ hzH h) ▸ hwnorm s)
  have hD0Γ : f '' (pt '' D0) ⊆ Γᶜ := hdisj D0 hD0H fun z hz => by
    have := hz.2; rw [mem_ball, dist_eq_norm] at this; exact this.ne
  have hEΓ : f '' (pt '' E) ⊆ Γᶜ := hdisj E hEH fun z hz => by
    have := hz.2; rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at this; exact this.ne'
  -- the Jordan loop
  have hpin : f (pt 0) ∈ K := by simpa using hbdry 0
  have hstart : pt (QuantumZipper.CA.cayley 0) ∈ (univ : Set Sph) := mem_univ _
  have hzΓ : ∃ z, z ∉ Γ := by
    have hz : (c0 : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I ∈ D0 := by
      constructor
      · show 0 < ((c0 : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I).im
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
          Complex.ofReal_re]
        linarith
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R / 2)]
        linarith
    exact ⟨_, hD0Γ (mem_image_of_mem f (mem_image_of_mem pt hz))⟩
  obtain ⟨z0, hz0⟩ := hzΓ
  obtain ⟨A, B, hA, hB, hAB, hcov, hΓA, hΓB⟩ :=
    loop_sides huc hui (hu0.trans hu1.symm) hz0
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hqΓ : u (1 / 2) ∈ Γ := mem_image_of_mem u (Ioo_subset_Icc_self hmid)
  have hqU : u (1 / 2) ∈ Kᶜ := hout _ (hwH _ hmid)
  have hmeet : ∀ C : Set Sph, IsOpen C → C ⊆ Γᶜ → Γ ⊆ closure C →
      (C ∩ f '' (pt '' D0)).Nonempty ∨ (C ∩ f '' (pt '' E)).Nonempty := by
    intro C hC hCΓ hΓC
    obtain ⟨q, hqK, hqC⟩ := mem_closure_iff.1 (hΓC hqΓ) Kᶜ hKcl.isOpen_compl hqU
    obtain ⟨_, ⟨z, hzH, rfl⟩, rfl⟩ := hbij.surjOn hqK
    have hne : ‖z - c0‖ ≠ R := by
      intro h
      have him : 0 < (z - c0).im := by simpa using (show 0 < z.im from hzH)
      have harg0 : 0 < (z - c0).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le)
        fun h' => him.ne' (Complex.arg_eq_zero_iff.1 h'.symm).2
      have hargπ : (z - c0).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _)
        fun h' => him.ne' (Complex.arg_eq_pi_iff.1 h').2
      have hs' : (z - c0).arg / π ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos harg0 Real.pi_pos, (div_lt_one Real.pi_pos).2 hargπ⟩
      have hzw : w ((z - c0).arg / π) = z := by
        show (c0 : ℂ) + R * Complex.exp (((π * ((z - c0).arg / π) : ℝ) : ℂ) * Complex.I) = z
        rw [mul_div_cancel₀ _ Real.pi_ne_zero, ← h, Complex.norm_mul_exp_arg_mul_I]
        ring
      exact hCΓ hqC ⟨_, Ioo_subset_Icc_self hs', by show f (pt (w _)) = _; rw [hzw]⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨_, hqC, mem_image_of_mem f (mem_image_of_mem pt
        ⟨hzH, by rwa [mem_ball, dist_eq_norm]⟩)⟩
    · exact Or.inr ⟨_, hqC, mem_image_of_mem f (mem_image_of_mem pt
        ⟨hzH, by rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]; exact h⟩)⟩
  have hAΓ : A ⊆ Γᶜ := hcov ▸ subset_union_left
  have hBΓ : B ⊆ Γᶜ := hcov ▸ subset_union_right
  -- the constancy argument, with `f D0` on one side and `f E` on the other
  have hfin : ∀ A B : Set Sph, IsOpen A → IsOpen B → Disjoint A B → Γᶜ = A ∪ B →
      Γ ⊆ closure B → f '' (pt '' D0) ⊆ A → f '' (pt '' E) ⊆ B → False := by
    intro A B hA hB hAB hcov hΓB hDA hEB
    -- the outer boundary
    set L : Set Sph := insert pole (pt '' (Complex.ofReal '' Iio x)) ∪
      insert pole (pt '' (Complex.ofReal '' Ioi y)) with hL
    have hIio : ∀ t : ℝ, t < x → pt (t : ℂ) ∈ closure (pt '' E) := by
      intro t ht
      refine pt_mem_closure_of_up t ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨by simpa [H, QuantumZipper.H] using hε, ?_⟩
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
      rw [abs_of_neg (show t - c0 < 0 by linarith)]; linarith
    have hIoi : ∀ t : ℝ, y < t → pt (t : ℂ) ∈ closure (pt '' E) := by
      intro t ht
      refine pt_mem_closure_of_up t ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨by simpa [H, QuantumZipper.H] using hε, ?_⟩
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
      refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
      rw [abs_of_pos (show 0 < t - c0 by linarith)]; linarith
    have hpoleE : pole ∈ closure (pt '' E) := by
      refine pole_mem_closure_of (z := fun n => (c0 : ℂ) + ((R + 1 + n : ℝ) : ℂ) * Complex.I)
        (fun n => ?_) ?_
      · have hn : (0 : ℝ) < R + 1 + n := by positivity
        constructor
        · show 0 < ((c0 : ℂ) + ((R + 1 + n : ℝ) : ℂ) * Complex.I).im
          simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
            Complex.ofReal_re]
          exact hn
        · rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, add_sub_cancel_left, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      · refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
          Complex.ofReal_re]
        exact le_trans (by linarith) (le_abs_self _)
    have hEcl : pt '' E ⊆ closure half := (hsub E hEH).trans subset_closure
    have hLE : L ⊆ closure (pt '' E) := by
      rintro q ((rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩) | (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩))
      exacts [hpoleE, hIio t ht, hpoleE, hIoi t ht]
    have hLcl : L ⊆ closure half := hLE.trans (closure_minimal hEcl isClosed_closure)
    have hpoleIio : pole ∈ closure (pt '' (Complex.ofReal '' Iio x)) := by
      refine pole_mem_closure_of (z := fun n => ((-(n : ℝ)) : ℂ))
        (fun n => ⟨-(n : ℝ), ?_, by push_cast; rfl⟩) ?_
      · exact lt_of_le_of_lt (neg_nonpos.2 (Nat.cast_nonneg n)) hx
      · simpa [norm_neg] using tendsto_natCast_atTop_atTop (R := ℝ)
    have hpoleIoi : pole ∈ closure (pt '' (Complex.ofReal '' Ioi y)) := by
      refine pole_mem_closure_of (z := fun n => (((y + 1 + n : ℝ)) : ℂ))
        (fun n => ⟨y + 1 + n, ?_, rfl⟩) ?_
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        show y < y + 1 + n
        linarith
      · refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_trans (by linarith) (le_abs_self _)
    have hLc : IsPreconnected L := by
      have h2 : ∀ I : Set ℝ, IsPreconnected I → pole ∈ closure (pt '' (Complex.ofReal '' I)) →
          IsPreconnected (insert pole (pt '' (Complex.ofReal '' I))) := fun I hI h => by
        refine IsPreconnected.subset_closure
          ((hI.image _ Complex.continuous_ofReal.continuousOn).image _
            OnePoint.continuous_coe.continuousOn) (subset_insert _ _) ?_
        exact insert_subset h subset_closure
      exact IsPreconnected.union pole (mem_insert _ _) (mem_insert _ _)
        (h2 _ isPreconnected_Iio hpoleIio) (h2 _ isPreconnected_Ioi hpoleIoi)
    have hfL : IsPreconnected (f '' L) := hLc.image _ (hfc.mono hLcl)
    have hLK : f '' L ⊆ K := by
      rintro _ ⟨q, ((rfl | ⟨_, ⟨t, -, rfl⟩, rfl⟩) | (rfl | ⟨_, ⟨t, -, rfl⟩, rfl⟩)), rfl⟩
      · rw [h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · exact hbdry t
      · rw [h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · exact hbdry t
    have hstartL : c.start ∈ f '' L := by
      refine ⟨pt ((0 : ℝ) : ℂ), Or.inl (Or.inr ⟨_, ⟨0, hx, rfl⟩, rfl⟩), ?_⟩
      rw [Complex.ofReal_zero, h0]
    have hfinL : c.finish ∈ f '' L := ⟨pole, Or.inl (Or.inl rfl), h1⟩
    have hKL : K ⊆ f '' L := by
      have hrc : Continuous c.run := N17_2Window.continuous_run c
      have hpre : IsPreconnected (unitInterval ∩ c.run ⁻¹' (f '' L)) := by
        have hcomp : CompactSpace unitInterval := inferInstance
        let h : unitInterval → Sph := fun t => c.run t
        have hh : IsInducing h := (Continuous.isClosedEmbedding (f := h)
          (hrc.comp continuous_subtype_val) (fun a b hab => Subtype.ext (hs a.2 b.2 hab))).isInducing
        have : IsPreconnected (h ⁻¹' (f '' L)) := by
          refine hh.isPreconnected_image.1 ?_
          have himg : h '' (h ⁻¹' (f '' L)) = f '' L := by
            refine image_preimage_eq_of_subset (hLK.trans ?_)
            rintro _ ⟨t, ht, rfl⟩
            exact ⟨⟨t, ht⟩, rfl⟩
          rw [himg]; exact hfL
        have h3 := this.image Subtype.val continuous_subtype_val.continuousOn
        have h4 : Subtype.val '' (h ⁻¹' (f '' L)) = unitInterval ∩ c.run ⁻¹' (f '' L) :=
          Subtype.image_preimage_coe unitInterval (c.run ⁻¹' (f '' L))
        rwa [h4] at h3
      rintro _ ⟨t, ht, rfl⟩
      have := hpre.Icc_subset (a := 0) (b := 1) ⟨⟨le_rfl, zero_le_one⟩, hstartL⟩
        ⟨⟨zero_le_one, le_rfl⟩, hfinL⟩ ht
      exact this.2
    have hfLE : f '' L ⊆ closure (f '' (pt '' E)) := by
      refine (image_mono hLE).trans ?_
      exact (hfc.mono (closure_minimal hEcl isClosed_closure)).image_closure
    have hKB : ∀ q ∈ K, q ≠ p → q ∈ B := by
      intro q hq hqp
      have hqB : q ∈ closure B := closure_mono hEB (hfLE (hKL hq))
      have hqΓ : q ∈ Γᶜ := fun h => hqp (hΓK q h hq)
      rw [hcov] at hqΓ
      rcases hqΓ with h | h
      · obtain ⟨r, hrA, hrB⟩ := mem_closure_iff.1 hqB A hA h
        exact (Set.disjoint_left.1 hAB hrA hrB).elim
      · exact h
    have hconst : ∀ t ∈ Ioo x y, f (pt (t : ℂ)) = p := by
      intro t ht
      by_contra hne
      have htB := hKB _ (hbdry t) hne
      have htD : pt (t : ℂ) ∈ closure (pt '' D0) := by
        refine pt_mem_closure_of_up t ?_
        have hlt : ‖((t : ℂ)) - c0‖ < R := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, hR, hc0]
          constructor <;> linarith [ht.1, ht.2]
        have hcont : Tendsto (fun ε : ℝ => ‖(t : ℂ) + ε * Complex.I - c0‖) (𝓝[>] (0 : ℝ))
            (𝓝 ‖(t : ℂ) - c0‖) := by
          have : Continuous (fun ε : ℝ => ‖(t : ℂ) + ε * Complex.I - c0‖) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hcont.eventually_lt_const hlt] with ε hε h
        exact ⟨by simpa [H, QuantumZipper.H] using hε, by rwa [mem_ball, dist_eq_norm]⟩
      have htcl : closure (pt '' D0) ⊆ closure half :=
        closure_minimal ((hsub D0 hD0H).trans subset_closure) isClosed_closure
      have htA : f (pt (t : ℂ)) ∈ closure A :=
        closure_mono hDA ((hfc.mono htcl).image_closure (mem_image_of_mem f htD))
      obtain ⟨r, hrB, hrA⟩ := mem_closure_iff.1 htA B hB htB
      exact Set.disjoint_left.1 hAB hrA hrB
    have hlt : π + 2 * Real.arctan x < π + 2 * Real.arctan y := by
      have := Real.arctan_strictMono hxy
      linarith
    refine ArcNonconstancy.not_const_on_arc hg hlt p fun v hv => ?_
    have hθ : (v - π) / 2 ∈ Ioo (Real.arctan x) (Real.arctan y) :=
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hθ' : (v - π) / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨(Real.neg_pi_div_two_lt_arctan x).trans hθ.1, hθ.2.trans (Real.arctan_lt_pi_div_two y)⟩
    set t := Real.tan ((v - π) / 2) with ht
    have hat : Real.arctan t = (v - π) / 2 := Real.arctan_tan hθ'.1 hθ'.2
    have htI : t ∈ Ioo x y := by
      rw [← hat] at hθ
      exact ⟨Real.arctan_strictMono.lt_iff_lt.1 hθ.1, Real.arctan_strictMono.lt_iff_lt.1 hθ.2⟩
    have hv' : v = π + 2 * Real.arctan t := by rw [hat]; ring
    rw [hv', hgf]
    exact hconst t htI
  -- `f D0` and `f E` lie on different sides
  have hside : ∀ S : Set Sph, IsPreconnected S → S ⊆ Γᶜ → S ⊆ A ∨ S ⊆ B := fun S hS' h =>
    hS'.subset_or_subset hA hB hAB (hcov ▸ h)
  have hne : ∀ S : Set Sph, ∀ C : Set Sph, (C ∩ S).Nonempty → ∀ C' : Set Sph, Disjoint C C' →
      ¬ S ⊆ C' := fun S C ⟨q, h1', h2'⟩ C' hd h => Set.disjoint_left.1 hd h1' (h h2')
  have hmA := hmeet A hA hAΓ hΓA
  have hmB := hmeet B hB hBΓ hΓB
  rcases hside _ (himc D0 hD0H hD0c) hD0Γ with hD | hD <;>
    rcases hside _ (himc E hEH hEc) hEΓ with hE' | hE'
  · rcases hmB with h | h
    exacts [hne _ B h A hAB.symm hD, hne _ B h A hAB.symm hE']
  · exact hfin A B hA hB hAB hcov hΓB hD hE'
  · exact hfin B A hB hA hAB.symm (by rw [union_comm]; exact hcov) hΓA hD hE'
  · rcases hmA with h | h
    exacts [hne _ A h B hAB hD, hne _ A h B hAB hE']

/-- A slit chart is injective on the closed half plane away from the negative boundary. -/
theorem slit_injOn {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) :
    InjOn (fun z : ℂ => c.slitChart (pt z)) {z | 0 ≤ z.im ∧ (z.im = 0 → 0 < z.re)} := by
  have hext : Extended c.slitChart half c.traceᶜ := (N46_2Fin.slit_spec hs hp).1
  obtain ⟨⟨-, -, hbij, -, -⟩, -⟩ := id hext
  have hKcl : IsClosed c.trace := (N19_2.isCompact_trace c).isClosed
  have hg := N46_2Fin.disc_ext hext
  have hreal : ∀ t : ℝ, c.slitChart (pt (t : ℂ)) ∈ c.trace := by
    intro t
    have hne : (t : ℂ) + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    have hT : T (pt (t : ℂ)) = cpt (π + 2 * Real.arctan t) := by
      rw [T_pt hne, cayley_ofReal]
      rfl
    have hc : cpt (π + 2 * Real.arctan t) ∈ unitCircle :=
      ⟨cis (π + 2 * Real.arctan t), by
        show cis (π + 2 * Real.arctan t) ∈ circle
        exact mem_sphere_zero_iff_norm.2 (ArcNonconstancy.norm_cis _), rfl⟩
    have h2 := ArcNonconstancy.mapsTo_frontier hg hc
    rw [← hT, frontier_compl, Function.comp_apply, T.symm_apply_apply] at h2
    exact hKcl.frontier_subset h2
  have hin : ∀ z : ℂ, 0 < z.im → c.slitChart (pt z) ∉ c.trace := fun z hz =>
    hbij.mapsTo ⟨z, hz, rfl⟩
  have hr : ∀ z : ℂ, z.im = 0 → (z.re : ℂ) = z := fun z h => Complex.ext rfl (by simp [h])
  intro a ha b hb hab
  rcases ha.1.lt_or_eq with ha1 | ha1 <;> rcases hb.1.lt_or_eq with hb1 | hb1
  · exact OnePoint.coe_injective (hbij.injOn ⟨a, ha1, rfl⟩ ⟨b, hb1, rfl⟩ hab)
  · refine absurd ?_ (hin a ha1)
    have := hreal b.re
    rw [hr b hb1.symm] at this
    exact (show c.slitChart (pt a) = c.slitChart (pt b) from hab) ▸ this
  · refine absurd ?_ (hin b hb1)
    have := hreal a.re
    rw [hr a ha1.symm] at this
    exact (show c.slitChart (pt a) = c.slitChart (pt b) from hab) ▸ this
  · have har := hr a ha1.symm
    have hbr := hr b hb1.symm
    have h2 : c.slitChart (pt (a.re : ℂ)) = c.slitChart (pt (b.re : ℂ)) := by
      rw [har, hbr]; exact hab
    rcases lt_trichotomy a.re b.re with h | h | h
    · exact absurd h2 (slit_injOn_reals hs hp (ha.2 ha1.symm) h)
    · rw [← har, ← hbr, h]
    · exact absurd h2.symm (slit_injOn_reals hs hp (hb.2 hb1.symm) h)

end IGBlueprint.Lib.N46_1
