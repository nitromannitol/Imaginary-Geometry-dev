import Mathlib

/-! The ring map of a hull, read on the closed strip.

`g` maps the closed ring `e^{-s} ≤ |z| ≤ 1` into the disc, the open ring onto the disc minus a hull `K` that
contains `closedBall 0 (e^{-m})`, the unit circle onto itself, and `g 1 = 1`. Then `g (exp (w - s)) = exp (Φ w - m)`
for a continuous `Φ` on the strip `0 ≤ re w ≤ s`, which keeps the strip structure: it commutes with the translation by
`2πi`, sends `s` to `m` and the outer edge at heights `(0, 2π)` into the same heights. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownLift

/-- A continuous function with integer values on a preconnected set is constant. -/
theorem const_of_int {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : ContinuousOn f S) (hint : ∀ x ∈ S, ∃ n : ℤ, f x = n) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  by_contra hne
  have key : ∀ a ∈ S, ∀ b ∈ S, f a < f b → False := by
    intro a ha b hb hlt
    obtain ⟨n, hn⟩ := hint a ha
    obtain ⟨p, hp⟩ := hint b hb
    have hnp : n < p := by rw [hn, hp] at hlt; exact_mod_cast hlt
    have hp' : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (f a) (f b) := by
      rw [hn, hp]; constructor <;> linarith
    obtain ⟨c, hc, hfc⟩ := hS.intermediate_value ha hb hf hmem
    obtain ⟨r, hr⟩ := hint c hc
    rw [hr] at hfc
    have h2 : (2 * r : ℤ) = 2 * n + 1 := by
      have : (2 : ℝ) * r = 2 * n + 1 := by linarith
      exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a ha b hb h
  · exact key b hb a ha h

theorem exists_lift (m s : ℝ) (K : Set ℂ) (g : ℂ → ℂ) (hs : 0 < s)
    (hK : closedBall (0 : ℂ) (Real.exp (-m)) ⊆ K)
    (hcont : ContinuousOn g {z : ℂ | Real.exp (-s) ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1})
    (hbij : BijOn g {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} (ball 0 1 \ K))
    (hedge : BijOn g (sphere 0 1) (sphere 0 1)) (hone : g 1 = 1) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ {w : ℂ | w.re ∈ Icc 0 s} ∧
      (∀ w ∈ {w : ℂ | w.re ∈ Icc 0 s}, Complex.exp (Φ w - m) = g (Complex.exp (w - s))) ∧
      (∀ w : ℂ, w.re ∈ Ioo 0 s → (Φ w).re ∈ Ioo 0 m) ∧ Φ s = m ∧
      (∀ y ∈ Ioo 0 (2 * π), ∃ y' ∈ Ioo 0 (2 * π), Φ (s + y * I) = m + y' * I) ∧
      (∀ w ∈ {w : ℂ | w.re ∈ Icc 0 s}, Φ (w + (2 * π : ℝ) * I) = Φ w + (2 * π : ℝ) * I) := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Icc 0 s} with hS
  set C : Set ℂ := {z : ℂ | Real.exp (-s) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} with hC
  have ha1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have ha0 := Real.exp_pos (-s)
  -- the closed ring lies in the closure of the open one
  have hclos : C ⊆ closure {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} := by
    intro z hz
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha0 hz.1
    set u : ℂ := z / (‖z‖ : ℂ) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le, div_self hz0.ne']
    have hzu : (‖z‖ : ℂ) * u = z := by
      rw [hu, mul_div_cancel₀]
      exact_mod_cast hz0.ne'
    have hr : ‖z‖ ∈ closure (Ioo (Real.exp (-s)) 1) := by
      rw [closure_Ioo ha1.ne]; exact hz
    have hmaps : MapsTo (fun r : ℝ => (r : ℂ) * u) (Ioo (Real.exp (-s)) 1)
        {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} := by
      intro r hr
      have : ‖(r : ℂ) * u‖ = r := by
        rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (ha0.trans hr.1))]
      exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
    have := map_mem_closure (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * u) hr hmaps
    simpa only [hzu] using this
  have hlow : ∀ z ∈ C, Real.exp (-m) ≤ ‖g z‖ := by
    intro z hz
    have hmaps : MapsTo g {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} {y : ℂ | Real.exp (-m) ≤ ‖y‖} := by
      intro y hy
      have h := hbij.mapsTo hy
      have : g y ∉ closedBall (0 : ℂ) (Real.exp (-m)) := fun hc => h.2 (hK hc)
      rw [mem_closedBall_zero_iff] at this
      exact le_of_lt (not_le.mp this)
    have hsub : {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} ⊆ C := fun y hy => ⟨hy.1.le, hy.2.le⟩
    have h1 : ContinuousWithinAt g {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} z := (hcont z hz).mono hsub
    have := h1.mem_closure (hclos hz) hmaps
    rwa [(isClosed_le continuous_const continuous_norm).closure_eq] at this
  set h : ℂ → ℂ := fun w => g (Complex.exp (w - s)) with hh
  have hnorm : ∀ w : ℂ, ‖Complex.exp (w - s)‖ = Real.exp (w.re - s) := fun w => by
    rw [Complex.norm_exp]; simp
  have hmapC : MapsTo (fun w : ℂ => Complex.exp (w - s)) S C := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [hnorm]; exact Real.exp_le_exp.mpr (by linarith [hw.1])
    · rw [hnorm, Real.exp_le_one_iff]; linarith [hw.2]
  have hhc : ContinuousOn h S := hcont.comp (by fun_prop) hmapC
  have hh0 : ∀ w ∈ S, h w ≠ 0 := by
    intro w hw h0
    have := hlow _ (hmapC hw)
    change Real.exp (-m) ≤ ‖h w‖ at this
    rw [h0, norm_zero] at this
    exact absurd this (not_le.mpr (Real.exp_pos _))
  have hSc : Convex ℝ S := (convex_Icc (0 : ℝ) s).linear_preimage Complex.reLm
  have hsS : (s : ℂ) ∈ S := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.le]
  have : ContractibleSpace S := hSc.contractibleSpace ⟨_, hsS⟩
  have : LocallyPathConnectedSpace S := hSc.locallyPathConnectedSpace
  -- the logarithm
  let H : C(S, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨h w, hh0 w w.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hhc).subtype_mk _⟩
  have hs1 : h s = 1 := by simp [hh, hone]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts H ⟨_, hsS⟩ 0
    (Subtype.ext (show Complex.exp 0 = h s by rw [Complex.exp_zero, hs1]))
  classical
  set L : ℂ → ℂ := fun w => if hw : w ∈ S then F ⟨w, hw⟩ else 0 with hL
  have hLS : ∀ w (hw : w ∈ S), L w = F ⟨w, hw⟩ := fun w hw => by simp [hL, hw]
  have hLc : ContinuousOn L S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict L = F := funext fun w => hLS w w.2
    rw [this]; exact F.continuous
  have hexp : ∀ w ∈ S, Complex.exp (L w) = h w := by
    intro w hw
    rw [hLS w hw]
    exact congrArg Subtype.val (congrFun hF ⟨w, hw⟩)
  have hLs : L s = 0 := by rw [hLS _ hsS]; exact hF0
  have hint : ∀ w : ℂ, w.re ∈ Ioo 0 s → S ∈ 𝓝 w := by
    intro w hw
    exact mem_of_superset ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hw)
      fun x hx => Ioo_subset_Icc_self hx
  have hLd : ∀ w : ℂ, w.re ∈ Ioo 0 s → DifferentiableAt ℂ L w := by
    intro w hw
    have hwS : w ∈ S := Ioo_subset_Icc_self hw
    have hAnn : Complex.exp (w - s) ∈ {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} := by
      refine ⟨?_, ?_⟩
      · rw [hnorm]; exact Real.exp_lt_exp.mpr (by linarith [hw.1])
      · rw [hnorm, Real.exp_lt_one_iff]; linarith [hw.2]
    have hopen : IsOpen {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hhd : DifferentiableAt ℂ h w :=
      (hdiff.differentiableAt (hopen.mem_nhds hAnn)).comp w (by fun_prop)
    have hq : DifferentiableAt ℂ (fun x => L w + Complex.log (h x / h w)) w := by
      refine DifferentiableAt.const_add _ (DifferentiableAt.clog (hhd.div_const _) ?_)
      rw [div_self (hh0 w hwS)]
      exact Complex.one_mem_slitPlane
    refine hq.congr_of_eventuallyEq ?_
    have hcw : ContinuousAt L w := hLc.continuousAt (hint w hw)
    have hsmall : ∀ᶠ x in 𝓝 w, (L x - L w).im ∈ Ioo (-π) π := by
      have : ContinuousAt (fun x => (L x - L w).im) w :=
        Complex.continuous_im.continuousAt.comp (hcw.sub continuousAt_const)
      exact this.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
    filter_upwards [hsmall, hint w hw] with x hx hxS
    have he : Complex.exp (L x - L w) = h x / h w := by
      rw [Complex.exp_sub, hexp x hxS, hexp w hwS]
    rw [← he, Complex.log_exp hx.1 hx.2.le]
    ring
  -- translation by `2πi`
  have htS : ∀ w ∈ S, w + (2 * π : ℝ) * I ∈ S := by
    intro w hw
    show (w + (2 * π : ℝ) * I).re ∈ Icc 0 s
    have hw' : w.re ∈ Icc 0 s := hw
    simpa using hw'
  have hper : ∀ w, h (w + (2 * π : ℝ) * I) = h w := by
    intro w
    have : Complex.exp (w + (2 * π : ℝ) * I - s) = Complex.exp (w - s) := by
      have e : w + (2 * π : ℝ) * I - s = (w - s) + 2 * π * I := by push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hh, this]
  have hzint : ∀ w ∈ S, ∃ n : ℤ, L (w + (2 * π : ℝ) * I) - L w = n * (2 * π * I) := by
    intro w hw
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hexp _ (htS w hw), hexp w hw, hper, div_self (hh0 w hw)]
  obtain ⟨k, hk0⟩ := hzint s hsS
  have hk : ∀ w ∈ S, L (w + (2 * π : ℝ) * I) = L w + k * (2 * π * I) := by
    intro w hw
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    set d : ℂ → ℝ := fun x => (L (x + (2 * π : ℝ) * I) - L x).im / (2 * π) with hd
    have hdc : ContinuousOn d S := by
      refine (Complex.continuous_im.comp_continuousOn
        ((hLc.comp (by fun_prop) fun x hx => htS x hx).sub hLc)).div_const _
    have hdv : ∀ x ∈ S, ∀ n : ℤ, L (x + (2 * π : ℝ) * I) - L x = n * (2 * π * I) → d x = n := by
      intro x _ n hn
      have him : ((n : ℂ) * (2 * π * I)).im = (n : ℝ) * (2 * π) := by simp
      rw [hd]; simp only [hn, him]
      field_simp
    obtain ⟨n, hn⟩ := hzint w hw
    have := const_of_int hSc.isPreconnected hdc
      (fun x hx => by obtain ⟨p, hp⟩ := hzint x hx; exact ⟨p, hdv x hx p hp⟩) hw hsS
    rw [hdv w hw n hn, hdv _ hsS k hk0] at this
    have hnk : n = k := by exact_mod_cast this
    rw [← hnk, ← hn]
    ring
  -- the real part on the two vertical lines
  have hre : ∀ w ∈ S, (L w).re = Real.log ‖h w‖ := by
    intro w hw
    rw [← hexp w hw, Complex.norm_exp, Real.log_exp]
  have hsphere : ∀ y : ℝ, Complex.exp (((s : ℂ) + y * I) - s) ∈ sphere (0 : ℂ) 1 := by
    intro y
    rw [mem_sphere_zero_iff_norm, add_sub_cancel_left, Complex.norm_exp_ofReal_mul_I]
  have hvS : ∀ x ∈ Icc 0 s, ∀ y : ℝ, (x : ℂ) + y * I ∈ S := by
    intro x hx y
    show ((x : ℂ) + y * I).re ∈ Icc 0 s
    simpa using hx
  have hre1 : ∀ y : ℝ, (L ((s : ℂ) + y * I)).re = 0 := by
    intro y
    rw [hre _ (hvS s ⟨hs.le, le_rfl⟩ y)]
    have := hedge.mapsTo (hsphere y)
    rw [mem_sphere_zero_iff_norm] at this
    change ‖h _‖ = 1 at this
    rw [this, Real.log_one]
  have hkpos : (0 : ℤ) < k := by
    set x1 : ℝ := s / 2 with hx1
    have hx1s : x1 ∈ Ioo 0 s := ⟨by positivity, by rw [hx1]; linarith⟩
    set z : ℂ := (x1 : ℂ) with hz
    set w : ℂ := (s : ℂ) + (2 * π : ℝ) * I with hw
    have hzre : z.re = x1 := by simp [hz]
    have hzim : z.im = 0 := by simp [hz]
    have hwre : w.re = s := by simp [hw]
    have hwim : w.im = 2 * π := by simp [hw]
    have h2 : (0 : ℝ) < 2 * π := by positivity
    have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn L z w
      (hLc.mono (by
        intro u hu
        have hu1 := hu.1
        rw [hzre, hwre, uIcc_of_le hx1s.2.le] at hu1
        exact ⟨hx1s.1.le.trans hu1.1, hu1.2⟩))
      (by
        intro u hu
        have hu1 := hu.1
        rw [hzre, hwre, min_eq_left hx1s.2.le, max_eq_right hx1s.2.le] at hu1
        exact (hLd u ⟨hx1s.1.trans hu1.1, hu1.2⟩).differentiableWithinAt)
    rw [hzre, hzim, hwre, hwim] at hrect
    have htop : (∫ x : ℝ in x1..s, L (x + (2 * π : ℝ) * I))
        = (∫ x : ℝ in x1..s, L (x + (0 : ℝ) * I)) + ((s - x1 : ℝ) : ℂ) * (k * (2 * π * I)) := by
      have hci : IntervalIntegrable (fun x : ℝ => L (x + (0 : ℝ) * I)) MeasureTheory.volume x1 s := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx1s.2.le]
        exact hLc.comp (by fun_prop) fun x hx => hvS x ⟨hx1s.1.le.trans hx.1, hx.2⟩ 0
      have : (∫ x : ℝ in x1..s, L (x + (2 * π : ℝ) * I))
          = ∫ x : ℝ in x1..s, (L (x + (0 : ℝ) * I) + k * (2 * π * I)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hx1s.2.le] at hx
        have hxS := hvS x ⟨hx1s.1.le.trans hx.1, hx.2⟩ 0
        have := hk _ hxS
        simpa using this
      rw [this, intervalIntegral.integral_add hci intervalIntegrable_const, intervalIntegral.integral_const,
        Complex.real_smul]
    rw [htop] at hrect
    have hvi : ∀ x ∈ Icc 0 s, IntervalIntegrable (fun y : ℝ => L (x + y * I)) MeasureTheory.volume 0 (2 * π) := by
      intro x hx
      exact (hLc.comp_continuous (by fun_prop) fun y => hvS x hx y).intervalIntegrable _ _
    have hsI := hvi s ⟨hs.le, le_rfl⟩
    have hx1I := hvi x1 (Ioo_subset_Icc_self hx1s)
    have hmain : (∫ y : ℝ in (0 : ℝ)..(2 * π), L (s + y * I)) - (∫ y : ℝ in (0 : ℝ)..(2 * π), L (x1 + y * I))
        = ((s - x1) * (k * (2 * π)) : ℝ) := by
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [smul_eq_mul, smul_eq_mul] at hrect
      push_cast at hrect ⊢
      linear_combination hrect
    have hr := congrArg Complex.re hmain
    rw [Complex.sub_re, Complex.ofReal_re] at hr
    have hre_int : ∀ f : ℝ → ℂ, IntervalIntegrable f MeasureTheory.volume 0 (2 * π) →
        (∫ y : ℝ in (0 : ℝ)..(2 * π), f y).re = ∫ y : ℝ in (0 : ℝ)..(2 * π), (f y).re := fun f hf =>
      (Complex.reCLM.intervalIntegral_comp_comm hf).symm
    rw [hre_int _ hsI, hre_int _ hx1I] at hr
    simp only [hre1, intervalIntegral.integral_zero] at hr
    have hneg : (∫ y : ℝ in (0 : ℝ)..(2 * π), (L (x1 + y * I)).re) < 0 := by
      have hc : Continuous fun y : ℝ => (L (x1 + y * I)).re :=
        Complex.continuous_re.comp (hLc.comp_continuous (by fun_prop) fun y => hvS x1 (Ioo_subset_Icc_self hx1s) y)
      have hlt : ∀ y : ℝ, (L (x1 + y * I)).re < 0 := by
        intro y
        have hyS := hvS x1 (Ioo_subset_Icc_self hx1s) y
        rw [hre _ hyS]
        have hAnn : Complex.exp (((x1 : ℂ) + y * I) - s) ∈ {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} := by
          have hre' : ((x1 : ℂ) + y * I).re = x1 := by simp
          refine ⟨?_, ?_⟩
          · rw [hnorm, hre']; exact Real.exp_lt_exp.mpr (by linarith [hx1s.1])
          · rw [hnorm, hre', Real.exp_lt_one_iff]; linarith [hx1s.2]
        have := (hbij.mapsTo hAnn).1
        rw [mem_ball_zero_iff] at this
        exact Real.log_neg (norm_pos_iff.mpr (hh0 _ hyS)) this
      have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h2 hc.continuousOn
        continuousOn_const (fun y _ => (hlt y).le) ⟨0, left_mem_Icc.mpr h2.le, hlt 0⟩
      simpa using this
    have hpos : 0 < (s - x1) * (k * (2 * π)) := by rw [← hr]; linarith
    have h1 : 0 < s - x1 := by linarith [hx1s.2]
    have h3 : (0 : ℝ) < k := pos_of_mul_pos_left (pos_of_mul_pos_right hpos h1.le) h2.le
    exact_mod_cast h3
  -- the outer edge
  set φ : ℝ → ℝ := fun y => (L ((s : ℂ) + y * I)).im with hφ
  have hφc : Continuous φ :=
    Complex.continuous_im.comp (hLc.comp_continuous (by fun_prop) fun y => hvS s ⟨hs.le, le_rfl⟩ y)
  have hφL : ∀ y : ℝ, L ((s : ℂ) + y * I) = (φ y : ℂ) * I := by
    intro y
    apply Complex.ext
    · simp [hre1 y]
    · simp [hφ]
  have hφ0 : φ 0 = 0 := by simp [hφ, hLs]
  have hφ1 : φ (2 * π) = k * (2 * π) := by
    have := hk s hsS
    rw [hLs, zero_add] at this
    show (L ((s : ℂ) + (2 * π : ℝ) * I)).im = k * (2 * π)
    rw [this]
    simp
  have hφne : ∀ y ∈ Ioo 0 (2 * π), ∀ n : ℤ, φ y ≠ n * (2 * π) := by
    intro y hy n hn
    have h1 : h ((s : ℂ) + y * I) = 1 := by
      rw [← hexp _ (hvS s ⟨hs.le, le_rfl⟩ y), hφL y, hn, Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    have h2 : Complex.exp (((s : ℂ) + y * I) - s) = 1 :=
      hedge.injOn (hsphere y) (by simp) (h1.trans hone.symm)
    rw [add_sub_cancel_left, Complex.exp_eq_one_iff] at h2
    obtain ⟨p, hp⟩ := h2
    have hyp : y = p * (2 * π) := by
      have := congrArg Complex.im hp
      simpa using this
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have hp0 : (0 : ℝ) < p := pos_of_mul_pos_left (hyp ▸ hy.1) h2π.le
    have hp1 : (p : ℝ) < 1 := by
      have := hyp ▸ hy.2
      exact lt_of_mul_lt_mul_right (by simpa using this) h2π.le
    have a0 : (0 : ℤ) < p := by exact_mod_cast hp0
    have a1 : p < (1 : ℤ) := by exact_mod_cast hp1
    omega
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hk1 : k = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    have hmem : (1 : ℤ) * (2 * π) ∈ Ioo (φ 0) (φ (2 * π)) := by
      rw [hφ0, hφ1]
      constructor
      · simpa using h2π
      · push_cast; nlinarith
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Ioo h2π.le hφc.continuousOn hmem
    exact hφne y hy 1 hyv
  have hφ1' : φ (2 * π) = 2 * π := by rw [hφ1, hk1]; simp
  have hφin : ∀ y ∈ Ioo 0 (2 * π), φ y ∈ Ioo 0 (2 * π) := by
    intro y hy
    have h0 : φ y ≠ 0 := by simpa using hφne y hy 0
    have h1 : φ y ≠ 2 * π := by simpa using hφne y hy 1
    constructor
    · by_contra hc
      have hlt : φ y < 0 := lt_of_le_of_ne (not_lt.mp hc) h0
      have hmem : (0 : ℝ) ∈ Ioo (φ y) (φ (2 * π)) := ⟨hlt, hφ1'.symm ▸ h2π⟩
      obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo hy.2.le hφc.continuousOn hmem
      exact hφne u ⟨hy.1.trans hu.1, hu.2⟩ 0 (by simpa using huv)
    · by_contra hc
      have hlt : 2 * π < φ y := lt_of_le_of_ne (not_lt.mp hc) h1.symm
      have hmem : 2 * π ∈ Ioo (φ 0) (φ y) := ⟨hφ0.symm ▸ h2π, hlt⟩
      obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo hy.1.le hφc.continuousOn hmem
      exact hφne u ⟨hu.1, hu.2.trans hy.2⟩ 1 (by simpa using huv)
  refine ⟨fun w => L w + m, hLc.add continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [add_sub_cancel_right]
    exact hexp w hw
  · intro w hw
    have hwS : w ∈ S := Ioo_subset_Icc_self hw
    have hAnn : Complex.exp (w - s) ∈ {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1} := by
      refine ⟨?_, ?_⟩
      · rw [hnorm]; exact Real.exp_lt_exp.mpr (by linarith [hw.1])
      · rw [hnorm, Real.exp_lt_one_iff]; linarith [hw.2]
    have hb := hbij.mapsTo hAnn
    have h1 : ‖h w‖ < 1 := mem_ball_zero_iff.mp hb.1
    have h2 : Real.exp (-m) < ‖h w‖ := by
      have : h w ∉ closedBall (0 : ℂ) (Real.exp (-m)) := fun hc => hb.2 (hK hc)
      rw [mem_closedBall_zero_iff] at this
      exact not_le.mp this
    have h3 : 0 < ‖h w‖ := (Real.exp_pos _).trans h2
    have h4 : Real.log ‖h w‖ < 0 := Real.log_neg h3 h1
    have h5 : -m < Real.log ‖h w‖ := (Real.lt_log_iff_exp_lt h3).mpr h2
    rw [Complex.add_re, Complex.ofReal_re, hre w hwS]
    exact ⟨by linarith, by linarith⟩
  · show L s + m = m
    rw [hLs, zero_add]
  · intro y hy
    refine ⟨φ y, hφin y hy, ?_⟩
    show L (s + y * I) + m = m + φ y * I
    rw [hφL y, add_comm]
  · intro w hw
    show L (w + (2 * π : ℝ) * I) + m = L w + m + (2 * π : ℝ) * I
    rw [hk w hw, hk1]
    push_cast
    ring

end IGBlueprint.Lib.GrownLift
