import IGBlueprint.Lib.N27_5BankCompare
import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5
open IGBlueprint

/-- The half disk with its flat side. -/
def closedSide : Set ℂ := halfDisk 1 ∪ flat

theorem mem_halfDisk_one {z : ℂ} : z ∈ halfDisk 1 ↔ 0 < z.im ∧ ‖z‖ < 1 := by
  refine ⟨fun h => ⟨h.1, by simpa using mem_ball_zero_iff.1 h.2⟩,
    fun h => ⟨h.1, mem_ball_zero_iff.2 h.2⟩⟩

theorem closedSide_bounds {z : ℂ} (hz : z ∈ closedSide) : 0 ≤ z.im ∧ ‖z‖ < 1 := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact ⟨(mem_halfDisk_one.1 hz).1.le, (mem_halfDisk_one.1 hz).2⟩
  · refine ⟨by simp, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx

/-- A segment from an inner point to any point of the closed side is inner. -/
theorem combo_mem_halfDisk {c y : ℂ} (hc : c ∈ halfDisk 1) (hy : y ∈ closedSide)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • c + b • y ∈ halfDisk 1 := by
  obtain ⟨hci, hcn⟩ := mem_halfDisk_one.1 hc
  obtain ⟨hyi, hyn⟩ := closedSide_bounds hy
  refine mem_halfDisk_one.2 ⟨?_, ?_⟩
  · simp only [add_im, smul_im, smul_eq_mul]
    nlinarith [mul_pos ha hci, mul_nonneg hb hyi]
  · calc ‖a • c + b • y‖ ≤ ‖a • c‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖c‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb]
      _ < a + b := by
        have h1 : a * ‖c‖ < a * 1 := mul_lt_mul_of_pos_left hcn ha
        have h2 : b * ‖y‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hyn.le hb
        linarith
      _ = 1 := hab

theorem midpoint_mem_halfDisk : (I / 2 : ℂ) ∈ halfDisk 1 := by
  refine mem_halfDisk_one.2 ⟨by norm_num, ?_⟩
  rw [norm_div, Complex.norm_I]
  norm_num

theorem chordDomain_of_inner {p : ℂ × ℂ} (h1 : p.1 ∈ halfDisk 1) (h2 : p.2 ∈ halfDisk 1) :
    p ∈ chordDomain :=
  ⟨Or.inl h1, Or.inl h2, fun _ => h1⟩

/-- The chord domain is star shaped about any inner pair. -/
theorem combo_mem_chordDomain {c y : ℂ × ℂ} (hc1 : c.1 ∈ halfDisk 1)
    (hc2 : c.2 ∈ halfDisk 1) (hy : y ∈ chordDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • c + b • y ∈ chordDomain := by
  rcases ha.eq_or_lt with h | h
  · have hb1 : b = 1 := by linarith
    simpa [← h, hb1] using hy
  · exact chordDomain_of_inner (combo_mem_halfDisk hc1 hy.1 h hb hab)
      (combo_mem_halfDisk hc2 hy.2.1 h hb hab)

theorem contractible_chordDomain : ContractibleSpace chordDomain := by
  have hs : StarConvex ℝ ((I / 2 : ℂ), (I / 2 : ℂ)) chordDomain := fun y hy a b ha hb hab =>
    combo_mem_chordDomain midpoint_mem_halfDisk midpoint_mem_halfDisk hy ha hb hab
  exact hs.contractibleSpace
    ⟨_, chordDomain_of_inner (p := ((I / 2 : ℂ), (I / 2 : ℂ)))
      midpoint_mem_halfDisk midpoint_mem_halfDisk⟩

theorem locallyPath_chordDomain : LocallyPathConnectedSpace chordDomain := by
  refine LocallyPathConnectedSpace.of_bases (p := fun _ (r : ℝ) => 0 < r)
    (s := fun (x : chordDomain) r => ball x r) (fun x => nhds_basis_ball) fun x r hr => ?_
  have himg : IsPathConnected (ball (x : ℂ × ℂ) r ∩ chordDomain) := by
    set c : ℂ × ℂ := (I / 2, I / 2) with hc
    have hcm : c.1 ∈ halfDisk 1 ∧ c.2 ∈ halfDisk 1 :=
      ⟨midpoint_mem_halfDisk, midpoint_mem_halfDisk⟩
    have hcont : Tendsto (fun t : ℝ => t • c + (1 - t) • (x : ℂ × ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ × ℂ)) := by
      have : Continuous (fun t : ℝ => t • c + (1 - t) • (x : ℂ × ℂ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, htb, ht0, ht1⟩ : ∃ t : ℝ,
        t • c + (1 - t) • (x : ℂ × ℂ) ∈ ball (x : ℂ × ℂ) r ∧ 0 < t ∧ t < 1 := by
      have h1 := hcont.eventually (ball_mem_nhds (x : ℂ × ℂ) hr)
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
      obtain ⟨t, ht⟩ := (h1.and h2).exists
      exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
    set q : ℂ × ℂ := t • c + (1 - t) • (x : ℂ × ℂ) with hq
    have hq1 : q.1 ∈ halfDisk 1 :=
      combo_mem_halfDisk hcm.1 x.2.1 ht0 (by linarith) (by ring)
    have hq2 : q.2 ∈ halfDisk 1 :=
      combo_mem_halfDisk hcm.2 x.2.2.1 ht0 (by linarith) (by ring)
    have hs : StarConvex ℝ q (ball (x : ℂ × ℂ) r ∩ chordDomain) := fun y hy a b ha hb hab =>
      ⟨convex_ball _ _ htb hy.1 ha hb hab, combo_mem_chordDomain hq1 hq2 hy.2 ha hb hab⟩
    exact hs.isPathConnected ⟨htb, chordDomain_of_inner hq1 hq2⟩
  have hpre : ball x r = (Subtype.val : chordDomain → ℂ × ℂ) ⁻¹'
      (ball (x : ℂ × ℂ) r ∩ chordDomain) := by
    ext y
    simp [Subtype.dist_eq]
  rw [hpre]
  exact himg.preimage_coe inter_subset_right

/-- A continuous nonvanishing function on the chord domain has a continuous angle. -/
theorem exists_angle_on_chordDomain {g : ℂ × ℂ → ℂ} (hg : ContinuousOn g chordDomain)
    (h0 : ∀ p ∈ chordDomain, g p ≠ 0) :
    ∃ Λ : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry Λ) chordDomain ∧
      ∀ p ∈ chordDomain, ArgOf (Λ p.1 p.2) (g p) := by
  haveI := contractible_chordDomain
  haveI := locallyPath_chordDomain
  let F : C(chordDomain, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨g p, h0 p p.2⟩, (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  have hm : ((I / 2 : ℂ), (I / 2 : ℂ)) ∈ chordDomain :=
    chordDomain_of_inner (p := ((I / 2 : ℂ), (I / 2 : ℂ)))
      midpoint_mem_halfDisk midpoint_mem_halfDisk
  have he : (⟨exp (log (g (I / 2, I / 2))), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) =
      F ⟨_, hm⟩ := Subtype.ext (exp_log (h0 _ hm))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F ⟨_, hm⟩ _ he
  have hexp : ∀ p : chordDomain, exp (L p) = g p :=
    fun p => congrArg Subtype.val (congrFun hL p)
  let Λ : ℂ → ℂ → ℝ := fun a b =>
    if h : (a, b) ∈ chordDomain then (L ⟨(a, b), h⟩).im else 0
  have hΛ : ∀ p : chordDomain, Λ p.1.1 p.1.2 = (L p).im := fun p => dite_eq_left p.2
  refine ⟨Λ, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : chordDomain.domRestrict (Function.uncurry Λ) = fun p => (L p).im := by
      funext p
      exact hΛ p
    rw [this]
    exact continuous_im.comp L.continuous
  · have h1 := hexp ⟨p, hp⟩
    rw [hΛ ⟨p, hp⟩]
    refine ⟨h0 p hp, ?_⟩
    rw [← h1, norm_exp, cis, ofReal_exp, ← exp_add, re_add_im]

/-- The divided difference of a holomorphic map is continuous at the diagonal. -/
theorem tendsto_dividedDifference {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {a : ℂ} (ha : a ∈ U) :
    Tendsto (fun p : ℂ × ℂ => if p.1 = p.2 then deriv f p.1
      else (f p.2 - f p.1) / (p.2 - p.1)) (𝓝 (a, a)) (𝓝 (deriv f a)) := by
  have han : AnalyticAt ℂ f a := hf.analyticAt (hU.mem_nhds ha)
  have hs : HasStrictDerivAt f (deriv f a) a := han.hasStrictDerivAt
  have hd : Tendsto (deriv f) (𝓝 a) (𝓝 (deriv f a)) := han.deriv.continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hs.hasStrictFDerivAt.isLittleO.def (half_pos hε)
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (a, a), dist (deriv f p.1) (deriv f a) < ε :=
    (continuous_fst.tendsto (a, a)).eventually (Metric.tendsto_nhds.1 hd ε hε)
  filter_upwards [h1, h2] with p hp hp2
  by_cases h : p.1 = p.2
  · simpa [h] using h ▸ hp2
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 h
  have he : (f p.2 - f p.1) / (p.2 - p.1) - deriv f a =
      (f p.1 - f p.2 - (p.1 - p.2) • deriv f a) / (p.1 - p.2) := by
    have h' : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [smul_eq_mul]
    field_simp
    ring
  rw [if_neg h, dist_eq_norm, he, norm_div]
  rw [div_lt_iff₀ (norm_pos_iff.2 hne)]
  exact lt_of_le_of_lt hp (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 hne))

/-- A chart of a pocket whose flat side follows a simple arc has a chord angle up
to the flat side, equal there to the secant angle of the arc. -/
theorem exists_chordLift_of_arc {f : ℂ → ℂ} {A : Set ℂ} (hA : IsOpen A)
    (hd : DifferentiableOn ℂ f (halfDisk 1)) (hi : InjOn f (halfDisk 1))
    (hm : MapsTo f (halfDisk 1) A)
    (hb : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ A, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), f w ∉ L)
    {u : Passage} {dir : Bool} {s0 s1 q : ℝ} {τ : ℝ → ℝ} (h : OnArc f u dir s0 s1 q τ) :
    ∃ Λ : ℂ → ℂ → ℝ, ChordLift f Λ ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' → Λ z z' = argSel u dir τ z z' := by
  obtain ⟨-, -, -, -, hinj, hlift, hτc, hτm, hτmaps, hτ⟩ := h
  set F : ℂ → ℂ := extendFrom (halfDisk 1) f with hF
  have hne : ∀ x ∈ Ioo (-1 : ℝ) 1, (𝓝[halfDisk 1] (x : ℂ)).NeBot := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.1 (flat_subset_closure ⟨x, hx, rfl⟩)
  have hFflat : ∀ x ∈ Ioo (-1 : ℝ) 1, F x = u.pos (τ x) := fun x hx => by
    haveI := hne x hx
    exact extendFrom_eq (flat_subset_closure ⟨x, hx, rfl⟩) (hτ x hx).2
  have hFin : ∀ z ∈ halfDisk 1, F z = f z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hd.continuousOn z hz)
  have hFc : ContinuousOn F closedSide := by
    refine continuousOn_extendFrom
      (union_subset subset_closure flat_subset_closure) fun z hz => ?_
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact ⟨f z, hd.continuousOn z hz⟩
    · exact ⟨_, (hτ x hx).2⟩
  have hout : ∀ x ∈ Ioo (-1 : ℝ) 1, u.pos (τ x) ∉ A := by
    intro x hx hmem
    haveI := hne x hx
    obtain ⟨L, hLn, hLA, hLc⟩ := local_compact_nhds (hA.mem_nhds hmem)
    obtain ⟨w, hw1, hw2⟩ :=
      (((hτ x hx).2.eventually hLn).and (hb x hx L hLA hLc)).exists
    exact hw2 hw1
  have hFinj : InjOn F closedSide := by
    intro a ha b hb' hab
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb' with hb' | ⟨y, hy, rfl⟩
    · rw [hFin a ha, hFin b hb'] at hab
      exact hi ha hb' hab
    · rw [hFin a ha, hFflat y hy] at hab
      exact absurd (hab ▸ hm ha) (hout y hy)
    · rw [hFflat x hx, hFin b hb'] at hab
      exact absurd (hab ▸ hm hb') (hout x hx)
    · rw [hFflat x hx, hFflat y hy] at hab
      have h1 : τ x = τ y :=
        hinj (Ioo_subset_Icc_self (hτmaps hx)) (Ioo_subset_Icc_self (hτmaps hy)) hab
      have h2 : InjOn τ (Ioo (-1) 1) := by
        cases dir
        · exact StrictAntiOn.injOn hτm
        · exact StrictMonoOn.injOn hτm
      rw [h2 hx hy h1]
  have hderiv : ∀ z ∈ halfDisk 1, deriv f z ≠ 0 := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_halfDisk z hz
    have hmap : MapsTo (fun w : ℂ => z + r * w) (ball 0 1) (ball z r) := fun w hw => by
      rw [mem_ball_zero_iff] at hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      nlinarith
    have hg : DifferentiableOn ℂ (fun w => f (z + r * w)) (ball 0 1) :=
      (hd.mono hball).comp (by fun_prop) hmap
    have hgi : InjOn (fun w => f (z + r * w)) (ball 0 1) := by
      intro a ha b hb' hab
      have h1 := hi (hball (hmap ha)) (hball (hmap hb')) hab
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') (add_left_cancel h1)
    have h0 := Koebe.deriv_ne_zero hg hgi (mem_ball_self one_pos)
    have hdf : HasDerivAt f (deriv f z) (z + r * 0) := by
      rw [mul_zero, add_zero]
      exact (hd.differentiableAt (isOpen_halfDisk.mem_nhds hz)).hasDerivAt
    have haff : HasDerivAt (fun w : ℂ => z + r * w) (r : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z
    have hc := hdf.comp 0 haff
    intro hzero
    apply h0
    rw [show (fun w => f (z + r * w)) = f ∘ fun w : ℂ => z + r * w from rfl, hc.deriv,
      hzero, zero_mul]
  have hcont : ContinuousOn (chord f) chordDomain := by
    intro p hp
    by_cases hpd : p.1 = p.2
    · have h1 : p.1 ∈ halfDisk 1 := hp.2.2 hpd
      have h2 := tendsto_dividedDifference isOpen_halfDisk hd h1
      have hp' : p = (p.1, p.1) := Prod.ext rfl hpd.symm
      have hc : chord f p = deriv f p.1 := if_pos hpd
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hc]
      nth_rewrite 1 [hp']
      refine h2.congr' ?_
      have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (p.1, p.1), q.1 ∈ halfDisk 1 ∧ q.2 ∈ halfDisk 1 :=
        (isOpen_halfDisk.prod isOpen_halfDisk).mem_nhds ⟨h1, h1⟩
      filter_upwards [h3] with q hq
      unfold chord
      rw [← hF, hFin _ hq.1, hFin _ hq.2]
    · have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (F q.2 - F q.1) / (q.2 - q.1))
          chordDomain p := by
        have ha : ContinuousWithinAt (fun q : ℂ × ℂ => F q.1) chordDomain p :=
          (hFc p.1 hp.1).comp continuous_fst.continuousWithinAt (fun q hq => hq.1)
        have hb' : ContinuousWithinAt (fun q : ℂ × ℂ => F q.2) chordDomain p :=
          (hFc p.2 hp.2.1).comp continuous_snd.continuousWithinAt (fun q hq => hq.2.1)
        exact (hb'.sub ha).div
          (continuous_snd.continuousWithinAt.sub continuous_fst.continuousWithinAt)
          (sub_ne_zero.2 (Ne.symm hpd))
      refine h1.congr_of_eventuallyEq ?_ (if_neg hpd)
      have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.1 ≠ q.2 :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpd
      filter_upwards [nhdsWithin_le_nhds h2] with q hq
      exact if_neg hq
  have h0 : ∀ p ∈ chordDomain, chord f p ≠ 0 := by
    intro p hp
    unfold chord
    split_ifs with hpd
    · exact hderiv _ (hp.2.2 hpd)
    · exact div_ne_zero (sub_ne_zero.2 fun e => hpd (hFinj hp.1 hp.2.1 e.symm))
        (sub_ne_zero.2 (Ne.symm hpd))
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_angle_on_chordDomain hcont h0
  set T : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ p.1 < p.2} with hT
  have hTc : Convex ℝ T := by
    have : T = (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∩ {p | p.1 - p.2 < 0} := by
      ext p
      simp [hT, and_assoc]
    rw [this]
    exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter
      (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
  have hmem : ∀ p ∈ T, (((p.1 : ℂ)), ((p.2 : ℂ))) ∈ chordDomain := fun p hp =>
    ⟨Or.inr ⟨_, hp.1, rfl⟩, Or.inr ⟨_, hp.2.1, rfl⟩,
      fun e => absurd (ofReal_injective e) hp.2.2.ne⟩
  have hS : ContinuousOn (fun p : ℝ × ℝ => argSel u dir τ p.1 p.2) T := by
    have hτ1 : ContinuousOn (fun p : ℝ × ℝ => τ p.1) T :=
      hτc.comp continuous_fst.continuousOn fun p hp => hp.1
    have hτ2 : ContinuousOn (fun p : ℝ × ℝ => τ p.2) T :=
      hτc.comp continuous_snd.continuousOn fun p hp => hp.2.1
    cases dir
    · have h1 : ContinuousOn (fun p : ℝ × ℝ => u.arg (τ p.2) (τ p.1)) T :=
        hlift.1.comp (hτ2.prodMk hτ1) fun p hp =>
          ⟨Ioo_subset_Icc_self (hτmaps hp.2.1), Ioo_subset_Icc_self (hτmaps hp.1),
            hτm hp.1 hp.2.1 hp.2.2⟩
      exact h1.sub continuousOn_const
    · exact hlift.1.comp (hτ1.prodMk hτ2) fun p hp =>
        ⟨Ioo_subset_Icc_self (hτmaps hp.1), Ioo_subset_Icc_self (hτmaps hp.2.1),
          hτm hp.1 hp.2.1 hp.2.2⟩
  have hArgS : ∀ p ∈ T, ArgOf (argSel u dir τ p.1 p.2) (chord f (p.1, p.2)) := by
    intro p hp
    have hne' : ((p.1 : ℂ)) ≠ p.2 := fun e => hp.2.2.ne (ofReal_injective e)
    have hc : chord f (p.1, p.2) = (u.pos (τ p.2) - u.pos (τ p.1)) / ((p.2 - p.1 : ℝ) : ℂ) := by
      unfold chord
      rw [if_neg hne', ← hF, hFflat _ hp.1, hFflat _ hp.2.1, ofReal_sub]
    have hpos : (0 : ℝ) < p.2 - p.1 := by linarith [hp.2.2]
    have hdiv : ∀ (θ : ℝ) (w : ℂ), ArgOf θ w → ArgOf θ (w / ((p.2 - p.1 : ℝ) : ℂ)) := by
      intro θ w hw
      refine ⟨div_ne_zero hw.1 (ofReal_ne_zero.2 hpos.ne'), ?_⟩
      conv_lhs => rw [hw.2]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, ofReal_div]
      ring
    rw [hc]
    refine hdiv _ _ ?_
    cases dir
    · have h1 := hlift.2 (τ p.2, τ p.1)
        ⟨Ioo_subset_Icc_self (hτmaps hp.2.1), Ioo_subset_Icc_self (hτmaps hp.1),
          hτm hp.1 hp.2.1 hp.2.2⟩
      change ArgOf (u.arg (τ p.2) (τ p.1) - π) (u.pos (τ p.2) - u.pos (τ p.1))
      refine ⟨sub_ne_zero.2 fun e => (sub_ne_zero.1 h1.1) e.symm, ?_⟩
      have h2 := h1.2
      rw [norm_sub_rev] at h2
      have h3 : cis (u.arg (τ p.2) (τ p.1) - π) = -cis (u.arg (τ p.2) (τ p.1)) := by
        rw [cis, cis, ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
          div_neg, div_one]
      rw [h3, mul_neg, ← h2, neg_sub]
    · exact hlift.2 (τ p.1, τ p.2)
        ⟨Ioo_subset_Icc_self (hτmaps hp.1), Ioo_subset_Icc_self (hτmaps hp.2.1),
          hτm hp.1 hp.2.1 hp.2.2⟩
  have hΛT : ContinuousOn (fun p : ℝ × ℝ => Λ p.1 p.2) T :=
    hΛc.comp ((continuous_ofReal.comp continuous_fst).prodMk
      (continuous_ofReal.comp continuous_snd)).continuousOn hmem
  set D : ℝ × ℝ → ℝ := fun p => (Λ p.1 p.2 - argSel u dir τ p.1 p.2) / (2 * π) with hD
  have hDc : ContinuousOn D T := (hΛT.sub hS).div_const _
  have hDint : ∀ p ∈ T, ∃ n : ℤ, D p = n := by
    intro p hp
    have h1 := hΛ _ (hmem p hp)
    have h2 := hArgS p hp
    have he : cis (Λ p.1 p.2) = cis (argSel u dir τ p.1 p.2) := by
      have h3 : ((‖chord f ((p.1 : ℂ), (p.2 : ℂ))‖ : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1.1)
      exact mul_left_cancel₀ h3 (h1.2.symm.trans h2.2)
    rw [cis, cis, Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨n, hn⟩ := he
    have h4 : Λ p.1 p.2 = argSel u dir τ p.1 p.2 + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    refine ⟨n, ?_⟩
    change (Λ p.1 p.2 - argSel u dir τ p.1 p.2) / (2 * π) = n
    rw [h4, add_sub_cancel_left]
    field_simp
  have hp0 : ((-(1/2) : ℝ), (1/2 : ℝ)) ∈ T :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  obtain ⟨n, hn⟩ := hDint _ hp0
  have hconst : ∀ p ∈ T, D p = n := by
    intro p hp
    obtain ⟨m, hm'⟩ := hDint p hp
    by_contra hcon
    have hmn : m ≠ n := fun e => hcon (by rw [hm', e])
    have himg : IsPreconnected (D '' T) := hTc.isPreconnected.image D hDc
    have hoc := himg.ordConnected
    have hhalf : ∃ t ∈ D '' T, ∀ k : ℤ, t ≠ k := by
      have hno : ∀ j : ℤ, ∀ k : ℤ, (j : ℝ) + 1/2 ≠ k := by
        intro j k e
        have h1 : (2 * j + 1 : ℤ) = 2 * k := by
          have : (2 * j + 1 : ℝ) = 2 * k := by linarith
          exact_mod_cast this
        omega
      rcases lt_or_gt_of_ne hmn with h | h
      · refine ⟨(m : ℝ) + 1/2, hoc.out ⟨p, hp, hm'⟩ ⟨_, hp0, hn⟩ ⟨by linarith, ?_⟩, hno m⟩
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith
      · refine ⟨(n : ℝ) + 1/2, hoc.out ⟨_, hp0, hn⟩ ⟨p, hp, hm'⟩ ⟨by linarith, ?_⟩, hno n⟩
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        linarith
    obtain ⟨t, ⟨p', hp', rfl⟩, ht⟩ := hhalf
    obtain ⟨k, hk⟩ := hDint p' hp'
    exact ht k hk
  refine ⟨fun a b => Λ a b - n * (2 * π), ⟨hΛc.sub continuousOn_const, fun p hp => ?_⟩,
    fun z hz z' hz' hzz => ?_⟩
  · have h1 := hΛ p hp
    refine ⟨h1.1, ?_⟩
    have h2 : cis (Λ p.1 p.2 - n * (2 * π)) = cis (Λ p.1 p.2) := by
      rw [cis, cis, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-n, ?_⟩
      push_cast
      ring
    rw [h2]
    exact h1.2
  · have h1 := hconst (z, z') ⟨hz, hz', hzz⟩
    have h2 : (Λ z z' - argSel u dir τ z z') / (2 * π) = n := h1
    rw [div_eq_iff (by positivity)] at h2
    linarith

end IGBlueprint.Lib.N27_5
