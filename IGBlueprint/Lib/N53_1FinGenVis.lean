import IGBlueprint.Lib.N53_1FinGenFin

/-!
# Node 53.1: the data of a contact from two rays of the plane

`side_near`: a ray which stays on one side of the wall is near the contact in a half disk of that side. `exists_vis`: a chart `F` of the half-plane carries the line near
`y₀` to the ray `a`, and a path `β`, which comes at the time `t` to `y₀`, to the ray `b`; the heights of `a` and `b` differ by a multiple of half a turn. Then there are
the data `Vis` of the contact; either `b` runs along `a` afterwards, or the path stays in the closed half-plane for some time and the height difference is positive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath Twin LocArc Co sameOut_iff localArc_mem localArc_cont)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn Nwl kap Meet)

variable {k φ : ℝ} {S : Set Sample} {U : Window} {d : Receiver} {a b A C : Passage} {x₀ s t s' t' : ℝ}

/-- **A ray on one side of the wall is near the contact in the half disk.** -/
theorem side_near (hP : Rcn U d A x₀ s') (pA : IsPath A) (h : A.onSide C s' t' d.s.opp) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ u in 𝓝 t', ∃ z ∈ base R, C.pos u = seat d x₀ z := by
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := seat_rcn hP hR
  obtain ⟨⟨hla, hlc, hpos⟩, f, hf, hside⟩ := h
  have h0 := hS.chart.pos
  have hcl := clear_disc hS hf (half_pos h0) (half_le_self h0.le)
  obtain ⟨-, hf0, N, hN, hmono, him⟩ := hf
  obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (wall_nhds hS))
  rw [Real.closedBall_eq_Icc] at hsub
  have m1 : s' - e ∈ Icc (s' - e) (s' + e) := ⟨le_rfl, by linarith⟩
  have m2 : s' + e ∈ Icc (s' - e) (s' + e) := ⟨by linarith, le_rfl⟩
  have m0 : s' ∈ Icc (s' - e) (s' + e) := ⟨by linarith, by linarith⟩
  have hAI : Icc (s' - e) (s' + e) ⊆ A.I := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := (hsub hu).2; exact (hS.chart.mem x hx).1
  have hgc : ContinuousOn (fun u => (f.F (A.pos u)).re) (Icc (s' - e) (s' + e)) :=
    Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn (pA.cont.mono hAI))
  have g1 := hmono (hsub m1).1 (hsub m0).1 (by linarith)
  have g2 := hmono (hsub m0).1 (hsub m2).1 (by linarith)
  simp only [hf0, Complex.zero_re] at g1 g2
  have hCc : Tendsto C.pos (𝓝 t') (𝓝 (A.pos s')) := hpos ▸ localArc_cont hlc
  have hre : Tendsto (fun u => (f.F (C.pos u)).re) (𝓝 t') (𝓝 0) := by
    have := (Complex.continuous_re.comp f.F.continuous).continuousAt.tendsto.comp hCc
    simpa only [Function.comp_def, hf0, Complex.zero_re] using this
  filter_upwards [hCc.eventually hcl, hside, hre (Ioo_mem_nhds g1 g2)] with u h1 h2 h3
  rcases h2.lt_or_eq with h4 | h4
  · obtain ⟨z, hz, e1⟩ := h1 (by unfold Flattening.height at h4; linarith)
    exact ⟨z, ⟨hz.1.le, (mem_ball_zero_iff.1 hz.2).trans_le (by linarith [hr₁.2])⟩, e1.symm⟩
  · obtain ⟨v, hv, e1⟩ := intermediate_value_Icc (by linarith) hgc ⟨h3.1.le, h3.2.le⟩
    obtain ⟨x, hx, rfl⟩ := (hsub hv).2
    have h5 : (f.F (C.pos u)).im = 0 := by
      unfold Flattening.height at h4
      cases hs : d.s <;> rw [hs] at h4 <;> simp only [Side.sign, Side.opp] at h4 <;> linarith
    have h6 : f.F (A.pos (ρ x)) = f.F (C.pos u) := Complex.ext e1 (by rw [h5, him _ (hsub hv).1])
    refine ⟨x, ⟨by simp, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 hx).trans_le hr₁.2
    · rw [(hS.chart.mem x hx).2]; exact (f.F.injective h6).symm

/-- A common part after the contact, for the twins of two rays. -/
theorem same_twin (tA : Twin a A s s') (tC : Twin b C t t') (h : A.sameOut C s' t') : a.sameOut b s t ∧ Mrg A C s' t' := by
  have h1 := (sameOut_iff tA.pb tC.pb tA.hb tC.hb).1 h
  refine ⟨(sameOut_iff tA.pa tC.pa tA.ha tC.ha).2 ((tA.co.trans h1).trans tC.symm.co), ?_⟩
  obtain ⟨u, hu, κ, k0, hF⟩ := h1.symm
  exact ⟨u, hu, κ, k0, hF.cont, hF.mono, fun r hr => (hF.pos r hr).symm⟩

/-- **The side of the height difference** is the side from which the path comes. -/
theorem Vis.side_eq {h : HField} {β : ℝ → ℂ} {s₀ s₁ : ℝ} {T₀ : Fld U} {O : Window} {σ : ℝ → ℝ} (V : Vis k φ S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) {e : Side} {D : ℝ}
    (hsg : A.signed C k s' t' e D) : e = d.s.opp := by
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := seat_rcn V.rcn one_pos
  obtain ⟨-, f, hf, hside, -⟩ := hsg
  obtain ⟨r, hr, m, f1, -, f3⟩ := flat_turn hS hf
  obtain ⟨δ, hδ, h1⟩ := V.close hr.1
  have key : ∀ u ∈ Icc s₀ s₁, |u - t| < δ → 0 ≤ f.height d.s.opp C (σ u) := fun u hu hut => by
    have hz := h1 u hu hut
    have h3 : f.height d.s.opp C (σ u) = (flat d x₀ f (β u - x₀)).im := by
      rw [flat_im, Flattening.height, (V.view hu).2]
      cases d.s <;> simp [Side.opp, Side.sign]
    rw [h3]
    rcases (V.view hu).1.lt_or_eq with h | h
    · exact ((f3 _ hz).1 (by simpa using h)).le
    · have e1 : β u - x₀ = (((β u).re - x₀ : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h5 := hz.2
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h5
      rw [e1]; exact (f1 _ h5).ge
  have mt : t ∈ Icc s₀ s₁ := ⟨V.lt.le, V.le⟩
  have h2 : max s₀ (t - δ / 2) < t := max_lt V.lt (by linarith)
  have hs : Icc (max s₀ (t - δ / 2)) t ⊆ Icc s₀ s₁ := Icc_subset_Icc (le_max_left _ _) V.le
  have h3 := V.mono (hs ⟨le_rfl, h2.le⟩) mt h2
  rw [V.time] at h3
  obtain ⟨u, hu, hu'⟩ := (hside.2.and_eventually (Ioo_mem_nhdsLT h3)).exists
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc h2.le (V.cont.mono hs) ⟨hu'.1.le, V.time.symm ▸ hu'.2.le⟩
  have h4 := key v (hs hv) (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, le_max_right s₀ (t - δ / 2)])
  by_contra hne
  have h5 : e = d.s := by revert hne; cases e <;> cases d.s <;> simp [Side.opp]
  rw [h5] at hu
  unfold Flattening.height at hu h4
  cases hs : d.s <;> rw [hs] at hu h4 <;> simp only [Side.sign, Side.opp] at hu h4 <;> linarith

variable {F : SphereMap} {c : Side} {ρ : ℝ → ℝ} {δ y₀ : ℝ} {B : ℂ → ℝ}

/-- `rcn_of` with a small receiver around `y₀`. -/
theorem rcn_small (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hd : DifferentiableOn ℂ (localCoord F) H)
    (hB : Lift H (localCoord F) B) (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ c a ρ δ) (hT : Twin a A (ρ y₀) s') {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ Ioc 0 η, Rcn ⊤ ⟨y₀, r, c, F, B⟩ A y₀ s' := by
  obtain ⟨r₀, hr₀, HR⟩ := kap hF hi hfin hI hl hN B
  have hδ := hN.pos
  set r := min (min r₀ δ) η with hr
  have hr' : 0 < r := lt_min (lt_min hr₀ hδ) hη
  have hle1 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨c1, c2, c3, -⟩ := HR r hr' hle1
  have hcap : points (win (H ∩ ball (y₀ : ℂ) r)) ⊆ H := fun z hz => (interior_subset hz).1
  let D : Receiver := ⟨y₀, r, c, F, B⟩
  have hbs : D.base ⊆ Ioo (y₀ - δ) (y₀ + δ) := fun y hy => ⟨by have := hy.1; show y₀ - δ < y; exact lt_of_le_of_lt (by linarith) this,
    by have := hy.2; show y < y₀ + δ; exact lt_of_lt_of_le this (by linarith)⟩
  have hb : y₀ ∈ D.base := ⟨by show y₀ - r < y₀; linarith, by show y₀ < y₀ + r; linarith⟩
  exact ⟨r, ⟨hr', min_le_right _ _⟩, hr', c1, c2, hd.mono hcap, ⟨hB.1.mono hcap, fun z hz => hB.2 z (hcap hz)⟩, c3, hb,
    wall_push (d := D) hb (hN.cont.mono hbs) (hN.mono.mono hbs) (fun y hy => ⟨hI ▸ mem_univ _, hN.wall y (hbs hy)⟩) hT⟩

/-- A path in a compact set, seen through an injective map. -/
theorem inv_cont' {F : SphereMap} {K : Set Sph} (hF : ContinuousOn F K) (hi : InjOn F K) (hK : IsCompact K) {β : ℝ → ℂ} {I : Set ℝ} (hm : ∀ r ∈ I, pt (β r) ∈ K)
    (hc : ContinuousOn (fun r => F (pt (β r))) I) : ContinuousOn β I := by
  have h1 : ContinuousOn (fun r => pt (β r)) I := by
    rw [continuousOn_iff_continuous_domRestrict] at hF hc ⊢
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have he : IsClosedEmbedding (K.domRestrict F) := hF.isClosedEmbedding fun x y e => Subtype.ext (hi x.2 y.2 e)
    have h2 : Continuous fun r : I => (⟨pt (β r), hm r r.2⟩ : K) := he.isInducing.continuous_iff.2 hc
    exact continuous_subtype_val.comp h2
  exact fun r hr => OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 (h1 r hr)

variable {h : HField} {T₀ : Fld ⊤} {β : ℝ → ℂ} {σ : ℝ → ℝ} {s₀ s₁ : ℝ}

/-- **The contact of a ray with a wall**, as `exists_vis`; at a bounce there is no common piece after the contact. -/
theorem exists_vis' (hk : flowing k) (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hd : DifferentiableOn ℂ (localCoord F) H)
    (hB : Lift H (localCoord F) B) (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ c a ρ δ) (hc : 0 < c.sign * y₀)
    (hM : Meet k (tst k S) T₀ a b) (hb : b.offset = -(φ * chi k)) {n : ℤ} (hn : b.offset - a.offset = n * (π * chi k))
    {η : ℝ} (hη : 0 < η) (hf : ∀ V : Window, points V ⊆ H ∩ ball (y₀ : ℂ) η → restrictField V h = coordField V (localCoord F) B (chi k) T₀)
    (h0 : s₀ < t) (h1 : t < s₁) (hσc : ContinuousOn σ (Icc s₀ s₁)) (hσm : StrictMonoOn σ (Icc s₀ s₁)) (hσI : MapsTo σ (Icc s₀ s₁) b.I)
    (hβt : β t = y₀) (hβc : ContinuousOn β (Icc s₀ t)) (hin : ∀ r ∈ Icc s₀ t, 0 ≤ (β r).im ∧ F (pt (β r)) = pt (b.pos (σ r)))
    (hβ : ∀ r ∈ Icc s₀ s₁, ∀ z : ℂ, 0 ≤ z.im → ‖z - y₀‖ < η → F (pt z) = pt (b.pos (σ r)) → β r = z)
    (hns : ¬ a.sameIn b (ρ y₀) (σ t)) :
    ∃ (d : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ' : ℝ → ℝ), d.s = c ∧ ∃ v₀ ∈ Ico s₀ t,
      (Vis k φ S h β t v₀ t y₀ T₀ d A C s' t' O σ' ∧ Mrg A C s' t' ∧ a.sameOut b (ρ y₀) (σ t)) ∨
      ∃ v₁ ∈ Ioc t s₁, ∃ D, Vis k φ S h β t v₀ v₁ y₀ T₀ d A C s' t' O σ' ∧ A.signed C k s' t' d.s.opp D ∧ 0 < d.s.opp.sign * D ∧ ¬ a.sameOut b (ρ y₀) (σ t) ∧
        ∀ r ∈ Icc t v₁, 0 ≤ (β r).im ∧ ‖β r - y₀‖ < η ∧ F (pt (β r)) = pt (b.pos (σ r)) := by
  have mt : t ∈ Icc s₀ s₁ := ⟨h0.le, h1.le⟩
  have hδ := hN.pos
  have my : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  have hab : a.pos (ρ y₀) = b.pos (σ t) := by
    have h2 := (hin t ⟨h0.le, le_rfl⟩).2
    rw [hβt] at h2
    exact pt_inj ((hN.wall y₀ my).symm.trans h2)
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := hM (ρ y₀) (hI ▸ mem_univ _) (σ t) (hσI mt) hab hns
  obtain ⟨R, hR, hP⟩ := rcn_small hF hi hfin hd hB hI hl hN tA hη
  set d : Receiver := ⟨y₀, R, c, F, B⟩ with hdd
  -- the clock of the twin
  obtain ⟨-, e, he, τ, τ0, -, τI, τc, τm, τp, -⟩ := tC.fwd
  have hσt := hσc t mt
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ r ∈ Icc s₀ s₁, |r - t| < m → σ r ∈ Icc (σ t - e) (σ t + e) := by
    obtain ⟨m, hm, h2⟩ := Metric.continuousWithinAt_iff.1 hσt e he
    refine ⟨m, hm, fun r hr hrt => ?_⟩
    have := h2 hr (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  obtain ⟨m', hmp, hm2⟩ : ∃ m' > 0, ∀ r ∈ Icc s₀ t, |r - t| < m' → ‖β r - y₀‖ < R := by
    obtain ⟨m, hm, h2⟩ := Metric.continuousWithinAt_iff.1 (hβc t ⟨h0.le, le_rfl⟩) R hR.1
    refine ⟨m, hm, fun r hr hrt => ?_⟩
    have := h2 hr (by rwa [Real.dist_eq])
    rwa [hβt, dist_eq_norm] at this
  have hrim : ∀ z : ℂ, 0 ≤ z.im → ‖z - y₀‖ < R → pt z ∈ d.rim := fun z hz hzR => mem_rim (d := d) hR.1 hz hzR.le
  have hof : C.offset = -(φ * chi k) := by rw [← tC.fwd.1, hb]
  have hfield : restrictField d.cap h = coordField d.cap (localCoord d.F) d.arg (chi k) T₀ := hf _ fun z hz => by
    rw [cap_points] at hz; exact ⟨hz.1, ball_subset_ball hR.2 hz.2⟩
  set v₀ := max s₀ (t - min m m' / 2) with hv₀
  have hmm : 0 < min m m' := lt_min hm hmp
  have v0t : v₀ < t := max_lt h0 (by linarith)
  have hv0 : v₀ ∈ Ico s₀ t := ⟨le_max_left _ _, v0t⟩
  have hvm : ∀ r ∈ Icc v₀ t, |r - t| < min m m' := fun r hr => by
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right s₀ (t - min m m' / 2)]
  have Tσ : (τ ∘ σ) t = t' := τ0
  -- the data for a longer time
  have build : ∀ v₁ ∈ Icc t s₁, (∀ r ∈ Icc t v₁, |r - t| < m) → ContinuousOn β (Icc v₀ v₁) →
      (∀ r ∈ Icc v₀ v₁, pt (β r) ∈ d.rim ∧ F (pt (β r)) = pt (b.pos (σ r))) → Vis k φ S h β t v₀ v₁ y₀ T₀ d A C s' t' O (τ ∘ σ) := fun v₁ hv₁ hvv hbc hmem => by
    have hs : Icc v₀ v₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc hv0.1 hv₁.2
    have hσJ : MapsTo σ (Icc v₀ v₁) (Icc (σ t - e) (σ t + e)) := fun r hr => hm' r (hs hr) (by
      rcases le_total r t with h | h
      · exact (hvm r ⟨hr.1, h⟩).trans_le (min_le_left _ _)
      · exact hvv r ⟨h, hr.2⟩)
    exact ⟨hP, hc, hfield, hof, tA.pb, tC.pb, v0t, hv₁.1, hβt, Tσ, hbc, τc.comp (hσc.mono hs) hσJ, fun x hx y hy hxy => τm (hσJ hx) (hσJ hy) (hσm (hs hx) (hs hy) hxy),
      fun r hr => ⟨(hmem r hr).1, τI (hσJ hr), by rw [Function.comp_apply, τp _ (hσJ hr)]; exact (hmem r hr).2⟩, hO, tA.pos ▸ haO, hfr, hrl, bA, bC, hat⟩
  have hold : ∀ r ∈ Icc v₀ t, pt (β r) ∈ d.rim ∧ F (pt (β r)) = pt (b.pos (σ r)) := fun r hr => by
    have hr' : r ∈ Icc s₀ t := ⟨hv0.1.trans hr.1, hr.2⟩
    exact ⟨hrim _ (hin r hr').1 (hm2 r hr' ((hvm r hr).trans_le (min_le_right _ _))), (hin r hr').2⟩
  have V₀ := build t ⟨le_rfl, h1.le⟩ (fun r hr => by rw [le_antisymm hr.2 hr.1, sub_self, abs_zero]; exact hm) (hβc.mono (Icc_subset_Icc_left hv0.1)) hold
  have hχ := chi_pos hk
  refine ⟨d, A, C, s', t', O, τ ∘ σ, rfl, v₀, hv0, ?_⟩
  -- the height difference
  obtain ⟨⟨e', D, hsg⟩, hr2, -⟩ := id hrl
  obtain ⟨c0, ⟨j, c1⟩, c2, c3, c4⟩ := hr2 _ _ hsg
  have hof2 : C.offset - A.offset = b.offset - a.offset := by rw [← tC.fwd.1, ← tA.fwd.1]
  have hD : ∃ i : ℤ, e'.sign * D = i * (π * chi k) := by
    rw [c1, hof2, hn, period]
    cases e'
    · exact ⟨-(n + 2 * j), by simp only [Side.sign]; push_cast; ring⟩
    · exact ⟨n + 2 * j, by simp only [Side.sign]; push_cast; ring⟩
  obtain ⟨i, hi'⟩ := hD
  have hpc : 0 < π * chi k := mul_pos Real.pi_pos hχ
  have hi0 : 0 ≤ i := by
    by_contra hneg
    have h2 : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have h3 := c0.1
    have h4 : (i : ℝ) * (π * chi k) ≤ -1 * (π * chi k) := mul_le_mul_of_nonneg_right h2 hpc.le
    rw [hi'] at h3; linarith
  rcases hi0.eq_or_lt with h2 | h2
  · left
    obtain ⟨u, hu, v, hv, hsu, htv, hag⟩ := c3.1 (by rw [hi', ← h2]; simp)
    obtain ⟨x1, x2⟩ := same_twin tA tC ⟨u, hu, v, hv, hsu, htv, hag.1⟩
    exact ⟨V₀, x2, x1⟩
  right
  have hpos : 0 < e'.sign * D := by rw [hi']; exact mul_pos (by exact_mod_cast h2) hpc
  -- the side
  obtain rfl := V₀.side_eq hsg
  have hside := side_near hP tA.pb (c4.1 hpos).1 hR.1
  have hτt : Tendsto (τ ∘ σ) (𝓝[Icc s₀ s₁] t) (𝓝 t') := by
    have h3 : ContinuousAt τ (σ t) := τc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h4 : Tendsto τ (𝓝 (σ t)) (𝓝 t') := τ0 ▸ h3.tendsto
    exact h4.comp hσt
  obtain ⟨m₂, hm₂, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hτt hside)
  set v₁ := min s₁ (t + min m m₂ / 2) with hv₁
  have hmm' : 0 < min m m₂ := lt_min hm hm₂
  have tv₁ : t < v₁ := lt_min h1 (by linarith)
  have hvm' : ∀ r ∈ Icc t v₁, |r - t| < min m m₂ := fun r hr => by
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right s₁ (t + min m m₂ / 2)]
  -- the later points
  have hnew : ∀ r ∈ Icc t v₁, ∃ z ∈ base R, C.pos (τ (σ r)) = seat d y₀ z ∧ β r = y₀ + z := fun r hr => by
    have hr' : r ∈ Icc s₀ s₁ := ⟨h0.le.trans hr.1, hr.2.trans (min_le_left _ _)⟩
    obtain ⟨z, hz, e1⟩ := h3 ⟨by rw [mem_ball, Real.dist_eq]; exact (hvm' r hr).trans_le (min_le_right _ _), hr'⟩
    refine ⟨z, hz, e1, hβ r hr' _ (by simpa using hz.1) (by rw [add_sub_cancel_left]; exact hz.2.trans_le hR.2) ?_⟩
    have h4 : pt ((y₀ : ℂ) + z) ∈ d.rim := hrim _ (by simpa using hz.1) (by rw [add_sub_cancel_left]; exact hz.2)
    have h5 := F_eq hP.maps h4
    have h6 := τp _ (hm' r hr' ((hvm' r hr).trans_le (min_le_left _ _)))
    rw [← h6]
    exact h5.trans (congrArg pt e1.symm)
  have hmem : ∀ r ∈ Icc t v₁, pt (β r) ∈ d.rim ∧ F (pt (β r)) = pt (b.pos (σ r)) := fun r hr => by
    obtain ⟨z, hz, e1, e2⟩ := hnew r hr
    have hr' : r ∈ Icc s₀ s₁ := ⟨h0.le.trans hr.1, hr.2.trans (min_le_left _ _)⟩
    have h4 : pt (β r) ∈ d.rim := e2 ▸ hrim _ (by simpa using hz.1) (by rw [add_sub_cancel_left]; exact hz.2)
    refine ⟨h4, ?_⟩
    rw [show F (pt (β r)) = _ from F_eq hP.maps h4, ← τp _ (hm' r hr' ((hvm' r hr).trans_le (min_le_left _ _))), e1, e2]; rfl
  have hcon : ContinuousOn β (Icc t v₁) := by
    refine inv_cont' hP.cont hP.inj (isClosed_closure.isCompact) (fun r hr => (hmem r hr).1) ?_
    have h4 : ContinuousOn (fun r => pt (b.pos (σ r))) (Icc t v₁) :=
      OnePoint.continuous_coe.comp_continuousOn (tC.pa.cont.comp (hσc.mono (Icc_subset_Icc h0.le (min_le_left _ _))) fun r hr => hσI ⟨h0.le.trans hr.1, hr.2.trans (min_le_left _ _)⟩)
    exact h4.congr fun r hr => (hmem r hr).2
  refine ⟨v₁, ⟨tv₁, min_le_left _ _⟩, D, build v₁ ⟨tv₁.le, min_le_left _ _⟩ (fun r hr => (hvm' r hr).trans_le (min_le_left _ _)) ?_ ?_, hsg, hpos, fun hso => ?_, fun r hr => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc v0t.le tv₁.le]
    exact (hβc.mono (Icc_subset_Icc_left hv0.1)).union_of_isClosed hcon isClosed_Icc isClosed_Icc
  · intro r hr
    rcases le_total r t with h | h
    exacts [hold r ⟨hr.1, h⟩, hmem r ⟨h, hr.2⟩]
  · have h4 := (sameOut_iff tA.pa tC.pa tA.ha tC.ha).1 hso
    have h5 : A.sameOut C s' t' := (sameOut_iff tA.pb tC.pb tA.hb tC.hb).2 (tA.symm.co.trans (h4.trans tC.co))
    obtain ⟨N, hN, V, hV, h6⟩ := (c4.1 hpos).2
    exact h6 s' (mem_of_mem_nhds hN) t' (mem_of_mem_nhds hV) h5
  · obtain ⟨z, hz, -, e2⟩ := hnew r hr
    exact ⟨by rw [e2]; simpa using hz.1, by rw [e2, add_sub_cancel_left]; exact hz.2.trans_le hR.2, (hmem r hr).2⟩

/-- **The data of a contact.** -/
theorem exists_vis (hk : flowing k) (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hd : DifferentiableOn ℂ (localCoord F) H)
    (hB : Lift H (localCoord F) B) (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ c a ρ δ) (hc : 0 < c.sign * y₀)
    (hM : Meet k (tst k S) T₀ a b) (hb : b.offset = -(φ * chi k)) {n : ℤ} (hn : b.offset - a.offset = n * (π * chi k))
    {η : ℝ} (hη : 0 < η) (hf : ∀ V : Window, points V ⊆ H ∩ ball (y₀ : ℂ) η → restrictField V h = coordField V (localCoord F) B (chi k) T₀)
    (h0 : s₀ < t) (h1 : t < s₁) (hσc : ContinuousOn σ (Icc s₀ s₁)) (hσm : StrictMonoOn σ (Icc s₀ s₁)) (hσI : MapsTo σ (Icc s₀ s₁) b.I)
    (hβt : β t = y₀) (hβc : ContinuousOn β (Icc s₀ t)) (hin : ∀ r ∈ Icc s₀ t, 0 ≤ (β r).im ∧ F (pt (β r)) = pt (b.pos (σ r)))
    (hβ : ∀ r ∈ Icc s₀ s₁, ∀ z : ℂ, 0 ≤ z.im → ‖z - y₀‖ < η → F (pt z) = pt (b.pos (σ r)) → β r = z)
    (hns : ¬ a.sameIn b (ρ y₀) (σ t)) :
    ∃ (d : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ' : ℝ → ℝ), d.s = c ∧ ∃ v₀ ∈ Ico s₀ t,
      (Vis k φ S h β t v₀ t y₀ T₀ d A C s' t' O σ' ∧ Mrg A C s' t' ∧ a.sameOut b (ρ y₀) (σ t)) ∨
      ∃ v₁ ∈ Ioc t s₁, ∃ D, Vis k φ S h β t v₀ v₁ y₀ T₀ d A C s' t' O σ' ∧ A.signed C k s' t' d.s.opp D ∧ 0 < d.s.opp.sign * D := by
  obtain ⟨d, A, C, s', t', O, σ', h2, v₀, h3, h | ⟨v₁, h4, D, h5, h6, h7, -, -⟩⟩ := exists_vis' hk hF hi hfin hd hB hI hl hN hc hM hb hn hη hf h0 h1 hσc hσm hσI hβt hβc hin hβ hns
  · exact ⟨d, A, C, s', t', O, σ', h2, v₀, h3, .inl h⟩
  · exact ⟨d, A, C, s', t', O, σ', h2, v₀, h3, .inr ⟨v₁, h4, D, h5, h6, h7⟩⟩

end IGBlueprint.Lib.N53_1Fin
