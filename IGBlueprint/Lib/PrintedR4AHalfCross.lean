import IGBlueprint.Meetings
import IGBlueprint.Lib.N28_2FinTrack
import IGBlueprint.Lib.N28_2FinTrackC

/-!
# Half discs at real points: going into a component and out again costs two crossings

No probability here. `E` is a closed set which near each of its points in the open set `O` is an arc of the
passage `a`, and `C` is a component of `O \ E`. A second passage `b` stays in `O`, and at every common point it
comes to `a` from one side and then crosses `a` or stays on that side. If `b` is outside the closure of `C`,
later in `C` and later outside the closure again, then it crosses `a` at two different times.

If `b` does not cross at the entry, it stays on one side of `a`, and this side does not belong to `C`. So `b`
runs on `E` for a while. But at every time on `E` it was off `E` just before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib.N28_2Fin

variable {a b : Passage} {k s : ℝ} {E O : Set ℂ}

/-! ## The last entry and the first exit -/

theorem last_out {p : ℝ → ℂ} {K C : Set ℂ} {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (hc : ContinuousOn p (Icc s₁ s₂))
    (hK : IsClosed K) (hC : IsOpen C) (hCK : C ⊆ K) (h1 : p s₁ ∉ K) (h2 : p s₂ ∈ C) :
    ∃ T ∈ Ioo s₁ s₂, p T ∈ K ∧ p T ∉ C ∧ (∀ ε > 0, ∃ u ∈ Ioo (T - ε) T, p u ∉ K) ∧
      ∀ u ∈ Ioc T s₂, p u ∈ K := by
  let S : Set ℝ := {u | u ∈ Icc s₁ s₂ ∧ p u ∉ K}
  have hne : S.Nonempty := ⟨s₁, ⟨le_rfl, h12.le⟩, h1⟩
  have hbd : BddAbove S := ⟨s₂, fun u hu => hu.1.2⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sSup S := ⟨_, rfl⟩
  have up : ∀ u ∈ S, u ≤ T := fun u hu => hT ▸ le_csSup hbd hu
  have hT1 : s₁ ≤ T := up s₁ ⟨⟨le_rfl, h12.le⟩, h1⟩
  have hT2 : T ≤ s₂ := hT ▸ csSup_le hne fun u hu => hu.1.2
  have after : ∀ u ∈ Ioc T s₂, p u ∈ K := by
    intro u hu
    by_contra h
    exact absurd (up u ⟨⟨hT1.trans hu.1.le, hu.2⟩, h⟩) (not_le.2 hu.1)
  have near : ∀ U : Set ℂ, IsOpen U → p T ∈ U → ∃ ε > 0, ∀ u ∈ Icc s₁ s₂, |u - T| < ε → p u ∈ U := by
    intro U hU hm
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1
      ((hc T ⟨hT1, hT2⟩).preimage_mem_nhdsWithin (hU.mem_nhds hm))
    exact ⟨ε, hε, fun u hu hd => h ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩⟩
  have hmem : p T ∈ K := by
    by_contra h
    obtain ⟨ε, hε, hn⟩ := near Kᶜ hK.isOpen_compl h
    have hlt : T < s₂ := lt_of_le_of_ne hT2 fun e => h (by rw [e]; exact hCK h2)
    have hu1 : T < min s₂ (T + ε / 2) := lt_min hlt (by linarith)
    refine hn (min s₂ (T + ε / 2)) ⟨hT1.trans hu1.le, min_le_left _ _⟩ ?_ (after _ ⟨hu1, min_le_left _ _⟩)
    rw [abs_of_pos (sub_pos.2 hu1)]
    linarith [min_le_right s₂ (T + ε / 2)]
  have before : ∀ ε > 0, ∃ u ∈ Ioo (T - ε) T, u ∈ S := by
    intro ε hε
    obtain ⟨u, hu, hlt⟩ := exists_lt_of_lt_csSup hne (show T - ε < sSup S by rw [← hT]; linarith)
    exact ⟨u, ⟨hlt, lt_of_le_of_ne (up u hu) fun e => hu.2 (by rw [e]; exact hmem)⟩, hu⟩
  have hTC : p T ∉ C := by
    intro h
    obtain ⟨ε, hε, hn⟩ := near C hC h
    obtain ⟨u, hu, huS⟩ := before ε hε
    refine huS.2 (hCK (hn u huS.1 ?_))
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hu.2)]
    linarith [hu.1]
  refine ⟨T, ⟨lt_of_le_of_ne hT1 fun e => h1 (by rw [e]; exact hmem),
    lt_of_le_of_ne hT2 fun e => hTC (by rw [e]; exact h2)⟩, hmem, hTC, fun ε hε => ?_, after⟩
  obtain ⟨u, hu, huS⟩ := before ε hε
  exact ⟨u, hu, huS.2⟩

theorem first_out {p : ℝ → ℂ} {K C : Set ℂ} {s₂ s₃ : ℝ} (h23 : s₂ < s₃) (hc : ContinuousOn p (Icc s₂ s₃))
    (hK : IsClosed K) (hC : IsOpen C) (hCK : C ⊆ K) (h2 : p s₂ ∈ C) (h3 : p s₃ ∉ K) :
    ∃ T ∈ Ioo s₂ s₃, p T ∈ K ∧ p T ∉ C ∧ (∀ ε > 0, ∃ u ∈ Ioo T (T + ε), p u ∉ K) ∧
      ∀ u ∈ Ico s₂ T, p u ∈ K := by
  have hc' : ContinuousOn (fun r => p (-r)) (Icc (-s₃) (-s₂)) :=
    hc.comp continuousOn_neg fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨T, hT, h4, h5, h6, h7⟩ := last_out (p := fun r => p (-r)) (neg_lt_neg h23) hc' hK hC hCK
    (by simpa only [neg_neg] using h3) (by simpa only [neg_neg] using h2)
  refine ⟨-T, ⟨by linarith [hT.2], by linarith [hT.1]⟩, h4, h5, fun ε hε => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, h8⟩ := h6 ε hε
    exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, h8⟩
  · have h8 := h7 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simpa only [neg_neg] using h8

/-! ## The two sides of an arc -/

/-- Near the time `s` the set `E` is the passage `a`. -/
structure Thin (a : Passage) (E : Set ℂ) (s : ℝ) : Prop where
  sub : ∀ N ∈ 𝓝 s, ∀ᶠ v in 𝓝 (a.pos s), v ∈ E → v ∈ a.pos '' N
  mem : ∀ᶠ r in 𝓝 s, a.pos r ∈ E

/-- In a flattening of `a` the set `E` is near the point the horizontal line. -/
theorem Thin.flat (h : Thin a E s) (hl : a.localArc s) {f : Flattening} (hf : f.straight a s)
    (hO : IsOpen O) (hsO : a.pos s ∈ O) :
    ∃ ρ > 0, ∀ v, f.F v ∈ ball (0 : ℂ) ρ → v ∈ O ∧ (v ∈ E ↔ (f.F v).im = 0) := by
  obtain ⟨-, h0, N, hN, hm, him⟩ := hf
  obtain ⟨d₀, hd₀, hd⟩ := localArc_small hl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN h.mem)
  obtain ⟨d, hd0, hdd, hdδ⟩ : ∃ d > 0, d ≤ d₀ ∧ d ≤ δ / 2 :=
    ⟨min d₀ (δ / 2), lt_min hd₀ (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨-, hc, -, -⟩ := hd d hd0 hdd
  have hJ : ∀ r ∈ Icc (s - d) (s + d), r ∈ N ∧ a.pos r ∈ E := by
    intro r hr
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have m0 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m1 : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have m2 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have g0 : (f.F (a.pos s)).re = 0 := by rw [h0]; rfl
  have l1 : (f.F (a.pos (s - d))).re < (f.F (a.pos s)).re := hm (hJ _ m1).1 (hJ _ m0).1 (by linarith)
  have l2 : (f.F (a.pos s)).re < (f.F (a.pos (s + d))).re := hm (hJ _ m0).1 (hJ _ m2).1 (by linarith)
  rw [g0] at l1 l2
  have hV : ∀ᶠ v in 𝓝 (a.pos s), v ∈ O ∧ (v ∈ E → v ∈ a.pos '' N) :=
    (hO.eventually_mem hsO).and (h.sub N hN)
  have ht : Tendsto f.F.symm (𝓝 0) (𝓝 (a.pos s)) :=
    f.F.symm.continuous.tendsto' 0 _ (by rw [← h0, f.F.symm_apply_apply])
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhds_iff.1 (ht.eventually hV)
  refine ⟨min ρ₁ (min (-(f.F (a.pos (s - d))).re) (f.F (a.pos (s + d))).re),
    lt_min hρ₁ (lt_min (by linarith) l2), fun v hv => ?_⟩
  have hv1 : v ∈ O ∧ (v ∈ E → v ∈ a.pos '' N) := by
    have h2 : f.F.symm (f.F v) ∈ O ∧ (f.F.symm (f.F v) ∈ E → f.F.symm (f.F v) ∈ a.pos '' N) :=
      h1 (ball_subset_ball (min_le_left _ _) hv)
    rwa [f.F.symm_apply_apply] at h2
  refine ⟨hv1.1, fun hE => ?_, fun h3 => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hv1.2 hE
    exact him r hr
  · rw [mem_ball_zero_iff] at hv
    have h4 := (Complex.abs_re_le_norm (f.F v)).trans_lt hv
    have h5 := abs_lt.1 (h4.trans_le (min_le_right _ _))
    have h6 : (f.F v).re < -(f.F (a.pos (s - d))).re ∧ -(-(f.F (a.pos (s - d))).re) < (f.F v).re :=
      ⟨h5.2.trans_le (min_le_left _ _), (neg_le_neg (min_le_left _ _)).trans_lt h5.1⟩
    have h7 : (f.F v).re < (f.F (a.pos (s + d))).re := h5.2.trans_le (min_le_right _ _)
    have hg : ContinuousOn (fun r => (f.F (a.pos r)).re) (Icc (s - d) (s + d)) :=
      Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn hc)
    obtain ⟨r, hr, h8⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) hg
      ⟨by linarith [h6.2], h7.le⟩
    have h9 : a.pos r = v := f.F.injective (Complex.ext h8 (by rw [him r (hJ r hr).1, h3]))
    exact h9 ▸ (hJ r hr).2

/-- The open half of the disc on the side `e`. -/
def halfOf (f : Flattening) (e : Side) (ρ : ℝ) : Set ℂ :=
  {v | f.F v ∈ ball (0 : ℂ) ρ ∧ 0 < -e.sign * (f.F v).im}

variable {f : Flattening} {e : Side} {ρ : ℝ}

theorem isOpen_halfOf : IsOpen (halfOf f e ρ) :=
  (isOpen_ball.preimage f.F.continuous).inter
    (isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp f.F.continuous)))

theorem isPreconnected_halfOf : IsPreconnected (halfOf f e ρ) := by
  have hc : Convex ℝ {z : ℂ | 0 < -e.sign * z.im} := by
    intro z hz w hw α β hα hβ hαβ
    have h3 : 0 < α * (-e.sign * z.im) + β * (-e.sign * w.im) := (convex_Ioi (0 : ℝ)) hz hw hα hβ hαβ
    have e1 : (α • z + β • w).im = α * z.im + β * w.im := by simp
    show 0 < -e.sign * (α • z + β • w).im
    rw [e1]
    have e2 : -e.sign * (α * z.im + β * w.im) = α * (-e.sign * z.im) + β * (-e.sign * w.im) := by ring
    rw [e2]; exact h3
  exact f.F.isPreconnected_preimage.2 ((convex_ball (0 : ℂ) ρ).inter hc).isPreconnected

theorem mem_closure_halfOf {v : ℂ} (hv : f.F v ∈ ball (0 : ℂ) ρ) (hv' : 0 ≤ -e.sign * (f.F v).im) :
    v ∈ closure (halfOf f e ρ) := by
  let g : ℝ → ℂ := fun ε => f.F v + ((-e.sign * ε : ℝ) : ℂ) * Complex.I
  have hg : Continuous g := by
    show Continuous fun ε : ℝ => f.F v + ((-e.sign * ε : ℝ) : ℂ) * Complex.I
    fun_prop
  have g0 : g 0 = f.F v := by simp [g]
  have ht : Tendsto (fun ε => f.F.symm (g ε)) (𝓝[>] 0) (𝓝 v) :=
    ((f.F.symm.continuous.comp hg).tendsto' 0 v
      (by show f.F.symm (g 0) = v; rw [g0, f.F.symm_apply_apply])).mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ ball (0 : ℂ) ρ :=
    nhdsWithin_le_nhds (hg.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [g0]; exact hv)))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, hb] with ε (hε : 0 < ε) h1
  show f.F (f.F.symm (g ε)) ∈ ball (0 : ℂ) ρ ∧ 0 < -e.sign * (f.F (f.F.symm (g ε))).im
  rw [f.F.apply_symm_apply]
  refine ⟨h1, ?_⟩
  have h2 : (g ε).im = (f.F v).im + -e.sign * ε := by simp [g]
  have h3 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have h4 : -e.sign * ((f.F v).im + -e.sign * ε) = -e.sign * (f.F v).im + ε := by
    linear_combination ε * h3
  rw [h2, h4]
  linarith

/-- If one point of the closed side `e` is outside the closure of a component, then the points of this side in
the closure of the component are on `E`. -/
theorem side_all (hρ : ∀ v, f.F v ∈ ball (0 : ℂ) ρ → v ∈ O ∧ (v ∈ E ↔ (f.F v).im = 0)) {w₀ v₁ v₂ : ℂ}
    (h1 : f.F v₁ ∈ ball (0 : ℂ) ρ) (h1' : 0 ≤ -e.sign * (f.F v₁).im)
    (n1 : v₁ ∉ closure (connectedComponentIn (O \ E) w₀))
    (h2 : f.F v₂ ∈ ball (0 : ℂ) ρ) (h2' : 0 ≤ -e.sign * (f.F v₂).im)
    (m2 : v₂ ∈ closure (connectedComponentIn (O \ E) w₀)) : v₂ ∈ E := by
  have hsub : halfOf f e ρ ⊆ O \ E := fun v hv =>
    ⟨(hρ v hv.1).1, fun hE => by
      have h3 : 0 < -e.sign * (f.F v).im := hv.2
      rw [(hρ v hv.1).2.1 hE, mul_zero] at h3
      exact lt_irrefl _ h3⟩
  have hdis : ∀ v ∈ halfOf f e ρ, v ∉ connectedComponentIn (O \ E) w₀ := by
    intro v hv hC
    have h3 : halfOf f e ρ ⊆ connectedComponentIn (O \ E) w₀ := by
      rw [connectedComponentIn_eq hC]
      exact isPreconnected_halfOf.subset_connectedComponentIn hv hsub
    exact n1 (closure_mono h3 (mem_closure_halfOf h1 h1'))
  by_contra hE
  have h3 : (f.F v₂).im ≠ 0 := fun h => hE ((hρ v₂ h2).2.2 h)
  have h4 : -e.sign * (f.F v₂).im ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (by cases e <;> simp [Side.sign])) h3
  obtain ⟨v, hv, hC⟩ := mem_closure_iff.1 m2 _ isOpen_halfOf
    (show v₂ ∈ halfOf f e ρ from ⟨h2, lt_of_le_of_ne h2' h4.symm⟩)
  exact hdis v hv hC

/-! ## Two crossings -/

/-- At every common point in `O` the passage `b` comes to `a` from one side, and it crosses `a` or stays there. -/
def Rubs (a b : Passage) (k : ℝ) (O : Set ℂ) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → b.pos t ∈ O →
    ∃ e d, a.signed b k s t e d ∧ (a.crossesAt b s t e ∨ a.onSide b s t e)

/-- `E` is near each of its points in `O` an arc of `a`. -/
def Arcs (a : Passage) (E O : Set ℂ) : Prop :=
  ∀ w ∈ E, w ∈ O → ∃ s ∈ a.I, a.pos s = w ∧ Thin a E s

/-- At a time on `E` the passage was off `E` just before. -/
theorem not_along (hO : IsOpen O) (R : Rubs a b k O) (hE : Arcs a E O) {T : ℝ} (hT : T ∈ b.I)
    (hTE : b.pos T ∈ E) (hTO : b.pos T ∈ O) : ∃ᶠ u in 𝓝[<] T, b.pos u ∉ E := by
  obtain ⟨s, hs, he, th⟩ := hE _ hTE hTO
  obtain ⟨e, d, ⟨hp, f, hf, hfr, -⟩, -⟩ := R s hs T hT he hTO
  obtain ⟨ρ, hρ, h1⟩ := th.flat hp.1 hf hO (he.symm ▸ hTO)
  have hc : ContinuousAt b.pos T := localArc_cont hp.2.1
  have h0 : f.F (b.pos T) = 0 := he ▸ hf.2.1
  have h2 : ∀ᶠ u in 𝓝[<] T, f.F (b.pos u) ∈ ball (0 : ℂ) ρ :=
    nhdsWithin_le_nhds ((f.F.continuous.continuousAt.comp hc).eventually
      (isOpen_ball.mem_nhds (by show f.F (b.pos T) ∈ _; rw [h0]; exact mem_ball_self hρ)))
  refine (hfr.2.and_eventually h2).mono fun u hu hE' => ?_
  have h3 : 0 < -e.sign * (f.F (b.pos u)).im := hu.1
  rw [(h1 _ hu.2).2.1 hE', mul_zero] at h3
  exact lt_irrefl _ h3

/-- At a time on `E` the passage crosses, or for a while its times in the closure of `C` are on `E`, if one of
its times is outside the closure. -/
theorem crosses_or (hO : IsOpen O) (R : Rubs a b k O) (hE : Arcs a E O) (w₀ : ℂ) {T : ℝ} (hT : T ∈ b.I)
    (hTE : b.pos T ∈ E) (hTO : b.pos T ∈ O) :
    (∃ s, (s, T) ∈ a.crossPairs b) ∨
      ∃ ε > 0, ∀ u₁ ∈ Ioo (T - ε) (T + ε), b.pos u₁ ∉ closure (connectedComponentIn (O \ E) w₀) →
        ∀ u ∈ Ioo (T - ε) (T + ε), b.pos u ∈ closure (connectedComponentIn (O \ E) w₀) → b.pos u ∈ E := by
  obtain ⟨s, hs, he, th⟩ := hE _ hTE hTO
  obtain ⟨e, d, -, hx | ⟨hp, f, hf, hh⟩⟩ := R s hs T hT he hTO
  · exact Or.inl ⟨s, e, hx⟩
  · obtain ⟨ρ, hρ, h1⟩ := th.flat hp.1 hf hO (he.symm ▸ hTO)
    have hc : ContinuousAt b.pos T := localArc_cont hp.2.1
    have h0 : f.F (b.pos T) = 0 := he ▸ hf.2.1
    have h2 : ∀ᶠ u in 𝓝 T, f.F (b.pos u) ∈ ball (0 : ℂ) ρ :=
      (f.F.continuous.continuousAt.comp hc).eventually
        (isOpen_ball.mem_nhds (by show f.F (b.pos T) ∈ _; rw [h0]; exact mem_ball_self hρ))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h2.and hh)
    have h4 : ∀ u ∈ Ioo (T - ε) (T + ε), f.F (b.pos u) ∈ ball (0 : ℂ) ρ ∧ 0 ≤ -e.sign * (f.F (b.pos u)).im :=
      fun u hu => h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    exact Or.inr ⟨ε, hε, fun u₁ hu₁ n1 u hu m => side_all h1 (h4 u₁ hu₁).1 (h4 u₁ hu₁).2 n1
      (h4 u hu).1 (h4 u hu).2 m⟩

/-- **Not in and out again.** -/
theorem not_in_out_of (hO : IsOpen O) (hEc : IsClosed E) (pb : IsPath b) (hbO : ∀ t ∈ b.I, b.pos t ∈ O)
    (R : Rubs a b k O) (hE : Arcs a E O) (hone : (a.crossPairs b).encard ≤ 1) (w₀ : ℂ) :
    ¬ ∃ s₁ ∈ b.I, ∃ s₂ ∈ b.I, ∃ s₃ ∈ b.I, s₁ < s₂ ∧ s₂ < s₃ ∧
      b.pos s₁ ∉ closure (connectedComponentIn (O \ E) w₀) ∧ b.pos s₂ ∈ connectedComponentIn (O \ E) w₀ ∧
        b.pos s₃ ∉ closure (connectedComponentIn (O \ E) w₀) := by
  rintro ⟨s₁, i1, s₂, i2, s₃, i3, h12, h23, n1, m2, n3⟩
  have hoC : ∀ w, IsOpen (connectedComponentIn (O \ E) w) := fun w => (hO.sdiff hEc).connectedComponentIn
  -- a point of the closure of the component which is not in it is on `E`
  have onE : ∀ T ∈ b.I, b.pos T ∈ closure (connectedComponentIn (O \ E) w₀) →
      b.pos T ∉ connectedComponentIn (O \ E) w₀ → b.pos T ∈ E := by
    intro T hT h1 h2
    by_contra h3
    have h4 : b.pos T ∈ O \ E := ⟨hbO T hT, h3⟩
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 h1 _ (hoC (b.pos T)) (mem_connectedComponentIn h4)
    refine h2 ?_
    rw [connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn h4
  obtain ⟨T₁, hT₁, a1, a2, a3, a4⟩ := last_out h12 (pb.contIcc i1 i2) isClosed_closure (hoC w₀)
    subset_closure n1 m2
  obtain ⟨T₂, hT₂, b1, b2, b3, b4⟩ := first_out h23 (pb.contIcc i2 i3) isClosed_closure (hoC w₀)
    subset_closure m2 n3
  have j1 : T₁ ∈ b.I := pb.ord.out i1 i2 ⟨hT₁.1.le, hT₁.2.le⟩
  have j2 : T₂ ∈ b.I := pb.ord.out i2 i3 ⟨hT₂.1.le, hT₂.2.le⟩
  have c1 : ∃ s, (s, T₁) ∈ a.crossPairs b := by
    refine (crosses_or hO R hE w₀ j1 (onE T₁ j1 a1 a2) (hbO T₁ j1)).resolve_right ?_
    rintro ⟨ε, hε, h⟩
    obtain ⟨u₁, hu₁, hn⟩ := a3 ε hε
    obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, T₁ < u ∧ u < T₁ + ε ∧ u ≤ s₂ :=
      ⟨min (T₁ + ε / 2) s₂, lt_min (by linarith) hT₁.2, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    have hon : ∀ r ∈ Ioc T₁ u, b.pos r ∈ E := fun r hr =>
      h u₁ ⟨hu₁.1, by linarith [hu₁.2]⟩ hn r ⟨by linarith [hr.1], hr.2.trans_lt hu2⟩ (a4 r ⟨hr.1, hr.2.trans hu3⟩)
    have hu : u ∈ b.I := pb.ord.out j1 i2 ⟨hu1.le, hu3⟩
    obtain ⟨r, hr1, hr2⟩ := ((not_along hO R hE hu (hon u ⟨hu1, le_rfl⟩) (hbO u hu)).and_eventually
      (Ioo_mem_nhdsLT hu1)).exists
    exact hr1 (hon r ⟨hr2.1, hr2.2.le⟩)
  have c2 : ∃ s, (s, T₂) ∈ a.crossPairs b := by
    refine (crosses_or hO R hE w₀ j2 (onE T₂ j2 b1 b2) (hbO T₂ j2)).resolve_right ?_
    rintro ⟨ε, hε, h⟩
    obtain ⟨u₁, hu₁, hn⟩ := b3 ε hε
    have h5 : max s₂ (T₂ - ε) < T₂ := max_lt hT₂.1 (by linarith)
    obtain ⟨r, hr1, hr2⟩ := ((not_along hO R hE j2 (onE T₂ j2 b1 b2) (hbO T₂ j2)).and_eventually
      (Ioo_mem_nhdsLT h5)).exists
    have h6 : s₂ < r := (le_max_left _ _).trans_lt hr2.1
    have h7 : T₂ - ε < r := (le_max_right _ _).trans_lt hr2.1
    exact hr1 (h u₁ ⟨by linarith [hu₁.1], hu₁.2⟩ hn r ⟨h7, by linarith [hr2.2]⟩ (b4 r ⟨h6.le, hr2.2⟩))
  obtain ⟨s, hs⟩ := c1
  obtain ⟨s', hs'⟩ := c2
  have h8 : (s, T₁) = (s', T₂) := encard_le_one_iff.1 hone _ _ hs hs'
  have h9 : T₁ = T₂ := congrArg Prod.snd h8
  linarith [hT₁.2, hT₂.1]

end IGBlueprint.PrintedIV.HalfDisc
