import IGBlueprint.Lib.N79_1RulWtrTai

/-!
# Step 1b of 79.1, `TrackStep`: a way to infinity in the half plane

`S` is a closed set of real points, upwards closed on the right of zero and downwards closed on the left. `Near S ε R` is a neighbourhood of
`S` and of infinity in the closed half plane. From each of its points a simple path leads in it to infinity (`ray`). `choose_near`: it avoids a
given compact set, and its complement stays in a compact set off `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint

/-- The neighbourhood of the real set `S` and of infinity. -/
def Near (S : Set ℝ) (ε R : ℝ) : Set ℂ :=
  {z | (z.re ∈ cthickening ε S ∧ z.im ≤ ε) ∨ R ≤ |z.re| ∨ R ≤ z.im}

theorem near_closed (S : Set ℝ) (ε R : ℝ) : IsClosed (Near S ε R) :=
  ((isClosed_cthickening.preimage Complex.continuous_re).inter (isClosed_le Complex.continuous_im continuous_const)).union
    ((isClosed_le continuous_const Complex.continuous_re.abs).union (isClosed_le continuous_const Complex.continuous_im))

/-- The height of the way to infinity. -/
def lift (ε y s : ℝ) : ℝ := y + (max y ε - y) * (s / (1 + s))

theorem lift_facts {ε y s : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) (hs : 0 ≤ s) : y ≤ lift ε y s ∧ lift ε y s ≤ max y ε ∧ (0 < s → 0 < lift ε y s) := by
  have h1 : 0 ≤ s / (1 + s) := by positivity
  have h2 : s / (1 + s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h3 : 0 ≤ max y ε - y := sub_nonneg.2 (le_max_left _ _)
  refine ⟨by unfold lift; nlinarith, by unfold lift; nlinarith, fun h => ?_⟩
  have h4 : 0 < s / (1 + s) := by positivity
  unfold lift
  rcases hy.eq_or_lt with rfl | h'
  · have : 0 < max 0 ε - 0 := by rw [sub_zero]; exact lt_max_of_lt_right hε
    nlinarith
  · nlinarith

/-- **The way to infinity**, to the right (`d = 1`) or to the left (`d = -1`). -/
def far (ε d : ℝ) (z : ℂ) (s : ℝ) : ℂ := ⟨z.re + d * s, lift ε z.im s⟩

theorem far_zero (ε d : ℝ) (z : ℂ) : far ε d z 0 = z := by
  apply Complex.ext <;> simp [far, lift]

theorem far_cont (ε d : ℝ) (z : ℂ) : ContinuousOn (far ε d z) (Ici 0) := by
  have h : ContinuousOn (fun s : ℝ => s / (1 + s)) (Ici 0) :=
    continuousOn_id.div (by fun_prop) fun s hs => by have : (0 : ℝ) ≤ s := hs; positivity
  have h1 : ContinuousOn (fun s => lift ε z.im s) (Ici 0) := continuousOn_const.add (continuousOn_const.mul h)
  have h2 : far ε d z = fun s => ((z.re + d * s : ℝ) : ℂ) + (lift ε z.im s : ℂ) * Complex.I := by
    funext s; apply Complex.ext <;> simp [far]
  rw [h2]
  exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ => z.re + d * s)).continuousOn.add
    ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)

theorem far_inj {ε d : ℝ} (hd : d = 1 ∨ d = -1) (z : ℂ) : Function.Injective (far ε d z) := fun s t h => by
  have h1 : z.re + d * s = z.re + d * t := congrArg Complex.re h
  rcases hd with rfl | rfl <;> linarith

theorem far_tendsto {ε d : ℝ} (hd : d = 1 ∨ d = -1) (z : ℂ) : Tendsto (far ε d z) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-|z.re|) tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  show s + -|z.re| ≤ |z.re + d * s|
  have h1 := le_abs_self z.re
  have h2 := neg_abs_le z.re
  rcases hd with rfl | rfl
  · linarith [le_abs_self (z.re + 1 * s)]
  · linarith [neg_abs_le (z.re + -1 * s)]

/-- **From each point of the neighbourhood a simple way leads in it to infinity.** -/
theorem ray {S : Set ℝ} {ε R : ℝ} (hε : 0 < ε) (hS : IsClosed S) (h0 : (0 : ℝ) ∉ S) (up : ∀ x ∈ S, 0 < x → ∀ y, x ≤ y → y ∈ S)
    (down : ∀ x ∈ S, x < 0 → ∀ y ≤ x, y ∈ S) {z : ℂ} (hz : z ∈ Near S ε R) (hi : 0 ≤ z.im) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ s, 0 ≤ s → far ε d z s ∈ Near S ε R := by
  rcases hz with ⟨h1, h2⟩ | h | h
  · rw [hS.cthickening_eq_biUnion_closedBall hε.le] at h1
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 h1
    have him : ∀ s, 0 ≤ s → lift ε z.im s ≤ ε := fun s hs => (lift_facts hε hi hs).2.1.trans (max_eq_right h2).le
    rcases lt_trichotomy x 0 with h | rfl | h
    · refine ⟨-1, Or.inr rfl, fun s hs => Or.inl ⟨mem_cthickening_of_dist_le _ (x - s) _ _ (down x hx h _ (by linarith)) ?_, him s hs⟩⟩
      rw [mem_closedBall, Real.dist_eq] at hxz
      rw [Real.dist_eq]; show |z.re + -1 * s - (x - s)| ≤ ε
      rwa [show z.re + -1 * s - (x - s) = z.re - x by ring]
    · exact absurd hx h0
    · refine ⟨1, Or.inl rfl, fun s hs => Or.inl ⟨mem_cthickening_of_dist_le _ (x + s) _ _ (up x hx h _ (by linarith)) ?_, him s hs⟩⟩
      rw [mem_closedBall, Real.dist_eq] at hxz
      rw [Real.dist_eq]; show |z.re + 1 * s - (x + s)| ≤ ε
      rwa [show z.re + 1 * s - (x + s) = z.re - x by ring]
  · rcases le_total 0 z.re with h' | h'
    · refine ⟨1, Or.inl rfl, fun s hs => Or.inr (Or.inl ?_)⟩
      show R ≤ |z.re + 1 * s|
      rw [abs_of_nonneg h'] at h; rw [abs_of_nonneg (by linarith)]; linarith
    · refine ⟨-1, Or.inr rfl, fun s hs => Or.inr (Or.inl ?_)⟩
      show R ≤ |z.re + -1 * s|
      rw [abs_of_nonpos h'] at h; rw [abs_of_nonpos (by linarith)]; linarith
  · exact ⟨1, Or.inl rfl, fun s hs => Or.inr (Or.inr (h.trans (lift_facts hε hi hs).1))⟩

/-- **Choice of the neighbourhood.** It avoids a given compact set off `S`, and its complement stays in a compact set off `S`. -/
theorem choose_near {S : Set ℝ} (hS : IsClosed S) {C : Set ℂ} (hC : IsCompact C) (hCi : ∀ z ∈ C, 0 ≤ z.im) (hCS : ∀ x ∈ S, ((x : ℝ) : ℂ) ∉ C) :
    ∃ ε R : ℝ, 0 < ε ∧ Disjoint C (Near S ε R) ∧
      ∃ Q : Set ℂ, IsCompact Q ∧ (∀ z ∈ Q, 0 ≤ z.im) ∧ (∀ x ∈ S, ((x : ℝ) : ℂ) ∉ Q) ∧ ∀ z : ℂ, 0 ≤ z.im → z ∉ Near S ε R → z ∈ Q := by
  have hS' : IsClosed ((fun x : ℝ => (x : ℂ)) '' S) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hS
  have hdis : Disjoint C ((fun x : ℝ => (x : ℂ)) '' S) := Set.disjoint_left.2 fun z hz ⟨x, hx, he⟩ => hCS x hx (by have : (x : ℂ) = z := he; rwa [this])
  obtain ⟨δ, hδ, hd⟩ := hdis.exists_cthickenings hC hS'
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  refine ⟨δ / 4, R + 1, by positivity, ?_, {z | 0 ≤ z.im ∧ |z.re| ≤ R + 1 ∧ z.im ≤ R + 1 ∧ ∀ x ∈ S, δ / 4 ≤ max |z.re - x| z.im}, ?_, fun z hz => hz.1, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun z hz h => ?_
    rcases h with ⟨h1, h2⟩ | h | h
    · rw [hS.cthickening_eq_biUnion_closedBall (by positivity)] at h1
      obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 h1
      rw [mem_closedBall, Real.dist_eq] at hxz
      have h3 := hCi z hz
      refine Set.disjoint_left.1 hd (self_subset_cthickening _ hz) (mem_cthickening_of_dist_le _ (x : ℂ) _ _ ⟨x, hx, rfl⟩ ?_)
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_nonneg h3]
      linarith
    · linarith [hR z hz, Complex.abs_re_le_norm z]
    · linarith [hR z hz, Complex.abs_im_le_norm z, le_abs_self z.im]
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed (⋂ x ∈ S, {z : ℂ | δ / 4 ≤ max |z.re - x| z.im}) := isClosed_biInter fun x _ =>
        isClosed_le continuous_const (((Complex.continuous_re.sub continuous_const).abs).max Complex.continuous_im)
      convert (isClosed_le continuous_const Complex.continuous_im : IsClosed {z : ℂ | 0 ≤ z.im}).inter
        ((isClosed_le Complex.continuous_re.abs continuous_const : IsClosed {z : ℂ | |z.re| ≤ R + 1}).inter
          ((isClosed_le Complex.continuous_im continuous_const : IsClosed {z : ℂ | z.im ≤ R + 1}).inter h1)) using 1
      ext z; simp
    · refine isBounded_iff_forall_norm_le.2 ⟨(R + 1) + (R + 1), fun z hz => (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
      rw [abs_of_nonneg hz.1]; exact add_le_add hz.2.1 hz.2.2.1
  · intro x hx h
    have := h.2.2.2 x hx
    simp at this
    linarith
  · intro z hz h
    simp only [Near, mem_setOf_eq, not_or, not_and, not_le] at h
    refine ⟨hz, h.2.1.le, h.2.2.le, fun x hx => ?_⟩
    by_contra h3
    obtain ⟨h4, h5⟩ := max_lt_iff.1 (not_le.1 h3)
    exact absurd (h.1 (mem_cthickening_of_dist_le _ x _ _ hx (by rw [Real.dist_eq]; exact h4.le))) (not_lt.2 h5.le)

end IGBlueprint.Lib.N79_1RulWtr
