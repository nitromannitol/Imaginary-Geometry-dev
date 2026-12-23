import IGBlueprint.Lib.N10_8FinStp

/-!
# Node 10.8: a way along a ray to the pole

`Op P x y`: a path from `x` to `y` whose other points are in `P`. `exists_way`: a way in the half-plane off
a compact set that ends on a ray, on which a chart is high from there on, continues to the pole in the high
part of the chart. `Wc.hits`: a path from `0` to the pole hits every crosscut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical unitInterval

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_7Fin

/-- A path whose interior points are in a set. -/
def Op (P : Set Sph) (x y : Sph) : Prop := ∃ p : Path x y, ∀ t : I, t ≠ 0 → t ≠ 1 → p t ∈ P

theorem Op.trans {P : Set Sph} {x m y : Sph} (h : Op P x m) (hm : m ∈ P) (h' : Op P m y) : Op P x y := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.trans q, fun t h0 h1 => ?_⟩
  have h0' : (t : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
  have h1' : (t : ℝ) ≠ 1 := fun e => h1 (Subtype.ext e)
  rw [Path.trans_apply]
  split_ifs with h
  · by_cases h2 : (2 * (t : ℝ)) = 1
    · have : (⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ : I) = 1 := Subtype.ext h2
      rw [this, p.target]; exact hm
    · exact hp _ (fun e => h0' (by have := congrArg Subtype.val e; simpa using this))
        (fun e => h2 (congrArg Subtype.val e))
  · push Not at h
    refine hq _ (fun e => ?_) (fun e => ?_)
    · have h3 : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val e
      linarith
    · have h3 : 2 * (t : ℝ) - 1 = 1 := congrArg Subtype.val e
      exact h1' (by linarith)

/-- A path hits a crosscut on its way from `0` to the pole. -/
theorem Wc.hits {γ : ℝ → Sph} {a : Side → ℝ} (h : Wc γ a) {d : ℝ → Sph} (hd : ContinuousOn d (Icc 0 1))
    (h0 : d 0 = pt 0) (h1 : d 1 = pole) (hdc : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ closure half) :
    ∃ t ∈ Icc (0 : ℝ) 1, d t ∈ tr γ := by
  obtain ⟨M, hM⟩ := h.pl_compact.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM _ (show ((Side.left.sign * a .left : ℝ) : ℂ) ∈ Wc.pl γ from h.end_mem .left))
  obtain ⟨t, ht, htp, htM⟩ := leave hd h0 h1 (R := M + 1) (by linarith)
  have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ := h.meets_far (K := (fun u => value (d u)) '' Icc 0 t)
    (isPreconnected_Icc.image _ ((Wc.value_cont (K := d '' Icc 0 t)
      (by rintro ⟨u, hu, e⟩; exact htp u hu e)).comp (hd.mono hsub) fun u hu => ⟨u, hu, rfl⟩))
    (by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_closed.1 (by rw [N17_2Chart.pt_value (htp u hu)]; exact hdc u (hsub hu)))
    ⟨0, ⟨le_rfl, ht.1⟩, by show value (d 0) = 0; rw [h0]; rfl⟩ (b := value (d t))
    ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩ (fun z hz => (hM z hz).trans_lt (by linarith))
  refine ⟨u, hsub hu, ?_⟩
  have hz' : pt (value (d u)) ∈ tr γ := hz
  rwa [N17_2Chart.pt_value (htp u hu)] at hz'

/-- The last piece: straight up to the pole. -/
theorem op_up {P : Set Sph} {Y : ℝ} (hY : 0 < Y)
    (hP : ∀ y : ℝ, Y ≤ y → pt ((y : ℂ) * Complex.I) ∈ P) : Op P (pt ((Y : ℂ) * Complex.I)) pole := by
  have hx : ∀ s : ℝ, 0 < s → exchange (pt ((s : ℂ) * Complex.I)) = pt (((s⁻¹ : ℝ) : ℂ) * Complex.I) := by
    intro s hs
    rw [N6_3.exchange_pt (mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') Complex.I_ne_zero)]
    congr 1
    rw [mul_inv, Complex.inv_I]; push_cast; ring
  refine ⟨⟨⟨fun t : I => exchange (pt ((((1 - (t : ℝ)) / Y : ℝ) : ℂ) * Complex.I)), ?_⟩, ?_, ?_⟩, ?_⟩
  · refine N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp ?_)
    fun_prop
  · show exchange (pt ((((1 - ((0 : I) : ℝ)) / Y : ℝ) : ℂ) * Complex.I)) = _
    rw [hx _ (by simpa using hY)]; simp
  · show exchange (pt ((((1 - ((1 : I) : ℝ)) / Y : ℝ) : ℂ) * Complex.I)) = _
    have e : (((1 - ((1 : I) : ℝ)) / Y : ℝ) : ℂ) * Complex.I = 0 := by simp
    rw [e]; exact N7_1C.exchange_zero
  · intro t _ h1
    have h2 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
    show exchange (pt ((((1 - (t : ℝ)) / Y : ℝ) : ℂ) * Complex.I)) ∈ P
    rw [hx _ (div_pos (by linarith) hY)]
    refine hP _ ?_
    rw [inv_div, le_div_iff₀ (by linarith)]
    nlinarith [t.2.1]

theorem open_high {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half)) (ℓ : ℝ) :
    ∃ O : Set Sph, IsOpen O ∧ ∀ p ∈ closure half, (p ∈ O ↔ high ℓ (Φ p)) := by
  obtain ⟨O, hO, h⟩ := continuousOn_iff'.1 hΦ _ (N14_1.isOpen_high ℓ)
  refine ⟨O, hO, fun p hp => ?_⟩
  have h1 : p ∈ Φ ⁻¹' {z | high ℓ z} ∩ closure half ↔ p ∈ O ∩ closure half := by rw [h]
  exact ⟨fun hpO => (h1.2 ⟨hpO, hp⟩).1, fun hpl => (h1.1 ⟨hpl, hp⟩).1⟩

/-- **The way along a ray.** -/
theorem exists_way {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half)) {ℓ : ℝ} (hpole : high ℓ (Φ pole))
    {x : Set Sph} (hx : IsClosed x) (hxp : pole ∉ x) {s : Side} {A : ℝ}
    (hray : ∀ y, A ≤ y → realPt (s.sign * y) ∉ x ∧ high ℓ (Φ (realPt (s.sign * y)))) {q : Sph}
    (hq : Op {p | p ∈ half ∧ p ∉ x ∧ high ℓ (Φ p)} q (realPt (s.sign * A))) :
    Op {p | p ∈ half ∧ p ∉ x ∧ high ℓ (Φ p)} q pole := by
  set P : Set Sph := {p | p ∈ half ∧ p ∉ x ∧ high ℓ (Φ p)} with hP
  obtain ⟨O, hO, hOh⟩ := open_high hΦ ℓ
  set G : Set ℂ := {z | pt (fold z) ∈ xᶜ ∩ O} with hG
  have hGo : IsOpen G :=
    (hx.isOpen_compl.inter hO).preimage (OnePoint.continuous_coe.comp continuous_fold)
  have hGP : ∀ z : ℂ, 0 < z.im → z ∈ G → pt z ∈ P := fun z hz h => by
    have h1 : pt (fold z) ∈ xᶜ ∩ O := h
    rw [fold_of hz.le] at h1
    exact ⟨⟨z, hz, rfl⟩, h1.1, (hOh _ (mem_closed.2 hz.le)).1 h1.2⟩
  obtain ⟨R₁, hR₁, hR₁'⟩ := out_sub ((hx.isOpen_compl.inter hO).mem_nhds
    ⟨hxp, (hOh pole N17_2Chart.pole_mem).2 hpole⟩)
  set R := max R₁ (|A| + 1) with hR
  have hR0 : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hRA : A < R := (le_abs_self A).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
  have hOut : ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → z ∈ G := fun z hz h => by
    show pt (fold z) ∈ xᶜ ∩ O
    rw [fold_of hz]; exact hR₁' z ((le_max_left _ _).trans_lt h)
  -- a collar of the ray
  set J : Set ℂ := (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc A R with hJ
  have hJk : IsCompact J := isCompact_Icc.image (by fun_prop)
  have hJG : J ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    show pt (fold _) ∈ xᶜ ∩ O
    rw [fold_of (by simp)]
    obtain ⟨h1, h2⟩ := hray y hy.1
    exact ⟨h1, (hOh _ (realPt_mem _)).2 h2⟩
  obtain ⟨δ, hδ, hδG⟩ := hJk.exists_thickening_subset_open hGo hJG
  have habs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  set N : Set ℂ := {z | z.im < δ / 2 ∧ A - δ / 2 < s.sign * z.re} with hN
  have hNo : IsOpen N := (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
  have hNG : ∀ z ∈ N, 0 < z.im → z ∈ G := by
    rintro z ⟨h1, h2⟩ h3
    by_cases h4 : R < ‖z‖
    · exact hOut z h3.le h4
    push Not at h4
    have h5 : s.sign * z.re ≤ R := (le_abs_self _).trans (by
      rw [abs_mul, habs, one_mul]; exact (Complex.abs_re_le_norm z).trans h4)
    refine hδG (mem_thickening_iff.2 ⟨_, ⟨max A (s.sign * z.re), ⟨le_max_left _ _, max_le hRA.le h5⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (z - ((s.sign * max A (s.sign * z.re) : ℝ) : ℂ)).im = z.im := by simp
    have e2 : (z - ((s.sign * max A (s.sign * z.re) : ℝ) : ℂ)).re =
        s.sign * (s.sign * z.re - max A (s.sign * z.re)) := by
      rw [Complex.sub_re, Complex.ofReal_re, mul_sub, ← mul_assoc, sign_sq, one_mul]
    rw [e1, e2, abs_mul, habs, one_mul, abs_of_pos h3]
    have h6 : |s.sign * z.re - max A (s.sign * z.re)| ≤ δ / 2 := by
      rw [abs_le]
      constructor
      · have : max A (s.sign * z.re) ≤ s.sign * z.re + δ / 2 := max_le (by linarith) (by linarith)
        linarith
      · have := le_max_right A (s.sign * z.re); linarith
    linarith
  set C : Set ℂ := (N ∩ {z | 0 < z.im}) ∪ {z | 0 < z.im ∧ R < ‖z‖} with hC
  have hCo : IsOpen C := (hNo.inter (isOpen_lt continuous_const Complex.continuous_im)).union
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const continuous_norm))
  have hCG : ∀ z ∈ C, pt z ∈ P := by
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hGP z h2 (hNG z h1 h2)
    · exact hGP z h1 (hOut z h1.le h2)
  have hNc : IsPreconnected (N ∩ {z : ℂ | 0 < z.im}) := by
    refine Convex.isPreconnected ?_
    refine Convex.inter (Convex.inter ?_ ?_) ?_
    · exact convex_halfSpace_im_lt _
    · exact (convex_Ioi (A - δ / 2)).linear_preimage (s.sign • Complex.reLm)
    · exact convex_halfSpace_im_gt _
  have hm : ((s.sign * (R + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I ∈
      (N ∩ {z : ℂ | 0 < z.im}) ∩ {z | 0 < z.im ∧ R < ‖z‖} := by
    have e1 : (((s.sign * (R + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I).im = δ / 4 := by simp
    have e2 : (((s.sign * (R + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I).re = s.sign * (R + 1) := by simp
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e2, ← mul_assoc, sign_sq]; linarith
    · show 0 < (((s.sign * (R + 1) : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ) * Complex.I).im
      rw [e1]; linarith
    · rw [e1]; linarith
    · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
      rw [e2, abs_mul, habs, one_mul, abs_of_pos (by linarith)]; linarith
  have hCc : IsConnected C := ⟨⟨_, Or.inl hm.1⟩, hNc.union _ hm.1 hm.2 (conn_out hR0)⟩
  have hCp := hCo.isConnected_iff_isPathConnected.1 hCc
  -- the first piece
  obtain ⟨p, hp⟩ := hq
  have hnear : ∀ᶠ t : I in 𝓝 1, p t ∈ pt '' N := by
    refine p.continuous.continuousAt.eventually ((OnePoint.isOpenMap_coe _ hNo).mem_nhds ?_)
    rw [p.target]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · simp [hδ]
    · rw [Complex.ofReal_re, ← mul_assoc, sign_sq]; linarith
  obtain ⟨t₁, ht₁, ht0, ht1⟩ : ∃ t₁ : I, p t₁ ∈ pt '' N ∧ t₁ ≠ 0 ∧ t₁ ≠ 1 := by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hnear
    have hm0 : 0 < min (ε / 2) (1 / 2) := by positivity
    have hm1 := min_le_left (ε / 2) (1 / 2)
    have hm2 := min_le_right (ε / 2) (1 / 2)
    refine ⟨⟨1 - min (ε / 2) (1 / 2), by constructor <;> linarith⟩, h1 ?_, fun e => ?_, fun e => ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq]
      show |1 - min (ε / 2) (1 / 2) - 1| < ε
      rw [show 1 - min (ε / 2) (1 / 2) - 1 = -min (ε / 2) (1 / 2) by ring, abs_neg, abs_of_pos hm0]
      linarith
    · have : 1 - min (ε / 2) (1 / 2) = 0 := congrArg Subtype.val e
      linarith
    · have : 1 - min (ε / 2) (1 / 2) = 1 := congrArg Subtype.val e
      linarith
  have hpP := hp t₁ ht0 ht1
  have hs1 : Op P q (p t₁) := by
    refine ⟨⟨⟨fun t => p (t₁ * t), p.continuous.comp (continuous_const.mul continuous_id)⟩, ?_, ?_⟩, ?_⟩
    · show p (t₁ * 0) = q; rw [mul_zero, p.source]
    · show p (t₁ * 1) = p t₁; rw [mul_one]
    · intro t h0 _
      show p (t₁ * t) ∈ P
      refine hp _ (mul_ne_zero ht0 h0) fun e => ht1 ?_
      have h2 : (t₁ : ℝ) * t = 1 := congrArg Subtype.val e
      refine Subtype.ext (le_antisymm t₁.2.2 ?_)
      show (1 : ℝ) ≤ t₁
      nlinarith [t₁.2.1, t₁.2.2, t.2.1, t.2.2]
  obtain ⟨z₁, hz₁, hz₁e⟩ := ht₁
  have hz₁i : 0 < z₁.im := N17_2Chart.mem_half.1 (hz₁e ▸ hpP.1)
  have hY : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ C := by
    refine Or.inr ⟨by simp; linarith, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  obtain ⟨g, hg⟩ := hCp.joinedIn z₁ (Or.inl ⟨hz₁, hz₁i⟩) _ hY
  have hs2 : Op P (p t₁) (pt (((R + 1 : ℝ) : ℂ) * Complex.I)) := by
    rw [← hz₁e]
    exact ⟨g.map OnePoint.continuous_coe, fun t _ _ => hCG _ (hg t)⟩
  refine (hs1.trans hpP hs2).trans (hCG _ hY) (op_up (by linarith) fun y hy => hCG _ (Or.inr ⟨?_, ?_⟩))
  · simp; linarith
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

end IGBlueprint.Lib.N10_8Fin
