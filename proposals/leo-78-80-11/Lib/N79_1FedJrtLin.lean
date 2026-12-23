import IGBlueprint.Lib.N79_1FedPckEnd
import IGBlueprint.Lib.N62_6FinLin
import IGBlueprint.S05

/-!
# `JoinRoot` of node 79.1: one line of the half-plane

`Ln`: the facts of one line, read in its own clock; `order`: its contacts on one side of the root come in their order. `pocket_meets`: a line from a point `y` of the real
line under the line from `v` meets it before the contact `Y`, by the second half of 5.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedJrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Cov IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N62_6Fin (chd line_chd)
open IGBlueprint.Lib.N79Edges (translate_injective')

variable {k θ v : ℝ} {b : Steps} {h : HField}

/-- The facts of one line. -/
structure Ln (b : Steps) (k v θ : ℝ) (h : HField) : Prop where
  simple : (b.line k v θ h).Simple
  start : (b.line k v θ h).run 0 = realPt v
  half : (b.line k v θ h).trace ⊆ closure half
  fin : ∀ u ∈ Ico (0:ℝ) 1, (b.line k v θ h).run u ≠ pole
  last : (b.line k v θ h).run 1 = pole ∨ ∃ y : ℝ, (b.line k v θ h).run 1 = realPt y ∧ ¬ Good b k θ y
  order : ∀ s t a d : ℝ, 0 ≤ s → s < t → t < 1 → (b.line k v θ h).run s = realPt a → (b.line k v θ h).run t = realPt d → 0 ≤ (a - v) * (d - v) → |a - v| < |d - v|

/-- The contacts of a piece of a chord. -/
theorem compl_order {c : Curve} (hc : N5_2.CompletionData c) {s t a d : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) (ha : c.run s = realPt a)
    (hd : c.run t = realPt d) (h : 0 ≤ a * d) : |a| < |d| := by
  obtain ⟨e, h1, h2, τ, hτ, rfl, -, -⟩ := hc
  have hr : ∀ r ∈ Icc (0:ℝ) 1, (e.part 0 τ).run r = e.run (τ * r) := fun r hr => N5_2.normalized_prefix_run ⟨hτ.1.le, hτ.2⟩ hr
  rw [hr s ⟨hs, (hst.trans ht).le⟩] at ha
  rw [hr t ⟨hs.trans hst.le, ht.le⟩] at hd
  obtain ⟨σ, g1, g2⟩ : ∃ σ : Side, 0 ≤ σ.sign * a ∧ 0 ≤ σ.sign * d := by
    rcases mul_nonneg_iff.1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact ⟨.right, by simpa [Side.sign] using g1, by simpa [Side.sign] using g2⟩
    · exact ⟨.left, by simpa [Side.sign] using g1, by simpa [Side.sign] using g2⟩
  have m : ∀ r ∈ Icc (0:ℝ) 1, τ * r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨mul_nonneg hτ.1.le hr.1, by nlinarith [hτ.1, hτ.2, hr.1, hr.2]⟩
  have key := N5_3Fin.contact_order (σ := σ) (c := e) ⟨h1, h2⟩ (a := τ * s) (b := τ * t) ⟨m s ⟨hs, (hst.trans ht).le⟩, by rw [mem_preimage, ha]; exact mem_shore g1⟩
    ⟨m t ⟨hs.trans hst.le, ht.le⟩, by rw [mem_preimage, hd]; exact mem_shore g2⟩ (mul_lt_mul_of_pos_left hst hτ.1)
  simp only [Function.comp, ha, hd] at key
  exact abs_of_height key

/-- The clock between a line and its piece from the root 0. -/
theorem line_clock (hs : (chd b k v θ h).Simple) : ∃ φ : ℝ → ℝ, N62_7Fin.Clk φ ∧ StrictMonoOn φ (Icc 0 1) ∧
    ∀ u ∈ Icc (0:ℝ) 1, (b.line k v θ h).run (φ u) = translate (v:ℂ) ((chd b k v θ h).run u) := by
  obtain ⟨φ, h1, h2⟩ := N62_7Fin.map_clock hs (F := translate (v : ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← line_chd] at h2
  exact ⟨φ, h1, clk_strict (D := fun u => translate (v:ℂ) ((chd b k v θ h).run u)) h1 h2 fun a ha b hb e => hs ha hb (translate_injective' _ e), h2⟩

theorem trans_real {q : Sph} {v y : ℝ} (h : translate (v:ℂ) q = realPt y) : q = realPt (y - v) := by
  refine translate_injective' (v:ℂ) (h.trans ?_)
  show pt (y:ℂ) = pt (((y - v : ℝ):ℂ) + v)
  congr 1; push_cast; ring

/-- **The facts of a ready line.** -/
theorem ae_ln (hk : flowing k) (hb : b.valid) (hw : (b.word k v θ).ready) : ∀ᵐ h ∂b.law, Ln b k v θ h := by
  obtain ⟨_, _, _, h1⟩ := line_facts hk hb hw
  filter_upwards [h1, N79Edges.ae_start_trace hk.1 hb v θ] with h ⟨_, _, g1, g2, g3, _, g5, g6, _⟩ g8
  obtain ⟨φ, c1, c2, c3⟩ := line_clock g3
  refine ⟨g1, g8.1, g8.2, fun u hu e => ?_, g2, fun s t a d hs hst ht ha hd had => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := c1.surj ⟨hu.1, hu.2.le⟩
    have h3 := c3 w hw
    rw [e] at h3
    refine g6 w ⟨hw.1, lt_of_le_of_ne hw.2 fun e1 => ?_⟩ (translate_injective' (v:ℂ) (h3.symm.trans rfl))
    rw [e1, c1.one] at hu; exact lt_irrefl _ hu.2
  · obtain ⟨s', hs', rfl⟩ := c1.surj ⟨hs, (hst.trans ht).le⟩
    obtain ⟨t', ht', rfl⟩ := c1.surj ⟨hs.trans hst.le, ht.le⟩
    refine compl_order g5 hs'.1 ((c2.lt_iff_lt hs' ht').1 hst) (lt_of_le_of_ne ht'.2 fun e1 => ?_) (trans_real ((c3 s' hs').symm.trans ha))
      (trans_real ((c3 t' ht').symm.trans hd)) had
    rw [e1, c1.one] at ht; exact lt_irrefl _ ht

/-- The second half of 5.2 for the lines of one field. -/
theorem ae_inside (hk : flowing k) (hb : b.valid) {v y : ℝ} (hvy : v ≠ y) : ∀ᵐ h ∂b.law, ∀ p : Pocket, StrictBase (b.line k v θ h) p v y (b.word k y θ) →
    JoinsInside ((b.line k v θ h).map (translate (-v))) ((b.line k y θ h).map (translate (-v))) p := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hl : ∀ y : ℝ, BoundaryLine k b y θ b.law id (fun h => b.line k y θ h) := fun y => by
    obtain ⟨η, ζ, hF, he⟩ := N27_3.ae_line_flow hk hb y θ
    exact ⟨(N27_3Fin.measurable_line hk b y θ).aemeasurable, η, ζ, hF, he⟩
  exact (n5_2 b.law hP k v y θ hk hvy b hb id (gff hb) _ _ (hl v) (hl y)).2

/-- Data between the critical heights near a point give a weight above -2 there. -/
theorem cum_good (hk : 0 < k) (hb : b.valid) {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hg : Good b k θ (x + y)) : -2 < (b.word k y θ).cum s |x| := by
  obtain ⟨C₁, hC, hL, hR⟩ := good_lims hg
  have h3 := N5_2Fin.cum_out hk hb y θ s (abs_nonneg x)
  have hsx : s.sign * |x| = x := by
    rw [← sign_abs hx]; cases s <;> simp [Side.sign]
  have h4 : N5_2Fin.outL b.value s (s.sign * |x| + y) = C₁ := by
    rw [hsx]; cases s <;> simp [N5_2Fin.outL, Side.select, hL, hR]
  rw [h4] at h3
  obtain ⟨h5, h6⟩ := abs_lt.1 hC
  have hl : 0 < lam k := (abs_nonneg _).trans_lt hC
  cases s <;> simp only [Side.sign] at h3 <;> by_contra hn <;> rw [not_lt] at hn <;> nlinarith

theorem map_back (c : Curve) (v : ℝ) : (c.map (translate (v:ℂ))).map (translate (-v)) = c := by
  rw [N61_1.map_comp_curve (N5_2.continuous_translate _) (N5_2.continuous_translate _)]
  have e : translate (-(v:ℂ)) ∘ translate (v:ℂ) = id := by
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg pt (by ring : w + (v:ℂ) + -v = w)
  rw [e]; exact N1_1.map_id _

/-- **A line from under a line meets it before the contact.** -/
theorem pocket_meets (hk : flowing k) (hb : b.valid) {v y Y τ : ℝ} (hv : (chd b k v θ h).Simple) (hv0 : (chd b k v θ h).run 0 = pt 0)
    (hvc : N5_2.CompletionData (chd b k v θ h)) (hvp : ∀ u ∈ Ico (0:ℝ) 1, (chd b k v θ h).run u ≠ pole) (hl : Ln b k y θ h)
    (J : ∀ p : Pocket, StrictBase (b.line k v θ h) p v y (b.word k y θ) → JoinsInside ((b.line k v θ h).map (translate (-v))) ((b.line k y θ h).map (translate (-v))) p)
    (hτ : τ ∈ Ioo (0:ℝ) 1) (hY : (b.line k v θ h).run τ = realPt Y) (hs : 0 < (y - v) * (Y - v)) (hyY : |y - v| < |Y - v|) (hy : realPt y ∉ (b.line k v θ h).trace)
    (hG : ∀ z : ℝ, 0 < (z - v) * (Y - v) → |z - v| < |Y - v| → Good b k θ z) : ∃ s ∈ Ico 0 τ, ∃ r ∈ Ico (0:ℝ) 1, (b.line k v θ h).run s = (b.line k y θ h).run r := by
  obtain ⟨φ, c1, c2, c3⟩ := line_clock hv
  set c := chd b k v θ h with hc
  have hLc : b.line k v θ h = c.map (translate (v:ℂ)) := line_chd b k v θ h
  obtain ⟨u, hu, huτ⟩ := c1.surj (Ioo_subset_Icc_self hτ)
  have hu0 : u ∈ Ioo (0:ℝ) 1 := time_in c1 hu huτ hτ
  have hcu : c.run u = realPt (Y - v) := trans_real ((c3 u hu).symm.trans (by rw [huτ, hY]))
  obtain ⟨s, g1, g2⟩ : ∃ s : Side, y - v ∈ s.ray ∧ Y - v ∈ s.ray := by
    rcases mul_pos_iff.1 hs with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using g1, by simpa [Side.ray, Side.sign] using g2⟩
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using g1, by simpa [Side.ray, Side.sign] using g2⟩
  have hyc : realPt (y - v) ∉ c.trace := by
    rintro ⟨w, hw, e⟩
    refine hy ⟨φ w, c1.maps hw, ?_⟩
    rw [c3 w hw, e]
    show pt (((y - v : ℝ):ℂ) + v) = pt (y:ℂ)
    congr 1; push_cast; ring
  -- the first contact beyond `y`
  obtain ⟨t₀, ⟨ht1, ht2⟩, htm⟩ := (isCompact_Icc.inter_right ((isClosed_beyond s |y - v|).preimage (N62_6Fin.run_c c)) : IsCompact (Icc 0 u ∩ _)).exists_isLeast
    ⟨u, ⟨hu.1, le_rfl⟩, by show c.run u ∈ N79_1Cov.Beyond s |y - v|; rw [hcu, mem_beyond, sign_abs g2]; exact hyY.le⟩
  have ht3 : c.run t₀ ∈ N79_1Cov.Beyond s |y - v| := ht2
  have hq0 : 0 < |y - v| := by rw [← sign_abs g1]; exact g1
  have ht0 : t₀ ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht1.1 fun e => ?_, ht1.2.trans_lt hu0.2⟩
    rw [← e, hv0] at ht3
    have h1 : realPt 0 ∈ N79_1Cov.Beyond s |y - v| := by simpa [realPt] using ht3
    rw [mem_beyond, mul_zero] at h1
    exact absurd h1 (not_le.2 hq0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c.run t₀ = realPt a := by
    rcases ht3 with h | ⟨w, hw, h⟩
    · exact absurd h (hvp t₀ (Ioo_subset_Ico_self ht0))
    · exact ⟨w.re, by rw [← h]; exact congrArg pt (Complex.ext rfl (by simpa using hw.1))⟩
  have hga : |y - v| ≤ s.sign * a := by rw [ha, mem_beyond] at ht3; exact ht3
  have har : a ∈ s.ray := by show 0 < s.sign * a; exact hq0.trans_le hga
  have hga' : |y - v| < |a| := by
    refine lt_of_le_of_ne (sign_abs har ▸ hga) fun e => hyc ?_
    have h1 : y - v = a := by
      have e1 := sign_abs g1; have e2 := sign_abs har
      rw [← e, ← e1] at e2
      cases s <;> simp only [Side.sign] at e2 <;> linarith
    rw [h1, ← ha]; exact ⟨t₀, Ioo_subset_Icc_self ht0, rfl⟩
  obtain ⟨p, hp, hps, hqb, hpl, -⟩ := N5_2.reverse_pocket hvc g1 har hga' hyc ht0 ha (by
    intro r hr a' ha' hra
    by_contra h2
    exact absurd (htm ⟨⟨hr.1, hr.2.le.trans ht1.2⟩, by show c.run r ∈ N79_1Cov.Beyond s |y - v|; rw [hra, mem_beyond, sign_abs ha']; exact not_lt.1 h2⟩) (not_le.2 hr.2))
  have hpu : p.last ≤ u := hpl.trans_le ht1.2
  have hbase : ∀ z : ℝ, realPt (z - v) ∈ p.base → 0 < (z - v) * (Y - v) ∧ |z - v| < |Y - v| := fun z hz => by
    have hzr : z - v ∈ s.ray := by
      obtain ⟨w', hw', he⟩ := hp.2.2.2.2.2.1 hz
      have : w' = z - v := Complex.ofReal_injective (OnePoint.coe_injective he)
      rw [← hps, ← this]; exact hw'
    have e1 := sign_abs g1; have e2 := sign_abs g2; have e3 := sign_abs hzr
    refine ⟨by cases s <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at g2 hzr <;> nlinarith, ?_⟩
    by_contra hn
    rw [not_lt] at hn
    refine disjoint_left.1 (N62_6Fin.Qk.base_free hp hqb hz) ⟨u, hu, hcu⟩ ⟨Y - v, ?_, rfl⟩
    rw [mem_uIcc]
    cases s <;> simp only [Side.sign] at e1 e2 e3
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  have hA : (b.line k v θ h).map (translate (-v)) = c := by rw [hLc]; exact map_back c v
  obtain ⟨s₁, t, k1, k2, k3, k4, k5⟩ := J p ⟨by rw [hA]; exact hp, hpu.trans_lt hu0.2, hqb, fun σ x hx hxb => cum_good hk.1 hb hx (by
    obtain ⟨m1, m2⟩ := hbase (x + y) hxb
    exact hG _ m1 m2)⟩
  rw [hA] at k4 k5
  have hs₁ : s₁ ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans k1.le, (k2.trans_le (hpu.trans hu0.2.le)).le⟩
  have hmeet : c.run s₁ = ((b.line k y θ h).map (translate (-v))).run t := by
    rcases N62_6Fin.lk_of_comparable hs₁ ⟨k3.1.le, k3.2.le⟩ k5 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> exact h1.bot
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ : ((b.line k y θ h).map (translate (-v))).run t ∈ translate (-v) '' (b.line k y θ h).trace := by
    rw [← N62_6Fin.trace_map' (N5_2.continuous_translate _).continuousOn]
    exact ⟨t, ⟨k3.1.le, k3.2.le⟩, rfl⟩
  have hsL : (b.line k v θ h).run (φ s₁) = (b.line k y θ h).run r := by
    rw [c3 s₁ hs₁, hmeet, ← e]
    generalize (b.line k y θ h).run r = q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg pt (by ring : w + -(v:ℂ) + v = w)
  refine ⟨φ s₁, ⟨(c1.maps hs₁).1, by rw [← huτ]; exact c2 hs₁ hu (k2.trans_le hpu)⟩, r, ⟨hr.1, lt_of_le_of_ne hr.2 fun e1 => ?_⟩, hsL⟩
  -- the second line does not end at a point of the open half-plane
  have h1 : (b.line k y θ h).run 1 = translate (v:ℂ) (c.run s₁) := by rw [← e1, ← hsL, c3 s₁ hs₁]
  obtain ⟨w, hw, hw'⟩ := k4
  have h2 : translate (v:ℂ) (c.run s₁) = pt (w + v) := by rw [← hw']; rfl
  rcases hl.last with h3 | ⟨z, h3, -⟩
  · exact OnePoint.infty_ne_coe _ (h3.symm.trans (h1.trans h2))
  · have h4 : (z:ℂ) = w + v := OnePoint.coe_injective (h3.symm.trans (h1.trans h2))
    have h5 := congrArg Complex.im h4
    simp only [Complex.ofReal_im, Complex.add_im, add_zero] at h5
    exact absurd hw (by show ¬ 0 < w.im; rw [← h5]; exact lt_irrefl _)

end IGBlueprint.Lib.N79_1FedJrt
