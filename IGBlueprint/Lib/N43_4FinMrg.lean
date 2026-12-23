import IGBlueprint.Lib.N43_4FinCrv

/-!
# Node 43.4: arms of one colour (deterministic)

`Arm s c`: the shape of a full arm of colour `s`. `Fam d R`: rays of one colour from the seeds `d i`. `Turns`: the arm and the
relays, as in `TurnStep`. `merge`: two arms with a common interior point go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

/-- The shape of a curve of colour `s`. -/
structure Arm (s : Side) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start ∈ half
  finish : c.finish ∈ s.physicalRay
  inside : c.openTrace ⊆ half ∪ s.opp.physicalRay

/-- The rays of one colour from the seeds `d i`. -/
structure Fam (d : ℕ → ℂ) (R : ℕ → Curve) : Prop where
  simple : ∀ i, (R i).Simple
  same : ∀ i j, d i ≠ d j → ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, (R i).run p = (R j).run q → (R i).run p ∈ half →
    Joins (R i) p (R j) q

/-- The arm and the relays `L q`. -/
def Turns (w : Word) (s : Side) (a : Curve) (L : ℚ → Curve) : Prop :=
  ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s.opp.ray, a.run t₀ = realPt x → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, |(q : ℝ) - x| < δ →
    (Lands a t₀ → (q : ℝ) ∈ ahead w s x → ∃ t ∈ Ioo t₀ (t₀ + ε), ∃ v ∈ Ico (0 : ℝ) 1, a.run t ∈ half ∧ Joins a t (L q) v) ∧
    (¬ Lands a t₀ → (q : ℝ) ∈ behind w s x → ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ v ∈ Ico (0 : ℝ) 1, a.run t ∈ half ∧ Joins a t (L q) v)

/-! ### Shores -/

theorem real_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨u, hu, e⟩
  have e' : u = (x : ℂ) := OnePoint.coe_injective e
  have : 0 < u.im := hu
  rw [e', Complex.ofReal_im] at this
  exact lt_irrefl _ this

theorem shore_not_half {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ∉ half := by
  obtain ⟨x, -, rfl⟩ := h
  exact real_not_half x

theorem shore_disj {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ∉ s.opp.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := h
  rintro ⟨y, hy, e⟩
  have e' : y = x := Complex.ofReal_injective (OnePoint.coe_injective e)
  subst e'
  have h1 : 0 < s.sign * y := hx
  have h2 : 0 < s.opp.sign * y := hy
  cases s <;> simp only [Side.opp, Side.sign] at h1 h2 <;> linarith

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

variable {s : Side} {a b c : Curve} {d : ℕ → ℂ} {R : ℕ → Curve} {L : ℚ → Curve} {w : Word}

theorem Arm.pos (h : Arm s a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : a.run t ∉ half) : 0 < t :=
  lt_of_le_of_ne ht.1 fun e => h1 (e ▸ h.start)

theorem Arm.lt_one (h : Arm s a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : a.run t ∉ s.physicalRay) : t < 1 :=
  lt_of_le_of_ne ht.2 fun e => h1 (e ▸ h.finish)

theorem Arm.mem (h : Arm s a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : a.run t ∉ half) :
    t = 1 ∧ a.run t ∈ s.physicalRay ∨ t < 1 ∧ a.run t ∈ s.opp.physicalRay := by
  rcases eq_or_lt_of_le ht.2 with e | e
  · exact .inl ⟨e, e ▸ h.finish⟩
  · exact .inr ⟨e, (h.inside ⟨t, ⟨h.pos ht h1, e⟩, rfl⟩).resolve_left h1⟩

/-! ### Rays which follow a curve -/

theorem isOpen_half' : IsOpen half := N17_2Far.isOpen_half

/-- A point of the half-plane on the curve lies on a followed piece. The seed avoids a given point. -/
theorem help_in (hH : Helped c d R) (hc : c.Simple) (hR : ∀ i, (R i).Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : c.run t ∈ half) (o : Sph) : ∃ i, pt (d i) ≠ o ∧ ∃ t' ∈ Ioo 0 t, ∃ e ∈ Ioc t 1, c.run '' Ico t' e ⊆ half ∧ c.run e ∉ half ∧
      ∃ q ∈ Ico (0 : ℝ) 1, Same c t e (R i) q 1 := by
  obtain ⟨r₀, hr₀, h1⟩ : ∃ r₀ ∈ Ioo 0 t, c.run '' Icc r₀ t ⊆ half := by
    have h2 : ∀ᶠ r in 𝓝 t, c.run r ∈ half := (cont c).continuousAt.eventually (isOpen_half'.mem_nhds h)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨max (t / 2) (t - ε / 2), ⟨lt_max_of_lt_left (by linarith [ht.1]), max_lt (by linarith [ht.1]) (by linarith)⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    refine h3 ?_
    have := le_trans (le_max_right _ _) hr.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.2]
  obtain ⟨r, hr, hro⟩ : ∃ r ∈ Ico r₀ t, c.run r ≠ o := by
    by_contra hcon
    push Not at hcon
    have e1 := hcon r₀ ⟨le_rfl, hr₀.2⟩
    have e2 := hcon ((r₀ + t) / 2) ⟨by linarith [hr₀.2], by linarith [hr₀.2]⟩
    have m1 : r₀ ∈ unitInterval := ⟨hr₀.1.le, by linarith [hr₀.2, ht.2]⟩
    have m2 : (r₀ + t) / 2 ∈ unitInterval := ⟨by linarith [hr₀.1, ht.1], by linarith [hr₀.2, ht.2]⟩
    have := hc m1 m2 (e1.trans e2.symm)
    linarith [hr₀.2]
  obtain ⟨i, t', ht', q, hq, e, he, h2, h3, h4, h5, h6⟩ := hH r t (hr₀.1.le.trans hr.1) hr.2 ht.2
    ((image_mono (show Ioc r t ⊆ Icc r₀ t from fun u hu => ⟨hr.1.trans hu.1.le, hu.2⟩)).trans h1) {o}ᶜ (isOpen_compl_singleton.mem_nhds hro)
  have h0t' : 0 < t' := (hr₀.1.trans_le hr.1).trans ht'.1
  obtain ⟨q', hq', h7, -, h8⟩ := Same.sub (c := c) (d := R i) ⟨h5, h6⟩ hc (hR i) h0t'.le (ht'.2.le.trans he.1.le) he.2 hq.1 hq.2.le
    le_rfl ⟨ht'.2.le, he.1.le⟩
  exact ⟨i, h2, t', ⟨h0t', ht'.2⟩, e, he, h3, h4, q', ⟨hq.1.trans hq'.1, h8 he.1⟩, h7⟩

/-- At the end of an excursion. -/
theorem help_land (hH : Helped c d R) (hc : c.Simple) (hR : ∀ i, (R i).Simple) {t : ℝ} (ht : t ≤ 1)
    (h : c.run t ∉ half) (hL : Lands c t) (o : Sph) : ∃ i, pt (d i) ≠ o ∧ ∃ t' ∈ Ioo 0 t, c.run '' Ico t' t ⊆ half ∧
      ∃ q ∈ Ico (0 : ℝ) 1, Same c t' t (R i) q 1 := by
  obtain ⟨r, hr, h1⟩ := hL
  have hm : (r + t) / 2 ∈ Ioo r t := ⟨by linarith [hr.2], by linarith [hr.2]⟩
  obtain ⟨i, h2, t', ht', e, he, h3, h4, q, hq, h5⟩ := help_in hH hc hR (t := (r + t) / 2) ⟨by linarith [hr.1, hm.1], by linarith [hm.2]⟩
    (h1 ⟨_, hm, rfl⟩) o
  have e1 : e = t := by
    rcases lt_trichotomy e t with h6 | h6 | h6
    · exact absurd (h1 ⟨e, ⟨hm.1.trans he.1, h6⟩, rfl⟩) h4
    · exact h6
    · exact absurd (h3 ⟨t, ⟨ht'.2.le.trans hm.2.le, h6⟩, rfl⟩) h
  subst e1
  exact ⟨i, h2, _, ⟨ht'.1.trans ht'.2, he.1⟩, (image_mono (Ico_subset_Ico_left ht'.2.le)).trans h3, q, hq, h5⟩

/-! ### Two curves on one relay -/

/-- Two curves which join one curve join each other. -/
theorem relayed {l : Curve} (ha : a.Simple) (hl : l.Simple) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (h : Joins a t l v) (h' : Joins b t' l v')
    (hvv : v ≤ v') : ∃ τ ∈ Icc t 1, Joins a τ b t' := by
  obtain ⟨τ, hτ, h1, -, -⟩ := (Same.symm h).sub hl ha hv.1 hv.2 le_rfl ht.1 ht.2 le_rfl ⟨hvv, hv'.2⟩
  exact ⟨τ, hτ, h1.symm.trans (Same.symm h')⟩

/-- The common point of two rays of a family can be moved to the last pieces. -/
theorem meet_late {f g : Curve} (hf : f.Simple) (hg : g.Simple) {p p' q q' : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hp' : p' ∈ Ico (0 : ℝ) 1)
    (hq : q ∈ Ico (0 : ℝ) 1) (hq' : q' ∈ Ico (0 : ℝ) 1) (h : Joins f p g p') :
    ∃ σ ∈ Ico q 1, ∃ σ' ∈ Ico q' 1, f.run σ = g.run σ' := by
  have hm : max p q ∈ Icc p 1 := ⟨le_max_left _ _, (max_lt hp.2 hq.2).le⟩
  obtain ⟨σ', hσ', h1, -, h2⟩ := Same.sub h hf hg hp.1 hp.2.le le_rfl hp'.1 hp'.2.le le_rfl hm
  have hσ1 : σ' < 1 := h2 (max_lt hp.2 hq.2)
  obtain ⟨ρ, hρ, h3, -, h4⟩ := h1.symm.sub hg hf (hp'.1.trans hσ'.1) hσ'.2 le_rfl (hp.1.trans hm.1) hm.2 le_rfl
    (t := max σ' q') ⟨le_max_left _ _, (max_lt hσ1 hq'.2).le⟩
  exact ⟨ρ, ⟨(le_max_right _ _).trans hρ.1, h4 (max_lt hσ1 hq'.2)⟩, _, ⟨le_max_right _ _, max_lt hσ1 hq'.2⟩, h3.1.symm⟩

/-! ### Rational points next to a contact -/

theorem ahead_near {x : ℝ} (hx : x ∈ s.opp.ray) {δ : ℝ} (hδ : 0 < δ) (F : Finset ℝ) (A : Set ℝ)
    (hA : A = {y | |y| < |x|} ∨ A = {y | |x| < |y|}) :
    ∃ q : ℚ, |(q : ℝ) - x| < δ ∧ (q : ℝ) ∈ A ∧ (q : ℝ) ∈ s.opp.ray ∧ (q : ℝ) ∉ F := by
  have hx0 : x ≠ 0 := by rintro rfl; have h0 : 0 < s.opp.sign * 0 := hx; rw [mul_zero] at h0; exact lt_irrefl _ h0
  have hxp : 0 < |x| := abs_pos.2 hx0
  -- an open interval of the shore next to `x` inside `A`
  obtain ⟨u, v, huv, h1⟩ : ∃ u v : ℝ, u < v ∧ ∀ y ∈ Ioo u v, |y - x| < δ ∧ y ∈ A ∧ y ∈ s.opp.ray := by
    set η := min δ (|x| / 2) with hη
    have h0 : 0 < η := lt_min hδ (by linarith)
    have h2 : η ≤ δ := min_le_left _ _
    have h3 : η ≤ |x| / 2 := min_le_right _ _
    have hs : ∀ y, |y - x| < |x| → y ∈ s.opp.ray := fun y hy => by
      have h4 : 0 < s.opp.sign * x := hx
      show 0 < s.opp.sign * y
      rw [abs_lt] at hy
      cases s <;> simp only [Side.opp, Side.sign] at h4 ⊢
      · rw [abs_of_pos (by linarith)] at hy; linarith [hy.1]
      · rw [abs_of_neg (by linarith)] at hy; linarith [hy.2]
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · rw [abs_of_neg hn] at h3
      rcases hA with rfl | rfl
      · refine ⟨x, x + η, by linarith, fun y hy => ?_⟩
        have e : |y - x| = y - x := abs_of_pos (by linarith [hy.1])
        exact ⟨by rw [e]; linarith [hy.2], by
          show |y| < |x|
          rw [abs_of_neg (by linarith [hy.2] : y < 0), abs_of_neg hn]; linarith [hy.1], hs y (by
          rw [e, abs_of_neg hn]; linarith [hy.2])⟩
      · refine ⟨x - η, x, by linarith, fun y hy => ?_⟩
        have e : |y - x| = x - y := by rw [abs_of_neg (by linarith [hy.2])]; ring
        exact ⟨by rw [e]; linarith [hy.1], by
          show |x| < |y|
          rw [abs_of_neg (by linarith [hy.2] : y < 0), abs_of_neg hn]; linarith [hy.2], hs y (by
          rw [e, abs_of_neg hn]; linarith [hy.1])⟩
    · rw [abs_of_pos hp] at h3
      rcases hA with rfl | rfl
      · refine ⟨x - η, x, by linarith, fun y hy => ?_⟩
        have e : |y - x| = x - y := by rw [abs_of_neg (by linarith [hy.2])]; ring
        exact ⟨by rw [e]; linarith [hy.1], by
          show |y| < |x|
          rw [abs_of_pos (by linarith [hy.1] : 0 < y), abs_of_pos hp]; linarith [hy.2], hs y (by
          rw [e, abs_of_pos hp]; linarith [hy.1])⟩
      · refine ⟨x, x + η, by linarith, fun y hy => ?_⟩
        have e : |y - x| = y - x := abs_of_pos (by linarith [hy.1])
        exact ⟨by rw [e]; linarith [hy.2], by
          show |x| < |y|
          rw [abs_of_pos (by linarith [hy.1] : 0 < y), abs_of_pos hp]; linarith [hy.1], hs y (by
          rw [e, abs_of_pos hp]; linarith [hy.2])⟩
  have hd : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have h2 : (Ioo u v \ (F : Set ℝ)).Nonempty := ((Ioo_infinite huv).sdiff F.finite_toSet).nonempty
  obtain ⟨y, ⟨hy, hyF⟩, q, rfl⟩ := hd.inter_open_nonempty _ (isOpen_Ioo.sdiff F.finite_toSet.isClosed) h2
  exact ⟨q, (h1 _ hy).1, (h1 _ hy).2.1, (h1 _ hy).2.2, hyF⟩

theorem ahead_cases (w : Word) (s : Side) (x : ℝ) : ahead w s x = {y | |y| < |x|} ∨ ahead w s x = {y | |x| < |y|} := by
  unfold ahead; split_ifs; exacts [.inl rfl, .inr rfl]

theorem behind_cases (w : Word) (s : Side) (x : ℝ) : behind w s x = {y | |y| < |x|} ∨ behind w s x = {y | |x| < |y|} := by
  unfold behind; split_ifs; exacts [.inr rfl, .inl rfl]

end IGBlueprint.Lib.N43_4Fin
