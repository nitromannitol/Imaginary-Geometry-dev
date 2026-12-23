import IGBlueprint.Lib.N78_SexOpnSel
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N77_2FinUnq
import IGBlueprint.Lib.N24_5K

/-!
# 78.1, `OpenPointStep`: no third visit

`ray_of_lined`: the capacity path of a curve with a cut line. `no_later_contact`: let `v` be the last repeat before `s` and `u < v` its last earlier
partner. Just after `u` there is no contact with a later time. `visits_two`: so, in the reversed path, `u` is the first repeat after a rational time, and
if neither path comes back after a point which it can read, the point is visited exactly at the times `u` and `v`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_SexOpn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- **The capacity path.** -/
theorem ray_of_lined {A : Curve} (h : Lined A) : ∃ (g : ℝ → ℂ) (c : ℝ ≃o ℝ) (κ : ℝ → ℝ), Cuts g ∧
    (coordinateRay A).generated ∧ Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ) ∧ (coordinateRay A).path = A ∧
    (∀ s, singleTip A s → (coordinateRay A).banksAt s) ∧
    Kap (coordinateRay A) κ ∧ (∀ s, (coordinateRay A).capTime A s = κ s) ∧
    ∀ t, (coordinateRay A).η t = Complex.exp (g (c t)) := by
  obtain ⟨a, hc, hA⟩ := h
  obtain ⟨e, c, hB, -, h2, h3⟩ := stub_of_lift hc hA
  obtain ⟨g, t, p, hb⟩ := hB.chosen h3
  have he : (coordinateRay A).η = e.η :=
    IGBlueprint.Lib.N24_5.eta_eq_of_path (e := coordinateRay A) g hB.gen t hB.top (p.trans h3.symm)
  obtain ⟨κ, hκ⟩ := exists_kap g t
  exact ⟨a.pos, c, κ, hc, g, t, p, hb, hκ, fun u => by have := hκ.capTime_eq u; rwa [p] at this, fun u => by rw [he, h2]⟩

variable {f : ℝ → ℂ} {g : ℝ → ℂ} {c : ℝ ≃o ℝ} {s u v : ℝ}

/-- Two times of the line near to given ones, with the same point, have the same number of turns between them. -/
theorem same_turn {z w z' w' : ℂ} {n m : ℤ} (h1 : z = deck n w) (h2 : z' = deck m w') (hz : dist z' z < 1) (hw : dist w' w < 1) : m = n := by
  have e : (((m - n : ℤ) : ℝ) * fullTurn : ℝ) = ((z' - z) - (w' - w)).im := by
    rw [h1, h2]; simp [deck]; ring
  have h3 : |((m - n : ℤ) : ℝ) * fullTurn| < 2 := by
    rw [e]
    refine (Complex.abs_im_le_norm _).trans_lt ((norm_sub_le _ _).trans_lt ?_)
    rw [dist_eq_norm] at hz hw
    linarith
  by_contra hne
  have h4 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  have h5 : (2 : ℝ) < fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < fullTurn)] at h3
  nlinarith

/-- **Just after `u` there is no contact with a later time.** -/
theorem no_later_contact (hg : Cuts g) (hf : ∀ t, f t = Complex.exp (g (c t))) (ht : Tendsto f atTop (Bornology.cobounded ℂ))
    (hv : IsGreatest (win (Iio s) f) v) (hu : IsGreatest {r | r < v ∧ f r = f v} u) (hs : ∀ w ≥ s, f w ≠ f v) :
    ∃ u' > u, ∀ y ∈ Ioo u u', ∀ y' > y, f y' ≠ f y := by
  have hgc : Continuous fun t => g (c t) := hg.line.cont.comp c.continuous
  have hfc : Continuous f := by
    rw [show f = fun t => Complex.exp (g (c t)) from funext hf]; exact Complex.continuous_exp.comp hgc
  have hinj : ∀ {a b : ℝ}, g (c a) = g (c b) → a = b := fun h => c.injective (hg.line.inj h)
  have huv : u < v := hu.1.1
  have hvs : v < s := hv.1.1
  obtain ⟨n, hn⟩ := N29_5Fin.exp_eq_deck (by rw [← hf, ← hf]; exact hu.1.2.symm : Complex.exp (g (c v)) = Complex.exp (g (c u)))
  -- small neighbourhoods
  have hU : ∀ᶠ y in 𝓝 u, dist (g (c y)) (g (c u)) < 1 := hgc.continuousAt.eventually (ball_mem_nhds _ one_pos)
  have hV : ∀ᶠ y in 𝓝 v, dist (g (c y)) (g (c v)) < 1 := hgc.continuousAt.eventually (ball_mem_nhds _ one_pos)
  obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff.1 hU
  obtain ⟨δ', hδ', hV⟩ := Metric.eventually_nhds_iff.1 (hV.and (Iio_mem_nhds hvs))
  -- far contacts are away from the point
  have hinf : ∀ᶠ t in atTop, ‖f v‖ + 1 < ‖f t‖ := (tendsto_norm_atTop_iff_cobounded.2 ht).eventually_gt_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 hinf
  set K : Set ℝ := Icc u M \ (ball u δ ∪ ball v δ') with hK
  have hKc : IsCompact K := isCompact_Icc.diff (isOpen_ball.union isOpen_ball)
  have hKo : ∀ y ∈ K, f y ≠ f v := by
    rintro y ⟨⟨hy1, -⟩, hy2⟩ he
    have hyu : y ≠ u := fun h => hy2 (Or.inl (h ▸ mem_ball_self hδ))
    have hyv : y ≠ v := fun h => hy2 (Or.inr (h ▸ mem_ball_self hδ'))
    rcases lt_or_gt_of_ne hyv with h | h
    · exact absurd (hu.2 ⟨h, he⟩) (not_le.2 (lt_of_le_of_ne hy1 hyu.symm))
    · rcases lt_or_ge y s with h' | h'
      · exact absurd (hv.2 ⟨h', v, h, he.symm⟩) (not_le.2 h)
      · exact hs y h' he
  have hdist : ∃ ε > 0, ∀ y ∈ K, ε ≤ dist (f y) (f v) := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd hy (h ▸ notMem_empty y)⟩
    · obtain ⟨y, hy, hm⟩ := hKc.exists_isMinOn h (hfc.dist continuous_const).continuousOn
      exact ⟨_, dist_pos.2 (hKo y hy), fun y' hy' => hm hy'⟩
  obtain ⟨ε, hε, hKd⟩ := hdist
  have hnear : ∀ᶠ y in 𝓝 u, dist (f y) (f v) < min ε 1 := by
    have : Tendsto (fun y => dist (f y) (f v)) (𝓝 u) (𝓝 0) := by
      have := (hfc.dist (continuous_const (y := f v))).tendsto u
      rwa [hu.1.2, dist_self] at this
    exact this.eventually (Iio_mem_nhds (lt_min hε one_pos))
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨min (u + min δ δ₁) v, lt_min (lt_add_of_pos_right _ (lt_min hδ hδ₁)) huv, fun y hy y' hyy he => ?_⟩
  have hy1 : y < u + min δ δ₁ := hy.2.trans_le (min_le_left _ _)
  have hyv : y < v := hy.2.trans_le (min_le_right _ _)
  have hyd : dist y u < min δ δ₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]; linarith
  have hy2 := h1 (hyd.trans_le (min_le_right _ _))
  have hyU := hU (hyd.trans_le (min_le_left _ _))
  rw [← he] at hy2
  have hyM : y' ≤ M := by
    by_contra! hlt
    have h3 := hM y' hlt.le
    have h4 : ‖f y'‖ ≤ ‖f v‖ + dist (f y') (f v) := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le (f y') (f v)]
    linarith [hy2.trans_le (min_le_right _ _)]
  have hmem : y' ∈ ball u δ ∪ ball v δ' := by
    by_contra hno
    exact absurd (hKd y' ⟨⟨(hy.1.trans hyy).le, hyM⟩, hno⟩) (not_le.2 (hy2.trans_le (min_le_left _ _)))
  obtain ⟨m, hm⟩ := N29_5Fin.exp_eq_deck (by rw [← hf, ← hf]; exact he : Complex.exp (g (c y')) = Complex.exp (g (c y)))
  rcases hmem with h | h
  · have : m = 0 := same_turn (z := g (c u)) (w := g (c u)) (by simp [deck]) hm (hU h) hyU
    subst this
    exact hyy.ne' (hinj (by simpa [deck] using hm))
  · obtain ⟨h5, h6⟩ := hV h
    have : m = n := same_turn hn hm h5 hyU
    subst this
    have hvy : v < y' := by
      rcases lt_trichotomy m 0 with h0 | h0 | h0
      · -- the line is below its translate by `-m`
        have e1 : g (c u) = (deck (-m) ∘ g) (c v) := by
          show _ = deck (-m) (g (c v)); rw [hn, deck_cancel]
        have e2 : g (c y) = (deck (-m) ∘ g) (c y') := by
          show _ = deck (-m) (g (c y')); rw [hm, deck_cancel]
        exact c.lt_iff_lt.1 (contact_order hg.line (proper_deck hg.line _) (hg.le0 (by omega)) e1 e2 (c.lt_iff_lt.2 hy.1))
      · subst h0
        exact absurd (hinj (by simpa [deck] using hn)) huv.ne'
      · by_contra! hle
        rcases hle.lt_or_eq with h7 | h7
        · exact absurd (c.lt_iff_lt.1 (contact_order hg.line (proper_deck hg.line _) (hg.le0 h0.le) hm hn (c.lt_iff_lt.2 h7)))
            (not_lt.2 hy.1.le)
        · rw [h7] at he
          exact absurd (hu.2 ⟨hyv, he.symm⟩) (not_le.2 hy.1)
    exact absurd (hv.2 ⟨h6, y, hyy, he.symm⟩) (not_le.2 hvy)

/-- The last repeat. -/
theorem lastRep_eq {f : C(ℝ, ℂ)} (hv : IsGreatest (win (Iio s) f) v) : lastRep s f = f v := by
  have h : sSup (win (Iio s) f) = v := hv.csSup_eq
  unfold lastRep pick
  rw [h, ite_eq_left ⟨⟨v, hv.1⟩, hv.1.1⟩]

theorem firstRep_eq {f : C(ℝ, ℂ)} {q t : ℝ} (hv : IsLeast (win (Ioo q t) f) v) : firstRep q t f = f v := by
  have h : sInf (win (Ioo q t) f) = v := hv.csInf_eq
  unfold firstRep pick
  rw [h, ite_eq_left ⟨⟨v, hv.1⟩, hv.1.1.2⟩]

/-- **Exactly two visits.** Here `fr` is the reversed path and `φ` the change of the times. -/
theorem visits_two {f fr : C(ℝ, ℂ)} (hg : Cuts g) (hf : ∀ t, f t = Complex.exp (g (c t))) (ht : Tendsto f atTop (Bornology.cobounded ℂ))
    {φ : ℝ → ℝ} (hφ : StrictAnti φ) (hon : Function.Surjective φ) (hr : ∀ a b, fr (φ a) = fr (φ b) ↔ f a = f b) (hr0 : ∀ a, fr a ≠ 0)
    (hv : IsGreatest (win (Iio s) f) v) (hu : IsGreatest {r | r < v ∧ f r = f v} u)
    (h1 : f ∉ Back (lastRep s) s) (h2 : ∀ q t : ℚ, fr ∉ Back (firstRep q t) t) {w : ℝ} (hw : f w = f v) : w = u ∨ w = v := by
  have hs : ∀ w ≥ s, f w ≠ f v := fun w hw he =>
    h1 ⟨by rw [lastRep_eq hv, hf]; exact Complex.exp_ne_zero _, w, hw, by rw [lastRep_eq hv, he]⟩
  by_contra! hno
  rcases lt_or_gt_of_ne hno.1 with h | h
  · obtain ⟨u', hu', hiso⟩ := no_later_contact hg hf ht hv hu hs
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (hφ h)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hφ hu')
    have hle : IsLeast (win (Ioo (q : ℝ) t) fr) (φ u) := by
      refine ⟨⟨⟨hq2, ht1⟩, φ v, hφ hu.1.1, (hr v u).2 hu.1.2.symm⟩, ?_⟩
      rintro x ⟨hx, x₀, hx0, he⟩
      by_contra! hlt
      obtain ⟨y, rfl⟩ := hon x
      obtain ⟨y', rfl⟩ := hon x₀
      exact hiso y ⟨hφ.lt_iff_gt.1 hlt, hφ.lt_iff_gt.1 (hq1.trans hx.1)⟩ y' (hφ.lt_iff_gt.1 hx0) ((hr _ _).1 he)
    refine h2 q t ⟨by rw [firstRep_eq hle]; exact hr0 _, φ w, ht2.le, ?_⟩
    rw [firstRep_eq hle]
    exact (hr w u).2 (hw.trans hu.1.2.symm)
  · rcases lt_or_gt_of_ne hno.2 with h' | h'
    · exact absurd (hu.2 ⟨h', hw⟩) (not_le.2 h)
    · rcases lt_or_ge w s with h3 | h3
      · exact absurd (hv.2 ⟨h3, v, h', hw.symm⟩) (not_le.2 h')
      · exact hs w h3 hw

end IGBlueprint.Lib.N78_SexOpn
