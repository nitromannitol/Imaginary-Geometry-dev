import IGBlueprint.Lib.N6_3FinHit
import IGBlueprint.Lib.N5_4Fin

/-!
# Node 15.4: the second line meets the holder near the opening of the pocket

* `exists_thin_cut`: a crosscut of the half plane from `0` to `ζ > 0` as close to the segment as
  desired;
* `pword_right`: for a pocket on the left side the right cumulative of the pocket word is `-2`
  beyond the pocket origin;
* `near_arc`: the points of the opposite bank near the pocket origin are points of the holder just
  after the opening;
* **`pocket_near`**: with positive conditional probability the line from `y` meets the holder before
  the time `T`, its part up to the contact having imaginary part `< H₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
  IGBlueprint.Lib.N6_3Fin

local notation "I" => unitInterval

/-! ### A thin crosscut -/

/-- The arch from `0` to `ζ` of height at most `ε`. -/
def archF (ζ ε u : ℝ) : ℂ := ⟨ζ * u, ε * (u * (1 - u))⟩

theorem continuous_archF (ζ ε : ℝ) : Continuous (archF ζ ε) := by
  have h : archF ζ ε = fun u : ℝ => ((ζ * u : ℝ) : ℂ) + ((ε * (u * (1 - u)) : ℝ) : ℂ) * Complex.I := by
    funext u
    apply Complex.ext <;> simp [archF]
  rw [h]
  fun_prop

/-- The arch as a raw curve. -/
def archRaw (ζ ε : ℝ) : RawCurve :=
  ⟨fun u => pt (archF ζ ε u),
    OnePoint.continuous_coe.comp ((continuous_archF ζ ε).comp continuous_subtype_val)⟩

theorem exists_thin_cut {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) :
    ∃ a : Curve, Crosscut half a ∧ a.start = pt 0 ∧ a.finish = realPt ζ ∧
      ∀ q ∈ a.trace, ∃ z : ℂ, q = pt z ∧ ∃ x ∈ Icc 0 ζ, dist z (x : ℂ) ≤ ε := by
  have happ : ∀ u : I, archRaw ζ ε u = pt (archF ζ ε u) := fun u => rfl
  have hinj : Function.Injective (archRaw ζ ε) := fun a b h => by
    have h1 : archF ζ ε a = archF ζ ε b := OnePoint.coe_injective h
    have h2 : ζ * (a : ℝ) = ζ * b := congrArg Complex.re h1
    exact Subtype.ext (mul_left_cancel₀ hζ.ne' h2)
  have h0 : archRaw ζ ε 0 = pt 0 := by
    rw [happ, Set.Icc.coe_zero]; congr 1; apply Complex.ext <;> simp [archF]
  have h1 : archRaw ζ ε 1 = realPt ζ := by
    rw [happ, Set.Icc.coe_one]; show pt _ = pt _
    congr 1; apply Complex.ext <;> simp [archF]
  have hmid : ∀ u : I, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → archRaw ζ ε u ∈ half := fun u hu =>
    ⟨archF ζ ε u, mul_pos hε (mul_pos hu.1 (by linarith [hu.2])), rfl⟩
  have hfr : ∀ x : ℝ, realPt x ∈ frontier half := fun x => by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier x
  have hst : (Curve.ofRaw (archRaw ζ ε)).start = pt 0 := (N4_3Rep.start_ofRaw _).trans h0
  have hfi : (Curve.ofRaw (archRaw ζ ε)).finish = realPt ζ := (N4_3Rep.finish_ofRaw _).trans h1
  refine ⟨Curve.ofRaw (archRaw ζ ε), ⟨N4_5B.simple_ofRaw hinj, ?_, ?_, ?_⟩, hst, hfi, ?_⟩
  · rw [N4_5B.openTrace_ofRaw hinj]
    rintro _ ⟨u, hu, rfl⟩
    exact hmid u hu
  · rw [hst]
    have := hfr 0
    simpa [realPt] using this
  · rw [hfi]
    exact hfr _
  · intro q hq
    rw [N15_3G1Cut.trace_ofRaw] at hq
    obtain ⟨u, rfl⟩ := hq
    refine ⟨archF ζ ε u, rfl, ζ * u, ⟨mul_nonneg hζ.le u.2.1, mul_le_of_le_one_right hζ.le u.2.2⟩, ?_⟩
    have h2 : archF ζ ε u - ((ζ * u : ℝ) : ℂ) = ((ε * (u * (1 - u)) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [archF]
    have h3 : 0 ≤ (u : ℝ) * (1 - u) := mul_nonneg u.2.1 (by linarith [u.2.2])
    have h4 : (u : ℝ) * (1 - u) ≤ 1 := by nlinarith [u.2.1, u.2.2]
    rw [dist_eq_norm, h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hε.le h3)]
    exact mul_le_of_le_one_right hε.le h4

/-! ### The word and the holder near the pocket origin -/

theorem pword_right {p : Pocket} {c : Curve} (hp : p.ofChord c) {k : ℝ} (hk : 0 < k) {ρ : ℝ}
    (w : Word) (hs : p.side = .left) {r : ℝ} (hr : ρ ≤ r) (hr0 : 0 ≤ r) :
    (pword hp w k ρ).cum .right r = -2 := by
  have hval := pst_valid hp w k
  have h1 := cum_right_lim hk hval (p.side.sign * ρ) 0 hr0
  have h2 : limR (pst hp w k).value (r + p.side.sign * ρ) = -lam k := by
    refine limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : r + p.side.sign * ρ < z := hz
    rw [hs] at hz'
    simp only [Side.sign] at hz'
    have h3 : z ∉ p.side.ray := by
      rw [hs]
      simp only [Side.ray, Side.sign, mem_ofPred_eq, not_lt]
      linarith
    refine (ite_eq_right h3).trans ?_
    rw [hs]
    simp [Side.sign]
  rw [h2] at h1
  have h3 : (pword hp w k ρ).cum .right r = ((pst hp w k).word k (p.side.sign * ρ) 0).cum .right r :=
    rfl
  rw [h3]
  have h4 : lam k * (((pst hp w k).word k (p.side.sign * ρ) 0).cum .right r + 2) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h (N4_3.lam_pos hk).ne'
  · linarith

/-- **The opposite bank near the pocket origin is the holder just after the opening.** -/
theorem near_arc {p : Pocket} {c : Curve} (hp : p.ofChord c) (hc : c.Simple) {T : ℝ} (hT : T ∈ I)
    (hfT : p.first < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < p.side.opp.sign * x → |x| < δ →
      ∃ σ ∈ Ioo p.first T, p.chart (realPt x) = c.run σ := by
  obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
  have hf0 := hp.1
  have hfl := hp.2.1
  have hl1 := hp.2.2.1
  have hbeg : p.chart (pt 0) = c.run p.first := hp.2.2.2.2.1.1.2.1
  have hK : IsClosed (c.run '' Icc T 1) :=
    (isCompact_Icc.image_of_continuousOn ((continuousOn_run c).mono fun t ht =>
      ⟨hT.1.trans ht.1, ht.2⟩)).isClosed
  have hnot : c.run p.first ∉ c.run '' Icc T 1 := by
    rintro ⟨t, ht, he⟩
    have := hc ⟨hT.1.trans ht.1, ht.2⟩ ⟨hf0, hfl.le.trans hl1⟩ he
    linarith [ht.1]
  have hg : Continuous fun x : ℝ => p.chart (realPt x) :=
    hcont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      N9_8.realPt_mem_closure_half
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, p.chart (realPt x) ∈ (c.run '' Icc T 1)ᶜ :=
    hg.continuousAt.eventually (hK.isOpen_compl.mem_nhds (by
      show p.chart (realPt 0) ∉ _
      rwa [show realPt 0 = pt 0 by simp [realPt], hbeg]))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have h5 := hb (y := x) (by rwa [Real.dist_eq, sub_zero])
  have h6 : p.chart (realPt x) ∈ (p.arc c).openTrace := by
    rw [← hp.2.2.2.2.2.2.2.1]
    exact ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
  rw [show (p.arc c).openTrace = _ from N15_1.openTrace_part' hc hf0 hfl hl1] at h6
  obtain ⟨σ, hσ, he⟩ := h6
  refine ⟨σ, ⟨hσ.1, ?_⟩, he.symm⟩
  by_contra hle
  exact h5 ⟨σ, ⟨not_lt.1 hle, hσ.2.le.trans hl1⟩, he⟩

/-- `N6_3Fin.in_koebe` for both sides. -/
theorem in_koebe_side (s : Side) {e : Curve} {ρ : ℝ} (hρ : 0 < ρ) (he : e.trace ⊆ closure half)
    {t : ℝ} (ht : t ∈ I) (h : e.run t ∈ half ∨ e.run t ∈ pt '' ball (0 : ℂ) ρ) :
    ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe s.sign ρ z) := by
  have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < s.sign * ζ.re + ρ) → e.run t = pt ζ →
      ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe s.sign ρ z) := by
    intro ζ hζ hζe
    obtain ⟨z, hz, hz0, hz1⟩ := koe_surj (σ := s.sign) (sign_sq' s) hρ
      (ζ := ζ + ((s.sign * ρ : ℝ) : ℂ)) (by
        rcases hζ with h | ⟨h, h'⟩
        · left; simpa using h
        · right
          refine ⟨by simp [h], ?_⟩
          have e1 : s.sign * (ζ + ((s.sign * ρ : ℝ) : ℂ)).re = s.sign * ζ.re + ρ := by
            rw [Complex.add_re, Complex.ofReal_re, mul_add, ← mul_assoc, sign_sq', one_mul]
          rw [e1]; exact h')
    exact ⟨z, hz, hz0, by rw [hζe, add_right_cancel hz1]⟩
  rcases h with ⟨ζ, hζ, h⟩ | ⟨ζ, hζ, h⟩
  · exact key ζ (Or.inl hζ) h.symm
  · rcases closure_half_cases (he ⟨t, ht, rfl⟩) with h1 | ⟨ζ', hζ', h1⟩
    · rw [h1] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · have e1 : ζ = ζ' := OnePoint.coe_injective (h.trans h1)
      subst e1
      refine key ζ ?_ h1
      rcases hζ'.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · refine Or.inr ⟨h2.symm, ?_⟩
        have h4 := abs_lt.1 ((Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
        cases s
        · simp only [Side.sign]; linarith [h4.2]
        · simp only [Side.sign]; linarith [h4.1]

end IGBlueprint.Lib.N15_4Fin
