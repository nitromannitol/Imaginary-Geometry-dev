import IGBlueprint.Lib.N27_3Persistence
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N5_2PairedComparison
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N6_4IntThrough

/-!
# Node 27.3 — 2-Cut Jordan-Pocket `GatePair` Construction, Regime-4 Exclusion & Dual-Nest Transfer (`N27_3PocketChart`)

Strict standard-only helper module (zero `sorry`s) providing the complete `Corridor` +
`GatePair` localization machinery for the first-contact rule (`firstAt → rule`):

1. `mkTwoGateSteps`, `mkTwoGatePair`, `mkTwoGatePair_valid`: explicit 3-jump `Steps`
   realizing ANY `x ≠ y`, `α, β : ℝ` as a valid `GatePair` (`g.valid k`) whose boundary
   values on the disjoint collars around `x` and `y` are `(±λ - αχ)` and `(±λ - βχ)`,
   with the compensating jump placed at the midpoint `(x + y) / 2` outside `C.contacts`.
2. `corridor_matched_of_twoGate_collars`: combines `N27_3BankOpening.corridor_matched_of_oddAcross`
   and `N42_1WordField.steps_mean_spec` to establish `C.matched k (g.steps.word k 0 0) m`
   for any harmonic mean `m` matching the two free collars around `x` and `y` up to `oddAcross`.
3. `word_one_right_regime4_heights` & `ae_no_open_bank_firstHit_regime4`: applies
   `N27_3PairRule.ae_no_interior_landing_of_out_of_range` (`IGBlueprint.n2_4`) to
   `w₄ := Word.one .right x₁ (Δ / lam k - 2)` (`0 < x₁`, `Δ ≤ -πχ`) to exclude any
   first landing in `(x₁, ∞)`.
4. `ae_corridor_dualNest_active_rule`: combines `N27_3Realization.corridor_comparison_steps`
   (`n4_1` conjunct 2), `N27_3GateComplete.ae_gatePair_active_part_rule` (ALL 4 active
   regimes `-πχ < Δ` via `h27_4 : N27_4Hyp k`), and `N4_6TurnGraph.exists_turn_graph`
   on two shifted flared `Nest`s `N₀` (at `g.x`) and `N₁` (at `g.y`) inside `C.obs`,
   transferring `a.rule b k u₁ u₂` directly to `(gffLaw V m)`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6 N4_6TurnGraph N42_1WordField

/-! ## Section 1: Explicit 3-jump `GatePair` for arbitrary `x ≠ y` and `α, β : ℝ` -/

/-- Explicit 3-jump `Steps` with free `+2λ` jumps at `x` (angle `α`) and `y` (angle `β`),
and a single compensating jump at the midpoint `(x + y) / 2`. -/
def mkTwoGateSteps (k x y α β : ℝ) : Steps :=
  let m := (x + y) / 2
  ⟨fun u =>
    if x < y then
      if u < x then -lam k - α * chi k
      else if u < m then lam k - α * chi k
      else if u < y then -lam k - β * chi k
      else lam k - β * chi k
    else
      if u < y then -lam k - β * chi k
      else if u < m then lam k - β * chi k
      else if u < x then -lam k - α * chi k
      else lam k - α * chi k,
   {x, m, y}⟩

/-- Explicit `GatePair` built from `mkTwoGateSteps k x y α β`. -/
def mkTwoGatePair (k x y α β : ℝ) : GatePair :=
  ⟨mkTwoGateSteps k x y α β, x, y, α, β⟩

theorem mkTwoGateSteps_valid (k x y α β : ℝ) :
    (mkTwoGateSteps k x y α β).valid := by
  intro u hu
  simp only [mkTwoGateSteps, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨hux, hum, huy⟩ := hu
  let m := (x + y) / 2
  let δ := min (min |u - x| |u - m|) |u - y|
  have hδ : 0 < δ := lt_min (lt_min (abs_pos.2 (sub_ne_zero.2 hux))
    (abs_pos.2 (sub_ne_zero.2 hum))) (abs_pos.2 (sub_ne_zero.2 huy))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds u hδ) fun z hz => ?_
  rw [Metric.mem_ball, Real.dist_eq] at hz
  have hzx : z < x ↔ u < x := by
    have h1 : |z - u| < |u - x| := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rcases lt_or_gt_of_ne hux with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1
      rw [abs_lt] at h1
      simp [h, show z < x by linarith]
    · rw [abs_of_pos (sub_pos.2 h)] at h1
      rw [abs_lt] at h1
      simp [not_lt.2 h.le, show ¬ z < x by linarith]
  have hzm : z < m ↔ u < m := by
    have h1 : |z - u| < |u - m| := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rcases lt_or_gt_of_ne hum with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1; rw [abs_lt] at h1
      simp [h, show z < m by linarith]
    · rw [abs_of_pos (sub_pos.2 h)] at h1; rw [abs_lt] at h1
      simp [not_lt.2 h.le, show ¬ z < m by linarith]
  have hzy : z < y ↔ u < y := by
    have h1 : |z - u| < |u - y| := hz.trans_le (min_le_right _ _)
    rcases lt_or_gt_of_ne huy with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h1; rw [abs_lt] at h1
      simp [h, show z < y by linarith]
    · rw [abs_of_pos (sub_pos.2 h)] at h1; rw [abs_lt] at h1
      simp [not_lt.2 h.le, show ¬ z < y by linarith]
  dsimp only [mkTwoGateSteps]
  split_ifs <;> simp_all

/-- `mkTwoGatePair k x y α β` is ALWAYS a valid `GatePair` whenever `x ≠ y`! -/
theorem mkTwoGatePair_valid {k x y α β : ℝ} (hxy : x ≠ y) :
    (mkTwoGatePair k x y α β).valid k := by
  refine ⟨mkTwoGateSteps_valid k x y α β, hxy, ?_, ?_⟩
  · -- `freeAt k x α` with radius `|y - x| / 4`:
    let r := |y - x| / 4
    have hr : 0 < r := div_pos (abs_pos.2 (sub_ne_zero.2 hxy.symm)) (by norm_num)
    refine ⟨r, hr, fun u hu hu0 => ?_⟩
    dsimp only [mkTwoGatePair, mkTwoGateSteps]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [if_pos hlt]
      have hr_eq : r = (y - x) / 4 := by dsimp only [r]; rw [abs_of_pos (sub_pos.2 hlt)]
      have hmid : x + u < (x + y) / 2 := by linarith [hu.2, hr_eq]
      by_cases hu_neg : u < 0
      · rw [if_pos (by linarith), if_pos hu_neg]
      · rw [if_neg (by linarith), if_pos hmid, if_neg hu_neg]
    · rw [if_neg (not_lt.2 hgt.le)]
      have hr_eq : r = (x - y) / 4 := by dsimp only [r]; rw [abs_of_neg (sub_neg.2 hgt)]; ring
      have hy_lt : ¬ (x + u < y) := by linarith [hu.1, hr_eq]
      have hm_lt : ¬ (x + u < (x + y) / 2) := by linarith [hu.1, hr_eq]
      rw [if_neg hy_lt, if_neg hm_lt]
      by_cases hu_neg : u < 0
      · rw [if_pos (by linarith), if_pos hu_neg]
      · rw [if_neg (by linarith), if_neg hu_neg]
  · -- `freeAt k y β` with radius `|y - x| / 4`:
    let r := |y - x| / 4
    have hr : 0 < r := div_pos (abs_pos.2 (sub_ne_zero.2 hxy.symm)) (by norm_num)
    refine ⟨r, hr, fun u hu hu0 => ?_⟩
    dsimp only [mkTwoGatePair, mkTwoGateSteps]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [if_pos hlt]
      have hr_eq : r = (y - x) / 4 := by dsimp only [r]; rw [abs_of_pos (sub_pos.2 hlt)]
      have hx_lt : ¬ (y + u < x) := by linarith [hu.1, hr_eq]
      have hm_lt : ¬ (y + u < (x + y) / 2) := by linarith [hu.1, hr_eq]
      rw [if_neg hx_lt, if_neg hm_lt]
      by_cases hu_neg : u < 0
      · rw [if_pos (by linarith), if_pos hu_neg]
      · rw [if_neg (by linarith), if_neg hu_neg]
    · rw [if_neg (not_lt.2 hgt.le)]
      have hr_eq : r = (x - y) / 4 := by dsimp only [r]; rw [abs_of_neg (sub_neg.2 hgt)]; ring
      have hmid : y + u < (x + y) / 2 := by linarith [hu.2, hr_eq]
      by_cases hu_neg : u < 0
      · rw [if_pos (by linarith), if_pos hu_neg]
      · rw [if_neg (by linarith), if_pos hmid, if_neg hu_neg]

/-- The harmonic mean of `(g.steps.word k 0 0)` tends to `g.steps.value t` at every
`t ∉ g.steps.changes`! -/
theorem tendsto_steps_word_mean {g : GatePair} {k : ℝ} (hk : 0 < k) (hg : g.steps.valid)
    {t : ℝ} (ht : t ∉ g.steps.changes) :
    Tendsto ((g.steps.word k 0 0).mean k) (𝓝[H] (t : ℂ)) (𝓝 (g.steps.value t)) := by
  have hspec := steps_mean_spec hg
  have hlim : Tendsto g.steps.mean (𝓝[H] (t : ℂ)) (𝓝 (g.steps.value t)) :=
    hspec.2.2 t (by simpa using ht)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hm := word_mean hg hk 0 0 hz
  simpa using hm.symm

/-! ## Section 2: Regime 4 (`Δ ≤ -πχ`) exclusion via `IGBlueprint.n2_4` -/

/-- Exact ordering and boundary heights of the 1-mark Regime-4 word
`w₄ := Word.one .right x₁ (Δ / lam k - 2)` (`0 < x₁`). -/
theorem word_one_right_regime4_props {k x₁ Δ : ℝ} (hk : flowing k) (hx₁ : 0 < x₁) :
    let w := Word.one .right x₁ (Δ / lam k - 2)
    w.ordered ∧
    (∀ u < 0, w.heights k u = -lam k) ∧
    (∀ u ∈ Ioo 0 x₁, w.heights k u = lam k) ∧
    (∀ u > x₁, w.heights k u = -lam k + Δ) := by
  have hlam : lam k ≠ 0 := (lam_pos hk.1).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Word.ordered Word.one Word.xL Word.xR
    refine ⟨by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i,
      by intro i; simp [hx₁.le], by intro i j hij; exact absurd hij (not_lt.2 (Subsingleton.elim i j).le)⟩
  · intro u hu
    unfold Word.heights Word.cum Word.atSide Side.select Word.one
    rw [if_pos hu]
    simp
  · intro u hu
    unfold Word.heights Word.cum Word.atSide Side.select Word.one
    rw [if_neg (not_lt.2 hu.1.le)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Fin.sum_univ_one,
      List.get_eq_getElem, List.getElem_cons_zero]
    rw [abs_of_pos hx₁, abs_of_pos hu.1, if_neg (not_le.2 hu.2)]
    ring
  · intro u hu
    unfold Word.heights Word.cum Word.atSide Side.select Word.one
    have hu0 : 0 < u := hx₁.trans hu
    rw [if_neg (not_lt.2 hu0.le)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Fin.sum_univ_one,
      List.get_eq_getElem, List.getElem_cons_zero]
    rw [abs_of_pos hx₁, abs_of_pos hu0, if_pos hu.le]
    field_simp [hlam]
    ring

/-- **Regime 4 (`Δ ≤ -πχ`) open-bank landing exclusion (`IGBlueprint.n2_4`)**:
For `0 < x₁` and `Δ ≤ -π * chi k`, under `stageLaw k (.one .right x₁ (Δ / lam k - 2))`,
almost surely the stage NEVER makes a first landing strictly inside `(x₁, ∞)`! -/
theorem ae_no_open_bank_firstHit_regime4 {k x₁ Δ : ℝ} (hk : flowing k) (hx₁ : 0 < x₁)
    (hΔ : Δ ≤ -π * chi k) :
    ∀ᵐ a ∂stageLaw k (.one .right x₁ (Δ / lam k - 2)),
      ¬ (∃ t, a.toDrive.contact .right 0 t) ∨ landing .right 0 a = x₁ :=
  ae_no_interior_landing_of_out_of_range hk hx₁ (fun h => not_lt.2 hΔ h.1)

/-! ## Section 3: Dual-nest `Corridor` transfer of `ae_gatePair_active_part_rule` -/

/-- `translate x₀ : Sph → Sph` commutes with `Curve.through` on any closed `E : Set Sph`. -/
theorem through_map_translate (x₀ : ℝ) (c : Curve) {E : Set Sph} (hE : IsClosed E) :
    (c.through E).map (translate x₀) = (c.map (translate x₀)).through (translate x₀ '' E) := by
  have hcont : Continuous (translate x₀) := by
    let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (x₀ : ℂ)
    have heq : translate x₀ = e.onePointCongr := by
      funext w; cases w <;> rfl
    rw [heq]; exact e.onePointCongr.continuous
  have hinj : Function.Injective (translate x₀) := by
    let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (x₀ : ℂ)
    have heq : translate x₀ = e.onePointCongr := by
      funext w; cases w <;> rfl
    rw [heq]; exact e.onePointCongr.injective
  exact (N6_4.through_map_injOn isCompact_univ (subset_univ _) hcont.continuousOn
    hinj.injOn hE (subset_univ _)).symm

/-- Linear positive rescaling preserves `boundaryPassage` lifted secants identically:
if `a` and `aq` satisfy `aq.pos u = a.pos (c_sc * u)` for all `u ∈ unitInterval` with
`0 < c_sc ≤ 1`, and both are continuous, injective on `Ico 0 1`, starting on `ℝ` and staying
in `Hbar`, then `aq.arg u v = a.arg (c_sc * u) (c_sc * v)` for all `u < v` in `Ico 0 1`! -/
theorem boundaryPassage_arg_rescale {k θ c_sc : ℝ} {c cq : Curve}
    (hc_pos : 0 < c_sc) (hc_le : c_sc ≤ 1)
    (hpos : ∀ u ∈ Ico (0 : ℝ) 1, (boundaryPassage k θ cq).pos u = (boundaryPassage k θ c).pos (c_sc * u))
    (hcont_a : ContinuousOn (boundaryPassage k θ c).pos (Ico 0 1))
    (hinj_a : InjOn (boundaryPassage k θ c).pos (Ico 0 1))
    (h0_a : ((boundaryPassage k θ c).pos 0).im = 0)
    (hHbar_a : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ ((boundaryPassage k θ c).pos u).im) :
    ∀ u v, u ∈ Ico (0 : ℝ) 1 → v ∈ Ico (0 : ℝ) 1 → u < v →
      (boundaryPassage k θ cq).arg u v = (boundaryPassage k θ c).arg (c_sc * u) (c_sc * v) := by
  set a := boundaryPassage k θ c
  set aq := boundaryPassage k θ cq
  have hmaps : MapsTo (fun u : ℝ => c_sc * u) (Ico 0 1) (Ico 0 1) := fun u hu =>
    ⟨mul_nonneg hc_pos.le hu.1, (mul_le_mul_of_nonneg_left hu.2.le hc_pos.le).trans_lt' (by nlinarith [hc_le, hu.2])⟩
  have hcont_aq : ContinuousOn aq.pos (Ico 0 1) :=
    (hcont_a.comp (continuousOn_const.mul continuousOn_id) hmaps).congr fun u hu => hpos u hu
  have hinj_aq : InjOn aq.pos (Ico 0 1) := fun u hu v hv heq =>
    mul_left_cancel₀ hc_pos.ne' (hinj_a (hmaps hu) (hmaps hv) ((hpos u hu).symm.trans (heq.trans (hpos v hv))))
  have h0_aq : (aq.pos 0).im = 0 := by rw [hpos 0 ⟨le_rfl, zero_lt_one⟩, mul_zero]; exact h0_a
  have hHbar_aq : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (aq.pos u).im := fun u hu => by
    rw [hpos u hu]; exact hHbar_a _ (hmaps hu)
  have hspec_a := boundaryPassage_arg_spec hcont_a hinj_a h0_a hHbar_a
  have hspec_aq := boundaryPassage_arg_spec hcont_aq hinj_aq h0_aq hHbar_aq
  -- Both `aq.arg` and `(u, v) ↦ a.arg (c_sc * u) (c_sc * v)` are `liftedSecants (Ico 0 1) aq.pos`
  -- agreeing at `u = 0`, so by connectedness of `secantDomain (Ico 0 1)` they are IDENTICAL!
  let L₁ : ℝ → ℝ → ℝ := aq.arg
  let L₂ : ℝ → ℝ → ℝ := fun u v => a.arg (c_sc * u) (c_sc * v)
  have hL₂_sec : liftedSecants (Ico 0 1) aq.pos L₂ := by
    refine ⟨?_, fun p hp => ?_⟩
    · have hm : MapsTo (fun p : ℝ × ℝ => (c_sc * p.1, c_sc * p.2))
          (secantDomain (Ico 0 1)) (secantDomain (Ico 0 1)) := fun p hp =>
        ⟨hmaps hp.1, hmaps hp.2.1, mul_lt_mul_of_pos_left hp.2.2 hc_pos⟩
      exact hspec_a.1.1.comp ((continuousOn_const.mul continuousOn_fst).prodMk
        (continuousOn_const.mul continuousOn_snd)) hm
    · rw [hpos p.2 hp.2.1, hpos p.1 hp.1]
      exact hspec_a.1.2 (c_sc * p.1, c_sc * p.2) ⟨hmaps hp.1, hmaps hp.2.1, mul_lt_mul_of_pos_left hp.2.2 hc_pos⟩
  have hconn : IsPreconnected (secantDomain (Ico (0 : ℝ) 1)) := by
    refine (Convex.isPreconnected ?_)
    intro p hp q hq a₁ b₁ ha₁ hb₁ hab
    refine ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
      ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩, ?_⟩
    change a₁ * p.1 + b₁ * q.1 < a₁ * p.2 + b₁ * q.2
    rcases eq_or_lt_of_le ha₁ with rfl | ha₁p
    · simp only [zero_add] at hab; rw [hab]; simpa using hq.2.2
    · rcases eq_or_lt_of_le hb₁ with rfl | hb₁p
      · simp only [add_zero] at hab; rw [hab]; simpa using hp.2.2
      · nlinarith [hp.2.2, hq.2.2]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hint : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), ∃ m : ℤ, L₁ p.1 p.2 - L₂ p.1 p.2 = (m : ℝ) * (2 * π) := by
    intro p hp
    obtain ⟨hne, h1⟩ := hspec_aq.1.2 p hp
    obtain ⟨_, h2⟩ := hL₂_sec.2 p hp
    have hexp : Complex.exp (((L₁ p.1 p.2 - L₂ p.1 p.2 : ℝ) : ℂ) * Complex.I) = 1 := by
      have hc1 : Complex.exp ((L₁ p.1 p.2 : ℂ) * Complex.I) = (aq.pos p.2 - aq.pos p.1) / ‖aq.pos p.2 - aq.pos p.1‖ :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hne).ne') (by rw [mul_comm]; simpa [IGBlueprint.cis] using h1.symm)
      have hc2 : Complex.exp ((L₂ p.1 p.2 : ℂ) * Complex.I) = (aq.pos p.2 - aq.pos p.1) / ‖aq.pos p.2 - aq.pos p.1‖ :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hne).ne') (by rw [mul_comm]; simpa [IGBlueprint.cis] using h2.symm)
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc1, hc2,
        div_self (div_ne_zero hne (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hne).ne'))]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      intCast_re, mul_re, re_ofNat, im_ofNat, sub_zero, intCast_im, zero_mul] at him
    linarith
  let p₀ : ℝ × ℝ := (0, 1 / 2)
  have hp₀ : p₀ ∈ secantDomain (Ico (0 : ℝ) 1) :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hdiff0 : L₁ p₀.1 p₀.2 - L₂ p₀.1 p₀.2 = 0 := by
    have h1 := hspec_aq.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := hspec_a.2 (c_sc * (1 / 2)) ⟨by positivity, by nlinarith⟩
    dsimp only [L₁, L₂, p₀]
    rw [mul_zero, h1, h2, hpos (1 / 2) ⟨by norm_num, by norm_num⟩, hpos 0 ⟨le_rfl, zero_lt_one⟩,
      mul_zero, sub_self]
  intro u v hu hv huv
  let g : ℝ × ℝ → ℝ := fun p => (L₁ p.1 p.2 - L₂ p.1 p.2) / (2 * π)
  have hgc : ContinuousOn g (secantDomain (Ico 0 1)) :=
    (hspec_aq.1.1.sub hL₂_sec.1).div_const _
  have hgi : ∀ p ∈ secantDomain (Ico 0 1), ∃ j : ℤ, g p = (j : ℝ) := fun p hp => by
    obtain ⟨m, hm⟩ := hint p hp
    exact ⟨m, by dsimp only [g]; rw [hm, mul_div_cancel_right₀ _ h2pi]⟩
  have hg0 : g p₀ = 0 := by dsimp only [g]; rw [hdiff0, zero_div]
  have hgp : g (u, v) = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := hgi (u, v) ⟨hu, hv, huv⟩
    have hj0 : j ≠ 0 := fun h => hne (by rw [hj, h, Int.cast_zero])
    have himg := hconn.image g hgc
    have hhalf : (if 0 < j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ g '' secantDomain (Ico 0 1) := by
      refine himg.Icc_subset ?_ ?_ ?_
      · split_ifs; exact ⟨p₀, hp₀, hg0⟩; exact ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩
      · split_ifs; exact ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩; exact ⟨p₀, hp₀, hg0⟩
      · split_ifs with hjpos
        · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
          exact ⟨by norm_num, by rw [hj]; linarith⟩
        · have : (j : ℝ) ≤ -1 := by have : j ≤ -1 := by omega; exact_mod_cast this
          exact ⟨by rw [hj]; linarith, by norm_num⟩
    obtain ⟨w, hw, hgw⟩ := hhalf
    obtain ⟨r, hr⟩ := hgi w hw
    rw [hr] at hgw
    split_ifs at hgw
    · have : (2 * r : ℤ) = 1 := by exact_mod_cast (show ((2 * r : ℤ) : ℝ) = 1 by push_cast; linarith)
      omega
    · have : (2 * r : ℤ) = -1 := by exact_mod_cast (show ((2 * r : ℤ) : ℝ) = -1 by push_cast; linarith)
      omega
  dsimp only [g, L₁, L₂] at hgp
  exact sub_eq_zero.1 ((div_eq_zero_iff.1 hgp).resolve_right h2pi)

/-- Shifted field read on `N.middle.inside` corresponding to a flow line of `g.steps`
started at `(x₀, θ₀)`: `pullAdd N.middle.inside (fun z => z + x₀) (fun _ => θ₀ * chi k) H_obs`
agrees with `restrictField N.middle.inside (pullAdd hWin (fun z => z + x₀) (fun _ => θ₀ * chi k) h)`
whenever `H_obs = restrictField C.obs h` and `(· + x₀) '' points N.middle.inside ⊆ points C.obs`! -/
theorem shifted_localField_eq_restrict {C_obs : Window} (hC_obs : C_obs ≤ hWin)
    {N : Nest} (hN : N.valid) {k x₀ θ₀ : ℝ}
    (hmaps : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) (points C_obs))
    (h : HField) :
    pullAdd N.middle.inside (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) (restrictField C_obs h) =
      restrictField N.middle.inside (pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h) := by
  have hmid_le : N.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
  have hdiff_mid : DifferentiableOn ℂ (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) :=
    differentiableOn_id.add_const _
  have hinj_mid : InjOn (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) :=
    (add_left_injective (x₀ : ℂ)).injOn
  have hmaps_H : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) (points hWin) :=
    fun z hz => hC_obs (hmaps hz)
  have hdiff_H : DifferentiableOn ℂ (fun z : ℂ => z + (x₀ : ℂ)) (points hWin) :=
    differentiableOn_id.add_const _
  have hinj_H : InjOn (fun z : ℂ => z + (x₀ : ℂ)) (points hWin) :=
    (add_left_injective (x₀ : ℂ)).injOn
  have hmaps_HH : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points hWin) (points hWin) := fun z hz => by
    change 0 < (z + (x₀ : ℂ)).im; simpa using hz
  -- Both sides equal `pullAdd N.middle.inside (fun z => z + x₀) (fun _ => θ₀ * chi k) h`:
  have hL : pullAdd N.middle.inside (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) (restrictField C_obs h) =
      pullAdd N.middle.inside (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h := by
    have h1 := coordField_restrict_ambient' hC_obs (-1) hdiff_mid hinj_mid hmaps
      (continuousOn_const (c := θ₀ * chi k)) h
    simpa [coordField, neg_one_mul, neg_neg] using h1
  have hR : restrictField N.middle.inside (pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h) =
      pullAdd N.middle.inside (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h := by
    rw [← N4_6.pullAdd_id hmid_le (fun _ => 0) (fun _ => rfl)]
    rw [N4_6FieldCompose.pullAdd_comp hdiff_H hinj_H hmaps_HH continuousOn_const
      differentiableOn_id (injOn_id _) hmid_le continuousOn_const]
    exact pullAdd_congrOn' (fun z _ => rfl) (fun z _ => by simp) h
  rw [hL, hR]

/-- **Dual-nest `Corridor` transfer of ALL active `GatePair` regimes (`-πχ < Δ`)**:
Given:
- a `Corridor C` fitting `(V, m)` (`C.fits V`, `Harmonic (points V) m`),
- a valid `GatePair g` (`g.valid k`) with `0 < e.sign * (g.y - g.x)`, `-πχ < e.sign * g.height k`,
  and `C.matched k (g.steps.word k 0 0) m`,
- two valid `Nest`s `N₀, N₁` whose shifted middle caps lie in `C.obs` and whose shifted outer
  flat bases avoid all other jumps of `g.steps` (so `(g.steps.word k g.x g.α)` and
  `(g.steps.word k g.y g.β)` match `idLaunch .bare` on `N₀` and `N₁`!),
- fixed bare-SLE opening graphs `G₀ : Fld N₀.middle.inside → Curve` (`atOpening N₀ k .bare G₀`)
  and `G₁ : Fld N₁.middle.inside → Curve` (`atOpening N₁ k .bare G₁`),
- rational truncations `τ₁, τ₂ ∈ Ioc 0 1`,

then for **`(gffLaw V m)`-a.e. `h_V`**, letting `H_obs := coordField C.obs C.f C.a (chi k) h_V`,
the two deterministic curves
`c₀ := (G₀ (pullAdd N₀.middle.inside (· + g.x) (fun _ => g.α * chi k) H_obs)).map (translate g.x)`
and
`c₁ := (G₁ (pullAdd N₁.middle.inside (· + g.y) (fun _ => g.β * chi k) H_obs)).map (translate g.y)`
satisfy: whenever `c₀` and `c₁` agree with `(g.steps.line k g.x g.α h_ref).part 0 τ₁` and
`(g.steps.line k g.y g.β h_ref).part 0 τ₂` (in fact, EVERY `firstAt` contact of
`boundaryPassage k g.α (c₀.part 0 σ₁)` and `boundaryPassage k g.β (c₁.part 0 σ₂)` for
rational `σ₁, σ₂ ∈ Ioc 0 1` whose arcs are injective on `Ico 0 1` satisfies **`a.rule b k s t`**!!)! -/
theorem ae_corridor_dualNest_active_rule {k : ℝ} (hk : flowing k)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m)
    {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x))
    (hΔ_gt : -π * chi k < e.sign * g.height k)
    (hmatch : C.matched k (g.steps.word k 0 0) m)
    (h27_4 : N27_4Hyp k)
    {N₀ N₁ : Nest} (hN₀ : N₀.valid) (hN₁ : N₁.valid)
    (hmaps₀ : MapsTo (fun z : ℂ => z + (g.x : ℂ)) (points N₀.middle.inside) (points C.obs))
    (hmaps₁ : MapsTo (fun z : ℂ => z + (g.y : ℂ)) (points N₁.middle.inside) (points C.obs))
    (hready₀ : (g.steps.word k g.x g.α).ready) (hready₁ : (g.steps.word k g.y g.β).ready)
    (hmatch₀ : (idLaunch .bare).matchesOn N₀ k (idLaunch (g.steps.word k g.x g.α)))
    (hmatch₁ : (idLaunch .bare).matchesOn N₁ k (idLaunch (g.steps.word k g.y g.β)))
    {G₀ : Fld N₀.middle.inside → Curve} (hG₀ : atOpening N₀ k .bare G₀)
    {G₁ : Fld N₁.middle.inside → Curve} (hG₁ : atOpening N₁ k .bare G₁)
    (hC_obs_le : C.obs ≤ hWin) :
    ∀ᵐ h_V ∂gffLaw V m,
      let H_obs := coordField C.obs C.f C.a (chi k) h_V
      let c₀ := (G₀ (pullAdd N₀.middle.inside (fun z => z + (g.x : ℂ))
        (fun _ => g.α * chi k) H_obs)).map (translate g.x)
      let c₁ := (G₁ (pullAdd N₁.middle.inside (fun z => z + (g.y : ℂ))
        (fun _ => g.β * chi k) H_obs)).map (translate g.y)
      ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
        let a := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
        let b := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
        InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
        ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  have hcomp := corridor_comparison_steps hk hg.1 hfits hharm hmatch
  -- First, transfer `G₀` and `G₁` to `g.steps.word k g.x g.α` and `g.steps.word k g.y g.β`
  -- using `N4_6.atOpening_transfer`!
  have hG₀_tr : atOpening N₀ k (g.steps.word k g.x g.α) G₀ :=
    N4_6.atOpening_transfer hk.1 (n4_1 k hk.1).1 hN₀ ready_bare hready₀ hmatch₀ hG₀
  have hG₁_tr : atOpening N₁ k (g.steps.word k g.y g.β) G₁ :=
    N4_6.atOpening_transfer hk.1 (n4_1 k hk.1).1 hN₁ ready_bare hready₁ hmatch₁ hG₁
  -- For `g.steps.law`-a.e. `h`, the shifted fields `(pullAdd hWin (· + g.x) (g.α * chi k) h)`
  -- and `(pullAdd hWin (· + g.y) (g.β * chi k) h)` have laws `(g.steps.word k g.x g.α).field k`
  -- and `(g.steps.word k g.y g.β).field k`!
  have hlaw_shift : ∀ (x₀ θ₀ : ℝ),
      g.steps.law.map (fun h : HField => pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h) =
        (g.steps.word k x₀ θ₀).field k := fun x₀ θ₀ => by
    have hh_gff : InteractingSLE.IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes :=
      N42_1WordField.gffLaw_boundary (Finset.finite_toSet g.steps.changes) (steps_mean_spec hg.1)
    exact (N5_2.law_recentered_field hk hg.1 hh_gff x₀ θ₀).2
  have hmeas_shift : ∀ (x₀ θ₀ : ℝ),
      Measurable (fun h : HField => pullAdd hWin (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k) h) :=
    fun x₀ θ₀ => N4_1.measurable_pullAdd (differentiable_id.add_const _).differentiableOn
      (fun _ _ _ _ h => add_right_cancel h) (fun z hz => by change 0 < (z + (x₀ : ℂ)).im; simpa using hz)
      (fun z _ => by rw [deriv_add_const, deriv_id'']; exact one_ne_zero) continuousOn_const
  -- Helper: for `g.steps.law`-a.e. `h`, `c₀ = (g.steps.line k g.x g.α h).through (translate g.x '' N₀.inner.edge.trace)`!
  have hc_eq : ∀ (x₀ θ₀ : ℝ) (N : Nest) (hN : N.valid)
      (hmaps : MapsTo (fun z : ℂ => z + (x₀ : ℂ)) (points N.middle.inside) (points C.obs))
      (G : Fld N.middle.inside → Curve) (hG : atOpening N k (g.steps.word k x₀ θ₀) G),
      ∀ᵐ h ∂g.steps.law,
        (G (pullAdd N.middle.inside (fun z => z + (x₀ : ℂ)) (fun _ => θ₀ * chi k)
          (restrictField C.obs h))).map (translate x₀) =
        (g.steps.line k x₀ θ₀ h).through (translate x₀ '' N.inner.edge.trace) := by
    intro x₀ θ₀ N hN hmaps G hG
    have hgraph : FieldGraph k (g.steps.word k x₀ θ₀) (graphPath k (g.steps.word k x₀ θ₀)) :=
      Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 (N5_2.word_ordered g.steps k x₀ θ₀))
    have hpair_eq : ∀ᵐ p ∂paired k (g.steps.word k x₀ θ₀),
        G (restrictField N.middle.inside p.2) =
          (graphPath k (g.steps.word k x₀ θ₀) p.2).through N.inner.edge.trace := by
      filter_upwards [hG.2, hgraph.2] with p hp1 hp2
      rw [hp1, hp2]
    have hf_ae : ∀ᵐ h' ∂(g.steps.word k x₀ θ₀).field k,
        G (restrictField N.middle.inside h') =
          (graphPath k (g.steps.word k x₀ θ₀) h').through N.inner.edge.trace := by
      have hmarg : (paired k (g.steps.word k x₀ θ₀)).map Prod.snd = (g.steps.word k x₀ θ₀).field k :=
        N4_1.paired_snd' hk.1 (N5_2.word_ordered g.steps k x₀ θ₀)
      rw [← hmarg]
      exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun
        (hG.1.comp (N25_2.measurable_restrictField (N4_1.inside_le_hWin hN.2.1)))
        ((N37_3.measurable_through (N19_2.isCompact_trace N.inner.edge).isClosed).comp hgraph.1))).2 hpair_eq
    have hpull := ae_of_ae_map (hmeas_shift x₀ θ₀).aemeasurable (hlaw_shift x₀ θ₀ ▸ hf_ae)
    filter_upwards [hpull] with h hh
    rw [shifted_localField_eq_restrict hC_obs_le hN hmaps h, hh]
    unfold Steps.line
    exact through_map_translate x₀ _ (N19_2.isCompact_trace N.inner.edge).isClosed
  -- Also extract a.e. continuity, start on `ℝ`, and `Hbar` values of `g.steps.line` on `Ico 0 1`!
  obtain ⟨η₁, η₂, ζ₁, ζ₂, _, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  have hst₁ := N5_2.ae_start hF₁
  have hst₂ := N5_2.ae_start hF₂
  have him₁ := ae_flowLine_im_nonneg hk hF₁
  have him₂ := ae_flowLine_im_nonneg hk hF₂
  have hinj₁ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.1) hF₁
  have hinj₂ := ae_injOn_pos_of_isFlowLine hk (gatePair_freeAt_ready hk hg.1 hg.2.2.2) hF₂
  -- Combine `hc_eq` for `(g.x, g.α, N₀)` and `(g.y, g.β, N₁)` with `ae_gatePair_active_part_rule`!
  have hactive_all : ∀ᵐ h ∂g.steps.law,
      ∀ (q₁ q₂ : ℚ), (0 : ℝ) < q₁ → (q₁ : ℝ) ≤ 1 → (0 : ℝ) < q₂ → (q₂ : ℝ) ≤ 1 →
        let a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 (q₁ : ℝ))
        let b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 (q₂ : ℝ))
        InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
        ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    by_cases hq : (0 : ℝ) < q₁ ∧ (q₁ : ℝ) ≤ 1 ∧ (0 : ℝ) < q₂ ∧ (q₂ : ℝ) ≤ 1
    · filter_upwards [ae_gatePair_active_part_rule hk hg he_xy hΔ_gt h27_4
        ⟨hq.1, hq.2.1⟩ ⟨hq.2.2.1, hq.2.2.2⟩] with h hh _ _ _ _
      exact hh
    · refine Eventually.of_forall fun _ h1 h2 h3 h4 => False.elim (hq ⟨h1, h2, h3, h4⟩)
  -- Put everything together as a property `Q (restrictField C.obs h)` on `g.steps.law`!
  have hQ_steps : ∀ᵐ h ∂g.steps.law,
      let H_obs := restrictField C.obs h
      let c₀ := (G₀ (pullAdd N₀.middle.inside (fun z => z + (g.x : ℂ))
        (fun _ => g.α * chi k) H_obs)).map (translate g.x)
      let c₁ := (G₁ (pullAdd N₁.middle.inside (fun z => z + (g.y : ℂ))
        (fun _ => g.β * chi k) H_obs)).map (translate g.y)
      ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
        let a := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
        let b := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
        InjOn a.pos (Ico 0 1) → InjOn b.pos (Ico 0 1) →
        ∀ T s t, a.gateArc T → b.gateArc t → a.firstAt b T s t → a.rule b k s t := by
    filter_upwards [hc_eq g.x g.α N₀ hN₀ hmaps₀ G₀ hG₀_tr,
      hc_eq g.y g.β N₁ hN₁ hmaps₁ G₁ hG₁_tr, hactive_all,
      hline₁, hline₂, hco₁, hco₂, htr₁, htr₂, hst₁, hst₂, him₁, him₂, hinj₁, hinj₂] with
      h hc₀ hc₁ hact hl₁ hl₂ hc1 hc2 ht1 ht2 h01 h02 hi1 hi2 ⟨hin1, hpos1⟩ ⟨hin2, hpos2⟩
    intro σ₁ σ₂ hσ₁0 hσ₁1 hσ₂0 hσ₂1 ha_inj hb_inj T s t ha_ga hb_ga hfa
    set r₀ := (g.steps.line k g.x g.α h).firstTime (translate g.x '' N₀.inner.edge.trace)
    set r₁ := (g.steps.line k g.y g.β h).firstTime (translate g.y '' N₁.inner.edge.trace)
    have hr₀ : r₀ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hr₁ : r₁ ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hσ₁I : (σ₁ : ℝ) ∈ unitInterval := ⟨hσ₁0.le, hσ₁1⟩
    have hσ₂I : (σ₂ : ℝ) ∈ unitInterval := ⟨hσ₂0.le, hσ₂1⟩
    have hc₀_part : ((G₀ (pullAdd N₀.middle.inside (fun z => z + (g.x : ℂ)) (fun _ => g.α * chi k)
        (restrictField C.obs h))).map (translate g.x)).part 0 (σ₁ : ℝ) =
        (g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ)) := by
      rw [hc₀]; unfold Curve.through
      rw [part_part_sub' _ hr₀ ⟨le_rfl, zero_le_one⟩ hσ₁I, mul_zero]
    have hc₁_part : ((G₁ (pullAdd N₁.middle.inside (fun z => z + (g.y : ℂ)) (fun _ => g.β * chi k)
        (restrictField C.obs h))).map (translate g.y)).part 0 (σ₂ : ℝ) =
        (g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ)) := by
      rw [hc₁]; unfold Curve.through
      rw [part_part_sub' _ hr₁ ⟨le_rfl, zero_le_one⟩ hσ₂I, mul_zero]
    have hr₀_pos : 0 < r₀ := by
      refine lt_of_le_of_ne hr₀.1 fun h0 => ?_
      have hconst : ∀ u ∈ Ico (0 : ℝ) 1,
          (boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ)))).pos u =
          value ((g.steps.line k g.x g.α h).run 0) := fun u hu => by
        simp only [boundaryPassage, Function.comp_def]
        rw [N1_1.part_run _ ⟨mul_nonneg hr₀.1 hσ₁0.le, mul_le_one₀ hr₀.2 hσ₁0.le hσ₁1⟩ ⟨hu.1, hu.2.le⟩,
          ← h0, zero_mul, zero_mul]
      rw [hc₀_part] at ha_inj
      have heq := ha_inj ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        ((hconst 0 ⟨le_rfl, zero_lt_one⟩).trans (hconst (1/2) ⟨by norm_num, by norm_num⟩).symm)
      norm_num at heq
    have hr₁_pos : 0 < r₁ := by
      refine lt_of_le_of_ne hr₁.1 fun h0 => ?_
      have hconst : ∀ u ∈ Ico (0 : ℝ) 1,
          (boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ)))).pos u =
          value ((g.steps.line k g.y g.β h).run 0) := fun u hu => by
        simp only [boundaryPassage, Function.comp_def]
        rw [N1_1.part_run _ ⟨mul_nonneg hr₁.1 hσ₂0.le, mul_le_one₀ hr₁.2 hσ₂0.le hσ₂1⟩ ⟨hu.1, hu.2.le⟩,
          ← h0, zero_mul, zero_mul]
      rw [hc₁_part] at hb_inj
      have heq := hb_inj ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        ((hconst 0 ⟨le_rfl, zero_lt_one⟩).trans (hconst (1/2) ⟨by norm_num, by norm_num⟩).symm)
      norm_num at heq
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show r₀ * (σ₁ : ℝ) * ((T + 1) / 2) < r₀ * (σ₁ : ℝ) by
      have : (T + 1) / 2 < 1 := by linarith [ha_ga.2.1]
      nlinarith [mul_pos hr₀_pos hσ₁0])
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show r₁ * (σ₂ : ℝ) * ((t + 1) / 2) < r₁ * (σ₂ : ℝ) by
      have : (t + 1) / 2 < 1 := by linarith [hb_ga.2.1]
      nlinarith [mul_pos hr₁_pos hσ₂0])
    have hq₁_pos : (0 : ℝ) < q₁ := lt_trans (mul_pos (mul_pos hr₀_pos hσ₁0) (by linarith [ha_ga.1])) hq₁1
    have hq₁_le1 : (q₁ : ℝ) ≤ 1 := hq₁2.le.trans (mul_le_one₀ hr₀.2 hσ₁0.le hσ₁1)
    have hq₂_pos : (0 : ℝ) < q₂ := lt_trans (mul_pos (mul_pos hr₁_pos hσ₂0) (by linarith [hb_ga.1])) hq₂1
    have hq₂_le1 : (q₂ : ℝ) ≤ 1 := hq₂2.le.trans (mul_le_one₀ hr₁.2 hσ₂0.le hσ₂1)
    set a := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ)))
    set b := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ)))
    set aq := boundaryPassage k g.α ((g.steps.line k g.x g.α h).part 0 (q₁ : ℝ))
    set bq := boundaryPassage k g.β ((g.steps.line k g.y g.β h).part 0 (q₂ : ℝ))
    rw [hc₀_part, hc₁_part] at ha_inj hb_inj ha_ga hb_ga hfa ⊢
    let c₁_sc := (q₁ : ℝ) / (r₀ * (σ₁ : ℝ))
    let c₂_sc := (q₂ : ℝ) / (r₁ * (σ₂ : ℝ))
    have hc₁_sc : c₁_sc ∈ Ioo ((T + 1) / 2) 1 :=
      ⟨(lt_div_iff₀ (mul_pos hr₀_pos hσ₁0)).2 (by linarith), (div_lt_one (mul_pos hr₀_pos hσ₁0)).2 hq₁2⟩
    have hc₂_sc : c₂_sc ∈ Ioo ((t + 1) / 2) 1 :=
      ⟨(lt_div_iff₀ (mul_pos hr₁_pos hσ₂0)).2 (by linarith), (div_lt_one (mul_pos hr₁_pos hσ₂0)).2 hq₂2⟩
    have hc₁_pos : 0 < c₁_sc := div_pos hq₁_pos (mul_pos hr₀_pos hσ₁0)
    have hc₂_pos : 0 < c₂_sc := div_pos hq₂_pos (mul_pos hr₁_pos hσ₂0)
    have haq_pos : ∀ u ∈ unitInterval, aq.pos u = a.pos (c₁_sc * u) := fun u hu => by
      simp only [aq, a, boundaryPassage, Function.comp_def]
      rw [N1_1.part_run _ ⟨hq₁_pos.le, hq₁_le1⟩ hu,
          N1_1.part_run _ ⟨mul_nonneg hr₀.1 hσ₁0.le, mul_le_one₀ hr₀.2 hσ₁0.le hσ₁1⟩
            ⟨mul_nonneg hc₁_pos.le hu.1, mul_le_one₀ hc₁_sc.2.le hu.1 hu.2⟩]
      congr 2; dsimp only [c₁_sc]; field_simp [(mul_pos hr₀_pos hσ₁0).ne']
    have hbq_pos : ∀ u ∈ unitInterval, bq.pos u = b.pos (c₂_sc * u) := fun u hu => by
      simp only [bq, b, boundaryPassage, Function.comp_def]
      rw [N1_1.part_run _ ⟨hq₂_pos.le, hq₂_le1⟩ hu,
          N1_1.part_run _ ⟨mul_nonneg hr₁.1 hσ₂0.le, mul_le_one₀ hr₁.2 hσ₂0.le hσ₂1⟩
            ⟨mul_nonneg hc₂_pos.le hu.1, mul_le_one₀ hc₂_sc.2.le hu.1 hu.2⟩]
      congr 2; dsimp only [c₂_sc]; field_simp [(mul_pos hr₁_pos hσ₂0).ne']
    have haq_inj : InjOn aq.pos (Ico 0 1) := fun u hu v hv heq => by
      have h1 : a.pos (c₁_sc * u) = a.pos (c₁_sc * v) :=
        (haq_pos u ⟨hu.1, hu.2.le⟩).symm.trans (heq.trans (haq_pos v ⟨hv.1, hv.2.le⟩))
      exact mul_left_cancel₀ hc₁_pos.ne' (ha_inj ⟨mul_nonneg hc₁_pos.le hu.1, by nlinarith [hc₁_sc.2, hu.2]⟩
        ⟨mul_nonneg hc₁_pos.le hv.1, by nlinarith [hc₁_sc.2, hv.2]⟩ h1)
    have hbq_inj : InjOn bq.pos (Ico 0 1) := fun u hu v hv heq => by
      have h1 : b.pos (c₂_sc * u) = b.pos (c₂_sc * v) :=
        (hbq_pos u ⟨hu.1, hu.2.le⟩).symm.trans (heq.trans (hbq_pos v ⟨hv.1, hv.2.le⟩))
      exact mul_left_cancel₀ hc₂_pos.ne' (hb_inj ⟨mul_nonneg hc₂_pos.le hu.1, by nlinarith [hc₂_sc.2, hu.2]⟩
        ⟨mul_nonneg hc₂_pos.le hv.1, by nlinarith [hc₂_sc.2, hv.2]⟩ h1)
    -- Verify continuity, start on `ℝ`, and `Hbar` values of `a` and `b` on `Ico 0 1` from `hl₁, hl₂`:
    have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc1, ht1⟩
    have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc2, ht2⟩
    have hL₁ := N5_2.ct_capacity_positive hreg₁ hin1 hpos1
    have hL₂ := N5_2.ct_capacity_positive hreg₂ hin2 hpos2
    have hρ₁ : r₀ * (σ₁ : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hr₀_pos hσ₁0, mul_le_one₀ hr₀.2 hσ₁0.le hσ₁1⟩
    have hρ₂ : r₁ * (σ₂ : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hr₁_pos hσ₂0, mul_le_one₀ hr₁.2 hσ₂0.le hσ₂1⟩
    have ha_cont : ContinuousOn a.pos (Ico 0 1) := fun u hu => by
      have hne : ((g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ))).run u ≠ pole := by
        rw [hl₁, N1_1.part_run _ ⟨hρ₁.1.le, hρ₁.2⟩ ⟨hu.1, hu.2.le⟩]
        exact completedTrace_run_ne_pole hreg₁ hin1 hpos1 hL₁ ⟨mul_nonneg hρ₁.1.le hu.1, by nlinarith [hρ₁.2, hu.2]⟩
      exact (N4_5.continuousAt_value hne).comp_continuousWithinAt (Curve.continuous_run _).continuousWithinAt
    have hb_cont : ContinuousOn b.pos (Ico 0 1) := fun u hu => by
      have hne : ((g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ))).run u ≠ pole := by
        rw [hl₂, N1_1.part_run _ ⟨hρ₂.1.le, hρ₂.2⟩ ⟨hu.1, hu.2.le⟩]
        exact completedTrace_run_ne_pole hreg₂ hin2 hpos2 hL₂ ⟨mul_nonneg hρ₂.1.le hu.1, by nlinarith [hρ₂.2, hu.2]⟩
      exact (N4_5.continuousAt_value hne).comp_continuousWithinAt (Curve.continuous_run _).continuousWithinAt
    have ha0_eq : a.pos 0 = (g.x : ℂ) := by
      change value (((g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ))).run 0) = (g.x : ℂ)
      rw [hl₁, part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hρ₁ le_rfl zero_lt_one, mul_zero,
        capOfRun_zero hreg₁ hin1 hpos1 hL₁]
      exact h01
    have hb0_eq : b.pos 0 = (g.y : ℂ) := by
      change value (((g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ))).run 0) = (g.y : ℂ)
      rw [hl₂, part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hρ₂ le_rfl zero_lt_one, mul_zero,
        capOfRun_zero hreg₂ hin2 hpos2 hL₂]
      exact h02
    have ha_Hbar : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (a.pos u).im := fun u hu => by
      change 0 ≤ (value (((g.steps.line k g.x g.α h).part 0 (r₀ * (σ₁ : ℝ))).run u)).im
      rw [hl₁, part_ct_pos_eq hreg₁ hin1 hpos1 hL₁ hρ₁ hu.1 hu.2]
      exact hi1 _ (capOfRun_lt_life hreg₁ hin1 hpos1 hL₁ ⟨mul_nonneg hρ₁.1.le hu.1, by nlinarith [hρ₁.2, hu.2]⟩)
    have hb_Hbar : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (b.pos u).im := fun u hu => by
      change 0 ≤ (value (((g.steps.line k g.y g.β h).part 0 (r₁ * (σ₂ : ℝ))).run u)).im
      rw [hl₂, part_ct_pos_eq hreg₂ hin2 hpos2 hL₂ hρ₂ hu.1 hu.2]
      exact hi2 _ (capOfRun_lt_life hreg₂ hin2 hpos2 hL₂ ⟨mul_nonneg hρ₂.1.le hu.1, by nlinarith [hρ₂.2, hu.2]⟩)
    have haq_arg := boundaryPassage_arg_rescale hc₁_pos hc₁_sc.2.le
      (fun u hu => haq_pos u ⟨hu.1, hu.2.le⟩) ha_cont ha_inj (by simp [ha0_eq]) ha_Hbar
    have hbq_arg := boundaryPassage_arg_rescale hc₂_pos hc₂_sc.2.le
      (fun u hu => hbq_pos u ⟨hu.1, hu.2.le⟩) hb_cont hb_inj (by simp [hb0_eq]) hb_Hbar
    -- Now transport `firstAt` and `rule` between `(a, T, s, b, t)` and `(aq, T/c₁_sc, s/c₁_sc, bq, t/c₂_sc)`
    -- via the identity `GateChart` `C_id := ⟨hWin, id, fun _ _ => 0, fun _ => 0⟩`!
    have hT_div : T / c₁_sc < 1 := (div_lt_one hc₁_pos).2 (by linarith [hc₁_sc.1, ha_ga.2.1])
    have hs_div : s / c₁_sc < T / c₁_sc := div_lt_div_of_pos_right hfa.2.1 hc₁_pos
    have ht_div : t / c₂_sc < 1 := (div_lt_one hc₂_pos).2 (by linarith [hc₂_sc.1, hb_ga.2.1])
    have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
    have ht0 : 0 < t := hfa.2.2.2.1.2.1.1.1
    have haq_ga : aq.gateArc (T / c₁_sc) := by
      refine ⟨div_pos ha_ga.1 hc₁_pos, hT_div,
        haq_inj.mono (Icc_subset_Ico_right hT_div), fun u hu => ?_⟩
      rw [haq_pos u ⟨hu.1.le, hu.2.le.trans hT_div.le⟩]
      exact ha_ga.2.2.2 ⟨mul_pos hc₁_pos hu.1, (mul_le_mul_of_nonneg_left hu.2 hc₁_pos.le).trans
        (by rw [mul_div_cancel₀ _ hc₁_pos.ne'])⟩
    have hbq_ga : bq.gateArc (t / c₂_sc) := by
      refine ⟨div_pos hb_ga.1 hc₂_pos, ht_div,
        hbq_inj.mono (Icc_subset_Ico_right ht_div), fun u hu => ?_⟩
      rw [hbq_pos u ⟨hu.1.le, hu.2.le.trans ht_div.le⟩]
      exact hb_ga.2.2.2 ⟨mul_pos hc₂_pos hu.1, (mul_le_mul_of_nonneg_left hu.2 hc₂_pos.le).trans
        (by rw [mul_div_cancel₀ _ hc₂_pos.ne'])⟩
    have hfa_q : aq.firstAt bq (T / c₁_sc) (s / c₁_sc) (t / c₂_sc) := by
      have ha_loc_q : aq.localArc (s / c₁_sc) := by
        obtain ⟨da, hda, haI, _, _, _⟩ := hfa.2.2.1.1
        let d' := min (da / c₁_sc) (min (s / (2 * c₁_sc)) ((1 - s / c₁_sc) / 2))
        have hd' : 0 < d' := lt_min (div_pos hda hc₁_pos) (lt_min (div_pos hs0 (by positivity)) (by linarith [hs_div.trans hT_div]))
        have hsub' : Icc (s / c₁_sc - d') (s / c₁_sc + d') ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
          ⟨by have : d' ≤ s / (2 * c₁_sc) := (min_le_right _ _).trans (min_le_left _ _)
              have : s / (2 * c₁_sc) = (s / c₁_sc) / 2 := by ring
              linarith [hu.1, div_pos hs0 hc₁_pos],
           by have : d' ≤ (1 - s / c₁_sc) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith [hu.2, hs_div.trans hT_div]⟩
        have hsub_Ico : Icc (s / c₁_sc - d') (s / c₁_sc + d') ⊆ Ico (0 : ℝ) 1 :=
          hsub'.trans Ioo_subset_Ico_self
        have haq_cont_Ico : ContinuousOn aq.pos (Ico 0 1) :=
          (ha_cont.comp (continuousOn_const.mul continuousOn_id) fun u hu =>
            ⟨mul_nonneg hc₁_pos.le hu.1, by nlinarith [hc₁_sc.2, hu.2]⟩).congr fun u hu =>
              haq_pos u ⟨hu.1, hu.2.le⟩
        have hspec_aq := boundaryPassage_arg_spec haq_cont_Ico haq_inj
          (by rw [haq_pos 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; simp [ha0_eq])
          (fun u hu => by rw [haq_pos u ⟨hu.1, hu.2.le⟩]; exact ha_Hbar _ ⟨mul_nonneg hc₁_pos.le hu.1, by nlinarith [hc₁_sc.2, hu.2]⟩)
        exact ⟨d', hd', hsub', haq_cont_Ico.mono hsub_Ico, haq_inj.mono hsub_Ico,
          ⟨hspec_aq.1.1.mono fun p hp => ⟨hsub_Ico hp.1, hsub_Ico hp.2.1, hp.2.2⟩,
           fun p hp => hspec_aq.1.2 p ⟨hsub_Ico hp.1, hsub_Ico hp.2.1, hp.2.2⟩⟩⟩
      have hb_loc_q : bq.localArc (t / c₂_sc) := by
        obtain ⟨db, hdb, _, _, _, _⟩ := hfa.2.2.2.1.1
        let d' := min (db / c₂_sc) (min (t / (2 * c₂_sc)) ((1 - t / c₂_sc) / 2))
        have hd' : 0 < d' := lt_min (div_pos hdb hc₂_pos) (lt_min (div_pos ht0 (by positivity)) (by linarith [ht_div]))
        have hsub' : Icc (t / c₂_sc - d') (t / c₂_sc + d') ⊆ Ioo (0 : ℝ) 1 := fun u hu =>
          ⟨by have : d' ≤ t / (2 * c₂_sc) := (min_le_right _ _).trans (min_le_left _ _)
              have : t / (2 * c₂_sc) = (t / c₂_sc) / 2 := by ring
              linarith [hu.1, div_pos ht0 hc₂_pos],
           by have : d' ≤ (1 - t / c₂_sc) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith [hu.2, ht_div]⟩
        have hsub_Ico : Icc (t / c₂_sc - d') (t / c₂_sc + d') ⊆ Ico (0 : ℝ) 1 :=
          hsub'.trans Ioo_subset_Ico_self
        have hbq_cont_Ico : ContinuousOn bq.pos (Ico 0 1) :=
          (hb_cont.comp (continuousOn_const.mul continuousOn_id) fun u hu =>
            ⟨mul_nonneg hc₂_pos.le hu.1, by nlinarith [hc₂_sc.2, hu.2]⟩).congr fun u hu =>
              hbq_pos u ⟨hu.1, hu.2.le⟩
        have hspec_bq := boundaryPassage_arg_spec hbq_cont_Ico hbq_inj
          (by rw [hbq_pos 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; simp [hb0_eq])
          (fun u hu => by rw [hbq_pos u ⟨hu.1, hu.2.le⟩]; exact hb_Hbar _ ⟨mul_nonneg hc₂_pos.le hu.1, by nlinarith [hc₂_sc.2, hu.2]⟩)
        exact ⟨d', hd', hsub', hbq_cont_Ico.mono hsub_Ico, hbq_inj.mono hsub_Ico,
          ⟨hspec_bq.1.1.mono fun p hp => ⟨hsub_Ico hp.1, hsub_Ico hp.2.1, hp.2.2⟩,
           fun p hp => hspec_bq.1.2 p ⟨hsub_Ico hp.1, hsub_Ico hp.2.1, hp.2.2⟩⟩⟩
      refine ⟨⟨div_pos ha_ga.1 hc₁_pos, hT_div⟩, hs_div,
        ⟨ha_loc_q, ⟨⟨div_pos hs0 hc₁_pos, hs_div.trans hT_div⟩, hs_div.le⟩, fun N hN hcl => ?_⟩,
        ⟨hb_loc_q, ⟨⟨div_pos ht0 hc₂_pos, ht_div⟩, le_rfl⟩, fun N hN hcl => ?_⟩, ?_, ?_⟩
      · -- `aq.isolatedIn`: pull back `N` to `(fun r => r / c₁_sc) ⁻¹' N ∈ 𝓝 s`:
        have hN' : (fun r => r / c₁_sc) ⁻¹' N ∈ 𝓝 s :=
          (continuousAt_id.div_const c₁_sc).preimage_mem_nhds hN
        apply hfa.2.2.1.2.2 _ hN'
        rw [haq_pos (s / c₁_sc) ⟨(div_pos hs0 hc₁_pos).le, (hs_div.trans hT_div).le⟩,
            mul_div_cancel₀ _ hc₁_pos.ne'] at hcl
        refine closure_mono ?_ hcl
        rintro _ ⟨u, ⟨⟨huI, huT⟩, huN⟩, rfl⟩
        refine ⟨c₁_sc * u, ⟨⟨⟨mul_pos hc₁_pos huI.1, by nlinarith [hc₁_sc.2, huI.2]⟩,
          (mul_le_mul_of_nonneg_left huT hc₁_pos.le).trans (by rw [mul_div_cancel₀ _ hc₁_pos.ne'])⟩,
          fun h => huN (by simpa [mul_div_cancel_left₀ _ hc₁_pos.ne'] using h)⟩,
          (haq_pos u ⟨huI.1.le, huI.2.le⟩).symm⟩
      · have hN' : (fun r => r / c₂_sc) ⁻¹' N ∈ 𝓝 t :=
          (continuousAt_id.div_const c₂_sc).preimage_mem_nhds hN
        apply hfa.2.2.2.1.2.2 _ hN'
        rw [hbq_pos (t / c₂_sc) ⟨(div_pos ht0 hc₂_pos).le, ht_div.le⟩,
            mul_div_cancel₀ _ hc₂_pos.ne'] at hcl
        refine closure_mono ?_ hcl
        rintro _ ⟨u, ⟨⟨huI, hut⟩, huN⟩, rfl⟩
        refine ⟨c₂_sc * u, ⟨⟨⟨mul_pos hc₂_pos huI.1, by nlinarith [hc₂_sc.2, huI.2]⟩,
          (mul_le_mul_of_nonneg_left hut hc₂_pos.le).trans (by rw [mul_div_cancel₀ _ hc₂_pos.ne'])⟩,
          fun h => huN (by simpa [mul_div_cancel_left₀ _ hc₂_pos.ne'] using h)⟩,
          (hbq_pos u ⟨huI.1.le, huI.2.le⟩).symm⟩
      · rw [haq_pos (s / c₁_sc) ⟨(div_pos hs0 hc₁_pos).le, (hs_div.trans hT_div).le⟩,
            hbq_pos (t / c₂_sc) ⟨(div_pos ht0 hc₂_pos).le, ht_div.le⟩,
            mul_div_cancel₀ _ hc₁_pos.ne', mul_div_cancel₀ _ hc₂_pos.ne']
        exact hfa.2.2.2.2.1
      · refine Set.disjoint_left.2 fun w hwb hwa => ?_
        obtain ⟨v, ⟨hvI, hvt⟩, rfl⟩ := hwb
        obtain ⟨u, ⟨huI, huT⟩, hwu⟩ := hwa
        have hvb : bq.pos v = b.pos (c₂_sc * v) := hbq_pos v ⟨hvI.1.le, hvI.2.le⟩
        have hua : aq.pos u = a.pos (c₁_sc * u) := haq_pos u ⟨huI.1.le, huI.2.le⟩
        exact Set.disjoint_left.1 hfa.2.2.2.2.2
          ⟨c₂_sc * v, ⟨⟨mul_pos hc₂_pos hvI.1, by nlinarith [hc₂_sc.2, hvI.2]⟩,
            (mul_lt_mul_of_pos_left hvt hc₂_pos).trans_eq (mul_div_cancel₀ _ hc₂_pos.ne')⟩, hvb.symm⟩
          ⟨c₁_sc * u, ⟨⟨mul_pos hc₁_pos huI.1, by nlinarith [hc₁_sc.2, huI.2]⟩,
            (mul_le_mul_of_nonneg_left huT hc₁_pos.le).trans_eq (mul_div_cancel₀ _ hc₁_pos.ne')⟩,
            hua.symm.trans hwu⟩
    have hrule_q := hact q₁ q₂ hq₁_pos hq₁_le1 hq₂_pos hq₂_le1 haq_inj hbq_inj
      (T / c₁_sc) (s / c₁_sc) (t / c₂_sc) haq_ga hbq_ga hfa_q
    let Cid : GateChart := ⟨hWin, id, fun _ _ => 0, fun _ => 0⟩
    have hCid_good : Cid.good hWin :=
      ⟨Subset.rfl, QuantumZipper.isConnected_H, differentiableOn_id, injOn_id _, mapsTo_id _,
        N4_6.lift_id _, ⟨continuousOn_const, fun z _ w _ hne =>
          ⟨by simp [sub_ne_zero.2 hne.symm, N4_6.argOf_zero_one], rfl⟩⟩,
        fun _ _ => tendsto_const_nhds⟩
    have hCa : Cid.carries k a s aq (s / c₁_sc) := by
      refine ⟨⟨div_pos hs0 hc₁_pos, hs_div.trans hT_div,
          haq_inj.mono (Icc_subset_Ico_right (hs_div.trans hT_div)), fun u hu => ?_⟩,
        Ioo 0 T, Ioo_mem_nhds hs0 hfa.2.1, fun _ hr => ⟨hr.1, hr.2.trans ha_ga.2.1⟩,
        fun r => r / c₁_sc, rfl, fun r hr => ⟨div_pos hr.1 hc₁_pos, (div_lt_div_of_pos_right hr.2 hc₁_pos).trans hT_div⟩,
        fun r₁ _ r₂ _ hlt => div_lt_div_of_pos_right hlt hc₁_pos,
        (continuous_id.div_const c₁_sc).continuousOn, fun r hr => ?_, fun r hr w hw hrw => ?_⟩
      · rw [haq_pos u ⟨hu.1.le, hu.2.le.trans (hs_div.trans hT_div).le⟩]
        exact ha_ga.2.2.2 ⟨mul_pos hc₁_pos hu.1, (mul_le_mul_of_nonneg_left hu.2 hc₁_pos.le).trans
          (by rw [mul_div_cancel₀ _ hc₁_pos.ne']; exact hfa.2.1.le)⟩
      · have hpos_r : aq.pos (r / c₁_sc) = a.pos r := by
          rw [haq_pos (r / c₁_sc) ⟨(div_pos hr.1 hc₁_pos).le, ((div_lt_div_of_pos_right hr.2 hc₁_pos).trans hT_div).le⟩,
              mul_div_cancel₀ _ hc₁_pos.ne']
        exact ⟨hpos_r.symm ▸ ha_ga.2.2.2 ⟨hr.1, hr.2.le⟩, hpos_r⟩
      · have harg_eq := haq_arg (r / c₁_sc) (w / c₁_sc)
          ⟨(div_pos hr.1 hc₁_pos).le, (div_lt_div_of_pos_right hr.2 hc₁_pos).trans hT_div⟩
          ⟨(div_pos hw.1 hc₁_pos).le, (div_lt_div_of_pos_right hw.2 hc₁_pos).trans hT_div⟩
          (div_lt_div_of_pos_right hrw hc₁_pos)
        rw [mul_div_cancel₀ _ hc₁_pos.ne', mul_div_cancel₀ _ hc₁_pos.ne'] at harg_eq
        simp only [Cid, add_zero, harg_eq]; rfl
    have hCb : Cid.carries k b t bq (t / c₂_sc) := by
      let t_hi := (t + c₂_sc) / 2
      have htt_hi : t < t_hi := by dsimp only [t_hi]; linarith [hc₂_sc.1, hb_ga.2.1]
      have ht_hi_lt : t_hi < c₂_sc := by dsimp only [t_hi]; linarith [hc₂_sc.1, hb_ga.2.1]
      have hbt_H : b.pos t ∈ H := hfa.2.2.2.2.1 ▸ ha_ga.2.2.2 ⟨hs0, hfa.2.1.le⟩
      have hcb_at : ContinuousAt b.pos t :=
        hb_cont.continuousAt (Ico_mem_nhds ht0 hb_ga.2.1)
      obtain ⟨δH, hδH, hδH_spec⟩ := Metric.eventually_nhds_iff.1
        (hcb_at.tendsto.eventually (QuantumZipper.isOpen_H.mem_nhds hbt_H))
      let d_b := min (min t (t_hi - t)) δH
      have hd_b : 0 < d_b := lt_min (lt_min ht0 (sub_pos.2 htt_hi)) hδH
      have hIb_sub : Ioo (t - d_b) (t + d_b) ⊆ Ioo 0 t_hi := fun r hr =>
        ⟨by linarith [hr.1, (min_le_left _ _).trans (min_le_left t (t_hi - t))],
         by linarith [hr.2, (min_le_left _ _).trans (min_le_right t (t_hi - t))]⟩
      refine ⟨hbq_ga,
        Ioo (t - d_b) (t + d_b), Ioo_mem_nhds (by linarith) (by linarith),
        fun _ hr => ⟨(hIb_sub hr).1, (hIb_sub hr).2.trans (ht_hi_lt.trans hc₂_sc.2)⟩,
        fun r => r / c₂_sc, rfl,
        fun r hr => ⟨div_pos (hIb_sub hr).1 hc₂_pos, (div_lt_one hc₂_pos).2 ((hIb_sub hr).2.trans ht_hi_lt)⟩,
        fun r₁ _ r₂ _ hlt => div_lt_div_of_pos_right hlt hc₂_pos,
        (continuous_id.div_const c₂_sc).continuousOn, fun r hr => ?_, fun r hr w hw hrw => ?_⟩
      · have hpos_r : bq.pos (r / c₂_sc) = b.pos r := by
          rw [hbq_pos (r / c₂_sc) ⟨(div_pos (hIb_sub hr).1 hc₂_pos).le,
                ((div_lt_one hc₂_pos).2 ((hIb_sub hr).2.trans ht_hi_lt)).le⟩,
              mul_div_cancel₀ _ hc₂_pos.ne']
        have hdist : dist r t < δH := by
          rw [Real.dist_eq, abs_lt]
          have hle : d_b ≤ δH := min_le_right _ _
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact ⟨hpos_r.symm ▸ hδH_spec hdist, hpos_r⟩
      · have harg_eq := hbq_arg (r / c₂_sc) (w / c₂_sc)
          ⟨(div_pos (hIb_sub hr).1 hc₂_pos).le, (div_lt_one hc₂_pos).2 ((hIb_sub hr).2.trans ht_hi_lt)⟩
          ⟨(div_pos (hIb_sub hw).1 hc₂_pos).le, (div_lt_one hc₂_pos).2 ((hIb_sub hw).2.trans ht_hi_lt)⟩
          (div_lt_div_of_pos_right hrw hc₂_pos)
        rw [mul_div_cancel₀ _ hc₂_pos.ne', mul_div_cancel₀ _ hc₂_pos.ne'] at harg_eq
        simp only [Cid, add_zero, harg_eq]; rfl
    exact gateChart_carries_rule hk hfa hCid_good hCa hCb hrule_q
  -- Finally, push `hQ_steps` from `g.steps.law` to `gffLaw V m` via `hcomp.1` (`Equivalent`)!
  have hcoord_m : Measurable (coordField C.obs C.f C.a (chi k) : Fld V → Fld C.obs) :=
    N4_1.measurable_pullAdd (hfits.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_left hfits.2.2.2.2.2.2.1)
      (fun z hz => (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 z (hfits.2.2.2.2.2.2.1 hz)).1)
      (continuousOn_const.mul (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono hfits.2.2.2.2.2.2.1))
  exact ae_corridor_pullback_of_ac hcoord_m.aemeasurable hcomp.1 hQ_steps
    (N25_2.measurable_restrictField hC_obs_le)

end IGBlueprint.Lib.N27_3
