import IGBlueprint.Lib.N69_2FinGapGod
import IGBlueprint.Lib.N47_2FinLawSit
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Node 69.2, `GapStep`: a walk of a copy enters the half-plane

`line_cover`: a simple chord which does not enter the half-plane covers a half line. `into_of_site`: if near the source the data on one side are above the
critical height, one of the two walks enters the half-plane. `stp_near0`: this holds for the data of each copy. **`low_into`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (wks tipB Into path01_of vl pt_vl)
open IGBlueprint.Lib.N47_2Fin (tipPlan dual_flowing)

attribute [-instance] curveTopology

variable {K : ℝ}

/-- **A simple chord on the line covers a half line.** -/
theorem line_cover {c : Curve} (hs : c.Simple) (hh : halfChord c) (hn : ∀ r ∈ Ioo (0 : ℝ) 1, c.run r ∉ half) :
    ∃ s : Side, ∀ x : ℝ, x ∈ s.ray → (x : ℂ) ∈ c.finiteTrace := by
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hs hh
  set φ : ℝ → ℝ := fun r => (vl c r).re with hφ
  have hre : ∀ r ∈ Ico (0 : ℝ) 1, vl c r = (φ r : ℂ) := fun r hr => by
    have h1 : (vl c r).im = 0 := by
      rcases (p1.up r hr).lt_or_eq with h5 | h5
      · rcases hr.1.lt_or_eq with h6 | h6
        · exact absurd (show c.run r ∈ half by rw [← pt_vl hs hh hr]; exact ⟨_, h5, rfl⟩) (hn r ⟨h6, hr.2⟩)
        · rw [← h6]; exact p1.zero
      · exact h5.symm
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)
  have hc : ContinuousOn φ (Ico 0 1) := Complex.continuous_re.comp_continuousOn p1.cont
  have h0 : φ 0 = 0 := by show (vl c 0).re = 0; rw [p2]; rfl
  have hne : ∀ r ∈ Ioo (0 : ℝ) 1, φ r ≠ 0 := fun r hr h => by
    have h1 : vl c r = vl c 0 := by rw [hre r ⟨hr.1.le, hr.2⟩, h, p2]; simp
    exact hr.1.ne' (p1.inj ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_lt_one⟩ h1)
  have hpre : IsPreconnected (φ '' Ioo 0 1) := isPreconnected_Ioo.image _ (hc.mono Ioo_subset_Ico_self)
  have hbig : ∀ x : ℝ, ∃ r ∈ Ioo (0 : ℝ) 1, |x| < |φ r| := fun x => by
    have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), |x| < ‖vl c r‖ := (tendsto_norm_cobounded_atTop.comp p3).eventually_gt_atTop _
    obtain ⟨r, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    refine ⟨r, h3, ?_⟩
    rw [hre r ⟨h3.1.le, h3.2⟩, Complex.norm_real] at h2
    exact h2
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨s, hs1⟩ : ∃ s : Side, φ (1/2) ∈ s.ray := N9_3Fin.sign_pos_or (hne _ hhalf)
  have hs2 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < s.sign * φ r := fun r hr => by
    by_contra hcon
    have h1 : IsPreconnected ((fun r => s.sign * φ r) '' Ioo 0 1) := isPreconnected_Ioo.image _ (continuousOn_const.mul (hc.mono Ioo_subset_Ico_self))
    have h2 := h1.ordConnected.out ⟨r, hr, rfl⟩ ⟨_, hhalf, rfl⟩ ⟨not_lt.1 hcon, le_of_lt hs1⟩
    obtain ⟨t, ht, e⟩ := h2
    rcases mul_eq_zero.1 e with h3 | h3
    · cases s <;> simp [Side.sign] at h3
    · exact hne t ht h3
  refine ⟨s, fun x hx => ?_⟩
  have hx' : 0 < s.sign * x := hx
  obtain ⟨r, hr, h1⟩ := hbig x
  have e1 : ∀ z : ℝ, 0 < s.sign * z → |z| = s.sign * z := fun z hz => by
    rw [← abs_of_pos hz, abs_mul]; cases s <;> simp [Side.sign]
  rw [e1 x hx', e1 _ (hs2 r hr)] at h1
  have h2 : ContinuousOn (fun r => s.sign * φ r) (Icc 0 r) := continuousOn_const.mul (hc.mono fun t ht => ⟨ht.1, ht.2.trans_lt hr.2⟩)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hr.1.le h2 (show s.sign * x ∈ Icc (s.sign * φ 0) (s.sign * φ r) from ⟨by rw [h0, mul_zero]; exact hx'.le, h1.le⟩)
  have h3 : φ t = x := by
    have h4 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact mul_left_cancel₀ h4 e
  rw [← p4, ← h3]
  exact ⟨t, ⟨ht.1, ht.2.trans_lt hr.2⟩, hre t ⟨ht.1, ht.2.trans_lt hr.2⟩⟩

/-- The data near the root are above the critical height on one side. -/
def Hgh (K : ℝ) (b : Steps) : Prop := ∃ s : Side, ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ (q : ℝ) ∉ b.changes ∧ -lam K < s.sign * b.value q

theorem into_of_site {b : Steps} {L R c₀ : Curve} {OL OR : Set ℂ} {A : Side → Set (Set ℝ)} (h : N47_2FinLaw.Site K b L R c₀ OL OR A) (hb : Hgh K b) : Into L R := by
  by_contra hcon
  unfold Into at hcon
  push Not at hcon
  obtain ⟨s, q, h1, h2, h3⟩ := hb
  obtain ⟨f1, f2, f3, f4, -⟩ := h.front
  have hsm : (s.select L R).Simple := by cases s; exacts [f1, f2]
  have hhc : halfChord (s.select L R) := by cases s; exacts [f3, f4]
  have hnn : ∀ r ∈ Ioo (0 : ℝ) 1, (s.select L R).run r ∉ half := by cases s; exacts [hcon.1, hcon.2]
  obtain ⟨s', hs'⟩ := line_cover hsm hhc hnn
  by_cases hss : s' = s
  · subst hss
    exact absurd (h.high s' q h1 h2 (hs' _ h1)) (not_le.2 h3)
  · have hop : ∀ x : ℝ, x ∈ s'.ray → s.sign * x < 0 := fun x hx => by
      have hx' : 0 < s'.sign * x := hx
      cases s <;> cases s' <;> simp [Side.sign] at hss hx' ⊢ <;> linarith
    have hO : ∀ x : ℝ, x ∈ s'.ray → (x : ℂ) ∈ s.select OL OR := fun x hx => by
      rcases (h.arcs s).cov x (hs' x hx) with h4 | h4 | ⟨a, ha, h4⟩
      · exact h4
      · exact absurd (hop x hx) (by rw [h4]; simp)
      · exact absurd (h.side s a ha x h4) (not_le.2 (hop x hx))
    obtain ⟨u, v, huv, h4⟩ : ∃ u v : ℝ, u < v ∧ ∀ x ∈ Ioo u v, x ∈ s'.ray := by
      cases s'
      · exact ⟨-1, 0, by norm_num, fun x hx => by show 0 < (-1 : ℝ) * x; linarith [hx.2]⟩
      · exact ⟨0, 1, by norm_num, fun x hx => by show 0 < (1 : ℝ) * x; linarith [hx.1]⟩
    obtain ⟨x, hx, h5⟩ := (h.arcs s).thin u v huv
    exact h5 (hO x (h4 x hx))

/-- **For fixed data one of the walks enters the half-plane.** -/
theorem into_fixed (hK : 4 < K) {b : Steps} (hb : b.valid) (ha : b.permits (dual K) tipPlan) (hh : Hgh K b) :
    ∀ᵐ ω ∂b.law, Into (wks K b ω).1 (wks K b ω).2 := by
  have hP := N42_1Fin.prob_law (dual_flowing hK) hb
  obtain ⟨X, E, h1, h2, h3⟩ := N47_2FinLaw.exists_setting hK hb ha
  filter_upwards [N47_2FinLaw.ae_site hK hb ha h1 h2 h3] with ω ⟨A, h4⟩ using into_of_site h4 hh

theorem Rdm.into {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X} {κ : X → Measure HField} {B : HField → Steps}
    {f : HField → HField} (h : Rdm P (dual K) old κ B f) (hK : 4 < K) (hG : ∀ᵐ g ∂P, (B g).permits (dual K) tipPlan) (hh : ∀ᵐ g ∂P, Hgh K (B g)) :
    ∀ᵐ g ∂P, Into (wks K (B g) (f g)).1 (wks K (B g) (f g)).2 := by
  have hW := h.wks_aem hK hG
  exact h.transfer (G := fun b => b.permits (dual K) tipPlan ∧ Hgh K b) (q := fun b ω => Into (wks K b ω).1 (wks K b ω).2) (hG.and hh)
    (fun b hb hp => into_fixed hK hb hp.1 hp.2) ((N47_2FinLaw.um_into (X := Curve × Curve) measurable_fst measurable_snd).pre hW)

/-! ### The data of a copy near its source -/

variable {a : Arrival} {i : ℕ}

theorem imR_cont (hg : gapV a i ≠ 0) : ContinuousAt (imR a i) 0 := by
  unfold imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; fun_prop
  · simp only [ite_eq_right hi]
    exact ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) (by simpa using hg)).add continuousAt_const

theorem imR_zero : imR a i 0 = srcV a i := by unfold imR; split_ifs <;> simp

theorem imR_sign {y : ℝ} (hy : |y| < |gapV a i|) : 0 < y → srcV a i < imR a i y := fun h => by
  unfold imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; linarith
  · simp only [ite_eq_right hi]
    rcases lt_or_ge (gapV a i) 0 with h1 | h1
    · rw [abs_of_neg h1, abs_of_pos h] at hy
      have := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h) (by linarith : gapV a i + y < 0)
      linarith
    · rw [abs_of_nonneg h1, abs_of_pos h] at hy
      have := div_pos (mul_pos (h.trans hy) h) (by linarith : 0 < gapV a i + y)
      linarith

theorem imR_sign' {y : ℝ} (hy : |y| < |gapV a i|) : y < 0 → imR a i y < srcV a i := fun h => by
  unfold imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; linarith
  · simp only [ite_eq_right hi]
    rcases lt_or_ge (gapV a i) 0 with h1 | h1
    · rw [abs_of_neg h1, abs_of_neg h] at hy
      have := div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h) (by linarith : gapV a i + y < 0)
      linarith
    · rw [abs_of_nonneg h1, abs_of_neg h] at hy
      have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < gapV a i) h) (by linarith : 0 < gapV a i + y)
      linarith

theorem turnN_near {y : ℝ} (hy : |y| < |gapV a i|) : turnN a i y = turnV a i := by
  unfold turnN
  have h1 : ¬ (gapV a i < 0 ∧ 0 < y + gapV a i) := fun ⟨h, h'⟩ => by rw [abs_of_neg h] at hy; linarith [le_abs_self y]
  have h2 : ¬ (0 < gapV a i ∧ y + gapV a i < 0) := fun ⟨h, h'⟩ => by rw [abs_of_pos h] at hy; linarith [neg_abs_le y]
  simp only [ite_eq_right h1, ite_eq_right h2, ite_self, add_zero]

/-- Rational points near the source. -/
theorem near_rat (hg : gapV a i ≠ 0) {l r : ℝ} (h : srcV a i ∈ Ioo l r) (s : Side) : ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ (q : ℝ) ∉ (stp a i).changes ∧
    |(q : ℝ)| < |gapV a i| ∧ imR a i q ∈ Ioo l r := by
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), |y| < |gapV a i| ∧ imR a i y ∈ Ioo l r := by
    refine ((continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by rw [abs_zero]; exact abs_pos.2 hg))).and ?_
    refine (imR_cont hg).eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [imR_zero]; exact h
  have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), y ∉ ((stp a i).changes : Set ℝ) \ {0} :=
    ((Finset.finite_toSet _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have h4 : ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ |(q : ℝ)| < ε := by
    cases s
    · obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show -ε < 0 by linarith)
      refine ⟨q, by show 0 < (-1 : ℝ) * q; linarith, ?_⟩
      rw [abs_of_neg (by exact_mod_cast q2)]; linarith
    · obtain ⟨q, q1, q2⟩ := exists_rat_btwn hε
      refine ⟨q, by show 0 < (1 : ℝ) * q; linarith, ?_⟩
      rwa [abs_of_pos q1]
  obtain ⟨q, q1, q2⟩ := h4
  obtain ⟨⟨h5, h6⟩, h7⟩ := h3 (show dist (q : ℝ) 0 < ε by rwa [Real.dist_eq, sub_zero])
  have hq0 : (q : ℝ) ≠ 0 := fun h => by
    have : 0 < s.sign * (q : ℝ) := q1
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  exact ⟨q, q1, fun h => h7 ⟨h, hq0⟩, h5, h6⟩

/-- **The data of a copy near its source.** -/
theorem stp_hgh (hK : narrow K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0)
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo (-lam a.k - period a.k / 2) (lam a.k)) : Hgh K (stp a i) := by
  obtain ⟨h1, h2, -, -⟩ := N64_4Fin.per_facts hK
  have hl := N64_4Fin.lam_dual hK
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have ht' : a.θ * chi a.k = -(period a.k / 4) := by
    rw [hθ]; unfold Side.θ period; simp [Side.sign]; ring
  rw [← hk] at hl h1 h2
  have hval : ∀ q : ℝ, q ∉ (stp a i).changes → |q| < |gapV a i| →
      (stp a i).value q = a.slitData.value (imR a i q) - turnV a i * period a.k + period a.k / 4 ∧ imR a i q ∉ a.slitData.changes := fun q hq hq' => by
    have hf := (fin_off hq).1
    refine ⟨?_, fun h => hq (stp_changes hg hf h)⟩
    rw [stp_val hg hf, turnN_near hq', ht']; ring
  by_cases h0 : i = 0
  · -- the first copy, at the seam
    have hs : srcV a i = a.seam := ite_eq_left h0
    obtain ⟨q, q1, q2, q3, q4⟩ := near_rat hg (l := a.port .left) (r := a.port .right) (by rw [hs]; exact hm) .left
    have q1' : (q : ℝ) < 0 := by have : 0 < (-1 : ℝ) * q := q1; linarith
    have q5 := imR_sign' q3 q1'
    rw [hs] at q5
    obtain ⟨e1, e2⟩ := hval q q2 q3
    refine ⟨.left, q, q1, q2, ?_⟩
    have ht : turnV a i = a.index := by unfold turnV; rw [h0]; simp
    rcases slit_cases hz hc e2 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨-, a2⟩ | ⟨a1, -⟩
    · linarith [q4.1]
    · linarith [q4.2]
    · rw [e1, a2, ht, hl]; simp only [Side.sign]; linarith
    · linarith [a1.1]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hiP : period a.k ≤ i * period a.k := by nlinarith
  by_cases hneg : a.index < 0
  · have hs : srcV a i = a.port .right := by unfold srcV; rw [ite_eq_right h0, ite_eq_left hneg]
    obtain ⟨q, q1, q2, q3, q4⟩ := near_rat hg (l := a.seam) (r := a.port .right + 1) (by rw [hs]; exact ⟨hm.2, by linarith⟩) .left
    have q1' : (q : ℝ) < 0 := by have : 0 < (-1 : ℝ) * q := q1; linarith
    have q5 := imR_sign' q3 q1'
    rw [hs] at q5
    obtain ⟨e1, e2⟩ := hval q q2 q3
    refine ⟨.left, q, q1, q2, ?_⟩
    have ht : (turnV a i : ℝ) = a.index + i := by unfold turnV; rw [ite_eq_left hneg]; push_cast; ring
    rcases slit_cases hz hc e2 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨-, a2⟩
    · linarith [q4.1, hm.1]
    · linarith
    · linarith [a1.2, q4.1]
    · rw [e1, a2, ht, hl]; simp only [Side.sign]; nlinarith
  · have hs : srcV a i = a.port .left := by unfold srcV; rw [ite_eq_right h0, ite_eq_right hneg]
    obtain ⟨q, q1, q2, q3, q4⟩ := near_rat hg (l := a.port .left - 1) (r := a.seam) (by rw [hs]; exact ⟨by linarith, hm.1⟩) .right
    have q1' : 0 < (q : ℝ) := by have : 0 < (1 : ℝ) * q := q1; linarith
    have q5 := imR_sign q3 q1'
    rw [hs] at q5
    obtain ⟨e1, e2⟩ := hval q q2 q3
    refine ⟨.right, q, q1, q2, ?_⟩
    have ht : (turnV a i : ℝ) = a.index - i := by unfold turnV; rw [ite_eq_right hneg]; push_cast; ring
    rcases slit_cases hz hc e2 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨-, a2⟩ | ⟨a1, -⟩
    · linarith
    · linarith [q4.2, hm.2]
    · rw [e1, a2, ht, hl]; simp only [Side.sign]; nlinarith
    · linarith [a1.1, q4.2]

end IGBlueprint.Lib.N69_2Fin
