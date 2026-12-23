import IGBlueprint.S28Graph
import IGBlueprint.Lib.N79_1DkfStubEvC
import IGBlueprint.Lib.N79_1DkfStubField
import IGBlueprint.Lib.N79_1DkfFollowAll

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 14 to 685); `set_option maxHeartbeats`
left out, therefore some steps of long proofs stand before them as lemmas. -/

set_option autoImplicit false

section File_MergeFamilies
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- the piece of a raw curve between the parameters `u` and `v` -/
def piece (g : RawCurve) (u v : ℝ) : Curve :=
  Curve.ofFun fun s => g (projIcc 0 1 zero_le_one (u + (v - u) * s))

/-- **Part: the rays of a dense family run into a given ray.** The ray from `z` up to its exit from the disc of radius
`δ` is a curve without pauses in the closed disc; every stretch of it, seen in a smaller disc, is followed from the
parameter `s2` to the parameter `s3` by a ray from a point of the dense family `Z`. -/
def RaysMerge (p : PairParameters) (L : CircleWord → Measure DiskPair) : Prop :=
  ∀ (w x : ℝ), x ∈ Ioo 0 (2 * π) → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
  ∀ (z c : ℂ) (δ η ε β : ℚ), ratPoint c → δ < η → η < ε → Metric.ball c ε ⊆ Ω → z ∈ Metric.ball c δ →
  (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
  ∀ᵐ y ∂L (gapWord p w x), ∃ g : RawCurve,
    Curve.ofRaw g = diskRay p ((gapWord p w x).strength p.q) β (win (Metric.ball c δ)) (win (Metric.ball c η))
      (win (Metric.ball c ε)) z y.2 ∧
    (∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, g t = g a) ∧
    (∀ u : unitInterval, g u ∈ pt '' Metric.closedBall c δ) ∧
    ∀ (s1 s2 s3 : ℚ), 0 ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ 1 → ∀ (c₀ : ℂ) (r₀ : ℚ), ratPoint c₀ →
      Metric.ball c₀ r₀ ⊆ Metric.ball c η →
      (∀ u : unitInterval, (u : ℝ) ∈ Icc (s1 : ℝ) s3 → g u ∈ pt '' Metric.ball c₀ r₀) →
      ∃ (m : ℕ) (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' ∧ δ' < η' ∧ η' < ε' ∧
        Metric.ball c' ε' ⊆ Metric.ball c₀ r₀ ∧ Z m ∈ Metric.ball c' δ' ∧
        (piece g s2 s3).subarc (diskRay p ((gapWord p w x).strength p.q) β (win (Metric.ball c' δ'))
          (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (Z m) y.2)

/-- The radial path of a coupling with one force point lives for ever, has a continuous tip and generates at every
time. -/
theorem ae_radial_facts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w x : ℝ) (hx : x ∈ Ioo 0 (2 * π)) :
    ∀ᵐ y ∂L (gapWord p w x), y.1.life = ⊤ ∧ y.1.valid ∧ IGBlueprint.Lib.N23_1Fin.AllGen y.1.W := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxI : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  have ho : (gapWord p w x).ordered := by
    let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · rw [gapWord_gap, gapWord_gap]
    · rw [gapWord_gap]; exact hxI
  have hfst := (hL.2 _ ho).1.1
  have hx' : w + x - 2 * π + 2 * π - w = x := by ring
  have hmap := IGBlueprint.Lib.N28_1Fin.radial_reciprocal_map (q := p.q) (ρ := p.ρ)
    (μ := 0 / Real.sqrt p.q) (w := w) (v := w + x - 2 * π) hρ (by rw [hx']; exact hxI)
  rw [hx'] at hmap
  have h1 := IGBlueprint.Lib.ChartInst.ae_valid_radial (q := p.q) (ρ := p.ρ) (μ := 0 / Real.sqrt p.q) (w := w)
    hq hρ hxI
  have h2 := IGBlueprint.Lib.N23_1Fin.ae_allGen (q := p.q) (ρ := p.ρ) (μ := 0 / Real.sqrt p.q) (w := w)
    (x := x) hq hρ hxI
  have h3 : ∀ᵐ r ∂OneRadial p.q p.ρ (0 / Real.sqrt p.q) w x,
      r.life = ⊤ ∧ r.valid ∧ IGBlueprint.Lib.N23_1Fin.AllGen r.W := by
    filter_upwards [h1, h2] with r hr1 hr2 using ⟨hr1.1, hr1.2, hr2⟩
  rw [← hmap] at h3
  have h4 := ae_of_ae_map (IGBlueprint.Lib.N20_1R.measurable_Sh _).aemeasurable h3
  change ∀ᵐ r ∂radial p.q (0 / Real.sqrt p.q) (gapWord p w x),
    r.life = ⊤ ∧ r.valid ∧ IGBlueprint.Lib.N23_1Fin.AllGen r.W at h4
  rw [← hfst] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- A curve without pauses which is a subarc of a curve without pauses is a stretch of it, after a change of
parameter. -/
theorem stretch_of_subarc (g : RawCurve) (hg : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, g t = g a)
    (f : RawCurve) (hf : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, f t = f a)
    (h : (Curve.ofRaw f).subarc (Curve.ofRaw g)) :
    ∃ u v : unitInterval, u < v ∧ ∃ φ : unitInterval ≃o unitInterval, ∀ t : unitInterval,
      g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * φ t)) = f t := by
  obtain ⟨p, hp, q, hq, he⟩ := h
  have hg' : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, g x ≠ g a := by
    intro a b hab
    have := hg a b hab
    push Not at this
    exact this
  obtain ⟨hcl, hmono⟩ := IGBlueprint.Lib.N30_1RawClock.strictMono_Phi_of_no_constant hg'
  have hqI : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  obtain ⟨u, hu⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj g hcl ⟨p, hp⟩
  obtain ⟨v, hv⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj g hcl ⟨q, hqI⟩
  have hrun : ∀ a : unitInterval, (Curve.ofRaw g).run ((IGBlueprint.Lib.N4_3Rep.Phi g a : unitInterval) : ℝ) = g a := by
    intro a
    rw [IGBlueprint.Lib.N1_2.run_eq_rep]
    exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hcl a
  set F : ℝ → Sph := fun s => (Curve.ofRaw g).run (p + (q - p) * s) with hF
  have hpart : Curve.ofFun F = Curve.ofRaw f := he
  have hrunc : Continuous (Curve.ofRaw g).run := by
    have e : (Curve.ofRaw g).run = fun s => (Curve.ofRaw g).rep (projIcc 0 1 zero_le_one s) := by
      funext s
      unfold Curve.run
      split_ifs with h1 h2
      · rw [projIcc_of_mem _ h1]
      · rw [projIcc_of_le_left _ h2.le]; rfl
      · have h3 : (1 : ℝ) ≤ s := by
          by_contra h4
          exact h1 ⟨not_lt.1 h2, (not_le.1 h4).le⟩
        rw [projIcc_of_right_le _ h3]; rfl
    rw [e]
    exact (Curve.ofRaw g).rep.continuous.comp continuous_projIcc
  have hFc : Continuous F := hrunc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hpq : p < q := by
    rcases hq.1.lt_or_eq with h | h
    · exact h
    exfalso
    have hFk : ∀ s, F s = (Curve.ofRaw g).run p := fun s => by simp only [hF, ← h, sub_self, zero_mul, add_zero]
    let K : RawCurve := ContinuousMap.const _ ((Curve.ofRaw g).run p)
    have h1 : Curve.ofRaw K = Curve.ofRaw f := by
      rw [← hpart, ← IGBlueprint.Lib.N5_2.ofFun_raw K]
      exact IGBlueprint.Lib.N5_2.ofFun_congr fun s _ => (hFk s).symm
    have h2 := IGBlueprint.Lib.N4_1.range_subset_of_matchCost
      (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h1.symm)
    refine hf 0 1 (by norm_num) fun t _ => ?_
    have h3 : ∀ a, f a = (Curve.ofRaw g).run p := by
      intro a
      obtain ⟨b, hb⟩ := h2 (mem_range_self a)
      exact hb.symm
    rw [h3 t, h3 0]
  have huv : u < v := by
    rw [← hmono.lt_iff_lt, hu, hv]
    exact hpq
  have huv' : (u : ℝ) < v := huv
  have haff : ∀ s ∈ unitInterval, (u : ℝ) + ((v : ℝ) - u) * s ∈ unitInterval := by
    intro s hs
    have h1 := u.2.1
    have h2 := v.2.2
    constructor <;> nlinarith [hs.1, hs.2]
  let G : RawCurve := ⟨fun s => g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * s)),
    g.continuous.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hG : Curve.ofRaw G = Curve.ofRaw f := by
    rw [← hpart, ← IGBlueprint.Lib.N5_2.ofFun_raw G]
    set τ : ℝ → ℝ := fun s =>
      (((IGBlueprint.Lib.N4_3Rep.Phi g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * s)) : unitInterval) : ℝ)
        - p) / (q - p) with hτ
    have hτm : Monotone τ := by
      intro s s' hs
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (sub_pos.2 hpq).le
      exact hmono.monotone (monotone_projIcc zero_le_one (by nlinarith))
    have hτc : Continuous τ := by
      refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
      exact continuous_subtype_val.comp ((IGBlueprint.Lib.N27_1.CurveSplit.continuous_Phi g).comp
        (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))))
    have hτ0 : τ 0 = 0 := by
      simp only [hτ, mul_zero, add_zero, projIcc_val, hu, sub_self, zero_div]
    have hτ1 : τ 1 = 1 := by
      have e : (u : ℝ) + ((v : ℝ) - u) * 1 = v := by ring
      simp only [hτ, e, projIcc_val, hv]
      exact div_self (sub_pos.2 hpq).ne'
    have hτI : ∀ s ∈ unitInterval, τ s ∈ unitInterval := fun s hs =>
      ⟨hτ0 ▸ hτm hs.1, hτ1 ▸ hτm hs.2⟩
    rw [← IGBlueprint.Lib.N5_2.ofFun_comp hFc.continuousOn hτI hτc.continuousOn (hτm.monotoneOn _) hτ0 hτ1]
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun s hs => ?_
    change g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ))) = F (τ s)
    rw [projIcc_of_mem zero_le_one hs]
    have e : p + (q - p) * τ s =
        ((IGBlueprint.Lib.N4_3Rep.Phi g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * s)) : unitInterval) : ℝ) := by
      simp only [hτ]
      rw [mul_div_cancel₀ _ (sub_pos.2 hpq).ne']
      ring
    simp only [hF, e, hrun]
  have hGn : ∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, G t = G a := by
    intro a b hab hc
    let A : unitInterval := ⟨(u : ℝ) + ((v : ℝ) - u) * a, haff _ a.2⟩
    let B : unitInterval := ⟨(u : ℝ) + ((v : ℝ) - u) * b, haff _ b.2⟩
    have hAB : A < B := by
      change (u : ℝ) + ((v : ℝ) - u) * a < (u : ℝ) + ((v : ℝ) - u) * b
      have : (a : ℝ) < b := hab
      nlinarith
    refine hg A B hAB fun s hs => ?_
    have h1 : (u : ℝ) + ((v : ℝ) - u) * a ≤ s := hs.1
    have h2 : (s : ℝ) ≤ (u : ℝ) + ((v : ℝ) - u) * b := hs.2
    have hd : (0 : ℝ) < (v : ℝ) - u := sub_pos.2 huv'
    let t : unitInterval := projIcc 0 1 zero_le_one (((s : ℝ) - u) / ((v : ℝ) - u))
    have ht1 : (a : ℝ) ≤ ((s : ℝ) - u) / ((v : ℝ) - u) := by rw [le_div_iff₀ hd]; nlinarith
    have ht2 : ((s : ℝ) - u) / ((v : ℝ) - u) ≤ b := by rw [div_le_iff₀ hd]; nlinarith
    have ht : (t : ℝ) = ((s : ℝ) - u) / ((v : ℝ) - u) := by
      simp only [t, projIcc_of_mem zero_le_one (show ((s : ℝ) - u) / ((v : ℝ) - u) ∈ Icc (0 : ℝ) 1 from
        ⟨a.2.1.trans ht1, ht2.trans b.2.2⟩)]
    have h3 := hc t ⟨show (a : ℝ) ≤ t by rw [ht]; exact ht1, show (t : ℝ) ≤ b by rw [ht]; exact ht2⟩
    have e1 : G t = g s := by
      change g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * t)) = g s
      rw [ht, mul_div_cancel₀ _ hd.ne', add_sub_cancel, projIcc_val]
    have e2 : G a = g A := by
      change g (projIcc 0 1 zero_le_one (A : ℝ)) = g A
      rw [projIcc_val]
    rw [e1, e2] at h3
    exact h3
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq hG.symm) hf hGn
  exact ⟨u, v, huv, φ, hφ⟩

theorem countable_ratPoint : {c : ℂ | ratPoint c}.Countable := by
  refine (countable_range fun a : ℚ × ℚ => (a.1 : ℂ) + (a.2 : ℂ) * Complex.I).mono ?_
  rintro c ⟨x, y, rfl⟩
  exact ⟨(x, y), rfl⟩

/-- the following of a radial path by the curves of a family, the curves being given -/
def FollowedBy (Ω : Set ℂ) (Z : ℕ → ℂ) (R : ℕ → ℂ → ℚ → ℚ → ℚ → ℚ → Curve) (r : Radial) : Prop :=
  ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ Ω → ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc (R n c δ η ε β)

/-- A run of the radial path without pauses (step of `followedBy_of_merge`). -/
theorem run_no_pause (r : Radial) (hlife : r.life = ⊤) (hval : r.valid) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    {α α' : unitInterval} (hαα : α < α') : ¬ ∀ s ∈ Icc α α', pt (radialTip r.W (a + (b - a) * ((s : unitInterval) : ℝ)).toNNReal) =
      pt (radialTip r.W (a + (b - a) * (α : ℝ)).toNNReal) := by
  intro hc'
  have hαα' : (α : ℝ) < α' := hαα
  have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ a + (b - a) * s := fun s hs => by
    nlinarith [mul_nonneg (sub_pos.2 hab).le hs]
  have hlt : (a + (b - a) * (α : ℝ)).toNNReal < (a + (b - a) * (α' : ℝ)).toNNReal := by
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (h0 _ α.2.1)]
    nlinarith [mul_lt_mul_of_pos_left hαα' (sub_pos.2 hab)]
  obtain ⟨s, hs, hne⟩ := IGBlueprint.Lib.N36_3.tip_not_const hlife hval hlt
  apply hne
  have h1 : a + (b - a) * (α : ℝ) ≤ s := by
    have := NNReal.coe_le_coe.2 hs.1
    rwa [Real.coe_toNNReal _ (h0 _ α.2.1)] at this
  have h2 : (s : ℝ) ≤ a + (b - a) * (α' : ℝ) := by
    have := NNReal.coe_le_coe.2 hs.2
    rwa [Real.coe_toNNReal _ (h0 _ α'.2.1)] at this
  have hd : 0 < b - a := sub_pos.2 hab
  have hk1 : (α : ℝ) ≤ ((s : ℝ) - a) / (b - a) := by rw [le_div_iff₀ hd]; nlinarith
  have hk2 : ((s : ℝ) - a) / (b - a) ≤ α' := by rw [div_le_iff₀ hd]; nlinarith
  let k : unitInterval := ⟨((s : ℝ) - a) / (b - a), α.2.1.trans hk1, hk2.trans α'.2.2⟩
  have h3 := hc' k ⟨hk1, hk2⟩
  have ek : a + (b - a) * (k : ℝ) = s := by
    change a + (b - a) * (((s : ℝ) - a) / (b - a)) = s
    rw [mul_div_cancel₀ _ hd.ne']; ring
  change pt (radialTip r.W (a + (b - a) * (k : ℝ)).toNNReal) =
    pt (radialTip r.W (a + (b - a) * (α : ℝ)).toNNReal) at h3
  rw [ek, Real.toNNReal_coe] at h3
  exact OnePoint.coe_injective h3

/-- A run between two parameters is a piece of the curve on which it lies (step of `followedBy_of_merge`). -/
theorem run_piece {G : ℝ → Sph} {g : RawCurve} {a b u v s2 s3 : ℝ} (φ : unitInterval ≃o unitInterval) (hd : 0 < v - u) (h23' : s2 < s3)
    (hφ : ∀ t : unitInterval, g (projIcc 0 1 zero_le_one (u + (v - u) * φ t)) = G (a + (b - a) * (t : ℝ))) {α α' : unitInterval}
    (hφα : u + (v - u) * φ α = s2) (hφα' : u + (v - u) * φ α' = s3) (hαα : (α : ℝ) < α') :
    (Curve.ofFun fun k => G (a + (b - a) * (α : ℝ) + (a + (b - a) * (α' : ℝ) - (a + (b - a) * (α : ℝ))) * k)) = piece g s2 s3 := by
  set F : ℝ → Sph := fun k => g (projIcc 0 1 zero_le_one (s2 + (s3 - s2) * k)) with hF
  have hFc : Continuous F := g.continuous.comp (continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  let m1 : ℝ → unitInterval := fun k => projIcc 0 1 zero_le_one ((α : ℝ) + ((α' : ℝ) - α) * k)
  set τ : ℝ → ℝ := fun k => (u + (v - u) * (φ (m1 k) : ℝ) - s2) / (s3 - s2) with hτ
  have hm1 : Monotone m1 := fun k k' h => monotone_projIcc zero_le_one (by nlinarith)
  have hτm : Monotone τ := by
    intro k k' h
    refine div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ hd.le) _) _) (sub_pos.2 h23').le
    exact φ.monotone (hm1 h)
  have hτc : Continuous τ := by
    refine Continuous.div_const (Continuous.sub (continuous_const.add (continuous_const.mul ?_))
      continuous_const) _
    exact continuous_subtype_val.comp (φ.continuous.comp
      (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))))
  have m10 : m1 0 = α := by simp only [m1, mul_zero, add_zero, projIcc_val]
  have m11 : m1 1 = α' := by
    have e : (α : ℝ) + ((α' : ℝ) - α) * 1 = α' := by ring
    simp only [m1, e, projIcc_val]
  have hτ0 : τ 0 = 0 := by simp only [hτ, m10, hφα, sub_self, zero_div]
  have hτ1 : τ 1 = 1 := by
    simp only [hτ, m11, hφα']
    exact div_self (sub_pos.2 h23').ne'
  have hτI : ∀ k ∈ unitInterval, τ k ∈ unitInterval := fun k hk =>
    ⟨hτ0 ▸ hτm hk.1, hτ1 ▸ hτm hk.2⟩
  change _ = Curve.ofFun F
  rw [← IGBlueprint.Lib.N5_2.ofFun_comp hFc.continuousOn hτI hτc.continuousOn (hτm.monotoneOn _) hτ0 hτ1]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun k hk => ?_
  have hzI : (α : ℝ) + ((α' : ℝ) - α) * k ∈ unitInterval := by
    constructor
    · nlinarith [α.2.1, hk.1, hαα]
    · nlinarith [α'.2.2, hk.2, hαα]
  have em : (m1 k : ℝ) = (α : ℝ) + ((α' : ℝ) - α) * k := by
    simp only [m1, projIcc_of_mem zero_le_one hzI]
  have es : s2 + (s3 - s2) * τ k = u + (v - u) * (φ (m1 k) : ℝ) := by
    simp only [hτ]
    rw [mul_div_cancel₀ _ (sub_pos.2 h23').ne']; ring
  change _ = g (projIcc 0 1 zero_le_one (s2 + (s3 - s2) * τ k))
  rw [es, hφ (m1 k)]
  change _ = G (a + (b - a) * (m1 k : ℝ))
  have et : a + (b - a) * (α : ℝ) + (a + (b - a) * (α' : ℝ) - (a + (b - a) * (α : ℝ))) * k = a + (b - a) * (m1 k : ℝ) := by
    rw [em]; ring
  rw [et]

/-- A rational point near a point (step of `followedBy_of_merge`). -/
theorem ratPoint_near (T : ℂ) {r₁ : ℝ} (hr₁ : 0 < r₁) : ∃ c₀ : ℂ, ratPoint c₀ ∧ dist c₀ T < r₁ / 4 := by
  have hr8 : (0 : ℝ) < r₁ / 8 := by positivity
  obtain ⟨x1, hx1, hx1'⟩ := exists_rat_btwn (show T.re - r₁ / 8 < T.re + r₁ / 8 by linarith)
  obtain ⟨x2, hx2, hx2'⟩ := exists_rat_btwn (show T.im - r₁ / 8 < T.im + r₁ / 8 by linarith)
  refine ⟨(x1 : ℂ) + (x2 : ℂ) * Complex.I, ⟨x1, x2, rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  have h1 : |((x1 : ℂ) + (x2 : ℂ) * Complex.I - T).re| < r₁ / 8 := by
    have : ((x1 : ℂ) + (x2 : ℂ) * Complex.I - T).re = (x1 : ℝ) - T.re := by simp
    rw [this, abs_lt]; constructor <;> linarith
  have h2 : |((x1 : ℂ) + (x2 : ℂ) * Complex.I - T).im| < r₁ / 8 := by
    have : ((x1 : ℂ) + (x2 : ℂ) * Complex.I - T).im = (x2 : ℝ) - T.im := by simp
    rw [this, abs_lt]; constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- The times of the run at which it is on the piece from `s2` to `s3` (step of `followedBy_of_merge`). -/
theorem run_times {G : ℝ → Sph} {g : RawCurve} {a b t s2 s3 : ℝ} {u v t₀ : unitInterval} (φ : unitInterval ≃o unitInterval) (hba : 0 < b - a)
    (hd : 0 < (v : ℝ) - u) (h23' : s2 < s3)
    (hφ : ∀ t : unitInterval, g (projIcc 0 1 zero_le_one ((u : ℝ) + ((v : ℝ) - u) * φ t)) = G (a + (b - a) * (t : ℝ)))
    (hus2 : (u : ℝ) < s2) (h2σ : s2 < (u : ℝ) + ((v : ℝ) - u) * φ t₀) (hσ3 : (u : ℝ) + ((v : ℝ) - u) * φ t₀ < s3) (hs3v : s3 < v)
    (ht₀ : (t₀ : ℝ) = (t - a) / (b - a)) :
    ∃ a' b' : ℝ, a < a' ∧ a' < t ∧ t < b' ∧ b' ≤ b ∧ (Curve.ofFun fun k => G (a' + (b' - a') * k)) = piece g s2 s3 := by
  have hs2I : (s2 - u) / ((v : ℝ) - u) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩
  have hs3I : (s3 - u) / ((v : ℝ) - u) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩
  set α := φ.symm ⟨_, hs2I⟩ with hα
  set α' := φ.symm ⟨_, hs3I⟩ with hα'
  have hφα : (u : ℝ) + ((v : ℝ) - u) * φ α = s2 := by
    rw [hα, φ.apply_symm_apply]
    change (u : ℝ) + ((v : ℝ) - u) * ((s2 - u) / ((v : ℝ) - u)) = s2
    rw [mul_div_cancel₀ _ hd.ne']; ring
  have hφα' : (u : ℝ) + ((v : ℝ) - u) * φ α' = s3 := by
    rw [hα', φ.apply_symm_apply]
    change (u : ℝ) + ((v : ℝ) - u) * ((s3 - u) / ((v : ℝ) - u)) = s3
    rw [mul_div_cancel₀ _ hd.ne']; ring
  have hlt : ∀ k k' : unitInterval, (u : ℝ) + ((v : ℝ) - u) * φ k < (u : ℝ) + ((v : ℝ) - u) * φ k' → k < k' := by
    intro k k' h
    have h' : (φ k : ℝ) < φ k' := by
      by_contra hc'
      exact absurd h (not_lt.2 (by nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc') hd.le]))
    exact φ.lt_iff_lt.1 h'
  have hαt : α < t₀ := hlt _ _ (by rw [hφα]; exact h2σ)
  have htα : t₀ < α' := hlt _ _ (by rw [hφα']; exact hσ3)
  have h0α : (0 : unitInterval) < α := hlt _ _ (by rw [hφα, show φ 0 = 0 from φ.map_bot]; simpa using hus2)
  have hαt' : (α : ℝ) < (t - a) / (b - a) := ht₀ ▸ hαt
  have htα' : (t - a) / (b - a) < (α' : ℝ) := ht₀ ▸ htα
  set a' : ℝ := a + (b - a) * (α : ℝ) with ha'
  set b' : ℝ := a + (b - a) * (α' : ℝ) with hb'
  have haa' : a < a' := by
    have h : (0 : ℝ) < α := h0α
    nlinarith [mul_pos hba h]
  have ha't : a' < t := by
    have h := mul_lt_mul_of_pos_left hαt' hba
    rw [mul_div_cancel₀ _ hba.ne'] at h
    linarith
  have htb' : t < b' := by
    have h := mul_lt_mul_of_pos_left htα' hba
    rw [mul_div_cancel₀ _ hba.ne'] at h
    linarith
  have hb'b : b' ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left α'.2.2 hba.le]
  exact ⟨a', b', haa', ha't, htb', hb'b, run_piece φ hd h23' hφ hφα hφα' (hαt'.trans htα')⟩

/-- The angle at the later start of the run (step of `followedBy_of_merge`). -/
theorem run_angle {P : ℝ≥0 → ℂ} {t : ℝ≥0} {e e' σ₀ a a' β : ℝ} (heσ : e' ≤ σ₀) (he'e : e' ≤ e / 4)
    (hσ : ∀ ⦃x : ℝ≥0⦄, dist x t < σ₀ → dist (P x) (P t) < min e 1 / 4) (ha0 : 0 < a) (hat : a < t) (hea : (t : ℝ) - e' < a)
    (he0 : 0 < e') (haa' : a < a') (ha't : a' < t) (hβ : |β - (P a.toNNReal).re| < e') : |β - (P a'.toNNReal).re| < e := by
  have hcl : ∀ v₁ : ℝ, a ≤ v₁ → v₁ ≤ t → dist (P v₁.toNNReal) (P t) < min e 1 / 4 := by
    intro v₁ h1 h2
    refine hσ ?_
    have hr0 : 0 ≤ v₁ := ha0.le.trans h1
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_sub_lt_iff]
    have h3 : e' ≤ σ₀ := heσ
    constructor <;> linarith
  have h1 := hcl a le_rfl hat.le
  have h2 := hcl a' haa'.le ha't.le
  have h3 : dist (P a.toNNReal) (P a'.toNNReal) < e / 2 := by
    have h4 : min e 1 ≤ e := min_le_left _ _
    have h5 := dist_triangle_right (P a.toNNReal) (P a'.toNNReal)
      (P t)
    linarith
  have h6 : |(P a.toNNReal).re - (P a'.toNNReal).re| < e / 2 := by
    rw [← Complex.sub_re]
    rw [Complex.dist_eq] at h3
    exact (Complex.abs_re_le_norm _).trans_lt h3
  have h7 := abs_sub_le (β : ℝ) (P a.toNNReal).re (P a'.toNNReal).re
  change |(β : ℝ) - (P a'.toNNReal).re| < e
  have h8 : |(β : ℝ) - (P a.toNNReal).re| < e' := hβ
  linarith

/-- **The deterministic step.** If a path is followed by one family and the rays of that family run into those of a
second one, then the path is followed by the second one. -/
theorem followedBy_of_merge (r : Radial) (hlife : r.life = ⊤) (hval : r.valid)
    (hAG : IGBlueprint.Lib.N23_1Fin.AllGen r.W) (D₀ Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D₀)
    (Z₀ Z : ℕ → ℂ) (R₀ R : ℕ → ℂ → ℚ → ℚ → ℚ → ℚ → Curve) (hf : FollowedBy D₀ Z₀ R₀ r)
    (hmy : ∀ (n : ℕ) (c : ℂ) (δ η ε β : ℚ), ratPoint c → δ < η → η < ε → Metric.ball c ε ⊆ Ω →
      Z₀ n ∈ Metric.ball c δ → (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
      ∃ g : RawCurve, Curve.ofRaw g = R₀ n c δ η ε β ∧
        (∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, g t = g a) ∧
        (∀ u : unitInterval, g u ∈ pt '' Metric.closedBall c δ) ∧
        ∀ (s1 s2 s3 : ℚ), 0 ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ 1 → ∀ (c₀ : ℂ) (r₀ : ℚ), ratPoint c₀ →
          Metric.ball c₀ r₀ ⊆ Metric.ball c η →
          (∀ u : unitInterval, (u : ℝ) ∈ Icc (s1 : ℝ) s3 → g u ∈ pt '' Metric.ball c₀ r₀) →
          ∃ (m : ℕ) (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' ∧ δ' < η' ∧ η' < ε' ∧
            Metric.ball c' ε' ⊆ Metric.ball c₀ r₀ ∧ Z m ∈ Metric.ball c' δ' ∧
            (piece g s2 s3).subarc (R m c' δ' η' ε' β)) :
    FollowedBy Ω Z R r := by
  intro t ht htΩ N hN e he
  have htip : Continuous (radialTip r.W) := by
    have h := hval.1
    have e : {s : ℝ≥0 | (s : ℝ≥0∞) < r.life} = univ := by
      ext s; simp [hlife]
    rw [e, continuousOn_univ] at h
    exact h
  have hcov := IGBlueprint.Lib.N23_1Fin.continuous_coverTip hAG
  have he4 : (0 : ℝ) < min e 1 / 4 := by positivity
  obtain ⟨σ₀, hσ₀, hσ⟩ := Metric.continuousAt_iff.1 (hcov.continuousAt (x := t)) _ he4
  set e' := min (min e 1 / 4) σ₀ with he'
  have he'0 : 0 < e' := lt_min he4 hσ₀
  have he'e : e' ≤ e / 4 := (min_le_left _ _).trans (by gcongr; exact min_le_left _ _)
  obtain ⟨n, c, δ, η, ε, β, a, b, hc, hδη, hηε, hball, hZn, ha0, hat, htb, hea, hbe, hβ, hhalf, hsub⟩ :=
    hf t ht (hΩD htΩ) (N ∩ Ω) (inter_mem hN (hΩ.mem_nhds htΩ)) e' he'0
  have hballΩ : Metric.ball c (ε : ℝ) ⊆ Ω := fun z hz => (hball hz).1.2
  obtain ⟨g, hg, hgn, hgδ, hgm⟩ := hmy n c δ η ε β hc hδη hηε hballΩ hZn hhalf
  have hab : a < b := hat.trans htb
  set f : RawCurve := ⟨fun s => pt (radialTip r.W (a + (b - a) * (s : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (htip.comp (continuous_real_toNNReal.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))))⟩ with hf_def
  have hfn : ∀ α α' : unitInterval, α < α' → ¬ ∀ s ∈ Icc α α', f s = f α := fun α α' h =>
    run_no_pause r hlife hval ha0.le hab h
  have hfsub : (Curve.ofRaw f).subarc (Curve.ofRaw g) := by
    have e1 : (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)) = Curve.ofRaw f := by
      rw [← IGBlueprint.Lib.N5_2.ofFun_raw f]
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun s hs => ?_
      change _ = pt (radialTip r.W (a + (b - a) * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)).toNNReal)
      rw [projIcc_of_mem zero_le_one hs]
    rw [← e1, hg]
    exact hsub
  obtain ⟨u, v, huv, φ, hφ⟩ := stretch_of_subarc g hgn f hfn hfsub
  have huv' : (u : ℝ) < v := huv
  have hd : (0 : ℝ) < (v : ℝ) - u := sub_pos.2 huv'
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hφ1 : φ 1 = 1 := φ.map_top
  have hba : 0 < b - a := sub_pos.2 hab
  have ht0 : ((t : ℝ) - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hat) hba, by rw [div_lt_one hba]; linarith⟩
  let t₀ : unitInterval := ⟨((t : ℝ) - a) / (b - a), ht0.1.le, ht0.2.le⟩
  have hφt0 : (0 : ℝ) < φ t₀ := by
    have h : φ 0 < φ t₀ := φ.strictMono (show (0 : ℝ) < t₀ from ht0.1)
    rw [hφ0] at h; exact h
  have hφt1 : (φ t₀ : ℝ) < 1 := by
    have h : φ t₀ < φ 1 := φ.strictMono (show (t₀ : ℝ) < 1 from ht0.2)
    rw [hφ1] at h; exact h
  set σ : ℝ := (u : ℝ) + ((v : ℝ) - u) * φ t₀ with hσdef
  have huσ : (u : ℝ) < σ := by nlinarith [mul_pos hd hφt0]
  have hσv : σ < v := by nlinarith [mul_lt_mul_of_pos_left hφt1 hd]
  have hσI : σ ∈ unitInterval := ⟨u.2.1.trans huσ.le, hσv.le.trans v.2.2⟩
  have hft : f t₀ = pt (radialTip r.W t) := by
    have e1 : a + (b - a) * (t₀ : ℝ) = t := by
      change a + (b - a) * (((t : ℝ) - a) / (b - a)) = t
      rw [mul_div_cancel₀ _ hba.ne']; ring
    change pt (radialTip r.W (a + (b - a) * (t₀ : ℝ)).toNNReal) = _
    rw [e1, Real.toNNReal_coe]
  have hgσ : g ⟨σ, hσI⟩ = pt (radialTip r.W t) := by
    have h := hφ t₀
    rw [← hσdef, projIcc_of_mem zero_le_one hσI, hft] at h
    exact h
  set T := radialTip r.W t with hT
  have hTη : T ∈ Metric.ball c (η : ℝ) := by
    obtain ⟨z, hz, hzT⟩ := hgδ ⟨σ, hσI⟩
    rw [hgσ] at hzT
    have hzT' : z = T := OnePoint.coe_injective hzT
    rw [← hzT']
    have hδη' : (δ : ℝ) < η := by exact_mod_cast hδη
    exact Metric.closedBall_subset_ball hδη' hz
  have hηεR : (η : ℝ) ≤ ε := by exact_mod_cast hηε.le
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hN (hΩ.mem_nhds htΩ)) (Metric.isOpen_ball.mem_nhds hTη))
  obtain ⟨c₀, hc₀, hc₀T⟩ := ratPoint_near T hr₁
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_rat_btwn (show r₁ / 4 < r₁ / 2 by linarith)
  have hTc₀ : T ∈ Metric.ball c₀ (r₀ : ℝ) := by
    rw [Metric.mem_ball, dist_comm]; exact hc₀T.trans hr₀
  have hc₀sub : Metric.ball c₀ (r₀ : ℝ) ⊆ Metric.ball T r₁ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    calc dist z T ≤ dist z c₀ + dist c₀ T := dist_triangle _ _ _
      _ < r₁ := by linarith
  have hc₀η : Metric.ball c₀ (r₀ : ℝ) ⊆ Metric.ball c (η : ℝ) := fun z hz => (hr₁sub (hc₀sub hz)).2
  have hopen : IsOpen (g ⁻¹' (pt '' Metric.ball c₀ (r₀ : ℝ))) :=
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage g.continuous
  obtain ⟨d, hd0, hdsub⟩ := Metric.isOpen_iff.1 hopen ⟨σ, hσI⟩ (by
    change g ⟨σ, hσI⟩ ∈ pt '' Metric.ball c₀ (r₀ : ℝ)
    rw [hgσ]; exact ⟨T, hTc₀, rfl⟩)
  obtain ⟨s1, hs1, hs1'⟩ := exists_rat_btwn (show max (u : ℝ) (σ - d) < σ from max_lt huσ (by linarith))
  obtain ⟨s2, hs2, hs2'⟩ := exists_rat_btwn hs1'
  obtain ⟨s3, hs3, hs3'⟩ := exists_rat_btwn (show σ < min (v : ℝ) (σ + d) from lt_min hσv (by linarith))
  have hus1 : (u : ℝ) < s1 := (le_max_left _ _).trans_lt hs1
  have hs3v : (s3 : ℝ) < v := hs3'.trans_le (min_le_left _ _)
  have h01 : 0 ≤ s1 := by exact_mod_cast u.2.1.trans hus1.le
  have h12 : s1 < s2 := by exact_mod_cast hs2
  have h23 : s2 < s3 := by exact_mod_cast hs2'.trans hs3
  have h31 : s3 ≤ 1 := by exact_mod_cast hs3v.le.trans v.2.2
  obtain ⟨m, c', δ', η', ε', hc', hδη', hηε', hsub', hZm, hmerge⟩ :=
    hgm s1 s2 s3 h01 h12 h23 h31 c₀ r₀ hc₀ hc₀η (by
      intro z hz
      refine hdsub ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : σ - d < s1 := (le_max_right _ _).trans_lt hs1
      have h2 : (s3 : ℝ) < σ + d := hs3'.trans_le (min_le_right _ _)
      constructor
      · have := hz.1; change -d < (z : ℝ) - σ; linarith
      · have := hz.2; change (z : ℝ) - σ < d; linarith)
  have hus2 : (u : ℝ) < s2 := hus1.trans (by exact_mod_cast h12)
  have h23' : (s2 : ℝ) < s3 := by exact_mod_cast h23
  obtain ⟨a', b', haa', ha't, htb', hb'b, e1⟩ := run_times (G := fun x => pt (radialTip r.W x.toNNReal)) (t₀ := t₀) φ hba hd h23' hφ hus2
    (hσdef ▸ hs2') (hσdef ▸ hs3) hs3v rfl
  have hsubarc : (Curve.ofFun fun k => pt (radialTip r.W (a' + (b' - a') * k).toNNReal)).subarc
      (R m c' δ' η' ε' β) := by
    rw [show (Curve.ofFun fun k => pt (radialTip r.W (a' + (b' - a') * k).toNNReal)) = piece g s2 s3 from e1]
    exact hmerge
  have htb'' : (t : ℝ) < b := htb
  have hβ' := run_angle (min_le_right _ _) he'e hσ ha0 hat (by linarith) (by linarith) haa' ha't hβ
  refine ⟨m, c', δ', η', ε', β, a', b', hc', hδη', hηε', ?_, hZm, ha0.trans haa', ha't, htb', ?_, ?_, hβ', ?_, hsubarc⟩
  · exact fun z hz => (hr₁sub (hc₀sub (hsub' hz))).1
  · linarith
  · linarith
  · exact fun ζ hζ => hhalf ζ (Metric.ball_subset_ball hηεR (hc₀η (hsub' hζ)))

/-- **One family is enough**, from the merging of the rays. -/
theorem merge_of_parts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hm : RaysMerge p L) : MergeFamilies p L := by
  intro w x hx Z₀ _ hfol Ω hΩ hΩD Z hZ
  have : Countable {c : ℂ // ratPoint c} := countable_ratPoint.to_subtype
  set s := (gapWord p w x).strength p.q with hs
  set R : (ℕ → ℂ) → DiskField → ℕ → ℂ → ℚ → ℚ → ℚ → ℚ → Curve := fun Y φ n c δ η ε β =>
    diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Y n) φ with hR
  have hev : ∀ᵐ y ∂L (gapWord p w x), ∀ (n : ℕ) (c : {c : ℂ // ratPoint c}) (δ η ε β : ℚ),
      δ < η → η < ε → Metric.ball (c : ℂ) ε ⊆ Ω → Z₀ n ∈ Metric.ball (c : ℂ) δ →
      (∀ ζ ∈ Metric.ball (c : ℂ) ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
      ∃ g : RawCurve, Curve.ofRaw g = R Z₀ y.2 n c δ η ε β ∧
        (∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, g t = g a) ∧
        (∀ u : unitInterval, g u ∈ pt '' Metric.closedBall (c : ℂ) δ) ∧
        ∀ (s1 s2 s3 : ℚ), 0 ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ 1 → ∀ (c₀ : ℂ) (r₀ : ℚ), ratPoint c₀ →
          Metric.ball c₀ r₀ ⊆ Metric.ball (c : ℂ) η →
          (∀ u : unitInterval, (u : ℝ) ∈ Icc (s1 : ℝ) s3 → g u ∈ pt '' Metric.ball c₀ r₀) →
          ∃ (m : ℕ) (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' ∧ δ' < η' ∧ η' < ε' ∧
            Metric.ball c' ε' ⊆ Metric.ball c₀ r₀ ∧ Z m ∈ Metric.ball c' δ' ∧
            (piece g s2 s3).subarc (R Z y.2 m c' δ' η' ε' β) := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro n c δ η ε β h1 h2 h3 h4 h5
    exact hm w x hx Ω hΩ hΩD Z hZ (Z₀ n) c δ η ε β c.2 h1 h2 h3 h4 h5
  have hfol' : ∀ᵐ y ∂L (gapWord p w x), FollowedBy (D \ {0}) Z₀ (R Z₀ y.2) y.1 := hfol
  have hgoal : ∀ᵐ y ∂L (gapWord p w x), FollowedBy Ω Z (R Z y.2) y.1 := by
    filter_upwards [hfol', hev, ae_radial_facts p hp L hL w x hx] with y hf hmy hr
    exact followedBy_of_merge y.1 hr.1 hr.2.1 hr.2.2 (D \ {0}) Ω hΩ hΩD Z₀ Z (R Z₀ y.2) (R Z y.2) hf
      fun n c δ η ε β hc => hmy n ⟨c, hc⟩ δ η ε β
  exact hgoal

end IGBlueprint.QLines

/-! ## The merging of the rays is a statement about the zero boundary field in one disc -/

namespace IGBlueprint.QLines

/-- the ray from `z` read from the field in the middle disc -/
def fieldRay (p : PairParameters) (V O U : Window) (z : ℂ) (f : Fld O) : Curve :=
  (Classical.epsilon (AnnularCut.RayVersion p V O U z) (moveField (around O z) z 0 f)).map (translate z)

/-- **Part: merging of the rays of the zero boundary field** in a disc, seen in a smaller disc. -/
def FieldRaysMerge (p : PairParameters) : Prop :=
  ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
  ∀ (z c : ℂ) (δ η ε : ℚ), ratPoint c → δ < η → η < ε → Metric.ball c ε ⊆ Ω → z ∈ Metric.ball c δ →
  ∀ᵐ h ∂(gffLaw (win (Metric.ball c ε)) fun _ => 0).map (restrictField (win (Metric.ball c η))),
  ∃ g : RawCurve,
    Curve.ofRaw g = fieldRay p (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z
      (restrictField (win (Metric.ball c η)) h) ∧
    (∀ a b : unitInterval, a < b → ¬ ∀ t ∈ Icc a b, g t = g a) ∧
    (∀ u : unitInterval, g u ∈ pt '' Metric.closedBall c δ) ∧
    ∀ (s1 s2 s3 : ℚ), 0 ≤ s1 → s1 < s2 → s2 < s3 → s3 ≤ 1 → ∀ (c₀ : ℂ) (r₀ : ℚ), ratPoint c₀ →
      Metric.ball c₀ r₀ ⊆ Metric.ball c η →
      (∀ u : unitInterval, (u : ℝ) ∈ Icc (s1 : ℝ) s3 → g u ∈ pt '' Metric.ball c₀ r₀) →
      ∃ (m : ℕ) (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' ∧ δ' < η' ∧ η' < ε' ∧
        Metric.ball c' ε' ⊆ Metric.ball c₀ r₀ ∧ Z m ∈ Metric.ball c' δ' ∧
        (piece g s2 s3).subarc (fieldRay p (win (Metric.ball c' δ')) (win (Metric.ball c' η'))
          (win (Metric.ball c' ε')) (Z m) (restrictField (win (Metric.ball c' η')) h))

theorem points_ball (c : ℂ) (r : ℝ) : points (win (Metric.ball c r)) = Metric.ball c r :=
  Metric.isOpen_ball.interior_eq

/-- The angle added to the disk field on a half plane is harmonic. -/
theorem harmonic_angle (s β : ℝ) (A : Set ℂ)
    (hA : ∀ ζ ∈ A, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) :
    Harmonic A (fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)))) := by
  intro x hx
  set k := Complex.exp (-(β : ℂ) * Complex.I) with hk
  set G : ℂ → ℂ := fun ζ => (s : ℂ) * ((β : ℂ) * Complex.I + Complex.log (ζ * k)) with hG
  have e : (fun ζ => s * (β + Complex.arg (ζ * k))) = fun ζ => (G ζ).im := by
    funext ζ
    simp [hG, Complex.log_im]
  have hopen : IsOpen {ζ : ℂ | 0 < (ζ * k).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hd : DifferentiableOn ℂ G {ζ : ℂ | 0 < (ζ * k).re} := by
    intro ζ hζ
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => Complex.log (ζ * k)) ζ :=
      (differentiableAt_id.mul_const k).clog (Complex.mem_slitPlane_iff.2 (Or.inl hζ))
    exact ((h1.const_add _).const_mul _).differentiableWithinAt
  rw [e]
  exact (hd.analyticAt (hopen.mem_nhds (hA x hx))).harmonicAt_im

theorem raysMerge_of_field (p : PairParameters) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hF : FieldRaysMerge p) : RaysMerge p L := by
  intro w x hx Ω hΩ hΩD Z hZ z c δ η ε β hc h1 h2 h3 h4 h5
  have hhyp := hF Ω hΩ hΩD Z hZ z c δ η ε hc h1 h2 h3 h4
  set E : Window := win (Metric.ball c η) with hE
  set U : Window := win (Metric.ball c ε) with hU
  set s : ℝ := (gapWord p w x).strength p.q with hs
  set βf : ℂ → ℝ := fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))) with hβf
  have hηε : (η : ℝ) < ε := by exact_mod_cast h2
  have hδη : (δ : ℝ) < η := by exact_mod_cast h1
  have hδ0 : (0 : ℝ) < δ := Metric.pos_of_mem_ball h4
  have hη0 : (0 : ℝ) < η := hδ0.trans hδη
  have hεD : Metric.ball c (ε : ℝ) ⊆ D := fun ζ hζ => (hΩD (h3 hζ)).1
  have hUD : points U ⊆ points dWin := by
    rw [hU, points_ball]
    intro ζ hζ
    change ζ ∈ interior D
    have hD : IsOpen D := by unfold D; exact Metric.isOpen_ball
    rw [hD.interior_eq]; exact hεD hζ
  have hEU : points E ⊆ points U := by
    rw [hE, hU, points_ball, points_ball]; exact Metric.ball_subset_ball hηε.le
  have hβh : Harmonic (points U) βf := by
    refine harmonic_angle s β _ fun ζ hζ => ?_
    rw [hU, points_ball] at hζ
    exact h5 ζ hζ
  have hβc : ContinuousOn βf (points E) :=
    (IGBlueprint.Lib.N25_2.continuousOn_of_harmonic hβh).mono hEU
  have hZU : LQGMetric.ZBAdmissible U :=
    LQGMetric.zbAdmissible_of_isBounded (by
      change Bornology.IsBounded (points U)
      rw [hU, points_ball]; exact Metric.isBounded_ball)
  have hcpt : ∀ d e : ℝ, 0 < d → d < e → insideCompactly (win (Metric.ball c d)) (win (Metric.ball c e)) := by
    intro d e hd hde
    unfold insideCompactly
    rw [points_ball, points_ball, closure_ball c hd.ne']
    exact ⟨isCompact_closedBall c d, Metric.closedBall_subset_ball hde⟩
  have hAC := IGBlueprint.Lib.N27_5.exit_pull_ac (N := dWin) (E := E)
    (E'' := win (Metric.ball c (((η : ℝ) + ε) / 2))) (E' := U) (m := (gapWord p w x).harmonic p.q (refC p))
    (β := βf) (g := id) IGBlueprint.Lib.N21_1Pair.diskWin_admissible
    (by
      have hD : IsOpen D := by unfold D; exact Metric.isOpen_ball
      have e : points dWin = D := hD.interior_eq
      rw [e]; exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _)
    (by
      rw [points_ball]
      exact ⟨c, Metric.mem_ball_self (by linarith)⟩)
    (hcpt _ _ hη0 (by linarith)) (hcpt _ _ (by linarith) (by linarith)) hZU
    differentiableOn_id (Set.injOn_id _) (fun ζ hζ => hUD hζ) hβh
  have hmeas : Measurable (pullAdd (U := dWin) E id βf) := by
    have h := IGBlueprint.Lib.N21_2Fin.measurable_pullAdd_chartFamily (U := dWin) (V := E) (Ω := Unit)
      (fun _ => id) (fun _ => βf) (fun _ => differentiableOn_id) (fun _ => (Set.injOn_id _))
      (fun _ ζ hζ => hUD (hEU hζ)) (fun _ _ => measurable_const) (fun _ => hβc) (fun _ _ => measurable_const)
    exact h.comp (measurable_prodMk_right (y := ()))
  have ho : (gapWord p w x).ordered := by
    let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · rw [gapWord_gap, gapWord_gap]
    · rw [gapWord_gap]; exact Ioo_subset_Icc_self hx
  have hsnd := (hL.2 _ ho).1.2
  have hae := hAC.ae_le hhyp
  have hae2 := ae_of_ae_map hmeas.aemeasurable hae
  rw [← hsnd] at hae2
  have hae3 := ae_of_ae_map measurable_snd.aemeasurable hae2
  filter_upwards [hae3] with y hy
  obtain ⟨g, hg, hgn, hgb, hgm⟩ := hy
  have hres : ∀ W : Window, W ≤ E →
      restrictField W (pullAdd (U := dWin) E id βf y.2) = pullAdd W id βf y.2 := fun W hW =>
    IGBlueprint.Lib.N21_2.restrictField_pullAdd hW differentiableOn_id (Set.injOn_id _)
      (fun ζ hζ => hUD (hEU hζ)) hβc y.2
  rw [hres E le_rfl] at hg
  refine ⟨g, hg, hgn, hgb, fun s1 s2 s3 a1 a2 a3 a4 c₀ r₀ b1 b2 b3 => ?_⟩
  obtain ⟨m, c', δ', η', ε', d1, d2, d3, d4, d5, d6⟩ := hgm s1 s2 s3 a1 a2 a3 a4 c₀ r₀ b1 b2 b3
  have hW : win (Metric.ball c' η') ≤ E := by
    have h : Metric.ball c' (η' : ℝ) ⊆ Metric.ball c (η : ℝ) :=
      (Metric.ball_subset_ball (by exact_mod_cast d3.le)).trans (d4.trans b2)
    intro ζ hζ
    have h1 : ζ ∈ points (win (Metric.ball c' η')) := hζ
    rw [points_ball] at h1
    change ζ ∈ points E
    rw [hE, points_ball]; exact h h1
  rw [hres _ hW] at d6
  exact ⟨m, c', δ', η', ε', d1, d2, d3, d4, d5, d6⟩

/-- **One family is enough**, from the merging of the rays of the zero boundary field. -/
theorem merge_of_field (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hF : FieldRaysMerge p) : MergeFamilies p L :=
  merge_of_parts p hp L hL (raysMerge_of_field p L hL hF)

end IGBlueprint.QLines
end
end File_MergeFamilies
