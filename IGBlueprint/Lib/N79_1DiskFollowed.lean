import IGBlueprint.S28Graph
import IGBlueprint.Lib.N79_1StubEvent
import IGBlueprint.Lib.N79_1StubField
import IGBlueprint.Lib.N79_1FollowAll

/-!
# The disk rays are followed (node 79.1)

`disk_followed`: every ordered disk coupling follows its rays, with the plane graph property of node 28.3.
-/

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

set_option maxHeartbeats 1000000 in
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
  have hfn : ∀ α α' : unitInterval, α < α' → ¬ ∀ s ∈ Icc α α', f s = f α := by
    intro α α' hαα hc'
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
  obtain ⟨c₀, hc₀, hc₀T⟩ : ∃ c₀ : ℂ, ratPoint c₀ ∧ dist c₀ T < r₁ / 4 := by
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
  have hs2I : ((s2 : ℝ) - u) / ((v : ℝ) - u) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩
  have hs3I : ((s3 : ℝ) - u) / ((v : ℝ) - u) ∈ unitInterval :=
    ⟨div_nonneg (by linarith) hd.le, by rw [div_le_one hd]; linarith⟩
  set α := φ.symm ⟨_, hs2I⟩ with hα
  set α' := φ.symm ⟨_, hs3I⟩ with hα'
  have hφα : (u : ℝ) + ((v : ℝ) - u) * φ α = s2 := by
    rw [hα, φ.apply_symm_apply]
    change (u : ℝ) + ((v : ℝ) - u) * (((s2 : ℝ) - u) / ((v : ℝ) - u)) = s2
    rw [mul_div_cancel₀ _ hd.ne']; ring
  have hφα' : (u : ℝ) + ((v : ℝ) - u) * φ α' = s3 := by
    rw [hα', φ.apply_symm_apply]
    change (u : ℝ) + ((v : ℝ) - u) * (((s3 : ℝ) - u) / ((v : ℝ) - u)) = s3
    rw [mul_div_cancel₀ _ hd.ne']; ring
  have hlt : ∀ k k' : unitInterval, (u : ℝ) + ((v : ℝ) - u) * φ k < (u : ℝ) + ((v : ℝ) - u) * φ k' → k < k' := by
    intro k k' h
    have h' : (φ k : ℝ) < φ k' := by
      by_contra hc'
      exact absurd h (not_lt.2 (by nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc') hd.le]))
    exact φ.lt_iff_lt.1 h'
  have hαt : α < t₀ := hlt _ _ (by rw [hφα, ← hσdef]; exact hs2')
  have htα : t₀ < α' := hlt _ _ (by rw [hφα', ← hσdef]; exact hs3)
  have h0α : (0 : unitInterval) < α := hlt _ _ (by rw [hφα, hφ0]; simpa using hus2)
  have hαt' : (α : ℝ) < ((t : ℝ) - a) / (b - a) := hαt
  have htα' : ((t : ℝ) - a) / (b - a) < (α' : ℝ) := htα
  set a' : ℝ := a + (b - a) * (α : ℝ) with ha'
  set b' : ℝ := a + (b - a) * (α' : ℝ) with hb'
  have haa' : a < a' := by
    have h : (0 : ℝ) < α := h0α
    nlinarith [mul_pos hba h]
  have ha't : a' < t := by
    have h := mul_lt_mul_of_pos_left hαt' hba
    rw [mul_div_cancel₀ _ hba.ne'] at h
    linarith
  have htb' : (t : ℝ) < b' := by
    have h := mul_lt_mul_of_pos_left htα' hba
    rw [mul_div_cancel₀ _ hba.ne'] at h
    linarith
  have hb'b : b' ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_left α'.2.2 hba.le]
  have hsubarc : (Curve.ofFun fun k => pt (radialTip r.W (a' + (b' - a') * k).toNNReal)).subarc
      (R m c' δ' η' ε' β) := by
    have e1 : (Curve.ofFun fun k => pt (radialTip r.W (a' + (b' - a') * k).toNNReal)) = piece g s2 s3 := by
      set F : ℝ → Sph := fun k => g (projIcc 0 1 zero_le_one ((s2 : ℝ) + ((s3 : ℝ) - s2) * k)) with hF
      have hFc : Continuous F := g.continuous.comp (continuous_projIcc.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
      let m1 : ℝ → unitInterval := fun k => projIcc 0 1 zero_le_one ((α : ℝ) + ((α' : ℝ) - α) * k)
      set τ : ℝ → ℝ := fun k => ((u : ℝ) + ((v : ℝ) - u) * (φ (m1 k) : ℝ) - s2) / ((s3 : ℝ) - s2) with hτ
      have hαα : (α : ℝ) < α' := hαt'.trans htα'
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
      have es : (s2 : ℝ) + ((s3 : ℝ) - s2) * τ k = (u : ℝ) + ((v : ℝ) - u) * (φ (m1 k) : ℝ) := by
        simp only [hτ]
        rw [mul_div_cancel₀ _ (sub_pos.2 h23').ne']; ring
      change _ = g (projIcc 0 1 zero_le_one ((s2 : ℝ) + ((s3 : ℝ) - s2) * τ k))
      rw [es, hφ (m1 k)]
      change _ = pt (radialTip r.W (a + (b - a) * (m1 k : ℝ)).toNNReal)
      have et : a' + (b' - a') * k = a + (b - a) * (m1 k : ℝ) := by
        rw [em, ha', hb']; ring
      rw [et]
    rw [e1]
    exact hmerge
  have htb'' : (t : ℝ) < b := htb
  have hcl : ∀ v₁ : ℝ, a ≤ v₁ → v₁ ≤ t → dist (IGBlueprint.Lib.N23_1.radialCoverTip r.W v₁.toNNReal) (IGBlueprint.Lib.N23_1.radialCoverTip r.W t) < min e 1 / 4 := by
    intro v₁ h1 h2
    refine hσ ?_
    have hr0 : 0 ≤ v₁ := ha0.le.trans h1
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_sub_lt_iff]
    have h3 : e' ≤ σ₀ := min_le_right _ _
    constructor <;> linarith
  have hβ' : |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal).re| < e := by
    have h1 := hcl a le_rfl hat.le
    have h2 := hcl a' haa'.le ha't.le
    have h3 : dist (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal) (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal) < e / 2 := by
      have h4 : min e 1 ≤ e := min_le_left _ _
      have h5 := dist_triangle_right (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal) (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal)
        (IGBlueprint.Lib.N23_1.radialCoverTip r.W t)
      linarith
    have h6 : |(IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal).re| < e / 2 := by
      rw [← Complex.sub_re]
      rw [Complex.dist_eq] at h3
      exact (Complex.abs_re_le_norm _).trans_lt h3
    have h7 := abs_sub_le (β : ℝ) (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal).re
    change |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a'.toNNReal).re| < e
    have h8 : |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e' := hβ
    linarith
  refine ⟨m, c', δ', η', ε', β, a', b', hc', hδη', hηε', ?_, hZm, ha0.trans haa', ha't, htb', ?_, ?_, hβ', ?_, hsubarc⟩
  · exact fun z hz => (hr₁sub (hc₀sub (hsub' hz))).1
  · linarith
  · linarith
  · exact fun ζ hζ => hhalf ζ (Metric.ball_subset_ball hηεR (hc₀η (hsub' hζ)))

set_option maxHeartbeats 1000000 in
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

section File_FieldRays
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- an almost sure property of the image of a map from a standard space, with no measurability asked of the property -/
theorem ae_map_of_standard {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] (μ : Measure X) [IsProbabilityMeasure μ] (r : X → Y) (hr : Measurable r) (Q : Y → Prop)
    (h : ∀ᵐ x ∂μ, Q (r x)) : ∀ᵐ y ∂μ.map r, Q y := by
  have : Nonempty X := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 : μ univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.2 hc] at h1
  have : IsProbabilityMeasure (μ.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  set M := toMeasurable μ {x | ¬ Q (r x)} with hM
  have hM0 : μ M = 0 := by rw [hM, measure_toMeasurable]; exact h
  set κ := condDistrib id r μ with hκ
  have hdis : (μ.map r) ⊗ₘ κ = μ.map fun x => (r x, x) :=
    compProd_map_condDistrib hr.aemeasurable aemeasurable_id
  set T : Set (Y × X) := (Prod.snd ⁻¹' M) ∪ {p | p.1 = r p.2}ᶜ with hT
  have hTm : MeasurableSet T :=
    (measurable_snd (measurableSet_toMeasurable _ _)).union
      (measurableSet_eq_fun measurable_fst (hr.comp measurable_snd)).compl
  have h0 : ((μ.map r) ⊗ₘ κ) T = 0 := by
    have hg : Measurable fun x => (r x, x) := hr.prodMk measurable_id
    rw [hdis, Measure.map_apply hg hTm]
    refine measure_mono_null (fun x hx => ?_) hM0
    rcases hx with hx | hx
    · exact hx
    · exact absurd rfl hx
  rw [Measure.compProd_apply hTm] at h0
  have h1 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hTm)).1 h0
  filter_upwards [h1] with y hy
  by_contra hQ
  have h2 : Prod.mk y ⁻¹' T = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : y = r x
    · exact Or.inl (subset_toMeasurable μ _ (show ¬ Q (r x) from hx ▸ hQ))
    · exact Or.inr hx
  change κ y (Prod.mk y ⁻¹' T) = 0 at hy
  rw [h2, measure_univ] at hy
  exact one_ne_zero hy

/-- the passage of the `i`-th ray of a family -/
def famRay (V : Window) (k : ℝ) (z : ℕ → ℂ) (γ : ℕ → Ray) (i : ℕ) : Passage := Passage.ray V (z i) (γ i) k 0

/-- the curve `C` is the passage run from its start point `w` up to the first time at which it leaves the disc -/
def StoppedPath (a : Passage) (w c : ℂ) (δ : ℝ) (C : Curve) : Prop :=
  ∃ (g : RawCurve) (τ : ℝ → ℝ) (T : ℝ), Curve.ofRaw g = C ∧ T ∈ a.I ∧ StrictMonoOn τ (Ioc (0 : ℝ) 1) ∧
    ContinuousOn τ (Ioc (0 : ℝ) 1) ∧ τ '' Ioc (0 : ℝ) 1 = Iic T ∧
    (∀ u : unitInterval, (u : ℝ) = 0 → g u = pt w) ∧
    (∀ u : unitInterval, 0 < (u : ℝ) → g u = pt (a.pos (τ u))) ∧
    (∀ t < T, a.pos t ∈ Metric.ball c δ) ∧ a.pos T ∈ Metric.sphere c δ

/-- **Part: a ray of a family is a continuous path on its clock and starts at its seed.** -/
def RayBasics (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ContinuousOn (famRay (win (Metric.ball c ε)) p.q z (γ x) i).pos
        (famRay (win (Metric.ball c ε)) p.q z (γ x) i).I ∧
      Tendsto (famRay (win (Metric.ball c ε)) p.q z (γ x) i).pos atBot (𝓝 (z i))

/-- **Part: the rays read from the field are the rays of a family, stopped at the exit of the disc.** -/
def RayStops (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ∀ (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' → δ' < η' → η' < ε' → Metric.ball c' ε' ⊆ Metric.ball c ε →
        z i ∈ Metric.ball c' δ' →
        StoppedPath (famRay (win (Metric.ball c ε)) p.q z (γ x) i) (z i) c' δ'
          (fieldRay p (win (Metric.ball c' δ')) (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (z i)
            (restrictField (win (Metric.ball c' η')) (h x)))

/-- **Part: fresh times are dense on a ray.** -/
def FreshDense (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ∀ x' y : ℝ, x' < y → y ∈ (famRay (win (Metric.ball c ε)) p.q z (γ x) i).I →
      ∃ r v : ℝ, x' ≤ r ∧ r < v ∧ v ≤ y ∧ (famRay (win (Metric.ball c ε)) p.q z (γ x) i).freshInterval r v

/-- **Part: rays of one angle which share a stretch stay together.** -/
def StaysMerged (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i j, ∀ s v t w : ℝ,
      let a := famRay (win (Metric.ball c ε)) p.q z (γ x) i
      let b := famRay (win (Metric.ball c ε)) p.q z (γ x) j
      s < v → v ∈ a.I → t < w → w ∈ b.I → a.agreesOn b p.q s v t w →
      ∀ v' ∈ a.I, v ≤ v' → ∃ w' ∈ b.I, t < w' ∧ a.piece s v' = b.piece t w'

/-- **Part: every list of start points has a family of rays.** -/
def FamilyExists : Prop :=
  ∀ (k : ℝ), flowing k → ∀ (V : Window), Greenian V → V ≠ ⊤ → IsConnected (points V) →
  ∀ (z : ℕ → ℂ), (∀ i, z i ∈ points V) → ∀ (φ : ℕ → ℝ),
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (Λ : Measure X) (h : X → Fld V)
      (γ : X → ℕ → Ray), Measurable h ∧ OrdinaryFamily (.proper V 0) k Λ z φ h γ

/-- two clocks on the same stretch give the same curve -/
theorem ofFun_reparam (f : ℝ → Sph) {x y : ℝ} (hxy : x < y) (hf : ContinuousOn f (Icc x y)) (σ : ℝ → ℝ)
    (hσc : ContinuousOn σ unitInterval) (hσm : MonotoneOn σ unitInterval) (h0 : σ 0 = x) (h1 : σ 1 = y) :
    Curve.ofFun (fun u => f (σ u)) = Curve.ofFun (fun u => f (x + (y - x) * u)) := by
  have hd : 0 < y - x := sub_pos.2 hxy
  set F : ℝ → Sph := fun s => f (x + (y - x) * s) with hF
  set τ : ℝ → ℝ := fun s => (σ s - x) / (y - x) with hτ
  have hFc : ContinuousOn F unitInterval := by
    refine hf.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun s hs => ?_
    have h2 := hs.1
    have h3 := hs.2
    constructor
    · change x ≤ x + (y - x) * s
      nlinarith
    · change x + (y - x) * s ≤ y
      nlinarith
  have hτ0 : τ 0 = 0 := by simp only [hτ, h0, sub_self, zero_div]
  have hτ1 : τ 1 = 1 := by simp only [hτ, h1]; exact div_self hd.ne'
  have h01 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hτm : MonotoneOn τ unitInterval := fun a ha b hb hab =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hσm ha hb hab) _) hd.le
  have hτc : ContinuousOn τ unitInterval := (hσc.sub continuousOn_const).div_const _
  have hτI : ∀ s ∈ unitInterval, τ s ∈ unitInterval := fun s hs =>
    ⟨hτ0 ▸ hτm h01 hs hs.1, hτ1 ▸ hτm hs h11 hs.2⟩
  have e := IGBlueprint.Lib.N5_2.ofFun_comp hFc hτI hτc hτm hτ0 hτ1
  have e1 : Curve.ofFun (F ∘ τ) = Curve.ofFun (fun u => f (σ u)) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun s _ => ?_
    change f (x + (y - x) * τ s) = f (σ s)
    simp only [hτ]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  rw [← e1]
  first
    | exact e
    | exact e.symm

/-- no stretch of the passage stands still -/
def NoStand (a : Passage) : Prop := ∀ x y : ℝ, x < y → y ∈ a.I → ¬ ∀ t ∈ Icc x y, a.pos t = a.pos x

theorem noStand_of_fresh {a : Passage}
    (h : ∀ x y : ℝ, x < y → y ∈ a.I → ∃ r v : ℝ, x ≤ r ∧ r < v ∧ v ≤ y ∧ a.freshInterval r v) : NoStand a := by
  intro x y hxy hy hc
  obtain ⟨r, v, h1, h2, h3, hf⟩ := h x y hxy hy
  have hr : r ∈ Icc x y := ⟨h1, h2.le.trans h3⟩
  have hv : v ∈ Icc x y := ⟨h1.trans h2.le, h3⟩
  have := IGBlueprint.Lib.N27_3.freshInterval_injOn hf ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ ((hc r hr).trans (hc v hv).symm)
  exact h2.ne this

theorem noPause_of_stopped {a : Passage} (ha : NoStand a) (g : RawCurve) (τ : ℝ → ℝ) (T : ℝ) (hT : T ∈ a.I)
    (hI : ∀ t ≤ T, t ∈ a.I) (hm : StrictMonoOn τ (Ioc (0 : ℝ) 1)) (hc : ContinuousOn τ (Ioc (0 : ℝ) 1))
    (hi : τ '' Ioc (0 : ℝ) 1 = Iic T) (hg : ∀ u : unitInterval, 0 < (u : ℝ) → g u = pt (a.pos (τ u))) :
    ∀ u v : unitInterval, u < v → ¬ ∀ t ∈ Icc u v, g t = g u := by
  intro u v huv hcon
  have huv' : (u : ℝ) < v := huv
  set m : ℝ := ((u : ℝ) + v) / 2 with hm'
  have hm0 : 0 < m := by have := u.2.1; simp only [hm']; linarith
  have hmu : (u : ℝ) < m := by simp only [hm']; linarith
  have hmv : m < v := by simp only [hm']; linarith
  have hsub : Icc m v ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hm0.trans_le hs.1, hs.2.trans v.2.2⟩
  have hmI : m ∈ Ioc (0 : ℝ) 1 := hsub ⟨le_rfl, hmv.le⟩
  have hvI : (v : ℝ) ∈ Ioc (0 : ℝ) 1 := hsub ⟨hmv.le, le_rfl⟩
  have hlt := hm hmI hvI hmv
  have hvT : τ v ≤ T := by
    have : τ v ∈ τ '' Ioc (0 : ℝ) 1 := mem_image_of_mem _ hvI
    rwa [hi] at this
  refine ha (τ m) (τ v) hlt (hI _ hvT) fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hmv.le (hc.mono hsub) ht
  have hsI := hsub hs
  have e1 : ∀ s' : ℝ, m ≤ s' → s' ≤ (v : ℝ) → pt (a.pos (τ s')) = g u := by
    intro s' h1 h2
    have hs' := hsub ⟨h1, h2⟩
    have h3 := hcon ⟨s', hs'.1.le, hs'.2⟩ ⟨show (u : ℝ) ≤ s' by linarith, h2⟩
    rw [← h3]
    exact (hg ⟨s', hs'.1.le, hs'.2⟩ hs'.1).symm
  exact OnePoint.coe_injective ((e1 s hs.1 hs.2).trans (e1 m le_rfl hmv.le).symm)

/-- **A shared stretch, cut down.** If two stretches are one curve, every part of the first is a part of the second. -/
theorem subpiece (a b : Passage) {s v t w : ℝ} (hsv : s < v) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s v)) (hb : ContinuousOn b.pos (Icc t w))
    (hna : ∀ x y, s ≤ x → x < y → y ≤ v → ¬ ∀ z ∈ Icc x y, a.pos z = a.pos x)
    (hnb : ∀ x y, t ≤ x → x < y → y ≤ w → ¬ ∀ z ∈ Icc x y, b.pos z = b.pos x)
    (h : a.piece s v = b.piece t w) :
    b.pos '' Icc t w ⊆ a.pos '' Icc s v ∧
    ∀ x y, s ≤ x → x < y → y ≤ v → ∃ x' y', t ≤ x' ∧ x' < y' ∧ y' ≤ w ∧ a.piece x y = b.piece x' y' := by
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have key : ∀ (c : Passage) (x y : ℝ), x < y → ContinuousOn c.pos (Icc x y) →
      (∀ x' y', x ≤ x' → x' < y' → y' ≤ y → ¬ ∀ z ∈ Icc x' y', c.pos z = c.pos x') →
      ∃ G : RawCurve, (∀ u : unitInterval, G u = pt (c.pos (x + (y - x) * u))) ∧ Curve.ofRaw G = c.piece x y ∧
        ∀ p q : unitInterval, p < q → ¬ ∀ z ∈ Icc p q, G z = G p := by
    intro c x y hxy hc hn
    have hd : 0 < y - x := sub_pos.2 hxy
    have hmem : ∀ u : unitInterval, x + (y - x) * u ∈ Icc x y := fun u => by
      have h2 := u.2.1
      have h3 := u.2.2
      constructor <;> nlinarith
    let G : RawCurve := ⟨fun u => pt (c.pos (x + (y - x) * u)),
      hpt.comp (hc.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val)) hmem)⟩
    have hG : ∀ u : unitInterval, G u = pt (c.pos (x + (y - x) * u)) := fun _ => rfl
    refine ⟨G, hG, (IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw hG).symm, fun p q hpq hcon => ?_⟩
    have hpq' : (p : ℝ) < q := hpq
    refine hn (x + (y - x) * p) (x + (y - x) * q) (hmem p).1 (by nlinarith) (hmem q).2 fun z hz => ?_
    have h1 : (p : ℝ) ≤ (z - x) / (y - x) := by rw [le_div_iff₀ hd]; linarith [hz.1]
    have h2 : (z - x) / (y - x) ≤ q := by rw [div_le_iff₀ hd]; linarith [hz.2]
    set z' : unitInterval := ⟨(z - x) / (y - x), p.2.1.trans h1, h2.trans q.2.2⟩ with hz'
    have h3 := hcon z' ⟨h1, h2⟩
    have e : x + (y - x) * (z' : ℝ) = z := by
      change x + (y - x) * ((z - x) / (y - x)) = z
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    rw [hG, hG, e] at h3
    exact OnePoint.coe_injective h3
  obtain ⟨G, hG, eG, nG⟩ := key a s v hsv ha hna
  obtain ⟨H, hH, eH, nH⟩ := key b t w htw hb hnb
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (eG.trans (h.trans eH.symm))) nG nH
  have hdv : 0 < v - s := sub_pos.2 hsv
  have hdw : 0 < w - t := sub_pos.2 htw
  refine ⟨?_, fun x y hx hxy hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : 0 ≤ (z - t) / (w - t) := div_nonneg (by linarith [hz.1]) hdw.le
    have h2 : (z - t) / (w - t) ≤ 1 := by rw [div_le_one hdw]; linarith [hz.2]
    set z' : unitInterval := ⟨(z - t) / (w - t), h1, h2⟩ with hz'
    have h3 := hφ (φ.symm z')
    rw [φ.apply_symm_apply, hH, hG] at h3
    have e : t + (w - t) * (z' : ℝ) = z := by
      change t + (w - t) * ((z - t) / (w - t)) = z
      rw [mul_div_cancel₀ _ hdw.ne', add_sub_cancel]
    rw [e] at h3
    refine ⟨s + (v - s) * ((φ.symm z' : unitInterval) : ℝ), ?_, (OnePoint.coe_injective h3).symm⟩
    have h4 := (φ.symm z').2.1
    have h5 := (φ.symm z').2.2
    constructor <;> nlinarith
  · have hu : ∀ z, s ≤ z → z ≤ v → (z - s) / (v - s) ∈ unitInterval := fun z h1 h2 =>
      ⟨div_nonneg (by linarith) hdv.le, by rw [div_le_one hdv]; linarith⟩
    set u1 : unitInterval := ⟨(x - s) / (v - s), hu x hx (hxy.le.trans hy)⟩ with hu1
    set u2 : unitInterval := ⟨(y - s) / (v - s), hu y (hx.trans hxy.le) hy⟩ with hu2
    have h12 : u1 < u2 := by
      change (x - s) / (v - s) < (y - s) / (v - s)
      exact div_lt_div_of_pos_right (by linarith) hdv
    have h12' : (u1 : ℝ) < u2 := h12
    set x' := t + (w - t) * ((φ u1 : unitInterval) : ℝ) with hx'
    set y' := t + (w - t) * ((φ u2 : unitInterval) : ℝ) with hy'
    have hφ12 : ((φ u1 : unitInterval) : ℝ) < ((φ u2 : unitInterval) : ℝ) := φ.strictMono h12
    have hxy' : x' < y' := by simp only [hx', hy']; nlinarith
    have htx : t ≤ x' := by have := (φ u1).2.1; simp only [hx']; nlinarith
    have hyw : y' ≤ w := by have := (φ u2).2.2; simp only [hy']; nlinarith
    refine ⟨x', y', htx, hxy', hyw, ?_⟩
    set m : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one ((u1 : ℝ) + ((u2 : ℝ) - u1) * r) with hm
    set σ : ℝ → ℝ := fun r => t + (w - t) * ((φ (m r) : unitInterval) : ℝ) with hσ
    have hmc : Continuous m := continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hmm : Monotone m := fun r1 r2 hr => monotone_projIcc zero_le_one (by nlinarith)
    have hσc : Continuous σ :=
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (φ.continuous.comp hmc)))
    have hσm : Monotone σ := fun r1 r2 hr => by
      have h1 : ((φ (m r1) : unitInterval) : ℝ) ≤ (φ (m r2) : unitInterval) := φ.monotone (hmm hr)
      simp only [hσ]
      nlinarith
    have hm0 : m 0 = u1 := by simp only [hm, mul_zero, add_zero, projIcc_val]
    have hm1 : m 1 = u2 := by
      have e : (u1 : ℝ) + ((u2 : ℝ) - u1) * 1 = u2 := by ring
      simp only [hm, e, projIcc_val]
    have hσ0 : σ 0 = x' := by simp only [hσ, hm0, hx']
    have hσ1 : σ 1 = y' := by simp only [hσ, hm1, hy']
    have hfc : ContinuousOn (fun r => pt (b.pos r)) (Icc x' y') :=
      hpt.comp_continuousOn (hb.mono (Icc_subset_Icc htx hyw))
    have e1 := ofFun_reparam (fun r => pt (b.pos r)) hxy' hfc σ hσc.continuousOn (hσm.monotoneOn _) hσ0 hσ1
    change Curve.ofFun (fun r => pt (a.pos (x + (y - x) * r))) = Curve.ofFun (fun r => pt (b.pos (x' + (y' - x') * r)))
    rw [← e1]
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun r hr => ?_
    have hmr : ((m r : unitInterval) : ℝ) = (u1 : ℝ) + ((u2 : ℝ) - u1) * r := by
      have h1 := u1.2.1
      have h2 := u2.2.2
      have h3 := hr.1
      have h4 := hr.2
      simp only [hm]
      rw [projIcc_of_mem zero_le_one (show (u1 : ℝ) + ((u2 : ℝ) - u1) * r ∈ Icc (0 : ℝ) 1 from
        ⟨by nlinarith, by nlinarith⟩)]
    have h5 := hφ (m r)
    rw [hH, hG] at h5
    have e2 : s + (v - s) * ((m r : unitInterval) : ℝ) = x + (y - x) * r := by
      rw [hmr]
      change s + (v - s) * ((x - s) / (v - s) + ((y - s) / (v - s) - (x - s) / (v - s)) * r) = _
      field_simp
      ring
    rw [e2] at h5
    exact h5.symm

end IGBlueprint.QLines

namespace IGBlueprint.QLines

theorem live_of_le {U : Window} {γ : Ray} {s t : ℝ} (hst : s ≤ t) (h : Ray.live U γ t) : Ray.live U γ s := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hst.trans hn⟩

set_option maxHeartbeats 2000000 in
/-- **The merging of the rays of the zero boundary field** from three facts about the rays of a family and the short
helpers. -/
theorem fieldRaysMerge_of_parts (p : PairParameters) (hp : p.good) (hShort : ShortHelpers p.q) (hFam : FamilyExists) (hBasic : RayBasics p)
    (hStops : RayStops p)
    (hFresh : FreshDense p) (hStay : StaysMerged p) : FieldRaysMerge p := by
  have hPaths : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
      (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
      OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ → _ :=
    fun P c ε z h γ hf => (hBasic P c ε z h γ hf).and (hStops P c ε z h γ hf)
  intro Ω hΩ hΩD Z hZ z c δ η ε hc hδη hηε hball hz
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hδηR : (δ : ℝ) < η := by exact_mod_cast hδη
  have hηεR : (η : ℝ) < ε := by exact_mod_cast hηε
  have hzc : dist z c < δ := Metric.mem_ball.1 hz
  have hδ0 : (0 : ℝ) < δ := dist_nonneg.trans_lt hzc
  have hε0 : (0 : ℝ) < ε := by linarith
  set V := win (Metric.ball c (ε : ℝ)) with hV
  set O := win (Metric.ball c (η : ℝ)) with hO
  have hpV : points V = Metric.ball c (ε : ℝ) := points_ball c ε
  have hOV : O ≤ V := by
    change points O ≤ points V
    rw [hpV, hO, points_ball]
    exact Metric.ball_subset_ball hηεR.le
  have hzV : z ∈ Metric.ball c (ε : ℝ) := Metric.ball_subset_ball (by linarith) hz
  set S : Set ℕ := {n | Z n ∈ Metric.ball c (ε : ℝ)} with hS
  have hcl : Metric.ball c (ε : ℝ) ⊆ closure (range Z ∩ Metric.ball c (ε : ℝ)) := by
    intro x hx
    have h1 := hZ (hball hx)
    rw [mem_closure_iff_nhds] at h1 ⊢
    intro N hN
    obtain ⟨y, hyN, ⟨n, hn⟩, -⟩ := h1 (N ∩ Metric.ball c (ε : ℝ))
      (Filter.inter_mem hN (Metric.isOpen_ball.mem_nhds hx))
    exact ⟨y, hyN.1, ⟨n, hn⟩, hyN.2⟩
  have hSne : S.Nonempty := by
    obtain ⟨y, ⟨n, hn⟩, hy⟩ := closure_nonempty_iff.1 ⟨c, hcl (Metric.mem_ball_self hε0)⟩
    exact ⟨n, show Z n ∈ _ by rw [hn]; exact hy⟩
  obtain ⟨m, hm⟩ := (Set.to_countable S).exists_eq_range hSne
  have hmS : ∀ n, Z (m n) ∈ Metric.ball c (ε : ℝ) := fun n => by
    have : m n ∈ S := by rw [hm]; exact mem_range_self n
    exact this
  set zs : ℕ → ℂ := fun i => Nat.casesOn i z (fun n => Z (m n)) with hzs
  have hzsV : ∀ i, zs i ∈ points V := fun i => by
    rw [hpV]
    cases i with
    | zero => exact hzV
    | succ n => exact hmS n
  have hdense : denseList V (fun i : ℕ => zs (i + 1)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hzsV (n + 1)
    · rw [hpV]
      refine hcl.trans (closure_mono ?_)
      rintro y ⟨⟨n, rfl⟩, hy⟩
      have : n ∈ S := hy
      rw [hm] at this
      obtain ⟨j, hj⟩ := this
      exact ⟨j, show Z (m j) = Z n by rw [hj]⟩
  have hadm : LQGMetric.ZBAdmissible V := by
    refine LQGMetric.zbAdmissible_of_isBounded ?_
    change Bornology.IsBounded (points V)
    rw [hpV]
    exact Metric.isBounded_ball
  have hGr : Greenian V := ⟨⟨c, by rw [hpV]; exact Metric.mem_ball_self hε0⟩, hadm⟩
  have hVt : V ≠ ⊤ := by
    intro h
    have h1 : points V = univ := by rw [h]; rfl
    rw [hpV] at h1
    have h2 : c + (ε : ℂ) ∈ Metric.ball c (ε : ℝ) := by rw [h1]; trivial
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      show ((ε : ℚ) : ℂ) = (((ε : ℚ) : ℝ) : ℂ) by norm_cast, Complex.norm_real,
      Real.norm_of_nonneg hε0.le] at h2
    exact lt_irrefl _ h2
  have hVc : IsConnected (points V) := by
    rw [hpV]
    exact (convex_ball c (ε : ℝ)).isConnected ⟨c, Metric.mem_ball_self hε0⟩
  obtain ⟨X, hXm, hXs, Λ, fh, γ0, hfh, hfam⟩ := hFam p.q hk V hGr hVt hVc zs hzsV (fun _ => 0)
  have : IsProbabilityMeasure Λ := hfam.2.2.1
  have hlaw : Λ.map fh = gffLaw V (fun _ => 0) := by
    refine hfam.2.2.2.1.2.trans ?_
    unfold IGBlueprint.Background.law
    exact if_neg hVt
  have : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hr : Measurable fun e : X => restrictField O (fh e) :=
    (IGBlueprint.Lib.N2_3R.measurable_restrictField hOV).comp hfh
  have hmap : (gffLaw V fun _ => 0).map (restrictField O) = Λ.map fun e => restrictField O (fh e) := by
    rw [← hlaw, Measure.map_map (IGBlueprint.Lib.N2_3R.measurable_restrictField hOV) hfh]
    rfl
  rw [hmap]
  refine ae_map_of_standard Λ _ hr _ ?_
  have hP := hPaths Λ c ε zs fh γ0 hfam
  have hF := hFresh Λ c ε zs fh γ0 hfam
  have hM := hStay Λ c ε zs fh γ0 hfam
  have hH := hShort (.proper V 0) Λ zs 0 fh γ0 hfam hdense
  filter_upwards [hP, hF, hM, hH] with e hPe hFe hMe hHe
  set h := restrictField O (fh e) with hh
  have hOO : restrictField O h = h := IGBlueprint.Lib.N21_2.restrictField_trans le_rfl hOV (fh e)
  set γ : ℕ → Ray := γ0 e with hγ
  set a : ℕ → Passage := fun i => famRay V p.q zs γ i with ha
  have hlow : ∀ i, ∀ s t : ℝ, s ≤ t → t ∈ (a i).I → s ∈ (a i).I := fun i s t hst ht => live_of_le hst ht
  have hns : ∀ i, NoStand (a i) := fun i => noStand_of_fresh (hFe i)
  -- the ray from z
  obtain ⟨⟨hcont0, -⟩, hst0⟩ := And.intro (hPe.1 0) (hPe.2 0)
  obtain ⟨g, τ, T, hgC, hTI, hτm, hτc, hτi, hg0, hg1, hin, hout⟩ :=
    hst0 c δ η ε hc hδη hηε Subset.rfl (show zs 0 ∈ Metric.ball c (δ : ℝ) from hz)
  have hnp : ∀ u v : unitInterval, u < v → ¬ ∀ t ∈ Icc u v, g t = g u :=
    noPause_of_stopped (hns 0) g τ T hTI (fun t ht => hlow 0 t T ht hTI) hτm hτc hτi hg1
  have hτT : ∀ u ∈ Ioc (0 : ℝ) 1, τ u ≤ T := fun u hu => by
    have : τ u ∈ τ '' Ioc (0 : ℝ) 1 := mem_image_of_mem _ hu
    rwa [hτi] at this
  refine ⟨g, ?_, hnp, ?_, ?_⟩
  · rw [hOO]
    exact hgC
  · intro u
    rcases u.2.1.lt_or_eq with hu | hu
    · rw [hg1 u hu]
      refine mem_image_of_mem _ ?_
      rcases (hτT u ⟨hu, u.2.2⟩).lt_or_eq with h1 | h1
      · exact Metric.ball_subset_closedBall (hin _ h1)
      · rw [h1]; exact Metric.sphere_subset_closedBall hout
    · rw [hg0 u hu.symm]
      exact mem_image_of_mem _ (Metric.ball_subset_closedBall hz)
  · intro s1 s2 s3 h1 h12 h23 h3 c₀ r₀ hc₀ hsub hg
    have h1R : (0 : ℝ) ≤ s1 := by exact_mod_cast h1
    have h12R : (s1 : ℝ) < s2 := by exact_mod_cast h12
    have h23R : (s2 : ℝ) < s3 := by exact_mod_cast h23
    have h3R : (s3 : ℝ) ≤ 1 := by exact_mod_cast h3
    set m1 : ℝ := ((s1 : ℝ) + s2) / 2 with hm1
    have hm10 : 0 < m1 := by simp only [hm1]; linarith
    have hm12 : m1 < s2 := by simp only [hm1]; linarith
    have hs1m : (s1 : ℝ) ≤ m1 := by simp only [hm1]; linarith
    have hsubI : Icc m1 (s3 : ℝ) ⊆ Ioc (0 : ℝ) 1 := fun u hu => ⟨hm10.trans_le hu.1, hu.2.trans h3R⟩
    have hm1I : m1 ∈ Ioc (0 : ℝ) 1 := hsubI ⟨le_rfl, hm12.le.trans h23R.le⟩
    have hs2I : (s2 : ℝ) ∈ Ioc (0 : ℝ) 1 := hsubI ⟨hm12.le, h23R.le⟩
    have hs3I : (s3 : ℝ) ∈ Ioc (0 : ℝ) 1 := hsubI ⟨hm12.le.trans h23R.le, le_rfl⟩
    set x := τ m1 with hx
    set y := τ s2 with hy
    set Y := τ s3 with hY
    have hxy : x < y := hτm hm1I hs2I hm12
    have hyY : y < Y := hτm hs2I hs3I h23R
    have hYT : Y ≤ T := hτT _ hs3I
    have hYI : Y ∈ (a 0).I := hlow 0 Y T hYT hTI
    have hyI : y ∈ (a 0).I := hlow 0 y Y hyY.le hYI
    have hpos : ∀ q ∈ Icc x Y, (a 0).pos q ∈ Metric.ball c₀ (r₀ : ℝ) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hm12.le.trans h23R.le) (hτc.mono hsubI) hq
      have hu' := hsubI hu
      have h4 := hg ⟨u, hu'.1.le, hu'.2⟩ ⟨hs1m.trans hu.1, hu.2⟩
      rw [hg1 ⟨u, hu'.1.le, hu'.2⟩ hu'.1] at h4
      obtain ⟨z', hz', e'⟩ := h4
      rw [← OnePoint.coe_injective e']
      exact hz'
    obtain ⟨r, v, hxr, hrv, hvy, hfr⟩ := hFe 0 x y hxy hyI
    have hrpos : (a 0).pos r ∈ Metric.ball c₀ (r₀ : ℝ) :=
      hpos r ⟨hxr, (hrv.le.trans hvy).trans hyY.le⟩
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Metric.isOpen_ball.mem_nhds hrpos)
    set O0 := Metric.ball ((a 0).pos r) ρ with hO0
    set u0 := (r + v) / 2 with hu0
    have hru0 : r < u0 := by simp only [hu0]; linarith
    have hu0v : u0 < v := by simp only [hu0]; linarith
    obtain ⟨i, hi0, s, hs, t, htI, w, hwI, htw, hearly, hagree, -, -⟩ :=
      hHe r u0 v hru0 hu0v hfr O0 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero hi0
    have hsv : s < v := hs.2.trans hu0v
    have hxs : x ≤ s := hxr.trans hs.1.le
    have hvY : v < Y := hvy.trans_lt hyY
    have hsY : s < Y := hsv.trans hvY
    have hvI : v ∈ (a 0).I := hlow 0 v Y hvY.le hYI
    obtain ⟨w', hw'I, htw', hpc⟩ := hMe 0 (n + 1) s v t w hsv hvI htw hwI hagree Y hYI hvY.le
    obtain ⟨⟨hcontb, hlim⟩, hstb⟩ := And.intro (hPe.1 (n + 1)) (hPe.2 (n + 1))
    set b := a (n + 1) with hb
    have hsubAI : Icc s Y ⊆ (a 0).I := fun q hq => hlow 0 q Y hq.2 hYI
    have hsubBI : Icc t w' ⊆ b.I := fun q hq => hlow (n + 1) q w' hq.2 hw'I
    have hca : ContinuousOn (a 0).pos (Icc s Y) := hcont0.mono hsubAI
    have hcb : ContinuousOn b.pos (Icc t w') := hcontb.mono hsubBI
    have hna : ∀ x' y', s ≤ x' → x' < y' → y' ≤ Y → ¬ ∀ q ∈ Icc x' y', (a 0).pos q = (a 0).pos x' :=
      fun x' y' _ hxy' hy' => hns 0 x' y' hxy' (hlow 0 y' Y hy' hYI)
    have hnb : ∀ x' y', t ≤ x' → x' < y' → y' ≤ w' → ¬ ∀ q ∈ Icc x' y', b.pos q = b.pos x' :=
      fun x' y' _ hxy' hy' => hns (n + 1) x' y' hxy' (hlow (n + 1) y' w' hy' hw'I)
    obtain ⟨hrange, hcut⟩ := subpiece (a 0) b hsY htw' hca hcb hna hnb hpc
    -- a smaller radius for the helper
    set K : Set ℂ := Metric.closedBall ((a 0).pos r) ρ ∪ (a 0).pos '' Icc x Y with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).union
      (isCompact_Icc.image_of_continuousOn (hcont0.mono fun q hq => hlow 0 q Y hq.2 hYI))
    have hKsub : K ⊆ Metric.ball c₀ (r₀ : ℝ) := by
      rintro q (hq | ⟨q', hq', rfl⟩)
      · exact hρ hq
      · exact hpos q' hq'
    have hr₀0 : (0 : ℝ) < r₀ := dist_nonneg.trans_lt (Metric.mem_ball.1 hrpos)
    obtain ⟨r', hr', hKr'⟩ := exists_lt_subset_ball hKc.isClosed hKsub
    obtain ⟨δ', hδ'1, hδ'2⟩ := exists_rat_btwn (max_lt hr' hr₀0)
    obtain ⟨η', hη'1, hη'2⟩ := exists_rat_btwn hδ'2
    have hKδ : K ⊆ Metric.ball c₀ (δ' : ℝ) :=
      hKr'.trans (Metric.ball_subset_ball ((le_max_left _ _).trans hδ'1.le))
    have hearlyK : ∀ q ∈ b.earlier t, q ∈ Metric.ball c₀ (δ' : ℝ) := fun q hq =>
      hKδ (Or.inl (Metric.ball_subset_closedBall (hearly hq)))
    have hbpos : ∀ q ≤ t, b.pos q ∈ b.earlier t := fun q hq =>
      subset_closure ⟨q, ⟨hlow (n + 1) q t hq htI, hq⟩, rfl⟩
    have hzb : zs (n + 1) ∈ b.earlier t := by
      refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards [Iic_mem_atBot t] with q hq
      exact hbpos q hq
    have hzm : Z (m n) ∈ Metric.ball c₀ (δ' : ℝ) := hearlyK _ hzb
    have hr₀V : Metric.ball c₀ (r₀ : ℝ) ⊆ Metric.ball c (ε : ℝ) :=
      hsub.trans (Metric.ball_subset_ball hηεR.le)
    have hδη' : δ' < η' := by exact_mod_cast hη'1
    have hηr' : η' < r₀ := by exact_mod_cast hη'2
    obtain ⟨g', τ', T', hgC', hT'I, hτm', hτc', hτi', hg0', hg1', hin', hout'⟩ :=
      hstb c₀ δ' η' r₀ hc₀ hδη' hηr' hr₀V hzm
    have hw'T : w' < T' := by
      by_contra hcon
      push Not at hcon
      have h5 : b.pos T' ∈ Metric.ball c₀ (δ' : ℝ) := by
        rcases le_or_gt T' t with h6 | h6
        · exact hearlyK _ (hbpos T' h6)
        · obtain ⟨q, hq, e'⟩ := hrange ⟨T', ⟨h6.le, hcon⟩, rfl⟩
          rw [← e']
          exact hKδ (Or.inr ⟨q, ⟨hxs.trans hq.1, hq.2⟩, rfl⟩)
      exact (Metric.mem_ball.1 h5).ne (Metric.mem_sphere.1 hout')
    have hsy : s ≤ y := (hsv.le).trans hvy
    obtain ⟨t', t'', htt', ht12, ht2w, hcut'⟩ := hcut y Y hsy hyY le_rfl
    have hsurj : ∀ q ≤ T', ∃ P ∈ Ioc (0 : ℝ) 1, τ' P = q := fun q hq => by
      have : q ∈ τ' '' Ioc (0 : ℝ) 1 := by rw [hτi']; exact hq
      exact this
    obtain ⟨P, hPI, hP'⟩ := hsurj t' ((ht12.le.trans ht2w).trans hw'T.le)
    obtain ⟨Q, hQI, hQ'⟩ := hsurj t'' (ht2w.trans hw'T.le)
    have hPQ : P < Q := by
      by_contra hcon
      push Not at hcon
      have := hτm'.monotoneOn hQI hPI hcon
      rw [hP', hQ'] at this
      exact absurd this (not_le.2 ht12)
    have hnp' : ∀ u v : unitInterval, u < v → ¬ ∀ q ∈ Icc u v, g' q = g' u :=
      noPause_of_stopped (hns (n + 1)) g' τ' T' hT'I (fun q hq => hlow (n + 1) q T' hq hT'I) hτm' hτc' hτi' hg1'
    have hnp'' : ∀ u v : unitInterval, u < v → ∃ q ∈ Icc u v, g' q ≠ g' u := fun u v huv => by
      have := hnp' u v huv
      push Not at this
      exact this
    obtain ⟨hL, -⟩ := IGBlueprint.Lib.N30_1RawClock.strictMono_Phi_of_no_constant hnp''
    -- a stretch of a stopped path is the stretch of the passage under its clock
    have stretch : ∀ (c' : Passage) (g₁ : RawCurve) (σ : ℝ → ℝ) (P₁ Q₁ : ℝ), P₁ ∈ Ioc (0 : ℝ) 1 →
        Q₁ ∈ Ioc (0 : ℝ) 1 → P₁ < Q₁ → StrictMonoOn σ (Ioc (0 : ℝ) 1) → ContinuousOn σ (Ioc (0 : ℝ) 1) →
        (∀ u : unitInterval, 0 < (u : ℝ) → g₁ u = pt (c'.pos (σ u))) →
        ContinuousOn c'.pos (Icc (σ P₁) (σ Q₁)) → piece g₁ P₁ Q₁ = c'.piece (σ P₁) (σ Q₁) := by
      intro c' g₁ σ P₁ Q₁ hP₁ hQ₁ hPQ₁ hσm hσc hg₁ hc₁
      have hmem : ∀ u ∈ unitInterval, P₁ + (Q₁ - P₁) * u ∈ Icc P₁ Q₁ := fun u hu => by
        have h2 := hu.1
        have h4 := hu.2
        constructor <;> nlinarith
      have hIoc : Icc P₁ Q₁ ⊆ Ioc (0 : ℝ) 1 := fun u hu => ⟨hP₁.1.trans_le hu.1, hu.2.trans hQ₁.2⟩
      set μ : ℝ → ℝ := fun u => σ (P₁ + (Q₁ - P₁) * u) with hμ
      have hμc : ContinuousOn μ unitInterval :=
        hσc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun u hu => hIoc (hmem u hu)
      have hμm : MonotoneOn μ unitInterval := fun u1 hu1 u2 hu2 h12' =>
        hσm.monotoneOn (hIoc (hmem u1 hu1)) (hIoc (hmem u2 hu2)) (by nlinarith)
      have hμ0 : μ 0 = σ P₁ := by simp only [hμ, mul_zero, add_zero]
      have hμ1 : μ 1 = σ Q₁ := by
        have e' : P₁ + (Q₁ - P₁) * 1 = Q₁ := by ring
        simp only [hμ, e']
      have e1 := ofFun_reparam (fun q => pt (c'.pos q)) (hσm hP₁ hQ₁ hPQ₁)
        (OnePoint.continuous_coe.comp_continuousOn hc₁) μ hμc hμm hμ0 hμ1
      change _ = Curve.ofFun (fun u => pt (c'.pos (σ P₁ + (σ Q₁ - σ P₁) * u)))
      rw [← e1]
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
      have h5 := hIoc (hmem u hu)
      have h6 : P₁ + (Q₁ - P₁) * u ∈ Icc (0 : ℝ) 1 := ⟨h5.1.le, h5.2⟩
      have h7 := hg₁ (projIcc 0 1 zero_le_one (P₁ + (Q₁ - P₁) * u))
        (show 0 < ((projIcc 0 1 zero_le_one (P₁ + (Q₁ - P₁) * u) : unitInterval) : ℝ) by
          rw [projIcc_of_mem zero_le_one h6]; exact h5.1)
      rw [projIcc_of_mem zero_le_one h6] at h7 ⊢
      exact h7
    have e2 : piece g s2 s3 = (a 0).piece y Y :=
      stretch (a 0) g τ s2 s3 hs2I hs3I h23R hτm hτc hg1
        (hcont0.mono fun q hq => hlow 0 q Y hq.2 hYI)
    have e3 : piece g' P Q = b.piece t' t'' := by
      have := stretch b g' τ' P Q hPI hQI hPQ hτm' hτc' hg1'
        (by rw [hP', hQ']; exact hcontb.mono fun q hq => hlow (n + 1) q w' (hq.2.trans ht2w) hw'I)
      rwa [hP', hQ'] at this
    refine ⟨m n, c₀, δ', η', r₀, hc₀, hδη', hηr', Subset.rfl, hzm, ?_⟩
    have hres : restrictField (win (Metric.ball c₀ (η' : ℝ))) h =
        restrictField (win (Metric.ball c₀ (η' : ℝ))) (fh e) := by
      refine IGBlueprint.Lib.N21_2.restrictField_trans ?_ hOV (fh e)
      change points (win (Metric.ball c₀ (η' : ℝ))) ≤ points O
      rw [hO, points_ball, points_ball]
      exact (Metric.ball_subset_ball hη'2.le).trans hsub
    change (piece g s2 s3).subarc (fieldRay p (win (Metric.ball c₀ (δ' : ℝ))) (win (Metric.ball c₀ (η' : ℝ)))
      (win (Metric.ball c₀ (r₀ : ℝ))) (zs (n + 1)) (restrictField (win (Metric.ball c₀ (η' : ℝ))) h))
    rw [hres, ← hgC']
    have hPm : P ∈ unitInterval := ⟨hPI.1.le, hPI.2⟩
    have hQm : Q ∈ unitInterval := ⟨hQI.1.le, hQI.2⟩
    refine ⟨IGBlueprint.Lib.StrongMarkov.phr g' P, IGBlueprint.Lib.StrongMarkov.phr_mem g' P,
      IGBlueprint.Lib.StrongMarkov.phr g' Q,
      ⟨IGBlueprint.Lib.StrongMarkov.monotone_phr g' hPQ.le,
        (IGBlueprint.Lib.StrongMarkov.phr_mem g' Q).2⟩, ?_⟩
    rw [IGBlueprint.Lib.StrongMarkov.part_ofRaw hL hPm hQm hPQ.le, e2, hcut', ← e3]
    rfl

end IGBlueprint.QLines

end
end File_FieldRays

section File_StaysMerged
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

namespace Piece

open IGBlueprint.Lib.N28_2Fin (Co Fol neg Fine LocArc)

/-- Almost surely every ray of an ordinary family in a window is fine: it walks consistently through the
exhausting windows of its window. -/
theorem ae_fine {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {k : ℝ} {z : ℕ → ℂ}
    {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U 0) k P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
  ae_all_iff.2 fun i => IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N28_4Fin.good hf.1)
    (show (Seed.flow k 0 0).q < 4 from hf.1.2) hf.2.1 (hf.2.2.2.2.1 i)

/-- The data of a proper background which fits a seed: the window is Greenian, not the whole plane and
connected, and the mean is harmonic. -/
theorem proper_data {U : Window} {m : ℂ → ℝ} {p : Seed} (h : (Background.proper U m).fits p) :
    Greenian U ∧ U ≠ ⊤ ∧ Harmonic (points U) m ∧ IsConnected (points U) := by
  obtain ⟨hv, hc, -⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hv.resolve_right fun h => h.2.2
  exact ⟨h1, h2, h3, hc⟩

/-- Two paths which agree near a time have the same germ there. -/
theorem germ_eq {x x' : ℝ → ℂ} {s : ℝ} (h : ∀ᶠ r in 𝓝 s, x r = x' r) :
    IGBlueprint.Lib.N28_4Fin.Germ x x' s s := by
  obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨ε, hε, id, rfl, continuousOn_id, strictMono_id.strictMonoOn _, fun r hr => ?_⟩
  exact (h1 (by rwa [Real.closedBall_eq_Icc])).symm

/-- The level `n` of the disc of centre `c` and radius `r`: the concentric open disc of radius
`r - r/(n+2)`. -/
def lv (c : ℂ) (r : ℝ) (n : ℕ) : Window := win (Metric.ball c (r - r / ((n : ℝ) + 2)))

theorem points_lv (c : ℂ) (r : ℝ) (n : ℕ) :
    points (lv c r n) = Metric.ball c (r - r / ((n : ℝ) + 2)) :=
  Metric.isOpen_ball.interior_eq

/-- The radii of the levels are positive, smaller than the radius of the disc, and increasing. -/
theorem lv_rad {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < r - r / ((n : ℝ) + 2) ∧ r - r / ((n : ℝ) + 2) < r ∧
    r - r / ((n : ℝ) + 2) < r - r / (((n + 1 : ℕ) : ℝ) + 2) := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : r / ((n : ℝ) + 2) < r := div_lt_self hr (by linarith [n.cast_nonneg (α := ℝ)])
  have h4 : 0 < r / ((n : ℝ) + 2) := div_pos hr h2
  have h5 : r / (((n + 1 : ℕ) : ℝ) + 2) < r / ((n : ℝ) + 2) :=
    div_lt_div_of_pos_left hr h2 (by push_cast; linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem lv_closure {r : ℝ} (c : ℂ) (n : ℕ) :
    closure (points (lv c r n)) ⊆ Metric.closedBall c (r - r / ((n : ℝ) + 2)) := by
  rw [points_lv]; exact Metric.closure_ball_subset_closedBall

/-- Each level lies compactly inside the next one. -/
theorem lv_step {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : insideCompactly (lv c r n) (lv c r (n + 1)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (lv_closure c n), ?_⟩
  rw [points_lv c r (n + 1)]
  exact (lv_closure c n).trans (Metric.closedBall_subset_ball (lv_rad hr n).2.2)

/-- Each level lies compactly inside the disc. -/
theorem lv_in {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : insideCompactly (lv c r n) (win (Metric.ball c r)) := by
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (lv_closure c n), ?_⟩
  show _ ⊆ interior (Metric.ball c r)
  rw [Metric.isOpen_ball.interior_eq]
  exact (lv_closure c n).trans (Metric.closedBall_subset_ball (lv_rad hr n).2.1)

/-- Each level is connected. -/
theorem lv_conn {r : ℝ} (hr : 0 < r) (c : ℂ) (n : ℕ) : IsConnected (points (lv c r n)) := by
  rw [points_lv]
  exact ⟨⟨c, Metric.mem_ball_self (lv_rad hr n).1⟩, (convex_ball _ _).isPreconnected⟩

/-- A compact subset of the disc lies in some level. -/
theorem lv_cover {r : ℝ} (hr : 0 < r) (c : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points (win (Metric.ball c r))) : ∃ n, K ⊆ points (lv c r n) := by
  have hmono : Monotone fun n => points (lv c r n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (lv_step hr c n).2
  refine hK.elim_directed_cover (fun n => points (lv c r n)) (fun n => (lv c r n).isOpen) (fun w hw => ?_)
    (directed_of_isDirected_le hmono)
  have h1 : dist w c < r := by
    have := hKU hw
    change w ∈ interior (Metric.ball c r) at this
    rwa [Metric.isOpen_ball.interior_eq, Metric.mem_ball] at this
  have h2 : 0 < r - dist w c := sub_pos.2 h1
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist w c))
  refine mem_iUnion.2 ⟨n, ?_⟩
  show w ∈ points (lv c r n)
  rw [points_lv, Metric.mem_ball]
  have h3 : r / ((n : ℝ) + 2) < r - dist w c := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ h2] at hn
    nlinarith
  linarith

/-- A live time of a fine ray comes before every exit of the ray from all high enough levels of an
exhaustion of its window. -/
theorem before_exit' {U : Window} {L : ℕ → Window} (hLm : Monotone fun n => points (L n))
    (hLx : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ n, K ⊆ points (L n))
    {γ : Ray} {z : ℂ} (hz : z ∈ points U) (hf : Fine (around U z) γ) {s : ℝ}
    (hs : s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z) γ) : ∃ n₀, ∀ n ≥ n₀, z ∈ points (L n) ∧
      ∀ T, IGBlueprint.Lib.N43_1Fin.pos U z γ T ∉ points (L n) → s < T := by
  obtain ⟨n, hn⟩ := hs
  have h1 : IsCompact ((γ n).trace s) :=
    IGBlueprint.Lib.N25_1Fin.isCompact_trace' (hf.walks.continuous_η n) (hf.walks.geo n).1 s
  have h2 : (fun w => w + z) '' (γ n).trace s ⊆ points U := by
    rintro _ ⟨w, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · simpa using hz
    · have hr' : r ≤ Ray.endTime (around U z) γ n := le_trans hr hn
      have h3 := (IGBlueprint.Lib.N28_2Fin.points_around' U z).1
        (hf.walks.pos_mem (show r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z) γ from ⟨n, hr'⟩))
      rw [(hf.walks.read hr').2] at h3
      exact h3
  obtain ⟨n₀, h3⟩ := hLx _ (h1.image (continuous_id.add continuous_const)) h2
  refine ⟨n₀, fun m hm => ⟨hLm hm (h3 ⟨0, mem_insert _ _, zero_add z⟩), fun T hT => ?_⟩⟩
  by_contra hcon
  have hle : T ≤ s := not_lt.1 hcon
  refine hT (hLm hm (h3 ⟨(γ n).η T, mem_insert_of_mem _ ⟨T, hle, rfl⟩, ?_⟩))
  show (γ n).η T + z = IGBlueprint.Lib.N25_6Fin.posAt _ _ _ + z
  rw [(hf.walks.read (hle.trans hn)).2]

/-- For a ray of an ordinary family in a proper window, the plane reading of the field near a level
gives the ray stopped at its exit from the level. -/
theorem code_fam {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U W O : Window} {m : ℂ → ℝ} {k : ℝ}
    {z : ℕ → ℂ} {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U m) k P z (fun _ => 0) h γ)
    (hF : ∃ F, PlaneVersion (IGBlueprint.Lib.N28_4Fin.sd k) F) (i : ℕ) (hz : z i ∈ points W)
    (hWc : IsConnected (points W)) (hOc : IsConnected (points O)) (hWO : insideCompactly W O)
    (hO : insideCompactly O U) :
    ∀ᵐ x ∂P, IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) W O (restrictField O (h x)) =
      (Ray.stop (around U (z i)) (around W (z i)) (γ x i)).exitPath (around W (z i)) := by
  obtain ⟨hHG, hHt, hm, hHc⟩ := proper_data hf.2.1
  have hWU : insideCompactly W U := ⟨hWO.1, hWO.2.trans (subset_closure.trans hO.2)⟩
  have hzU : z i ∈ points U := hWU.2 (subset_closure hz)
  have hs := IGBlueprint.Lib.N43_1Fin.sample_proper (φ := 0) hHt (hf.2.2.2.2.1 i)
  have hV := IGBlueprint.Lib.N30_2Around.properData_around (0 * (IGBlueprint.Lib.N28_4Fin.sd k).σ)
    hHG hHt hHc hm hzU
  have hE := IGBlueprint.Lib.N25_1Fin.exitLaws_of IGBlueprint.Lib.N22_1Fin.n22_1_of
    (IGBlueprint.Lib.N28_4Fin.good hf.1) hV
  have hWe : exitWindow (around W (z i)) (around U (z i)) :=
    IGBlueprint.Lib.N43_1Fin.exit_around hz hWc hWU
  have hOe : exitWindow (around O (z i)) (around U (z i)) :=
    IGBlueprint.Lib.N43_1Fin.exit_around (hWO.2 (subset_closure hz)) hOc hO
  have hl := IGBlueprint.Lib.N25_1Fin.law_stop hE hs hWe
  have h4 := IGBlueprint.Lib.N43_1Fin.gr_exit (IGBlueprint.Lib.N28_4Fin.good hf.1) hF hV hWe hOe
    (IGBlueprint.Lib.N43_1Fin.inside_around hWO) (hE.pres _ hWe)
  rw [← hl.2] at h4
  filter_upwards [ae_of_ae_map hl.1 h4] with x hx
  unfold IGBlueprint.Lib.N43_2Fin.rd
  rw [← IGBlueprint.Lib.N43_1Fin.restrict_move (fun w hw => hO.2 (subset_closure hw))]
  exact hx

/-- **The rays of an ordinary family in a proper window are plane rays up to each level.** For each level
of an exhaustion there is a plane field with a given almost sure property whose rays from the seeds agree
with the rays of the family up to their exit from the level. -/
theorem copy_fam {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k : ℝ}
    {z : ℕ → ℂ} {h : Ω → Fld U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper U m) k P z (fun _ => 0) h γ)
    {F : WPField (IGBlueprint.Lib.N28_4Fin.sd k).r → PlaneRay}
    (hF : PlaneVersion (IGBlueprint.Lib.N28_4Fin.sd k) F)
    {L : ℕ → Window} (hLs : ∀ n, insideCompactly (L n) (L (n + 1))) (hLi : ∀ n, insideCompactly (L n) U)
    (hLc : ∀ n, IsConnected (points (L n))) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), Q g) :
    ∀ᵐ x ∂P, ∀ n, ∃ g, Q g ∧ ∀ i, z i ∈ points (L n) →
      ∃ T ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i),
        (∀ t < T, IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) t ∈ points (L n)) ∧
        IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) T ∉ points (L n) ∧
        ∀ t ≤ T, IGBlueprint.Lib.N43_1Fin.pos U (z i) (γ x i) t = IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g t := by
  obtain ⟨hHG, hHt, hm, -⟩ := proper_data hf.2.1
  have hk := hf.1
  have hlaw0 : (Background.proper U m).law = gffLaw U m := ite_eq_right hHt
  have hlaw := hf.2.2.2.1
  rw [hlaw0] at hlaw
  refine ae_all_iff.2 fun n => ?_
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (IGBlueprint.Lib.N28_4Fin.good hk)
  let G : Gauge := .turns (IGBlueprint.Lib.N28_4Fin.sd k).r
  have hGp : G.plane := hr
  set O := L (n + 1)
  have hOn : (points O).Nonempty := (hLc (n + 1)).1
  have hOU : insideCompactly O U := hLi (n + 1)
  let S : Set PlaneField := {g | Q g ∧ ∀ i, z i ∈ points (L n) →
    IGBlueprint.Lib.N28_4Fin.Nice (IGBlueprint.Lib.N28_4Fin.ray F 0 (z i) g) ∧
    IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) (L n) O (restrictField O g) =
      (IGBlueprint.Lib.N28_4Fin.ray F 0 (z i) g).exitPath (around (L n) (z i))}
  have hS : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), g ∈ S := by
    refine hQ.and (ae_all_iff.2 fun i => ?_)
    by_cases hi : z i ∈ points (L n)
    · filter_upwards [IGBlueprint.Lib.N28_4Fin.ae_ray hk hF 0 (z i),
        IGBlueprint.Lib.N43_2Fin.plane_code (θ := 0) hk hF hi (hLs n)] with g a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  have := IGBlueprint.Lib.N28_4Fin.isProb_plaw (IGBlueprint.Lib.N28_4Fin.good hk)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hlift : ∀ᵐ x ∂P, ∃ g ∈ S, G.localize O g = G.localize O (h x) := by
    have hpin : Measurable (G.pin : Fld O → Fld O) := IGBlueprint.Lib.N25_2Pin.measurable_pin hOn hGp
    have hLp : Measurable (G.localize O : PlaneField → Fld O) :=
      hpin.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize O : Fld U → Fld O) :=
      hpin.comp (IGBlueprint.Lib.N2_3R.measurable_restrictField (subset_closure.trans hOU.2))
    have h5 : (gffLaw U m).map (G.localize O) ≪
        (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k)).map (G.localize O) := by
      have h6 := (IGBlueprint.Lib.N25_2.clause_one hGp hHG hm hOU).1
      have h7 : (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k)).map (G.localize O) =
          G.planeLaw O := by
        unfold IGBlueprint.Lib.N28_4Fin.plaw
        rw [IGBlueprint.Lib.N28_3.plane_background_law (IGBlueprint.Lib.N28_4Fin.good hk),
          Measure.map_map hLp (IGBlueprint.Lib.N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    have h8 : ∀ᵐ f ∂(P.map h), ∃ g ∈ S, G.localize O g = G.localize O f := by
      have e : P.map h = gffLaw U m := hlaw.2
      rw [e]
      exact ae_of_ae_map hLu.aemeasurable (h5.ae_le (IGBlueprint.Lib.N31_1Fin.exists_loc_lift hLp hS))
    exact ae_of_ae_map hlaw.1 h8
  have hread : ∀ᵐ x ∂P, ∀ i, z i ∈ points (L n) →
      IGBlueprint.Lib.N25_1Fin.Rg (IGBlueprint.Lib.N28_4Fin.sd k) (around U (z i)) (γ x i) ∧
      IGBlueprint.Lib.N43_2Fin.rd k 0 (z i) (L n) O (restrictField O (h x)) =
        (Ray.stop (around U (z i)) (around (L n) (z i)) (γ x i)).exitPath (around (L n) (z i)) := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : z i ∈ points (L n)
    · filter_upwards [IGBlueprint.Lib.N43_1Fin.ae_rg_one (IGBlueprint.Lib.N28_4Fin.good hk) hf.2.1
          (hf.2.2.2.2.1 i),
        code_fam hf ⟨F, hF⟩ i hi (hLc n) (hLc (n + 1)) (hLs n) hOU] with x a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hi
  filter_upwards [hlift, hread] with x ⟨g, ⟨hgQ, hg⟩, hgh⟩ h2
  refine ⟨g, hgQ, fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := hg i hi
  obtain ⟨a3, a4⟩ := h2 i hi
  refine IGBlueprint.Lib.N43_2Fin.same_path a3 a1 hi (hLi n) ?_
  rw [← a4, ← a2]
  unfold IGBlueprint.Lib.N43_2Fin.rd
  congr 1
  have hv : ∀ w ∈ points (around O (z i)), w + z i ∈ points O := fun w hw =>
    IGBlueprint.Lib.N25_1Fin.mem_around.1 hw
  change G.pin (restrictField O g) = G.pin (restrictField O (h x)) at hgh
  rw [← IGBlueprint.Lib.N31_1Fin.reduce_pin hOn hr hv,
    ← IGBlueprint.Lib.N31_1Fin.reduce_pin hOn hr hv (T := restrictField O g), hgh]

/-- Almost surely, whenever two rays of an ordinary family in a disc meet and arrive at the meeting point
together, they also leave it together. -/
theorem ae_keep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : ℂ} {ε : ℚ} {k : ℝ} {z : ℕ → ℂ}
    {h : Ω → Fld (win (Metric.ball c ε))} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) k P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i j, ∀ s ∈ (famRay (win (Metric.ball c ε)) k z (γ x) i).I,
      ∀ t ∈ (famRay (win (Metric.ball c ε)) k z (γ x) j).I,
      (famRay (win (Metric.ball c ε)) k z (γ x) i).pos s = (famRay (win (Metric.ball c ε)) k z (γ x) j).pos t →
      Co (neg (famRay (win (Metric.ball c ε)) k z (γ x) i).pos)
        (neg (famRay (win (Metric.ball c ε)) k z (γ x) j).pos) (-s) (-t) →
      Co (famRay (win (Metric.ball c ε)) k z (γ x) i).pos (famRay (win (Metric.ball c ε)) k z (γ x) j).pos s t := by
  have hr : (0 : ℝ) < ε :=
    Metric.nonempty_ball.1 ⟨_, interior_subset (s := Metric.ball c (ε : ℝ)) (hf.2.2.2.2.1 0).1⟩
  have hG3 := IGBlueprint.Lib.N28_4Fin.graph28_3 IGBlueprint.Lib.N29_12Fin.frozen27_5
    IGBlueprint.Lib.N28_2Proof.n28_2 hf.1
  obtain ⟨F, hF⟩ := hG3.2.1
  -- in the plane, two rays of the same angle which arrive together at a common point leave it together
  have h0 : ∀ᵐ g ∂IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd k), ∀ i j : ℕ, ∀ s t : ℝ,
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g s = IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g t →
      Co (neg (IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g)) (neg (IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g))
        (-s) (-t) →
      Co (IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g) (IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g) s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact (IGBlueprint.Lib.N28_4Fin.ae_contact IGBlueprint.Lib.N29_12Fin.frozen27_5
      IGBlueprint.Lib.N28_2Proof.n28_2 hf.1 hG3.1 hF 0 (z i) (z j)).mono
        fun g h s t hst => (h s t hst).1.keep
  -- the rays of the family are plane rays up to each level of the disc
  have h1 := copy_fam hf hF (lv_step hr c) (lv_in hr c) (lv_conn hr c) h0
  have hm : Monotone fun n => points (lv c ε n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (lv_step hr c n).2
  filter_upwards [h1, ae_fine hf] with x h2 h3 i j s hs t ht hst hc
  obtain ⟨n₁, hn₁⟩ := before_exit' hm (fun K hK hKU => lv_cover hr c hK hKU) (hf.2.2.2.2.1 i).1 (h3 i) hs
  obtain ⟨n₂, hn₂⟩ := before_exit' hm (fun K hK hKU => lv_cover hr c hK hKU) (hf.2.2.2.2.1 j).1 (h3 j) ht
  obtain ⟨g, hg, h5⟩ := h2 (max n₁ n₂)
  obtain ⟨w1, a1⟩ := hn₁ _ (le_max_left _ _)
  obtain ⟨z1, a2⟩ := hn₂ _ (le_max_right _ _)
  obtain ⟨T, -, -, b2, b3⟩ := h5 i w1
  obtain ⟨T', -, -, c2, c3⟩ := h5 j z1
  have d1 := a1 T b2
  have d2 := a2 T' c2
  -- near the given times each ray of the family is the corresponding plane ray
  have q1 : ∀ᶠ r in 𝓝 s, (famRay (win (Metric.ball c ε)) k z (γ x) i).pos r =
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z i) g r := by
    filter_upwards [(IGBlueprint.Lib.N28_2Fin.isOpen_alive (h3 i).walks).mem_nhds hs, gt_mem_nhds d1]
      with r e1 e2
    exact (IGBlueprint.Lib.N43_1Fin.ray_pos_eq (k := k) (θ := 0) (h3 i) e1).trans (b3 r e2.le)
  have q2 : ∀ᶠ r in 𝓝 t, (famRay (win (Metric.ball c ε)) k z (γ x) j).pos r =
      IGBlueprint.Lib.N28_4Fin.ln F 0 (z j) g r := by
    filter_upwards [(IGBlueprint.Lib.N28_2Fin.isOpen_alive (h3 j).walks).mem_nhds ht, gt_mem_nhds d2]
      with r e1 e2
    exact (IGBlueprint.Lib.N43_1Fin.ray_pos_eq (k := k) (θ := 0) (h3 j) e1).trans (c3 r e2.le)
  have g1 := germ_eq q1
  have g2 := germ_eq q2
  have e1 := q1.self_of_nhds
  have e2 := q2.self_of_nhds
  exact (g1.co.trans (hg i j s t (e1.symm.trans (hst.trans e2))
    ((g1.co_neg.symm.trans hc).trans g2.co_neg))).trans g2.co.symm

/-- If a curve inside the window is followed by a fine ray on every initial stretch, then the following
times stay bounded and their supremum is still a live time of the ray. -/
theorem stay_fol {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} {j : ℤ}
    (h : Fine (around U z) γ) {x : ℝ → ℂ} {s e : ℝ} {σ : ℝ → ℝ} (hse : s < e)
    (ht : ∀ r ∈ Ico s e, Fol x (Passage.fromRay U z γ p θ j).pos s r σ)
    (hσ : σ s ∈ (Passage.fromRay U z γ p θ j).I) (hc : ContinuousOn x (Icc s e))
    (hU : x '' Icc s e ⊆ points U) :
    BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ (Passage.fromRay U z γ p θ j).I := by
  set c := Passage.fromRay U z γ p θ j with hcd
  set V := around U z with hV
  have hs : s ∈ Ico s e := ⟨le_rfl, hse⟩
  by_contra hcon
  -- otherwise the followed times pass every exit time of the ray
  have key : ∀ n, ∃ r ∈ Ico s e, Ray.endTime V γ n < σ r := by
    by_contra! h1
    obtain ⟨n, h2⟩ := h1
    have h3 : ∀ y ∈ σ '' Ico s e, y ≤ Ray.endTime V γ n := by
      rintro _ ⟨r, hr, rfl⟩; exact h2 r hr
    exact hcon ⟨⟨_, h3⟩, n, csSup_le ⟨_, mem_image_of_mem _ hs⟩ h3⟩
  -- the curve lies in one of the exhausting windows
  have hK : IsCompact ((fun w => w - z) '' (x '' Icc s e)) :=
    (isCompact_Icc.image_of_continuousOn hc).image (by fun_prop)
  have hKV : (fun w => w - z) '' (x '' Icc s e) ⊆ ⋃ n, points (exhauster V n) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : w - z ∈ points V := (IGBlueprint.Lib.N28_2Fin.points_around' U z).2 (by simpa using hU hw)
    obtain ⟨n, hn⟩ : ∃ n, w - z ∈ points (exhauster V n) := by
      by_contra! h2
      rw [← h.cover] at h1
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact h2 i hi
    exact mem_iUnion.2 ⟨n, hn⟩
  have hmono : Monotone fun n => points (exhauster V n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (h.walks.nestedCl n)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => (exhauster V n).isOpen) hKV
    (directed_of_isDirected_le hmono)
  obtain ⟨m, hm⟩ := hσ
  set N := max n m with hN
  have hmN : Ray.endTime V γ m ≤ Ray.endTime V γ N := (h.walks.past (le_max_right n m)).1
  obtain ⟨r, hr, hr'⟩ := key N
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc hr.1 (ht r hr).cont
    (⟨hm.trans hmN, hr'.le⟩ : Ray.endTime V γ N ∈ Icc (σ s) (σ r))
  -- at the exit time the ray would be inside the window it leaves
  have h1 : c.pos (σ q) = x q := (ht r hr).pos q hq
  rw [hqe, hcd, h.pos_eq (IGBlueprint.Lib.N25_6Fin.endTime_alive N), (h.walks.read le_rfl).2] at h1
  have h2 : (γ N).η (Ray.endTime V γ N) ∈ points (exhauster V N) := by
    refine hmono (le_max_left n m) (hn ⟨x q, ⟨q, ⟨hq.1, hq.2.trans hr.2.le⟩, rfl⟩, ?_⟩)
    show x q - z = _
    rw [← h1]; ring
  exact (h.walks.cons N).1.1 h2

/-- Matched stretches which start together agree wherever the second curve is simple near the matched
times. -/
theorem fol_eqOn' {x y : ℝ → ℂ} {s u : ℝ} {σ τ : ℝ → ℝ} (h : Fol x y s u σ) (h' : Fol x y s u τ)
    (hy : ∀ r ∈ Icc s u, LocArc y (σ r)) (h0 : σ s = τ s) : EqOn σ τ (Icc s u) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc s u) := by
    have := (h.cont.sub h'.cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Pi.sub_apply, sub_eq_zero]
    tauto
  refine fun r hr => (hcl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) hr
  rintro r ⟨hr, hsr⟩
  obtain ⟨N, hN, hi⟩ := IGBlueprint.Lib.N28_4Fin.inj_nhds (hy r ⟨hsr.1, hsr.2.le⟩)
  have hr' : r ∈ Icc s u := ⟨hsr.1, hsr.2.le⟩
  have hle : 𝓝[>] r ≤ 𝓝[Icc s u] r := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hsr.2]
    exact nhdsWithin_mono _ fun q hq => ⟨hsr.1.trans hq.1.le, hq.2⟩
  have e1 := ((h.cont r hr').mono_left hle).eventually_mem hN
  have hr2 : σ r = τ r := hr
  have e2 := ((h'.cont r hr').mono_left hle).eventually_mem (show N ∈ 𝓝 (τ r) from hr2 ▸ hN)
  filter_upwards [e1, e2, Ioc_mem_nhdsGT hsr.2] with q q1 q2 q3
  have hq : q ∈ Icc s u := ⟨hsr.1.trans q3.1.le, q3.2⟩
  exact hi q1 q2 ((h.pos q hq).trans (h'.pos q hq).symm)

/-- Matched stretches on every initial piece of `[s, U)` have a matched limit on `[s, U]`, provided the
first curve is continuous on `[s, U]`, the matched times are bounded, and the second curve is continuous at
their supremum. -/
theorem fol_limit' {x y : ℝ → ℂ} {s U : ℝ} {σ : ℝ → ℝ} (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol x y s q σ) (hxc : ContinuousOn x (Icc s U))
    (hbd : BddAbove (σ '' Ico s U)) (hyc : ContinuousAt y (sSup (σ '' Ico s U))) :
    Fol x y s U (Function.update σ U (sSup (σ '' Ico s U))) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
  set T := sSup (σ '' Ico s U)
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    have hne : (σ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨r, hqr, hrU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hrU⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hrU⟩, rfl⟩)
  have hyT : y T = x U := by
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := hyc.tendsto.comp hT
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) := (hxc U ⟨hsU.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset hIo Ico_subset_Icc_self))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q ∈ Ico s U, Function.update σ U T q = σ q := fun q hq =>
    Function.update_of_ne hq.2.ne _ _
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt σ (Icc s U) q := by
        obtain ⟨r, hqr, hrU⟩ := exists_between hlt'
        refine ((h r ⟨hq.1.trans hqr.le, hrU⟩).cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)]
          with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update σ q T) (Iio q) q := by
        rw [continuousWithinAt_update_same]
        exact hT.mono_left (nhdsWithin_mono _ sdiff_subset)
      have h2 : ContinuousWithinAt (Function.update σ q T) (Iic q) q :=
        continuousWithinAt_Iio_iff_Iic.1 h1
      exact h2.mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hmono hpU ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hpos q ⟨hq.1, hlt'⟩
    · rw [Function.update_self]; exact hyT

/-- Two paths, the second of which leaves every common point together with the first whenever they
arrived there together: a matched stretch from `(s, t)` extends up to any later time `v'` of the first
path, as long as the second path stays alive along every matched stretch. -/
theorem continue_gen {a b : Passage} (pa : IGBlueprint.Lib.N28_2Fin.IsPath a)
    (pb : IGBlueprint.Lib.N28_2Fin.IsPath b)
    (hkeep : ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → Co (neg a.pos) (neg b.pos) (-s) (-t) →
      Co a.pos b.pos s t)
    {s t v' : ℝ} (hs : s ∈ a.I) (ht : t ∈ b.I) (hv' : v' ∈ a.I)
    (stay : ∀ e σ, s < e → e ≤ v' → (∀ r ∈ Ico s e, Fol a.pos b.pos s r σ) → σ s ∈ b.I →
      BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ b.I)
    {u₀ : ℝ} (hu₀ : s < u₀) (hu₀v : u₀ ≤ v') {σ₀ : ℝ → ℝ} (hσ₀ : σ₀ s = t) (hσ₀I : σ₀ u₀ ∈ b.I)
    (hf₀ : Fol a.pos b.pos s u₀ σ₀) :
    ∃ σ, σ s = t ∧ σ v' ∈ b.I ∧ Fol a.pos b.pos s v' σ := by
  classical
  -- the times up to which a matched stretch from `(s, t)` exists
  let S := {u | s < u ∧ u ≤ v' ∧ ∃ σ : ℝ → ℝ, σ s = t ∧ σ u ∈ b.I ∧ Fol a.pos b.pos s u σ}
  have hSB : BddAbove S := ⟨v', by rintro u ⟨-, hu, -⟩; exact hu⟩
  have hS0 : u₀ ∈ S := ⟨hu₀, hu₀v, σ₀, hσ₀, hσ₀I, hf₀⟩
  set U := sSup S with hUdef
  have hUs : s < U := lt_of_lt_of_le hu₀ (le_csSup hSB hS0)
  have hUv : U ≤ v' := csSup_le ⟨_, hS0⟩ (by rintro u ⟨-, hu, -⟩; exact hu)
  have hUa : U ∈ a.I := pa.ord.out hs hv' ⟨hUs.le, hUv⟩
  have hex : ∀ q ∈ Ico s U, ∃ u ∈ S, q < u := fun q hq => exists_lt_of_lt_csSup ⟨_, hS0⟩ hq.2
  have inB : ∀ u σ, σ s = t → σ u ∈ b.I → Fol a.pos b.pos s u σ → ∀ r ∈ Icc s u, σ r ∈ b.I :=
    fun u σ h0 hu hf r hr => pb.ord.out (by rw [h0]; exact ht) hu (hf.maps hr)
  have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = t ∧ σ q ∈ b.I ∧ Fol a.pos b.pos s q σ :=
    fun q => by
      by_cases hq : q ∈ Ico s U
      · obtain ⟨u, ⟨-, -, σ, h0, hu, hf⟩, hqu⟩ := hex q hq
        exact ⟨σ, fun _ => ⟨h0, inB u σ h0 hu hf q ⟨hq.1, hqu.le⟩, hf.mono' le_rfl hqu.le⟩⟩
      · exact ⟨id, fun h => absurd h hq⟩
  choose G hG using hsig
  -- the matched stretches agree, so they combine into one
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
    have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
    refine fol_eqOn' (hG p hp').2.2 ((hG q hq).2.2.mono' le_rfl hp.2) (fun r hr => ?_)
      ((hG p hp').1.trans (hG q hq).1.symm) ⟨hp.1, le_rfl⟩
    exact IGBlueprint.Lib.N28_2Fin.locArc_of
      (pb.arc _ (inB p (G p) (hG p hp').1 (hG p hp').2.1 (hG p hp').2.2 r hr))
  have hRF : ∀ q ∈ Ico s U, Fol a.pos b.pos s q R := fun q hq =>
    ⟨(hG q hq).2.2.cont.congr (hR q hq), (hG q hq).2.2.mono.congr (hR q hq).symm, fun r hr => by
      rw [hR q hq hr]; exact (hG q hq).2.2.pos r hr⟩
  have hRs : R s = t := (hG s ⟨le_rfl, hUs⟩).1
  -- the limit of the matched stretches
  have hst := stay U R hUs hUv hRF (by rw [hRs]; exact ht)
  have hT : sSup (R '' Ico s U) ∈ b.I := hst.2
  have hρ := fol_limit' hUs hRF (pa.contIcc hs hUa) hst.1
    (IGBlueprint.Lib.N28_2Fin.locArc_of (pb.arc _ hT)).contAt
  set T := sSup (R '' Ico s U) with hTdef
  set ρ := Function.update R U T with hρdef
  have hρU : ρ U = T := Function.update_self _ _ _
  have hρs : ρ s = t := by
    rw [hρdef, Function.update_of_ne hUs.ne]
    exact hRs
  rcases hUv.lt_or_eq with hlt | heq
  · -- before `v'` the two paths leave the common point together, so the stretch goes on
    exfalso
    have hpos : a.pos U = b.pos T := by rw [← hρU]; exact (hρ.pos U ⟨hUs.le, le_rfl⟩).symm
    have hin : Co (neg a.pos) (neg b.pos) (-U) (-T) :=
      ⟨-s, by simpa using hUs, _, by simp [hρU], IGBlueprint.Lib.N28_4Fin.fol_neg hρ⟩
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := hkeep U hUa T hT hpos hin
    obtain ⟨dT, hdT, hTI, -⟩ := pb.arc T hT
    obtain ⟨u₂, hu₂, hu₂e, hτ₂⟩ := hfτ.short hu₁ (lt_min hdT (sub_pos.2 hlt))
    have hfτ' := hfτ.mono' le_rfl hu₂.2
    have hg := IGBlueprint.Lib.N28_4Fin.Fol.glue hρ hfτ' hUs.le hu₂.1.le (hρU.trans hτ.symm)
    have hlt2 : τ U < τ u₂ := hfτ'.mono ⟨le_rfl, hu₂.1.le⟩ ⟨hu₂.1.le, le_rfl⟩ hu₂.1
    have hm := min_le_left dT (v' - U)
    have hm2 := min_le_right dT (v' - U)
    have hτ₂I : τ u₂ ∈ b.I := hTI ⟨by linarith, by linarith⟩
    have hmem : u₂ ∈ S := ⟨hUs.trans hu₂.1, by linarith, _,
      by simp only [ite_eq_left hUs.le]; exact hρs,
      by simp only [ite_eq_right (not_le.2 hu₂.1)]; exact hτ₂I, hg⟩
    exact absurd (le_csSup hSB hmem) (not_le.2 hu₂.1)
  · refine ⟨ρ, hρs, ?_, ?_⟩
    · rw [← heq, hρU]; exact hT
    · rw [← heq]; exact hρ

/-- Two fine rays in one window which arrive together at every common point also leave it together; then a
common stretch of the two rays continues as long as the first ray lives. -/
theorem continue_of_keep {V : Window} {k : ℝ} {z : ℕ → ℂ} {g : ℕ → Ray} {i j : ℕ}
    (hi : Fine (around V (z i)) (g i)) (hj : Fine (around V (z j)) (g j))
    (hkeep : ∀ s ∈ (famRay V k z g i).I, ∀ t ∈ (famRay V k z g j).I,
      (famRay V k z g i).pos s = (famRay V k z g j).pos t →
      Co (neg (famRay V k z g i).pos) (neg (famRay V k z g j).pos) (-s) (-t) →
      Co (famRay V k z g i).pos (famRay V k z g j).pos s t)
    {s v t w : ℝ} (hsv : s < v) (hv : v ∈ (famRay V k z g i).I) (htw : t < w) (hw : w ∈ (famRay V k z g j).I)
    (hpc : (famRay V k z g i).piece s v = (famRay V k z g j).piece t w)
    {v' : ℝ} (hv' : v' ∈ (famRay V k z g i).I) (hvv : v ≤ v') :
    ∃ w' ∈ (famRay V k z g j).I, t < w' ∧ (famRay V k z g i).piece s v' = (famRay V k z g j).piece t w' := by
  have pa : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V k z g i) :=
    hi.isPath (p := .flow k 0 0) (θ := 0) (j := 0)
  have pb : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V k z g j) :=
    hj.isPath (p := .flow k 0 0) (θ := 0) (j := 0)
  have hs : s ∈ (famRay V k z g i).I :=
    IGBlueprint.Lib.N28_2Fin.low_alive (V := around V (z i)) (γ := g i) hv hsv.le
  have ht : t ∈ (famRay V k z g j).I :=
    IGBlueprint.Lib.N28_2Fin.low_alive (V := around V (z j)) (γ := g j) hw htw.le
  have ca := pa.contIcc hs hv
  have cb := pb.contIcc ht hw
  have harc : IGBlueprint.Lib.N28_2Fin.arc (famRay V k z g i).pos s v =
      IGBlueprint.Lib.N28_2Fin.arc (famRay V k z g j).pos t w := hpc
  -- the common piece starts as a matched stretch
  have h0 := IGBlueprint.Lib.N28_2Fin.arc_start hsv.le htw.le ca cb harc
  obtain ⟨u₀, hu₀, σ₀, hσ₀, hσ₀w, hf₀⟩ := IGBlueprint.Lib.N28_2Fin.fol_of_arc
    (IGBlueprint.Lib.N28_2Fin.locArc_of (pa.arc s hs)) (IGBlueprint.Lib.N28_2Fin.locArc_of (pb.arc t ht))
    h0 hsv htw ca cb harc
  have hσ₀le : σ₀ s ≤ σ₀ u₀ := hf₀.mono.monotoneOn ⟨le_rfl, hu₀.1.le⟩ ⟨hu₀.1.le, le_rfl⟩ hu₀.1.le
  have hσ₀I : σ₀ u₀ ∈ (famRay V k z g j).I := pb.ord.out ht hw ⟨by rw [← hσ₀]; exact hσ₀le, hσ₀w⟩
  -- the second ray stays alive along every matched stretch inside the window
  have stay : ∀ e σ, s < e → e ≤ v' →
      (∀ r ∈ Ico s e, Fol (famRay V k z g i).pos (famRay V k z g j).pos s r σ) →
      σ s ∈ (famRay V k z g j).I →
      BddAbove (σ '' Ico s e) ∧ sSup (σ '' Ico s e) ∈ (famRay V k z g j).I := by
    intro e σ hse hev hF hσs
    refine stay_fol (p := .flow k 0 0) (θ := 0) (j := 0) hj hse hF hσs
      (pa.contIcc hs (pa.ord.out hs hv' ⟨hse.le, hev⟩)) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hrI : r ∈ (famRay V k z g i).I := pa.ord.out hs hv' ⟨hr.1, hr.2.trans hev⟩
    have e1 := hi.pos_eq (p := .flow k 0 0) (θ := 0) (j := 0) hrI
    change (Passage.fromRay V (z i) (g i) (.flow k 0 0) 0 0).pos r ∈ points V
    rw [e1]
    exact (IGBlueprint.Lib.N28_2Fin.points_around' V (z i)).1 (hi.walks.pos_mem hrI)
  obtain ⟨σ, hσs, hσI, hF⟩ :=
    continue_gen pa pb hkeep hs ht hv' stay hu₀.1 (hu₀.2.trans hvv) hσ₀ hσ₀I hf₀
  have hsv' : s < v' := hsv.trans_le hvv
  have hlt : σ s < σ v' := hF.mono ⟨le_rfl, hsv'.le⟩ ⟨hsv'.le, le_rfl⟩ hsv'
  refine ⟨σ v', hσI, by rw [← hσs]; exact hlt, ?_⟩
  have e := IGBlueprint.Lib.N28_2Fin.arc_of_fol hsv' (pa.contIcc hs hv')
    (pb.contIcc (by rw [hσs]; exact ht) hσI) hF
  rw [hσs] at e
  exact e

end Piece

/-! The piece (ig-general, 23 December 2026). Not a word of the statement changes. Further hypotheses of the theorem are
allowed only as named pieces with a supplier. -/

theorem staysMerged (p : PairParameters) (hp : p.good) : StaysMerged p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [Piece.ae_fine hf, Piece.ae_keep hf] with x h1 h2
  intro i j s v t w a b hsv hv htw hw hag v' hv' hvv
  exact Piece.continue_of_keep (h1 i) (h1 j) (h2 i j) hsv hv htw hw hag.1 hv' hvv

end IGBlueprint.QLines
end
end File_StaysMerged

section File_Suppliers

/-! The proved parts under the merging of the rays of the zero boundary field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines





theorem familyExists : FamilyExists := by
  intro k hk V hV hVt hVc z hz φ
  obtain ⟨Λ, hfam, -⟩ := IGBlueprint.Lib.N27_5Fin.exists_family hk hV hVt hVc z hz φ
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  exact ⟨Fld V × (ℕ → IGBlueprint.Lib.N28_2Fin.RayStd), inferInstance, inferInstance, Λ, Prod.fst,
    fun e i => IGBlueprint.Lib.N28_2Fin.decR (e.2 i), measurable_fst, hfam⟩

/-- the short helpers of node 27.3 -/
theorem shortHelpersAll (k : ℝ) (hk : flowing k) : ShortHelpers k :=
  IGBlueprint.Lib.N27_5Closed.shortHelpers hk

/-- every ray of every family is fine -/
theorem family_fine (p : PairParameters) (hp : p.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Window)
    (z : ℕ → ℂ) (h : Ω → Fld V) (γ : Ω → ℕ → Ray)
    (hf : OrdinaryFamily (.proper V 0) p.q P z (fun _ => 0) h γ) :
    ∀ᵐ x ∂P, ∀ i, IGBlueprint.Lib.N28_2Fin.Fine (around V (z i)) (γ x i) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  exact ae_all_iff.2 fun i => IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N26_1Fin.flow_good p.q hk)
    (show (Seed.flow p.q 0 0).q < 4 from hk.2) hf.2.1 (hf.2.2.2.2.1 i)

theorem freshDense (p : PairParameters) (hp : p.good) : FreshDense p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [family_fine p hp P _ z h γ hf] with x hx i x' y hxy hy
  obtain ⟨r, u, h1, h2, h3, hfr⟩ := (hx i).exists_fresh (p := .flow p.q 0 0) (θ := 0) (j := 0) hy hxy
  exact ⟨r, u, h1.le, h2, h3.le, hfr⟩

theorem rayBasics (p : PairParameters) (hp : p.good) : RayBasics p := by
  intro Ω _ P c ε z h γ hf
  filter_upwards [family_fine p hp P _ z h γ hf] with x hx i
  set V := win (Metric.ball c (ε : ℝ)) with hV
  have hF := hx i
  have hpath : IGBlueprint.Lib.N28_2Fin.IsPath (famRay V p.q z (γ x) i) := hF.isPath
  refine ⟨hpath.cont, ?_⟩
  have hlive : ∀ t ≤ Ray.endTime (around V (z i)) (γ x i) 0,
      (famRay V p.q z (γ x) i).pos t = (γ x i 0).η t + z i := by
    intro t ht
    have e1 : (famRay V p.q z (γ x) i).pos t = IGBlueprint.Lib.N25_6Fin.posAt (around V (z i)) (γ x i) t + z i :=
      hF.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) ⟨0, ht⟩
    rw [e1, (hF.walks.read ht).2]
  have h1 : Tendsto (fun s => (γ x i 0).η s + z i) atBot (𝓝 (z i)) := by
    simpa using (hF.walks.geo 0).1.add_const (z i)
  refine h1.congr' ?_
  filter_upwards [Iic_mem_atBot (Ray.endTime (around V (z i)) (γ x i) 0)] with t ht
  exact (hlive t ht).symm

end IGBlueprint.QLines
end


end File_Suppliers

section File_RayStops

/-! The rays read from the field are the rays of a family, stopped at the exit of a disc. The first two
parts below are copies of the library modules `N79_1RayWindow` and `N79_1RayMember` (the latter only its
lemmas on discs), which are not yet in the tree; drop the copies once they are. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N79_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2

/-- The same seam collar inside a larger ambient window. -/
private def widen {O U : Window} {C : Set ℂ} (G : ExitSeamSetup O O C) (h : O ≤ U) :
    ExitSeamSetup U O C :=
  { G with
    WU := ⟨G.WU.1, G.WU.2.trans h⟩
    ψplateau := ⟨G.ψplateau.1, G.ψplateau.2.1, G.ψplateau.2.2.1.trans h, G.ψplateau.2.2.2⟩
    θplateau := ⟨G.θplateau.1, G.θplateau.2.1, G.θplateau.2.2.1.trans h, G.θplateau.2.2.2⟩ }

/-- A property of the ray and the local field which holds almost surely holds under their law. -/
private theorem ae_joint {U A : Window} {J : Measure (PlaneRay × Fld U)}
    [SigmaFinite (J.map (fun x => (x.1, restrictDist A x.2)))]
    (hc : ∀ᵐ x ∂J, x.1 ∈ planeCont) {q : PlaneRay × Fld A → Prop}
    (hq : ∀ᵐ x ∂J, q (x.1, restrictDist A x.2)) :
    ∀ᵐ y ∂J.map (fun x => (x.1, restrictDist A x.2)), q y := by
  let E (x : PlaneRay × Fld U) : PlaneCode × Fld U := (encodePlane x.1, x.2)
  let D (x : PlaneCode × Fld U) : PlaneRay × Fld U := (decodePlane x.1, x.2)
  let A₀ (x : PlaneRay × Fld U) : PlaneRay × Fld A := (x.1, restrictDist A x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  have hBD : (J.map E).map D = J := by
    have hDE : D ∘ E =ᵐ[J] id := hc.mono fun x hx => by
      change (decodePlane (encodePlane x.1), x.2) = x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  have hm : (J.map E).map (A₀ ∘ D) = J.map A₀ := by
    rw [← Measure.map_map hA hD, hBD]
  haveI : SigmaFinite ((J.map E).map (A₀ ∘ D)) := by
    rw [hm]; infer_instance
  have hc' : ∀ᵐ z ∂J.map E, ((A₀ ∘ D) z).1 ∈ planeCont :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => x.1 ∈ planeCont) hD.aemeasurable
      (hBD.symm ▸ hc)
  have hq' : ∀ᵐ z ∂J.map E, q ((A₀ ∘ D) z) :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => q (A₀ x)) hD.aemeasurable (hBD.symm ▸ hq)
  have h := ae_map_continuous_pair_sigmaFinite (hA.comp hD).aemeasurable hc' hq'
  rwa [hm] at h

/-- The exit law of a proper window and the law of the whole plane have the same null sets
for the ray and the field in the collar. -/
private theorem collar_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay × PlaneField), AbsoluteExitLaw p V S ∧
      S.map Prod.snd = (P.prod volume).map (model 1 h) ∧
      SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) ∧
      J.map (fun z => (z.1, restrictDist G.A z.2)) ≪ S.map (fun z => (z.1, restrictDist G.A z.2)) ∧
      S.map (fun z => (z.1, restrictDist G.A z.2)) ≪ J.map (fun z => (z.1, restrictDist G.A z.2)) := by
  letI := hJ.1.1
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨S, hS, hF, _, hR⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  obtain ⟨d, hd, hR'⟩ : ∃ d : Fld G.A → ℝ≥0∞, Measurable d ∧
      (S.map (fun z => (z.1, restrictDist G.A z.2))).withDensity (d ∘ Prod.snd) =
        J.map (fun z => (z.1, restrictDist G.A z.2)) :=
    ⟨_, (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _), hR⟩
  have hm : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hField : J.map Prod.snd = gffLaw U m := proper_field_marginal hm hU.1.2 hJ.1
  have hA₀ : Measurable (fun z : PlaneRay × Fld U => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable (fun z : PlaneRay × PlaneField => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz => G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A))
    ((gffLaw G.W (fun _ => 0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U := U) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_U),
    show (restrictField (U := G.W) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_W)] at hEq₁
  have hWQ : ((P.prod volume).map (model 1 h)).map (restrictDist G.A) ≪
      (gffLaw U m).map (restrictDist G.A) := hEq₂.1.trans hEq₁.2
  have hμW : (S.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      ((P.prod volume).map (model 1 h)).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₁, ← hF,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  have hνQ : (J.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      (gffLaw U m).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₀, ← hField,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  haveI : SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist G.A)) :=
    sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hsf : SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) := by
    apply SigmaFinite.of_map _ measurable_snd.aemeasurable
    rw [hμW]; infer_instance
  have hT : MeasurableSet {y : Fld G.A | d y = 0} := hd (measurableSet_singleton 0)
  have hQ0 : (gffLaw U m).map (restrictDist G.A) {y | d y = 0} = 0 := by
    rw [← hνQ, Measure.map_apply measurable_snd hT, ← hR',
      withDensity_apply _ (measurable_snd hT)]
    exact setLIntegral_eq_zero (measurable_snd hT) (fun z hz => hz)
  have hpos : ∀ᵐ y ∂((P.prod volume).map (model 1 h)).map (restrictDist G.A), d y ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hWQ hQ0
  have hpos' : ∀ᵐ z ∂S.map (fun z => (z.1, restrictDist G.A z.2)), (d ∘ Prod.snd) z ≠ 0 :=
    ae_of_ae_map (p := fun y => d y ≠ 0) measurable_snd.aemeasurable (hμW.symm ▸ hpos)
  refine ⟨S, hS, hF, hsf, ?_, ?_⟩
  · rw [← hR']
    exact withDensity_absolutelyContinuous _ _
  · rw [← hR']
    exact withDensity_absolutelyContinuous' (hd.comp measurable_snd).aemeasurable hpos'



section Discs
open Metric






end Discs
end IGBlueprint.Lib.N79_1

namespace IGBlueprint.AnnularCut
open IGBlueprint


end IGBlueprint.AnnularCut

namespace IGBlueprint.QLines
open IGBlueprint IGBlueprint.Lib






theorem stops_win_ne_top (c : ℂ) (r : ℝ) : win (Metric.ball c r) ≠ ⊤ := by
  intro h
  have h1 : points (win (Metric.ball c r)) = univ := by rw [h]; rfl
  rw [IGBlueprint.Lib.N79_1.points_disc] at h1
  have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ Metric.isBounded_ball
  exact NormedSpace.unbounded_univ ℝ ℂ h2

/-- **The rays read from the field are the rays of a family**, stopped at the exit of the disc, given the
plane graph property of the seed. -/
theorem rayStops (p : PairParameters) (hp : p.good) (hG : PlaneGraph (.flow p.q 0 0)) : RayStops p := by
  intro Ω _ P c ε z h γ hf
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hps : (Seed.flow p.q 0 0).good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hk
  have hfine := family_fine p hp P _ z h γ hf
  suffices H : ∀ (i : ℕ) (a b δ' η' ε' : ℚ), ∀ᵐ x ∂P, δ' < η' → η' < ε' →
      Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) ε' ⊆ Metric.ball c ε →
      z i ∈ Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) δ' →
      StoppedPath (famRay (win (Metric.ball c ε)) p.q z (γ x) i) (z i) ((a : ℂ) + (b : ℂ) * Complex.I) δ'
        (fieldRay p (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) δ'))
          (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) η'))
          (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) ε')) (z i)
          (restrictField (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) η')) (h x))) by
    have H' := ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun d =>
      ae_all_iff.2 fun e => ae_all_iff.2 fun f => H i a b d e f
    filter_upwards [H'] with x hx i c' δ' η' ε' hc' h1 h2 h3 h4
    obtain ⟨a, b, rfl⟩ := hc'
    exact hx i a b δ' η' ε' h1 h2 h3 h4
  intro i a b δ' η' ε'
  generalize (a : ℂ) + (b : ℂ) * Complex.I = c₁
  by_cases hyp : δ' < η' ∧ η' < ε' ∧ Metric.ball c₁ ε' ⊆ Metric.ball c ε ∧ z i ∈ Metric.ball c₁ δ'
  swap
  · exact Eventually.of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hyp
  obtain ⟨h1, h2, h3, h4⟩ := hyp
  have h1r : (δ' : ℝ) < η' := by exact_mod_cast h1
  have h2r : (η' : ℝ) < ε' := by exact_mod_cast h2
  let V : Window := win (Metric.ball c (ε : ℝ))
  have hVdef : V = win (Metric.ball c (ε : ℝ)) := rfl
  set z₀ : ℂ := z i with hz₀
  set W := around V z₀ with hWdef
  set B := around (win (Metric.ball c₁ (δ' : ℝ))) z₀ with hBdef
  set O := around (win (Metric.ball c₁ (η' : ℝ))) z₀ with hOdef
  set U := around (win (Metric.ball c₁ (ε' : ℝ))) z₀ with hUdef
  have hW : W = win (Metric.ball (c - z₀) ε) := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hB : B = win (Metric.ball (c₁ - z₀) δ') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hO : O = win (Metric.ball (c₁ - z₀) η') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hU : U = win (Metric.ball (c₁ - z₀) ε') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hd : ∀ (a w : ℂ) (r : ℝ), w ∈ Metric.ball (a - z₀) r ↔ w + z₀ ∈ Metric.ball a r := fun a w r => by
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have h0 : (0 : ℂ) ∈ Metric.ball (c₁ - z₀) (δ' : ℝ) := by
    rw [hd, zero_add]; exact h4
  have hδ : (0 : ℝ) < δ' := Metric.pos_of_mem_ball h0
  have hsub : Metric.ball (c₁ - z₀) (ε' : ℝ) ⊆ Metric.ball (c - z₀) ε := fun w hw =>
    (hd _ _ _).2 (h3 ((hd _ _ _).1 hw))
  have hUd : properData U (fun _ => 0) :=
    hU ▸ IGBlueprint.Lib.N79_1.disc_properData (Metric.ball_subset_ball (h1r.trans h2r).le h0)
  have hWd : properData W (fun _ => 0) :=
    hW ▸ IGBlueprint.Lib.N79_1.disc_properData (hsub (Metric.ball_subset_ball (h1r.trans h2r).le h0))
  have hBU : exitWindow B U := by
    rw [hB, hU]; exact IGBlueprint.Lib.N79_1.disc_exitWindow h0 (h1r.trans h2r)
  have hOUe : exitWindow O U := by
    rw [hO, hU]; exact IGBlueprint.Lib.N79_1.disc_exitWindow (Metric.ball_subset_ball h1r.le h0) h2r
  have hOU : insideCompactly O U := by
    rw [hO, hU]; exact IGBlueprint.Lib.N79_1.disc_compactly _ (hδ.trans h1r) h2r
  have hBO : insideCompactly B O := by
    rw [hB, hO]; exact IGBlueprint.Lib.N79_1.disc_compactly _ hδ h1r
  have hUW : points U ⊆ points W := by
    rw [hU, hW, IGBlueprint.Lib.N79_1.points_disc, IGBlueprint.Lib.N79_1.points_disc]; exact hsub
  have hBW : exitWindow B W := ⟨hBU.1, hBU.2.1, hBU.2.2.1, hBU.2.2.2.trans hUW⟩
  have hOW : insideCompactly O W := ⟨hOU.1, hOU.2.trans hUW⟩
  have hGraph : ∀ A : Window, exitWindow A U → insideCompactly B A →
      ExitGraph (.flow p.q 0 0) (fun _ => 0) B A U := fun A hA hBA =>
    (((n22_1 _ U (fun _ => 0) hps hUd).1 B hBU).2.2 A hA hBA).2 hG
  have hver : ∃ F, AnnularCut.RayVersion p (win (Metric.ball c₁ (δ' : ℝ))) (win (Metric.ball c₁ (η' : ℝ)))
      (win (Metric.ball c₁ (ε' : ℝ))) z₀ F := by
    obtain ⟨-, f, hfm, hfae⟩ := hGraph O hOUe hBO
    exact ⟨fun k => f (reduceField _ k), hfm.comp (fun _ hs => hs), hfae⟩
  have hF := Classical.epsilon_spec hver
  set F := Classical.epsilon (AnnularCut.RayVersion p (win (Metric.ball c₁ (δ' : ℝ)))
    (win (Metric.ball c₁ (η' : ℝ))) (win (Metric.ball c₁ (ε' : ℝ))) z₀) with hFdef
  have hwin : ∀ᵐ q ∂exitJoint (.flow p.q 0 0) (fun _ => 0) B W, F (restrictField O q.2) = q.1.exitPath B :=
    IGBlueprint.Lib.N79_1.ray_window hps hUd hWd hBU hBO hOU hOW hGraph hF.1 hF.2
  obtain ⟨hex, -, hae, hlawB⟩ := IGBlueprint.Lib.N27_5.maximal_exit_law hps hWd
  have hdir : Directed (· ⊆ ·) fun n => points (exhauster W n) :=
    (monotone_nat_of_le_succ (f := fun n => points (exhauster W n)) fun n =>
      subset_closure.trans (hex.1 n).2.2).directed_le
  obtain ⟨n, hn⟩ := hBW.2.2.1.elim_directed_cover (fun n => points (exhauster W n))
    (fun n => (exhauster W n).isOpen) (hex.2 ▸ hBW.2.2.2) hdir
  have hmax : ∀ᵐ y ∂maximal (.flow p.q 0 0) W (fun _ => 0),
      F (restrictField O y.2) = ((IGBlueprint.Lib.N20_0.planeContinuous (y.1 n)).exitRay B).exitPath B := by
    have hl := hlawB B n hBW ⟨hBW.2.2.1, hn⟩
    exact ae_of_ae_map (p := fun q : ExitPair W => F (restrictField O q.2) = q.1.exitPath B) hl.1
      (by rw [hl.2]; exact hwin)
  have hVt : V ≠ ⊤ := stops_win_ne_top _ _
  have hs : HasLawOn P (fun x => (γ x i, moveField W z₀ 0 (h x)))
      (maximal (.flow p.q 0 0) W (fun _ => 0)) := by
    have e := (hf.2.2.2.2.1 i).2.2
    rw [if_neg (show (Background.proper V 0).U ≠ ⊤ from hVt)] at e
    simp only [Background.proper, zero_mul, add_zero, Pi.zero_apply] at e
    exact e
  have hP : ∀ᵐ x ∂P,
      F (restrictField O (moveField W z₀ 0 (h x))) =
          ((IGBlueprint.Lib.N20_0.planeContinuous (γ x i n)).exitRay B).exitPath B ∧
        γ x i n ∈ IGBlueprint.Lib.N22_1.PrefixRegular ∧ (γ x i n).stoppedAt (exhauster W n) := by
    refine ae_of_ae_map (p := fun y : Ray × Fld W =>
      F (restrictField O y.2) = ((IGBlueprint.Lib.N20_0.planeContinuous (y.1 n)).exitRay B).exitPath B ∧
        y.1 n ∈ IGBlueprint.Lib.N22_1.PrefixRegular ∧ (y.1 n).stoppedAt (exhauster W n)) hs.1 ?_
    rw [hs.2]
    filter_upwards [hmax, hae] with y h1 h2
    exact ⟨h1, h2.2 n⟩
  filter_upwards [hP, hfine] with x hx hxf _ _ _ _
  obtain ⟨hx1, hpr, hst⟩ := hx
  have hFi : IGBlueprint.Lib.N28_2Fin.Fine W (γ x i) := hxf i
  set e := γ x i n with he
  have hcont : Continuous e.η := hpr.1.1.2
  have h0e : Tendsto e.η atBot (𝓝 0) := (hFi.walks.geo n).1
  have hBpts : points B = Metric.ball (c₁ - z₀) δ' := by rw [hB, IGBlueprint.Lib.N79_1.points_disc]
  have hBo : IsOpen (points B) := hBpts ▸ Metric.isOpen_ball
  set E : Set ℝ := {s | e.η s ∉ points B} with hE
  have hEc : IsClosed E := (hBo.preimage hcont).isClosed_compl
  have hE1 : Ray.endTime W (γ x i) n ∈ E := fun hc => hst.1 (hn (subset_closure hc))
  have hEbdd : BddBelow E := by
    have : ∀ᶠ s in atBot, e.η s ∈ points B := h0e (hBo.mem_nhds hBW.1)
    obtain ⟨N, hN⟩ := eventually_atBot.1 this
    exact ⟨N, fun s hs => le_of_not_ge fun h => hs (hN s h)⟩
  set T := e.exitTime B with hT
  have hTE : T ∈ E := hEc.csInf_mem ⟨_, hE1⟩ hEbdd
  have hTle : T ≤ Ray.endTime W (γ x i) n := csInf_le hEbdd hE1
  have hin : ∀ s < T, e.η s ∈ points B := fun s hs =>
    by_contra fun h => not_lt.2 (csInf_le hEbdd (show s ∈ E from h)) hs
  have hcl : e.η T ∈ closure (points B) :=
    map_mem_closure hcont (show T ∈ closure (Iio T) by rw [closure_Iio]; exact self_mem_Iic)
      (fun s hs => hin s hs)
  have hy : (e.absolute T).exitTime B = T := by
    have : {s | (e.absolute T).η s ∉ points B} = Ici T := by
      ext s
      change e.η (min T s) ∉ points B ↔ T ≤ s
      rcases lt_or_ge s T with h | h
      · rw [min_eq_right h.le]; exact iff_of_false (fun h' => h' (hin s h)) (not_le.2 h)
      · rw [min_eq_left h]; exact iff_of_true hTE h
    change sInf {s | (e.absolute T).η s ∉ points B} = T
    rw [this, csInf_Ici]
  have hfield : moveField O z₀ 0 (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)) =
      restrictField O (moveField W z₀ 0 (h x)) := by
    have hle : (win (Metric.ball c₁ (η' : ℝ)) : Window) ≤ V := by
      intro w hw
      change w ∈ points (win (Metric.ball c₁ (η' : ℝ))) at hw
      change w ∈ points V
      rw [IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [hVdef, IGBlueprint.Lib.N79_1.points_disc]
      exact h3 (Metric.ball_subset_ball h2r.le hw)
    have hOW' : O ≤ W := fun w hw => hOW.2 (subset_closure hw)
    have hmO : MapsTo (fun w => w + z₀) (points O) (points (win (Metric.ball c₁ (η' : ℝ)))) := by
      intro w hw
      rw [hO, IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [IGBlueprint.Lib.N79_1.points_disc]
      exact (hd _ _ _).1 hw
    have hmW : MapsTo (fun w => w + z₀) (points W) (points V) := by
      intro w hw
      rw [hW, IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [hVdef, IGBlueprint.Lib.N79_1.points_disc]
      exact (hd _ _ _).1 hw
    have hdf : ∀ s : Set ℂ, DifferentiableOn ℂ (fun w => w + z₀) s := fun s =>
      (differentiable_id.add_const z₀).differentiableOn
    have hin' : ∀ s : Set ℂ, InjOn (fun w => w + z₀) s := fun s => (add_left_injective z₀).injOn
    unfold moveField
    rw [IGBlueprint.Lib.N27_1.pullAdd_restrict_input hle (hdf _) (hin' _) hmO continuousOn_const,
      IGBlueprint.Lib.N21_2.restrictField_pullAdd hOW' (hdf _) (hin' _) hmW continuousOn_const]
  have hC : fieldRay p (win (Metric.ball c₁ (δ' : ℝ))) (win (Metric.ball c₁ (η' : ℝ)))
      (win (Metric.ball c₁ (ε' : ℝ))) z₀ (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)) =
      ((e.absolute T).prefixTo T).map (translate z₀) := by
    change (F (moveField O z₀ 0 (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)))).map (translate z₀) = _
    rw [hfield, hx1, show IGBlueprint.Lib.N20_0.planeContinuous e = e from if_pos hpr.1]
    change ((e.absolute T).prefixTo ((e.absolute T).exitTime B)).map (translate z₀) = _
    rw [hy]
  set st : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η (T + Real.log u) with hst_def
  have hstc : ContinuousOn st unitInterval := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h
      refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono fun w hw => hw.1
      change Tendsto st (𝓝[>] 0) (𝓝 (st 0))
      have h00 : st 0 = 0 := if_pos le_rfl
      rw [h00]
      refine (h0e.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (not_le.2 hw)).symm
    · have : st =ᶠ[𝓝 u] fun w => e.η (T + Real.log w) := by
        filter_upwards [Ioi_mem_nhds h] with w hw
        exact if_neg (not_le.2 hw)
      exact ((hcont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))).congr
        this.symm).continuousWithinAt
  have htr : Continuous (translate z₀) := IGBlueprint.Lib.N5_2.continuous_translate z₀
  have hφ : ContinuousOn (fun u => pt (st u)) unitInterval := OnePoint.continuous_coe.comp_continuousOn hstc
  have hψ : ContinuousOn (translate z₀ ∘ fun u => pt (st u)) unitInterval := htr.comp_continuousOn hφ
  have hpre : (e.absolute T).prefixTo T = Curve.ofFun (fun u => pt (st u)) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
    by_cases h : u ≤ 0
    · simp only [hst_def, if_pos h]
    · have hl : Real.log u ≤ 0 := Real.log_nonpos hu.1 hu.2
      simp only [hst_def, if_neg h]
      change pt (e.η (min T (T + Real.log u))) = _
      rw [min_eq_right (by linarith)]
  have hpos : ∀ t ≤ T, (famRay V p.q z (γ x) i).pos t = e.η t + z₀ := by
    intro t ht
    have e1 : (famRay V p.q z (γ x) i).pos t = IGBlueprint.Lib.N25_6Fin.posAt W (γ x i) t + z₀ :=
      hFi.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) ⟨n, ht.trans hTle⟩
    rw [e1, (hFi.walks.read (ht.trans hTle)).2]
  rw [hC, hpre, IGBlueprint.Lib.N5_2.map_ofFun hφ htr, IGBlueprint.Lib.N27_5.ofFun_eq_ofRaw _ hψ]
  refine ⟨_, fun u => T + Real.log u, T, rfl, ⟨n, hTle⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have := Real.strictMonoOn_log hu.1 hv.1 huv
    simpa using this
  · exact continuousOn_const.add (Real.continuousOn_log.mono fun u hu => ne_of_gt hu.1)
  · ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      have := Real.log_nonpos hu.1.le hu.2
      exact mem_Iic.2 (by linarith)
    · intro hs'
      have hs'' : s ≤ T := hs'
      refine ⟨Real.exp (s - T), ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      simp [Real.log_exp]
  · intro u hu
    change translate z₀ (pt (st u)) = pt z₀
    rw [show st u = 0 from if_pos hu.le]
    change pt (0 + z₀) = pt z₀
    rw [zero_add]
  · intro u hu
    change translate z₀ (pt (st u)) = pt ((famRay V p.q z (γ x) i).pos (T + Real.log u))
    have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le u.2.2
    rw [show st u = e.η (T + Real.log u) from if_neg (not_le.2 hu), hpos _ (by linarith)]
    rfl
  · intro t ht
    rw [hpos t ht.le]
    exact (hd _ _ _).1 (hBpts ▸ hin t ht)
  · rw [hpos T le_rfl, Metric.mem_sphere]
    refine le_antisymm ?_ ?_
    · have h5 := Metric.closure_ball_subset_closedBall (hBpts ▸ hcl)
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h5
      rwa [dist_eq_norm]
    · exact not_lt.1 fun h => hTE (hBpts.symm ▸ (hd _ _ _).2 h)

end IGBlueprint.QLines
end


end File_RayStops

section File_RayTurn

/-! ## `RayTurn`: the rays turn with the pair (a part of the root of `followed_gap`, node 79.1)

The definitions, `RayTurn` and `kernel_turn` are copied word for word from the root `FollowedGapRoot.lean`. The one
further hypothesis of `ray_turn` is the plane graph property of the flow seed (node 28.3). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.AnnularCut


end IGBlueprint.AnnularCut

namespace IGBlueprint.QLines











section Turn
variable {p : PairParameters} {x : ℝ}











end Turn

/-! ### The driver of a legal word -/

theorem ae_good_driver {q : ℝ} (hq : 0 < q) (μ : ℝ) {b : CircleWord} (hb : b.legal) :
    ∀ᵐ r ∂radial q μ b, r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ IGBlueprint.Lib.N23_1Fin.AllGen r.W := by
  obtain ⟨ε, hε, hcl⟩ := IGBlueprint.Lib.N35_2Fin.exists_cls hb
  filter_upwards [IGBlueprint.Lib.N24_2Fin.ae_rg (μ := μ) hq hε hcl,
    IGBlueprint.Lib.N21_1Pair.ae_radialValidityEvent (μ := μ) hq hb.1] with r h1 h2
  exact ⟨⟨h1.good.contW, h1.good.contV⟩,
    IGBlueprint.Lib.N40_2Cor.allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2⟩

/-! ### The tip in the logarithmic cover turns with the driver -/

theorem norm_cis_mul' (c : ℝ) (z : ℂ) : ‖cis c * z‖ = ‖z‖ := by
  rw [norm_mul, IGBlueprint.Lib.norm_cis, one_mul]

theorem cis_neg_mul (c : ℝ) (z : ℂ) : cis (-c) * (cis c * z) = z := by
  rw [← mul_assoc, ← IGBlueprint.Lib.N21_1.cis_add, neg_add_cancel]
  simp [cis]

theorem cis_mul_neg (c : ℝ) (z : ℂ) : cis c * (cis (-c) * z) = z := by
  have h := cis_neg_mul (-c) z
  rwa [neg_neg] at h

theorem coverTip_shift {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (c : ℝ)
    (hg' : diskGenerated (fun s => c + W s) t) :
    IGBlueprint.Lib.N23_1.radialCoverTip (fun s => c + W s) t =
      (c : ℂ) + IGBlueprint.Lib.N23_1.radialCoverTip W t := by
  have hW' : Continuous (fun s => c + W s) := continuous_const.add hW
  obtain ⟨hc1, h01, he1⟩ := IGBlueprint.Lib.N23_1.radialCoverLog_spec hW hg
  obtain ⟨hc2, h02, he2⟩ := IGBlueprint.Lib.N23_1.radialCoverLog_spec hW' hg'
  set L1 := IGBlueprint.Lib.N23_1.radialCoverLog W t with hL1
  set L2 := IGBlueprint.Lib.N23_1.radialCoverLog (fun s => c + W s) t with hL2
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := by rw [D, closure_ball _ one_ne_zero]
  have hmem : ∀ z ∈ closure D, cis (-c) * z ∈ closure D := by
    intro z hz
    rw [hcl, mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_cis_mul']
  have h0 : (0 : ℂ) ∈ closure D := by rw [hcl]; simp
  have hexp : ∀ z ∈ closure D, Complex.exp (L2 z - L1 (cis (-c) * z)) = 1 := by
    intro z hz
    have heq : Complex.exp (L2 z) = Complex.exp (L1 (cis (-c) * z)) := by
      by_cases h : z = 0
      · subst h
        rw [mul_zero, h02, h01]
      · have hw : cis (-c) * z ≠ 0 := by
          intro h'
          apply h
          have := congrArg (fun u => cis c * u) h'
          simpa [cis_mul_neg] using this
        rw [he2 z hz, he1 _ (hmem z hz), ite_eq_right h, ite_eq_right hw]
        have hr := IGBlueprint.Lib.N23_1.radialInv_rotate_closed hW hg c hg' (hmem z hz)
        rw [cis_mul_neg] at hr
        rw [hr]
        have hc : cis c ≠ 0 := by
          intro h'
          have := IGBlueprint.Lib.norm_cis c
          rw [h'] at this
          simp at this
        have hz' : z = cis c * (cis (-c) * z) := (cis_mul_neg c z).symm
        conv_lhs => arg 2; rw [hz']
        exact mul_div_mul_left _ _ hc
    rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  have key : ∀ z ∈ closure D, L2 z = L1 (cis (-c) * z) := by
    intro z hz
    have hseg : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * z ∈ closure D := by
      intro x hx
      rw [hcl, mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_one₀ hx.2 (norm_nonneg _) hz
    set f : ℝ → ℝ := fun x => (L2 ((x : ℂ) * z) - L1 (cis (-c) * ((x : ℂ) * z))).im with hf
    have hfc : ContinuousOn f (Icc (0 : ℝ) 1) := by
      have hm : Continuous fun x : ℝ => (x : ℂ) * z := Complex.continuous_ofReal.mul continuous_const
      refine Complex.continuous_im.comp_continuousOn (ContinuousOn.sub ?_ ?_)
      · exact hc2.comp hm.continuousOn hseg
      · exact hc1.comp (continuous_const.mul hm).continuousOn fun x hx => hmem _ (hseg x hx)
    have hf0 : f 0 = 0 := by
      simp only [hf, Complex.ofReal_zero, zero_mul, mul_zero, h01, h02, sub_self, Complex.zero_im]
    have hint : ∀ x ∈ Icc (0 : ℝ) 1, ∃ n : ℤ,
        L2 ((x : ℂ) * z) - L1 (cis (-c) * ((x : ℂ) * z)) = n * (2 * π * Complex.I) := fun x hx =>
      Complex.exp_eq_one_iff.1 (hexp _ (hseg x hx))
    have him : ∀ n : ℤ, ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
      intro n; simp [Complex.mul_im]
    obtain ⟨n, hn⟩ := hint 1 (by norm_num)
    have hn0 : n = 0 := by
      by_contra hne
      have hf1 : f 1 = n * (2 * π) := by simp only [hf]; rw [hn, him]
      have hπ := Real.pi_pos
      have hmid : ∃ x ∈ Icc (0 : ℝ) 1, f x = π ∨ f x = -π := by
        rcases lt_or_gt_of_ne hne with h | h
        · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' zero_le_one hfc
            (show -π ∈ Icc (f 1) (f 0) by rw [hf0, hf1]; constructor <;> nlinarith)
          exact ⟨x, hx, Or.inr hfx⟩
        · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hfc
            (show π ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; constructor <;> nlinarith)
          exact ⟨x, hx, Or.inl hfx⟩
      obtain ⟨x, hx, hfx⟩ := hmid
      obtain ⟨m, hm⟩ := hint x hx
      have hfm : f x = m * (2 * π) := by simp only [hf]; rw [hm, him]
      have h2 : (2 * m : ℝ) = 1 ∨ (2 * m : ℝ) = -1 := by
        rcases hfx with h | h
        · left
          have : (2 * (m : ℝ)) * π = 1 * π := by linarith [hfm.symm.trans h]
          exact mul_right_cancel₀ hπ.ne' this
        · right
          have : (2 * (m : ℝ)) * π = (-1) * π := by linarith [hfm.symm.trans h]
          exact mul_right_cancel₀ hπ.ne' this
      rcases h2 with h | h
      · have : 2 * m = 1 := by exact_mod_cast h
        omega
      · have : 2 * m = -1 := by exact_mod_cast h
        omega
    rw [hn0] at hn
    simp only [Complex.ofReal_one, one_mul, Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.1 hn
  have hcis : Complex.exp (Complex.I * ((c + W t : ℝ) : ℂ)) = cis c * Complex.exp (Complex.I * (W t : ℂ)) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hmemW : cis c * Complex.exp (Complex.I * (W t : ℂ)) ∈ closure D := by
    rw [hcl, mem_closedBall_zero_iff, norm_cis_mul', mul_comm, Complex.norm_exp_ofReal_mul_I]
  unfold IGBlueprint.Lib.N23_1.radialCoverTip IGBlueprint.Lib.N23_1.radialCoverInv
  rw [← hL1, ← hL2, hcis, key _ hmemW, cis_neg_mul]
  push_cast; ring

/-! ### Two elementary estimates -/

/-- a point near a positive multiple of `cis θ` lies in the half plane of an angle near `θ` -/
theorem half_plane {v : ℂ} {ρ θ β R : ℝ} (hR : 0 < R) (hρ : 3 * R ≤ ρ) (hv : ‖v - ρ * cis θ‖ ≤ 2 * R)
    (hθ : |θ - β| ≤ 1 / 2) : 0 < (v * Complex.exp (-(β : ℂ) * Complex.I)).re := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hn : ‖Complex.exp (-(β : ℂ) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h1 : (((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)).re = ρ * Real.cos (θ - β) := by
    have e : ((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
      unfold cis
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h2 : -(2 * R) ≤ ((v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)).re := by
    have h := (abs_le.1 (Complex.abs_re_le_norm ((v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I)))).1
    rw [norm_mul, hn, mul_one] at h
    linarith
  have h3 : 7 / 8 ≤ Real.cos (θ - β) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ - β)
    have hs : (θ - β) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith
  have e : v * Complex.exp (-(β : ℂ) * Complex.I) = ((ρ : ℂ) * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) +
      (v - ρ * cis θ) * Complex.exp (-(β : ℂ) * Complex.I) := by ring
  rw [e, Complex.add_re, h1]
  nlinarith [mul_le_mul_of_nonneg_left h3 hρ0]

/-- the argument in the branch turns with the point -/
theorem argAt_turn {u : ℂ} {c β β' : ℝ} (hu : 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (h : |c + β - β'| < 1 / 2) :
    IGBlueprint.Lib.N79_1RadialRay.argAt β' (cis c * u) = IGBlueprint.Lib.N79_1RadialRay.argAt β u + c := by
  unfold IGBlueprint.Lib.N79_1RadialRay.argAt
  set v := u * Complex.exp (-(β : ℂ) * Complex.I) with hv
  set d := c + β - β' with hd
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hu
    simp at hu
  have e : cis c * u * Complex.exp (-(β' : ℂ) * Complex.I) = v * Complex.exp ((d : ℂ) * Complex.I) := by
    have key : cis c * Complex.exp (-(β' : ℂ) * Complex.I) =
        Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * Complex.I) := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hd]; push_cast; ring
    rw [hv]
    linear_combination u * key
  have hav : |v.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu)
  have hπ := Real.pi_gt_three
  have had : (Complex.exp ((d : ℂ) * Complex.I)).arg = d := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    have := abs_lt.1 h
    constructor <;> linarith
  rw [e, Complex.arg_mul hv0 (Complex.exp_ne_zero _), had]
  · rw [hd]; ring
  · rw [had]
    have h1 := abs_lt.1 hav
    have h2 := abs_lt.1 h
    constructor <;> linarith

/-- a rational point near a given point -/
theorem exists_ratPoint_near (z : ℂ) {e : ℝ} (he : 0 < e) : ∃ x y : ℚ, ‖(x : ℂ) + (y : ℂ) * Complex.I - z‖ < e := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show z.re - e / 2 < z.re + e / 2 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show z.im - e / 2 < z.im + e / 2 by linarith)
  refine ⟨x, y, lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_⟩
  have h1 : |(x : ℝ) - z.re| < e / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h2 : |(y : ℝ) - z.im| < e / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  simp
  linarith

/-! ### The turn of the field and the chart -/

theorem strength_gapWord (p : PairParameters) (w x : ℝ) :
    (gapWord p w x).strength p.q = chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) := by
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  unfold CircleWord.strength CircleWord.total
  rw [Fintype.sum_unique]
  rfl

/-- the old field is recovered from the turned one through the chart of the rotation -/
theorem pull_turn (c κ : ℝ) (V : Window) (hV : points V ⊆ D) (f : ℂ → ℝ) (hf : ∀ u ∈ points V, f u = -κ)
    (φ : DiskField) :
    pullAdd V (fun u => cis c * u) f (IGBlueprint.Lib.N35_3.rotField c κ φ) = restrictField V φ := by
  have hD : points dWin = D := IGBlueprint.Lib.N21_1Pair.points_diskWin
  have hVW : V ≤ dWin := by
    show points V ⊆ points dWin
    rw [hD]; exact hV
  have hmul : ∀ a : ℝ, Differentiable ℂ (fun u : ℂ => cis a * u) := fun a => differentiable_id.const_mul _
  have hinj : ∀ a : ℝ, Function.Injective (fun u : ℂ => cis a * u) := by
    intro a u v h
    have := congrArg (fun z => cis (-a) * z) h
    simpa [cis_neg_mul] using this
  have hmaps : ∀ (a : ℝ) (z : ℂ), z ∈ D → cis a * z ∈ D := by
    intro a z hz
    exact IGBlueprint.Lib.N35_3.rot_mem hz
  have hcg : pullAdd V (fun u => cis c * u) f (IGBlueprint.Lib.N35_3.rotField c κ φ) =
      pullAdd V (fun u => cis c * u) (fun _ => -κ) (IGBlueprint.Lib.N35_3.rotField c κ φ) := by
    apply IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
    · intro z _; rfl
    · intro z hz; exact hf z hz
  rw [hcg]
  unfold IGBlueprint.Lib.N35_3.rotField
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (hmul (-c)).differentiableOn (hinj (-c)).injOn
    (fun z hz => by rw [hD] at hz ⊢; exact hmaps (-c) z hz) continuousOn_const (hmul c).differentiableOn
    (hinj c).injOn (fun z hz => by rw [hD]; exact hmaps c z (hV hz)) continuousOn_const,
    ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hVW]
  apply IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
  · intro z _
    exact cis_neg_mul c z
  · intro z _
    show κ + -κ = 0
    ring

/-- the deterministic hypotheses of `chart_ray` for the rotation by `c0` -/
def ChartData (c0 : ℝ) (c z c' : ℂ) (δ η ε δ' η' ε' β β' : ℝ) : Prop :=
  δ < η ∧ η < ε ∧ z ∈ Metric.ball c δ ∧ δ' < η' ∧ η' < ε' ∧ cis c0 * z ∈ Metric.ball c' δ' ∧
    (∀ u ∈ Metric.ball c ε, ‖u‖ < 1) ∧ Metric.ball c' ε' ⊆ (fun u => cis c0 * u) '' Metric.ball c δ ∧
    (∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re) ∧
    (∀ u ∈ Metric.ball c ε, 0 < (cis c0 * u * Complex.exp (-(β' : ℂ) * Complex.I)).re)

theorem lift_rot (c0 : ℝ) (s : Set ℂ) : IGBlueprint.Lift s (fun u => cis c0 * u) (fun _ => c0) := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have h : deriv (fun u : ℂ => cis c0 * u) z = cis c0 := by
    simp
  rw [h]
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := IGBlueprint.Lib.norm_cis c0
    rw [h0] at h1
    simp at h1
  · rw [IGBlueprint.Lib.norm_cis]
    simp

/-- the chart change of the rays by the rotation, for all rational data and the new field `φ'` -/
def ChartAll (k c0 s : ℝ) (Z : ℕ → ℂ) (φ' : Fld dWin) : Prop :=
    ∀ (n : ℕ) (xc yc xc' yc' δ η ε δ' η' ε' β β' : ℚ) (φ : DiskField),
      ChartData c0 ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I)
        δ η ε δ' η' ε' β β' →
      restrictField (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ))) φ =
        pullAdd (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ))) (fun u => cis c0 * u)
          (IGBlueprint.Lib.N79_1RadialRay.correction k s β β' (fun u => cis c0 * u) (fun _ => c0)) φ' →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
        IGBlueprint.Lib.N79_1RadialRay.ray k s β (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (δ : ℝ)))
          (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (η : ℝ)))
          (win (Metric.ball ((xc : ℂ) + (yc : ℂ) * Complex.I) (ε : ℝ))) (Z n) φ =
            (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, IGBlueprint.Lib.N79_1RadialRay.ray k s β'
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (δ' : ℝ)))
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (η' : ℝ)))
          (win (Metric.ball ((xc' : ℂ) + (yc' : ℂ) * Complex.I) (ε' : ℝ))) (cis c0 * Z n) φ' =
            Curve.ofFun fun u => pt (cis c0 * R (σ * u))

/-- the conclusion of `chart_ray` for the rotation, for all rational data at once -/
theorem chart_all {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (c0 s : ℝ) (Z : ℕ → ℂ)
    (M : ℂ → ℝ) (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ' ∂gffLaw dWin M, ChartAll k c0 s Z φ' := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun xc => ae_all_iff.2 fun yc => ae_all_iff.2 fun xc' =>
    ae_all_iff.2 fun yc' => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε =>
    ae_all_iff.2 fun δ' => ae_all_iff.2 fun η' => ae_all_iff.2 fun ε' => ae_all_iff.2 fun β =>
    ae_all_iff.2 fun β' => ?_
  by_cases h : ChartData c0 ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I)
      δ η ε δ' η' ε' β β'
  swap
  · exact ae_of_all _ fun _ φ h' => absurd h' h
  obtain ⟨h1, h2, hz, h1', h2', hz', hc1, hU', hβ, hβ'⟩ := h
  have hinj : Function.Injective (fun u : ℂ => cis c0 * u) := by
    intro u v h
    have := congrArg (fun z => cis (-c0) * z) h
    simpa [cis_neg_mul] using this
  have h := IGBlueprint.Lib.N79_1RadialRay.chart_ray hk hpg (fun u => cis c0 * u) (fun _ => c0)
    ((xc : ℂ) + (yc : ℂ) * Complex.I) (Z n) ((xc' : ℂ) + (yc' : ℂ) * Complex.I) δ η ε δ' η' ε' s β β'
    h1 h2 hz h1' h2' hz' hc1 (differentiable_id.const_mul _).differentiableOn hinj.injOn
    (fun u hu => by rw [norm_cis_mul']; exact hc1 u hu) hU' (lift_rot c0 _) hβ hβ' M hM
  filter_upwards [h] with φ' hf φ _ hr
  obtain ⟨R, hR, -, he, σ, hσ, he'⟩ := hf φ hr
  exact ⟨R, hR, he, σ, hσ, he'⟩

/-- a prefix of the turned curve, turned back, is a subarc of the old curve -/
theorem subarc_back {T R : ℝ → ℂ} {c0 σ : ℝ} (hT : Continuous T) (hR : ContinuousOn R unitInterval)
    (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (h : (Curve.ofFun fun u => pt (cis c0 * T u)).subarc (Curve.ofFun fun u => pt (cis c0 * R (σ * u)))) :
    (Curve.ofFun fun u => pt (T u)).subarc (Curve.ofFun fun u => pt (R u)) := by
  have hc : cis (-c0) ≠ 0 := by
    intro h'
    have := IGBlueprint.Lib.norm_cis (-c0)
    rw [h'] at this
    simp at this
  set f : SphereMap := atInfinity (fun z => cis (-c0) * z) with hf
  have hfc : Continuous f := by
    have e : f = (Homeomorph.mulLeft₀ (cis (-c0)) hc).onePointCongr := by
      funext z
      rfl
    rw [e]
    exact Homeomorph.continuous _
  have hfpt : ∀ z, f (pt z) = pt (cis (-c0) * z) := fun _ => rfl
  have hmem : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
    ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hF1 : ContinuousOn (fun u => pt (cis c0 * T u)) unitInterval :=
    (hpt.comp (continuous_const.mul hT)).continuousOn
  have hF2 : ContinuousOn (fun u => pt (cis c0 * R (σ * u))) unitInterval :=
    hpt.comp_continuousOn (continuousOn_const.mul (hR.comp (continuous_const_mul σ).continuousOn hmem))
  have h' := IGBlueprint.Lib.N60_1Fin.subarc_map h (f := f) hfc.continuousOn
  rw [IGBlueprint.Lib.N62_7Fin.map_ofFun hF1 (hfc.comp_continuousOn hF1),
    IGBlueprint.Lib.N62_7Fin.map_ofFun hF2 (hfc.comp_continuousOn hF2)] at h'
  simp only [hfpt, cis_neg_mul] at h'
  refine IGBlueprint.Lib.N63_1Fin.subarc_trans h' ?_
  have hF : ContinuousOn (fun u => pt (R u)) unitInterval := hpt.comp_continuousOn hR
  have hw := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hF (α := 0) (β := σ) le_rfl hσ.1.le hσ.2
  simpa only [sub_zero, zero_add] using hw

/-! ### The rays turn with the pair -/

theorem ray_turn (p : PairParameters) (hp : p.good) (hpg : PlaneGraph (.flow p.q 0 0))
    (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : RayTurn p L := by
  intro w w' x hx H Ω hΩ hsub Z hZ
  have hq : 0 < p.q := hp.1.1
  have hx' : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  set c0 := w - w' with hc0
  set s := chi p.q + (2 + p.ρ) / (2 * Real.sqrt p.q) with hs
  have hsw : ∀ v, (gapWord p v x).strength p.q = s := fun v => strength_gapWord p v x
  -- the turned family
  set Ω' : Set ℂ := (fun u => cis (-c0) * u) ⁻¹' Ω with hΩ'
  set Z' : ℕ → ℂ := fun n => cis c0 * Z n with hZ'
  have hΩ'o : IsOpen Ω' := hΩ.preimage (continuous_const.mul continuous_id)
  have hsub' : Ω' ⊆ D \ {0} := by
    intro u hu
    have h := hsub hu
    refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => h.2 ?_⟩
    · have h1 := mem_ball_zero_iff.1 h.1
      rwa [norm_cis_mul'] at h1
    · rw [mem_singleton_iff] at h0 ⊢
      rw [h0]
      exact mul_zero _
  have hZ'd : Ω' ⊆ closure (range Z' ∩ Ω') := by
    intro u hu
    have h := hZ hu
    have h' := map_mem_closure (f := fun v => cis c0 * v) (continuous_const.mul continuous_id) h
      (t := range Z' ∩ Ω') (by
        rintro v ⟨⟨n, rfl⟩, hv⟩
        refine ⟨⟨n, rfl⟩, ?_⟩
        show cis (-c0) * (cis c0 * Z n) ∈ Ω
        rwa [cis_neg_mul])
    rwa [cis_mul_neg] at h'
  have H' := H Ω' hΩ'o hsub' Z' hZ'd
  rw [hsw w] at H'
  -- the facts which hold almost surely
  have ha := gapWord_legal (p := p) (neg_two_lt_rho hp) hx' w
  have ha' := gapWord_legal (p := p) (neg_two_lt_rho hp) hx' w'
  have hP := (hL.2 (gapWord p w x) ha.1).1
  have hP' := (hL.2 (gapWord p w' x) ha'.1).1
  have hkt := kernel_turn (x := x) hp hL w w' hx'
  set M := (gapWord p w x).harmonic p.q (refC p) with hM
  have hMh : Harmonic (points dWin) M := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _
  have hch : ∀ᵐ y ∂L (gapWord p w' x), ChartAll p.q c0 s Z (turnTo p w w' x y).2 := by
    have h := chart_all (k := p.q) ⟨hq, hp.1.2⟩ hpg c0 s Z M hMh
    rw [← hP.2] at h
    have h1 := ae_of_ae_map measurable_snd.aemeasurable h
    rw [hkt] at h1
    exact ae_of_ae_map (measurable_turnTo p w w' x).aemeasurable h1
  have hg : ∀ᵐ y ∂L (gapWord p w' x), y.1 ∈ IGBlueprint.Lib.RadTransfer.Cont ∧
      IGBlueprint.Lib.N23_1Fin.AllGen y.1.W := by
    have h := ae_good_driver hq (0 / Real.sqrt p.q) ha'
    rw [← hP'.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hg' : ∀ᵐ y ∂L (gapWord p w' x), IGBlueprint.Lib.N23_1Fin.AllGen (turnTo p w w' x y).1.W := by
    have h := ae_good_driver hq (0 / Real.sqrt p.q) ha
    rw [← hP.1] at h
    have h1 := ae_of_ae_map measurable_fst.aemeasurable h
    rw [hkt] at h1
    exact (ae_of_ae_map (measurable_turnTo p w w' x).aemeasurable h1).mono fun y hy => hy.2
  rw [hsw w']
  filter_upwards [H', hch, hg, hg'] with y hf hchy ⟨hcont, hA⟩ hA'
  set r := y.1 with hr
  have hW' : (turnTo p w w' x y).1.W = fun v => c0 + r.W v := by
    show (IGBlueprint.Lib.N35_3.turnRadial (gapWord p w x) (gapWord p w' x) (w - w') (fun i => i) r).W = _
    refine (congrArg (fun q : Radial => q.W) (IGBlueprint.Lib.N35_3.turnRadial_eq (gapWord p w x) (gapWord p w' x)
      (w - w') (fun i => i) (r := r) hcont)).trans ?_
    funext v
    exact add_comm _ _
  have hs0 : ∀ W : Angle, IGBlueprint.Lib.RadSew.shiftW W 0 = W := by
    intro W
    funext v
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hWc : Continuous r.W := hA.cont
  have hgen : ∀ t, diskGenerated r.W t := fun t => by
    have h := hA.gen 0 t
    rwa [hs0] at h
  have htc : Continuous (radialTip r.W) := by
    have h := hA.tip 0
    rwa [hs0] at h
  have hgen' : ∀ t, diskGenerated (fun v => c0 + r.W v) t := fun t => by
    have h := hA'.gen 0 t
    rwa [hs0, hW'] at h
  have htip' : ∀ v, radialTip (fun u => c0 + r.W u) v = cis c0 * radialTip r.W v := fun v =>
    IGBlueprint.Lib.N20_1.radialTip_rotate hWc (hgen v) c0 (hgen' v)
  intro t ht htip N hN e he
  set τ := radialTip r.W t with hτ
  have hτ0 : τ ≠ 0 := fun h => (hsub htip).2 h
  obtain ⟨R1, hR1, hball1⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hΩ.mem_nhds htip))
  set R0 := min R1 (‖τ‖ / 4) with hR0
  have hR00 : 0 < R0 := lt_min hR1 (div_pos (norm_pos_iff.2 hτ0) (by norm_num))
  have hR01 : R0 ≤ R1 := min_le_left _ _
  have hR0τ : 4 * R0 ≤ ‖τ‖ := by
    have := min_le_right R1 (‖τ‖ / 4)
    rw [← hR0] at this
    linarith
  obtain ⟨d1, hd1, hcd⟩ := Metric.continuous_iff.1 htc t (R0 / 4) (by positivity)
  set e' := min (e / 2) (min d1 (1 / 4)) with he'
  have he'0 : 0 < e' := lt_min (by linarith) (lt_min hd1 (by norm_num))
  have he'e : e' ≤ e / 2 := min_le_left _ _
  have he'd : e' ≤ d1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have he'4 : e' ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have htΩ' : radialTip (turnTo p w w' x y).1.W t ∈ Ω' := by
    rw [hW', htip']
    show cis (-c0) * (cis c0 * τ) ∈ Ω
    rwa [cis_neg_mul]
  have hN' : Metric.ball (cis c0 * τ) (R0 / 4) ∈ 𝓝 (radialTip (turnTo p w w' x y).1.W t) := by
    rw [hW', htip']
    exact Metric.ball_mem_nhds _ (by positivity)
  obtain ⟨n, c', δ', η', ε', β', a, b, hc', hδη', hηε', hball', hZn', ha0, hat, htb, hta, hbt, hβ't, -,
    hsubarc⟩ := hf t ht htΩ' _ hN' e' he'0
  obtain ⟨xc', yc', hc'e⟩ := hc'
  have hδ'0 : (0 : ℝ) < δ' := Metric.pos_of_mem_ball hZn'
  have hδη'r : (δ' : ℝ) < η' := by exact_mod_cast hδη'
  have hηε'r : (η' : ℝ) < ε' := by exact_mod_cast hηε'
  have hε'0 : (0 : ℝ) < ε' := by linarith
  have hc'near : ‖c' - cis c0 * τ‖ < R0 / 4 := by
    have h := (hball' (Metric.mem_ball_self hε'0)).1
    rwa [Metric.mem_ball, dist_eq_norm] at h
  have hε'R : (ε' : ℝ) ≤ R0 / 4 := by
    refine le_of_forall_lt fun v hv => ?_
    rcases le_or_gt v 0 with h0 | h0
    · exact lt_of_le_of_lt h0 (by positivity)
    have hn : ‖(v : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    have h1 : c' + (v : ℂ) ∈ Metric.ball c' (ε' : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hv
    have h2 : c' - (v : ℂ) ∈ Metric.ball c' (ε' : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]; exact hv
    have h3 := (hball' h1).1
    have h4 := (hball' h2).1
    rw [Metric.mem_ball] at h3 h4
    have h5 := dist_triangle_right (c' + (v : ℂ)) (c' - (v : ℂ)) (cis c0 * τ)
    have h6 : dist (c' + (v : ℂ)) (c' - (v : ℂ)) = 2 * v := by
      rw [dist_eq_norm, show c' + (v : ℂ) - (c' - v) = 2 * (v : ℂ) by ring, norm_mul, hn]
      norm_num
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_rat_btwn (show R0 / 32 < R0 / 16 by linarith)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk1
  obtain ⟨xc, yc, hcn⟩ := exists_ratPoint_near (cis (-c0) * c') hk0
  set c : ℂ := (xc : ℂ) + (yc : ℂ) * Complex.I with hc
  have hiso : ∀ (a : ℝ) (u v : ℂ), ‖cis a * u - cis a * v‖ = ‖u - v‖ := fun a u v => by
    rw [← mul_sub, norm_cis_mul']
  have hcc' : ‖cis c0 * c - c'‖ < k := by
    have h := hiso c0 c (cis (-c0) * c')
    rw [cis_mul_neg] at h
    rw [h]; exact hcn
  have hZn : Z n ∈ Metric.ball c ((ε' + 2 * k : ℚ) : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm, ← hiso c0]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (cis c0 * Z n) c' (cis c0 * c)
    have h2 : ‖cis c0 * Z n - c'‖ < δ' := by rwa [Metric.mem_ball, dist_eq_norm] at hZn'
    have h3 : ‖c' - cis c0 * c‖ < k := by rwa [norm_sub_rev]
    push_cast
    linarith
  have hcover : Metric.ball c' (ε' : ℝ) ⊆ (fun u => cis c0 * u) '' Metric.ball c ((ε' + 2 * k : ℚ) : ℝ) := by
    intro v hv
    refine ⟨cis (-c0) * v, ?_, cis_mul_neg c0 v⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hiso c0, cis_mul_neg]
    have h1 := norm_sub_le_norm_sub_add_norm_sub v c' (cis c0 * c)
    have h2 : ‖v - c'‖ < ε' := by rwa [Metric.mem_ball, dist_eq_norm] at hv
    have h3 : ‖c' - cis c0 * c‖ < k := by rwa [norm_sub_rev]
    push_cast
    linarith
  have hnear : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u - τ‖ < 13 * R0 / 16 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    push_cast at hu
    have h1 := norm_sub_le_norm_sub_add_norm_sub u c τ
    have h2 : ‖c - τ‖ < k + R0 / 4 := by
      rw [← hiso c0]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (cis c0 * c) c' (cis c0 * τ)
      linarith
    linarith
  have hsubset : Metric.ball c ((ε' + 4 * k : ℚ) : ℝ) ⊆ N ∩ Ω := fun u hu => hball1 (by
    rw [Metric.mem_ball, dist_eq_norm]
    have := hnear u hu
    linarith)
  -- the time `a`
  have ha1 : 0 ≤ a := ha0.le
  have hda : dist a.toNNReal t < d1 := by
    rw [NNReal.dist_eq, Real.coe_toNNReal a ha1, abs_lt]
    constructor <;> linarith
  set τa := radialTip r.W a.toNNReal with hτa
  have hτad : ‖τa - τ‖ < R0 / 4 := by
    have := hcd a.toNNReal hda
    rwa [dist_eq_norm] at this
  have hτan : 3 * R0 ≤ ‖τa‖ := by
    have := norm_sub_norm_le τ τa
    rw [norm_sub_rev] at this
    linarith
  set θ := (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re with hθ
  have hθ' : (IGBlueprint.Lib.N23_1.radialCoverTip (turnTo p w w' x y).1.W a.toNNReal).re = c0 + θ := by
    rw [hW', coverTip_shift hWc (hgen _) c0 (hgen' _), Complex.add_re, Complex.ofReal_re]
  have hpolar : τa = (‖τa‖ : ℂ) * cis θ := by
    have h := IGBlueprint.Lib.N23_1.radialCoverTip_exp hWc (hgen a.toNNReal)
    have e1 : Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal) =
        (Real.exp (-(IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).im) : ℂ) * cis θ := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal)]
      rw [← hθ]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, ← hτa] at h
    have e2 : ‖τa‖ = Real.exp (-(IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).im) := by
      rw [← h, norm_mul, IGBlueprint.Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [e2]
    exact h.symm
  rw [hθ'] at hβ't
  have hβ'θ : |β' - c0 - θ| < e' := by
    have e1 : (β' : ℝ) - c0 - θ = β' - (c0 + θ) := by ring
    rw [e1]; exact hβ't
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn
    (show (β' : ℝ) - c0 - min (e / 2) (1 / 4) < β' - c0 + min (e / 2) (1 / 4) by
      have : 0 < min (e / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
      linarith)
  have hββ' : |(β : ℝ) - (β' - c0)| < min (e / 2) (1 / 4) := abs_lt.2 ⟨by linarith, by linarith⟩
  have hβθ : |(β : ℝ) - θ| < min (e / 2) (1 / 4) + e' := by
    have h := abs_sub_le (β : ℝ) (β' - c0) θ
    linarith
  have hβe : |(β : ℝ) - θ| < e := by
    have := min_le_left (e / 2) (1 / 4 : ℝ)
    linarith
  have hturn : |c0 + β - β'| < 1 / 2 := by
    have e1 : c0 + (β : ℝ) - β' = β - (β' - c0) := by ring
    rw [e1]
    have := min_le_right (e / 2) (1 / 4 : ℝ)
    linarith
  have hfar : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u - (‖τa‖ : ℂ) * cis θ‖ ≤ 2 * R0 := by
    intro u hu
    rw [← hpolar]
    have h1 := norm_sub_le_norm_sub_add_norm_sub u τ τa
    rw [norm_sub_rev τ] at h1
    have := hnear u hu
    linarith
  have hhalf : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), 0 < (u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re := by
    intro u hu
    refine half_plane hR00 hτan (hfar u hu) ?_
    rw [abs_sub_comm]
    have := min_le_right (e / 2) (1 / 4 : ℝ)
    linarith
  have hhalf' : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ),
      0 < (cis c0 * u * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)).re := by
    intro u hu
    refine half_plane (ρ := ‖τa‖) (θ := c0 + θ) hR00 hτan ?_ ?_
    · have e1 : (‖τa‖ : ℂ) * cis (c0 + θ) = cis c0 * ((‖τa‖ : ℂ) * cis θ) := by
        rw [IGBlueprint.Lib.N21_1.cis_add]; ring
      rw [e1, hiso]
      exact hfar u hu
    · rw [abs_sub_comm]
      linarith
  have h12 : ((ε' + 2 * k : ℚ) : ℝ) < ((ε' + 3 * k : ℚ) : ℝ) := by push_cast; linarith
  have h23 : ((ε' + 3 * k : ℚ) : ℝ) < ((ε' + 4 * k : ℚ) : ℝ) := by push_cast; linarith
  have hD : ∀ u ∈ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ), ‖u‖ < 1 := fun u hu =>
    mem_ball_zero_iff.1 (hsub (hsubset hu).2).1
  have hdata : ChartData c0 c (Z n) c' (ε' + 2 * k : ℚ) (ε' + 3 * k : ℚ) (ε' + 4 * k : ℚ) δ' η' ε' β β' :=
    ⟨h12, h23, hZn, hδη'r, hηε'r, hZn', hD, hcover, hhalf, hhalf'⟩
  have hsub3 : Metric.ball c ((ε' + 3 * k : ℚ) : ℝ) ⊆ Metric.ball c ((ε' + 4 * k : ℚ) : ℝ) :=
    Metric.ball_subset_ball h23.le
  set V := win (Metric.ball c ((ε' + 3 * k : ℚ) : ℝ)) with hV
  have hpV : points V = Metric.ball c ((ε' + 3 * k : ℚ) : ℝ) := Metric.isOpen_ball.interior_eq
  have hrel : restrictField V y.2 = pullAdd V (fun u => cis c0 * u)
      (IGBlueprint.Lib.N79_1RadialRay.correction p.q s β β' (fun u => cis c0 * u) (fun _ => c0))
      (turnTo p w w' x y).2 := by
    refine (pull_turn c0 (-(w - w') * (2 + p.ρ) / (2 * Real.sqrt p.q)) V ?_ _ ?_ y.2).symm
    · rw [hpV]
      exact fun u hu => mem_ball_zero_iff.2 (hD u (hsub3 hu))
    · intro u hu
      rw [hpV] at hu
      unfold IGBlueprint.Lib.N79_1RadialRay.correction
      rw [argAt_turn (hhalf u (hsub3 hu)) hturn, hs, ← hc0]
      ring
  have hch1 := hchy n xc yc xc' yc' (ε' + 2 * k) (ε' + 3 * k) (ε' + 4 * k) δ' η' ε' β β' y.2
  rw [← hc, ← hc'e] at hch1
  obtain ⟨R, hR, he1, σ, hσ, he2⟩ := hch1 hdata hrel
  refine ⟨n, c, ε' + 2 * k, ε' + 3 * k, ε' + 4 * k, β, a, b, ⟨xc, yc, hc⟩, ?_, ?_, hsubset, hZn, ha0, hat, htb,
    by linarith, by linarith, hβe, hhalf, ?_⟩
  · exact_mod_cast h12
  · exact_mod_cast h23
  · have e1 : diskRay p s β (win (Metric.ball c ((ε' + 2 * k : ℚ) : ℝ))) V
        (win (Metric.ball c ((ε' + 4 * k : ℚ) : ℝ))) (Z n) y.2 = Curve.ofFun fun u => pt (R u) := he1
    have e2 : diskRay p s β' (win (Metric.ball c' δ')) (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (Z' n)
        (turnTo p w w' x y).2 = Curve.ofFun fun u => pt (cis c0 * R (σ * u)) := he2
    have e3 : (fun u => pt (radialTip (turnTo p w w' x y).1.W (a + (b - a) * u).toNNReal)) =
        fun u => pt (cis c0 * radialTip r.W (a + (b - a) * u).toNNReal) := by
      funext u
      rw [hW', htip']
    rw [e2, e3] at hsubarc
    rw [e1]
    refine subarc_back (T := fun u => radialTip r.W (a + (b - a) * u).toNNReal) ?_ hR hσ hsubarc
    exact htc.comp (continuous_real_toNNReal.comp (by fun_prop))

end IGBlueprint.QLines


end
end File_RayTurn

section File_GapLaw

/-!
# The gap of a typical stub (part `StubGapAC` of the root of `followed_gap`)

A property of the gap at the capacity time `1` which holds for almost every configuration of the entrance pair holds for
Lebesgue almost every gap. No measurability of the property is asked.

This module is compiled alone: it reaches the tree's `S77OrderedData`, which the text of the definitions inlines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.FollowedGap
open IGBlueprint IGBlueprint.Lib

/- copy of `gap_law_at`: its module reaches the tree's `S77SupportData`, inlined here -/
open InteractingSLE in
/-- The law of the gap at the cut `s`. -/
theorem gap_law_at {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) : (wpLaw q ρ μ).map (fun a => a.X s) = gapLaw q ρ μ := by
  have hst0 : Measurable fun a : PlaneRay => IGBlueprint.Lib.N73_1Fin.st s a := IGBlueprint.Lib.N73_1Fin.measurable_st s
  have := (IGBlueprint.Lib.N73_1Fin.wp_law μ hq hρ).1
  have h6 := IGBlueprint.Lib.N73_1Fin.wp_state (μ := μ) hq hρ s
  have hg1 := (IGBlueprint.Lib.N20_0.gapLaw_probability (μ := μ) hq hρ).1
  have hU : uniformPhase univ = 1 := by
    have h7 : (wpLaw q ρ μ).map (IGBlueprint.Lib.N73_1Fin.st s) univ = 1 := by
      rw [Measure.map_apply hst0 MeasurableSet.univ, preimage_univ]; exact measure_univ
    rw [h6, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gapLaw q ρ μ), mul_one] at h7
    exact h7
  have h9 := congrArg (fun Q : Measure (ℂ × ℝ) => Q.map Prod.snd) h6
  change ((wpLaw q ρ μ).map (IGBlueprint.Lib.N73_1Fin.st s)).map Prod.snd = (uniformPhase.prod (gapLaw q ρ μ)).map Prod.snd at h9
  rw [Measure.map_map measurable_snd hst0, Measure.map_snd_prod, hU, one_smul] at h9
  exact h9

/-- **Images of null sets on a standard space.** -/
theorem ae_map_of_ae_standard {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (h : Ω → ℝ) (hh : Measurable h) (S : Set ℝ) (hS : ∀ᵐ ω ∂ν, h ω ∈ S) :
    ∀ᵐ g ∂ν.map h, g ∈ S := by
  set M := toMeasurable ν {ω | h ω ∉ S} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : ν M = 0 := by
    rw [hM, measure_toMeasurable]
    exact ae_iff.1 hS
  have hc : (ν.map h) ⊗ₘ condDistrib id h ν = ν.map fun ω => (h ω, ω) :=
    compProd_map_condDistrib hh.aemeasurable aemeasurable_id
  have hpair : Measurable fun ω => (h ω, ω) := hh.prodMk measurable_id
  have h1 : ∀ᵐ z ∂(ν.map h) ⊗ₘ condDistrib id h ν, z.2 ∉ M ∧ h z.2 = z.1 := by
    rw [hc]
    have hm : MeasurableSet {z : ℝ × Ω | z.2 ∉ M ∧ h z.2 = z.1} :=
      (hMm.compl.preimage measurable_snd).inter (measurableSet_eq_fun (hh.comp measurable_snd) measurable_fst)
    rw [ae_map_iff hpair.aemeasurable hm]
    have h2 : ∀ᵐ ω ∂ν, ω ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
    exact h2.mono fun ω hω => ⟨hω, rfl⟩
  have h3 := Measure.ae_ae_of_ae_compProd h1
  have : IsProbabilityMeasure ((condDistrib id h ν) 0) := inferInstance
  filter_upwards [h3] with g hg
  obtain ⟨ω, hω, he⟩ := hg.exists
  have hmem : h ω ∈ S := by
    by_contra hn
    exact hω (subset_toMeasurable _ _ hn)
  exact he ▸ hmem

/-- The same through a measurable code of the configurations. -/
theorem ae_map_of_ae_coded {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure X) [IsFiniteMeasure P] (ψ : X → Ω) (hψ : Measurable ψ) (Φ : Ω → X) (hΦ : Measurable Φ)
    (hid : ∀ᵐ x ∂P, Φ (ψ x) = x) (f : X → ℝ) (hf : Measurable f) (S : Set ℝ) (hS : ∀ᵐ x ∂P, f x ∈ S) :
    ∀ᵐ g ∂P.map f, g ∈ S := by
  set B := {x | f x ∉ S} ∪ {x | Φ (ψ x) ≠ x} with hB
  have hB0 : P B = 0 := measure_union_null (ae_iff.1 hS) (ae_iff.1 hid)
  set M := toMeasurable P B with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : P M = 0 := by rw [hM, measure_toMeasurable, hB0]
  have hsub : B ⊆ M := subset_toMeasurable _ _
  have h1 : (P.map ψ) (Φ ⁻¹' M) = 0 := by
    rw [Measure.map_apply hψ (hMm.preimage hΦ)]
    have h2 : ψ ⁻¹' (Φ ⁻¹' M) ⊆ M := by
      intro x hx
      by_cases h : Φ (ψ x) = x
      · have hx' : Φ (ψ x) ∈ M := hx
        rwa [h] at hx'
      · exact hsub (Or.inr h)
    exact measure_mono_null h2 hM0
  have h3 : ∀ᵐ ω ∂P.map ψ, f (Φ ω) ∈ S := by
    refine ae_iff.2 (measure_mono_null ?_ h1)
    intro ω hω
    exact hsub (Or.inl hω)
  have h4 := ae_map_of_ae_standard (P.map ψ) (fun ω => f (Φ ω)) (hf.comp hΦ) S h3
  have h5 : (P.map ψ).map (fun ω => f (Φ ω)) = P.map f := by
    have h6 : (fun ω => f (Φ ω)) = f ∘ Φ := rfl
    rw [h6, Measure.map_map (hf.comp hΦ) hψ]
    exact Measure.map_congr (hid.mono fun x hx => by simp only [Function.comp, hx])
  rwa [h5] at h4

/-! ### The entrance pair -/

/-- the code of a plane ray with continuous paths -/
abbrev RayCode := C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℂ)

def contOr {E : Type} [TopologicalSpace E] [Zero E] (f : ℝ → E) : C(ℝ, E) :=
  if h : Continuous f then ⟨f, h⟩ else ContinuousMap.const ℝ 0

def decodeRay (c : RayCode) : PlaneRay := ⟨c.1, c.2.1, c.2.2⟩

theorem measurable_coords : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
    decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  comap_measurable _

theorem measurable_U (t : ℝ) : Measurable fun a : PlaneRay => a.U t :=
  (measurable_pi_apply t).comp measurable_coords.fst

theorem measurable_X (t : ℝ) : Measurable fun a : PlaneRay => a.X t :=
  (measurable_pi_apply t).comp measurable_coords.snd.fst

theorem measurable_eta (t : ℝ) : Measurable fun a : PlaneRay => a.η t :=
  (measurable_pi_apply t).comp measurable_coords.snd.snd.fst

theorem measurableSet_cont :
    MeasurableSet {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} := by
  have h1 : MeasurableSet {a : PlaneRay | decide (Continuous a.U ∧ Continuous a.η) = true} :=
    measurable_coords.snd.snd.snd.fst (measurableSet_singleton true)
  have h2 : MeasurableSet {a : PlaneRay | decide (Continuous a.X) = true} :=
    measurable_coords.snd.snd.snd.snd (measurableSet_singleton true)
  simp only [decide_eq_true_eq] at h1 h2
  exact h1.inter h2

theorem measurable_decodeRay : Measurable decodeRay := by
  have hb : ∀ c : RayCode, (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η) ∧ Continuous (decodeRay c).X :=
    fun c => ⟨⟨c.1.continuous, c.2.2.continuous⟩, c.2.1.continuous⟩
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_fst
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.fst
  · exact Measurable.of_eval fun t => (ContinuousMap.measurable_eval t).comp measurable_snd.snd
  · have e : (fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)) = fun _ => true :=
      funext fun c => decide_eq_true (hb c).1
    change Measurable fun c : RayCode => decide (Continuous (decodeRay c).U ∧ Continuous (decodeRay c).η)
    rw [e]; exact measurable_const
  · have e : (fun c : RayCode => decide (Continuous (decodeRay c).X)) = fun _ => true :=
      funext fun c => decide_eq_true (hb c).2
    change Measurable fun c : RayCode => decide (Continuous (decodeRay c).X)
    rw [e]; exact measurable_const

theorem measurable_contOr {E : Type} [TopologicalSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E]
    (F : PlaneRay → ℝ → E) (hF : ∀ t, Measurable fun a => F a t) (hs : MeasurableSet {a | Continuous (F a)}) :
    Measurable fun a => contOr (F a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun a => contOr (F a) t) = fun a => if Continuous (F a) then F a t else 0 := by
    funext a
    unfold contOr
    by_cases h : Continuous (F a)
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h]; rfl
  rw [e]
  exact Measurable.ite hs (hF t) measurable_const

/-- the law of the gap at the capacity time one -/
theorem map_gap (p : Seed) (hp : p.good) :
    (entrance p).map (fun x => x.1.X 1) = gapLaw p.q p.ρ p.μ := by
  have e : (fun x : PlaneRay × WPField p.r => x.1.X 1) = (fun a : PlaneRay => a.X 1) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (measurable_X 1) measurable_fst, N24_5.Closed.map_fst_entrance hp]
  exact gap_law_at hp.1 hp.2 1

/-- **`StubGapInside`.** -/
theorem stub_gap_inside (p : Seed) (hp : p.good) : ∀ᵐ x ∂entrance p, x.1.X 1 ∈ Ioo 0 (2 * π) := by
  have hf : Measurable fun x : PlaneRay × WPField p.r => x.1.X 1 := (measurable_X 1).comp measurable_fst
  have h : ∀ᵐ g ∂gapLaw p.q p.ρ p.μ, g ∈ Ioo 0 (2 * π) :=
    ae_iff.2 (IGBlueprint.Lib.N20_0.gapLaw_probability (μ := p.μ) hp.1 hp.2).2
  rw [← map_gap p hp] at h
  exact ae_of_ae_map hf.aemeasurable h

/-- **`StubGapAC`.** -/
theorem stub_gap_ac (p : Seed) (hp : p.good) (S : Set ℝ) (hS : ∀ᵐ x ∂entrance p, x.1.X 1 ∈ S) :
    ∀ᵐ g ∂volume.restrict (Ioo 0 (2 * π)), g ∈ S := by
  have hq : 0 < p.q := hp.1
  have hρ : -2 < p.ρ := hp.2
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  have hfst := N24_5.Closed.map_fst_entrance hp
  have hgen := (N24_5.Closed.isEntrance hp).2.2.1
  have hwp : ∀ᵐ a ∂p.rayLaw, Continuous a.X :=
    ((IGBlueprint.Lib.N73_1Fin.wp_law p.μ hq hρ).2.1).mono fun a ha => ha.2.1
  have hXc : ∀ᵐ x ∂entrance p, Continuous x.1.X := by
    rw [← hfst] at hwp
    exact ae_of_ae_map measurable_fst.aemeasurable hwp
  have hcont : ∀ᵐ x ∂entrance p, Continuous x.1.U ∧ Continuous x.1.X ∧ Continuous x.1.η := by
    filter_upwards [hgen, hXc] with x hx hX
    have hU : Continuous x.1.U := continuous_iff_continuousAt.2 fun t =>
      ((hx.2 (t + 1)).1.2.1 : ContinuousOn x.1.U (Iic (t + 1))).continuousAt (Iic_mem_nhds (by linarith))
    have he : Continuous x.1.η := continuous_iff_continuousAt.2 fun t =>
      ((hx.2 (t + 1)).1.2.2.1 : ContinuousOn x.1.η (Iic (t + 1))).continuousAt (Iic_mem_nhds (by linarith))
    exact ⟨hU, hX, he⟩
  have hc := measurableSet_cont
  -- the code
  set ψ : PlaneRay × WPField p.r → RayCode × Fld ⊤ := fun x =>
    (if (Continuous x.1.U ∧ Continuous x.1.η) ∧ Continuous x.1.X then
      (contOr x.1.U, contOr x.1.X, contOr x.1.η) else 0, x.2.rep) with hψdef
  set Φ : RayCode × Fld ⊤ → PlaneRay × WPField p.r := fun c => (decodeRay c.1, reduceField p.r c.2) with hΦdef
  have : StandardBorelSpace (Fld ⊤) := LQGMetric.standardBorelSpace_distOn _
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ((IGBlueprint.Lib.N21_2.measurable_rep hr).comp measurable_snd)
    have hgood : Measurable fun a : PlaneRay => if (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X then
        (contOr a.U, contOr a.X, contOr a.η) else (0 : RayCode) := by
      classical
      have hsub : Measurable fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} =>
          ((contOr a.1.U, contOr a.1.X, contOr a.1.η) : RayCode) := by
        have key : ∀ {E : Type} [TopologicalSpace E] [Zero E] [MeasurableSpace E] [BorelSpace E]
            [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E] (F : PlaneRay → ℝ → E),
            (∀ t, Measurable fun a => F a t) →
            (∀ a : PlaneRay, ((Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X) → Continuous (F a)) →
            Measurable fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} =>
              contOr (F a.1) := by
          intro E _ _ _ _ _ _ F hF hFc
          refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
          have e : (fun a : {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X} => contOr (F a.1) t)
              = fun a => F a.1 t := by
            funext a
            unfold contOr
            rw [dif_pos (hFc a.1 a.2)]
            rfl
          rw [e]
          exact (hF t).comp measurable_subtype_coe
        exact (key (fun a => a.U) measurable_U fun a h => h.1.1).prodMk
          ((key (fun a => a.X) measurable_X fun a h => h.2).prodMk
            (key (fun a => a.η) measurable_eta fun a h => h.1.2))
      exact Measurable.dite (s := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X}) hsub
        (measurable_const (a := (0 : RayCode))) hc
    exact hgood.comp measurable_fst
  have hΦ : Measurable Φ :=
    (measurable_decodeRay.comp measurable_fst).prodMk
      ((show Measurable (reduceField (U := ⊤) p.r) from fun _ h => h).comp measurable_snd)
  have hid : ∀ᵐ x ∂entrance p, Φ (ψ x) = x := by
    filter_upwards [hcont] with x hx
    have h : (Continuous x.1.U ∧ Continuous x.1.η) ∧ Continuous x.1.X := ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩
    refine Prod.ext ?_ ?_
    · change decodeRay (ψ x).1 = x.1
      have e : (ψ x).1 = (contOr x.1.U, contOr x.1.X, contOr x.1.η) := by
        simp only [hψdef, if_pos h]
      rw [e]
      unfold decodeRay contOr
      simp only [dif_pos hx.1, dif_pos hx.2.1, dif_pos hx.2.2]
      rfl
    · exact IGBlueprint.Lib.N21_2.reduce_rep hr x.2
  have hf : Measurable fun x : PlaneRay × WPField p.r => x.1.X 1 := (measurable_X 1).comp measurable_fst
  have h1 := ae_map_of_ae_coded (entrance p) ψ hψ Φ hΦ hid (fun x => x.1.X 1) hf S hS
  rw [map_gap p hp] at h1
  exact (IGBlueprint.Lib.N38_6Fin.restrict_ac_gapLaw p.μ hq hρ).ae_le h1

end IGBlueprint.FollowedGap


end
end File_GapLaw

section File_LiftRead

/-!
# The lift of the reduced field of the punctured disk (node 79.1, `LiftRead`)

The field of the disk is a measurable function of the word and of the field of the punctured disk
taken modulo constants.  Two facts give it.  A zero-boundary field on the disk is a measurable
function of its restriction to the punctured disk, since a test cut off near the origin has small
Green energy.  The additive constant is read from the word: the pushed bank tests have mass one and
small Green energy, so their pairing with the field minus the harmonic mean of the word tends to
zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_2LiftRead

open IGBlueprint IGBlueprint.Lib

/-- the zero-boundary field of the disk -/
abbrev zb : Measure DiskField := gffLaw dWin fun _ => 0

theorem zb_field : IsZeroBoundaryGFF dWin id zb :=
  N25_2.isZeroBoundaryGFF_gffLaw_zero N21_1Pair.diskWin_admissible

/-- tests of small energy pair to zero along a subsequence -/
theorem ae_subseq (χ : ℕ → Test dWin)
    (h : Tendsto (fun n => greenCov (points dWin) (χ n) (χ n)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∀ᵐ T ∂zb, Tendsto (fun k => T (χ (n k))) atTop (𝓝 0) := by
  have hex : ∀ k : ℕ, ∃ n, greenCov (points dWin) (χ n) (χ n) < (1 / 2 : ℝ) ^ k ∧ k ≤ n := fun k =>
    ((h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))).and
      (eventually_ge_atTop k)).exists
  choose n hn hk using hex
  refine ⟨n, tendsto_atTop_mono hk tendsto_id, ?_⟩
  have hP : IsProbabilityMeasure zb :=
    N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible locallyIntegrableOn_zero
  have hX := zb_field.process
  have h2 : ∀ φ : Test dWin, ∫⁻ T, ENNReal.ofReal ((T φ) ^ 2) ∂zb =
      ENNReal.ofReal (greenCov (points dWin) φ φ) := by
    intro φ
    have hL : MemLp (fun T : DiskField => T φ) 2 zb := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two
    have hv : Var[fun T : DiskField => T φ; zb] = greenCov (points dWin) φ φ := by
      rw [← covariance_self hL.aemeasurable]; exact hX.covariance_eq φ φ
    rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (ae_of_all _ fun T => sq_nonneg _), ← hv,
      variance_of_integral_eq_zero hL.aemeasurable (hX.centered φ)]
  have hm : ∀ k, Measurable fun T : DiskField => ENNReal.ofReal ((T (χ (n k))) ^ 2) := fun k =>
    ((measurable_distOn_apply (χ (n k))).pow_const 2).ennreal_ofReal
  have hsum : ∫⁻ T, ∑' k, ENNReal.ofReal ((T (χ (n k))) ^ 2) ∂zb ≠ ∞ := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ?_
      (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    · rw [h2]
      exact ENNReal.ofReal_le_ofReal (hn k).le
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hsum] with T hT
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT.ne
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have h3 : Tendsto (fun k => (T (χ (n k))) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal, sq_nonneg] using h1
  have h4 := (Real.continuous_sqrt.tendsto _).comp h3
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h4

/-! ### Cutting a test off near the origin -/

def bmp (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩

def near (Φ : Test dWin) (n : ℕ) : Test dWin :=
  ⟨fun z => Φ z * bmp n z, Φ.contDiff.mul (bmp n).contDiff, Φ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left (f := (Φ : ℂ → ℝ)) (g := (bmp n : ℂ → ℝ))).trans Φ.tsupport_subset⟩

theorem points_punc : points punctured = D \ {0} :=
  (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem punc_le : punctured ≤ dWin := by
  show points punctured ⊆ points dWin
  rw [N21_1Pair.points_diskWin, points_punc]
  exact sdiff_subset

def far (Φ : Test dWin) (n : ℕ) : Test punctured :=
  ⟨fun z => Φ z - Φ z * bmp n z, Φ.contDiff.sub (Φ.contDiff.mul (bmp n).contDiff),
    Φ.hasCompactSupport.sub Φ.hasCompactSupport.mul_right, by
      intro z hz
      have h1 : z ∈ tsupport (Φ : ℂ → ℝ) := by
        refine closure_mono (show Function.support (fun w => Φ w - Φ w * bmp n w) ⊆
            Function.support (Φ : ℂ → ℝ) from fun w hw => ?_) hz
        exact Function.mem_support.2 fun h => Function.mem_support.1 hw (by simp [h])
      have h2 : z ≠ 0 := by
        rintro rfl
        refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
        filter_upwards [(bmp n).eventuallyEq_one] with w hw
        simp [hw]
      show z ∈ points punctured
      rw [points_punc, ← N21_1Pair.points_diskWin]
      exact ⟨Φ.tsupport_subset h1, h2⟩⟩

theorem restrict_far (Φ : Test dWin) (n : ℕ) (T : DiskField) :
    restrictField punctured T (far Φ n) = T Φ - T (near Φ n) := by
  have e : asTest dWin (far Φ n : ℂ → ℝ) = Φ - near Φ n := by
    rw [N2_3R.asTest_eq punc_le]
    ext z
    rw [show N2_3R.incl punctured dWin (far Φ n) z = far Φ n z by
      simp [N2_3R.incl, TestFunction.monoCLM_apply, punc_le]]
    rfl
  rw [N2_3R.restrictField_apply punc_le, e, map_sub]

theorem tendsto_near (Φ : Test dWin) :
    Tendsto (fun n => greenCov (points dWin) (near Φ n) (near Φ n)) atTop (𝓝 0) := by
  have hD : points dWin = Metric.ball (0 : ℂ) 1 := N21_1Pair.points_diskWin
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  let t (φ : Test dWin) : TestOn B :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hD.subset⟩
  have e : ∀ n, greenCov (points dWin) (near Φ n) (near Φ n) =
      ∫ p : ℂ × ℂ, near Φ n p.1 * near Φ n p.2 * QuantumZipper.K3.discG 0 1 p.1 p.2
        ∂((volume : Measure ℂ).prod volume) := by
    intro n
    rw [hD]
    exact SupercriticalConformalCovariance.TV.zeroGFFTestCov_disk_eq_discG one_pos
      (t (near Φ n)) (t (near Φ n))
  simp only [e]
  have hlim : Tendsto (fun n => ∫ p : ℂ × ℂ, near Φ n p.1 * near Φ n p.2 *
      QuantumZipper.K3.discG 0 1 p.1 p.2 ∂((volume : Measure ℂ).prod volume)) atTop
      (𝓝 (∫ _ : ℂ × ℂ, (0 : ℝ) ∂((volume : Measure ℂ).prod volume))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖Φ p.1 * Φ p.2 * QuantumZipper.K3.discG 0 1 p.1 p.2‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos
        (t (near Φ n)) (t (near Φ n))).aestronglyMeasurable
    · exact (SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos (t Φ) (t Φ)).norm
    · refine ae_of_all _ fun p => ?_
      have hb : ∀ z : ℂ, ‖near Φ n z‖ ≤ ‖Φ z‖ := by
        intro z
        show ‖Φ z * bmp n z‖ ≤ ‖Φ z‖
        rw [norm_mul, Real.norm_of_nonneg (bmp n).nonneg]
        exact mul_le_of_le_one_right (norm_nonneg _) (bmp n).le_one
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      gcongr
      · exact hb _
      · exact hb _
    · have h0 : ∀ᵐ p : ℂ × ℂ ∂((volume : Measure ℂ).prod volume), p.1 ≠ 0 := by
        rw [ae_iff]
        have : {p : ℂ × ℂ | ¬p.1 ≠ 0} = ({0} : Set ℂ) ×ˢ univ := by
          ext p; simp
        rw [this, Measure.prod_prod, measure_singleton, zero_mul]
      filter_upwards [h0] with p hp
      refine tendsto_const_nhds.congr' ?_
      have hr : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hr.eventually (gt_mem_nhds (norm_pos_iff.2 hp))] with n hn
      have hz : bmp n p.1 = 0 :=
        (bmp n).zero_of_le_dist (by rw [dist_zero_right]; exact hn.le)
      show (0 : ℝ) = Φ p.1 * bmp n p.1 * near Φ n p.2 * _
      simp [hz]
  simpa using hlim

/-- A zero-boundary field of the disk is a measurable function of its restriction to the punctured
disk. -/
theorem exists_recover : ∃ E : Fld punctured → DiskField, Measurable E ∧
    ∀ᵐ T ∂zb, E (restrictField punctured T) = T := by
  let Φ (j : ℕ × ℕ) : Test dWin := distGen dWin j
  let ι (T : DiskField) (j : ℕ × ℕ) : ℝ := T (Φ j)
  have hι : MeasurableEmbedding ι :=
    (Measurable.of_eval fun j => measurable_distOn_apply (Φ j) : Measurable ι).measurableEmbedding
      (injective_distOn_pairings dWin)
  obtain ⟨inv, hinvm, hinv⟩ :=
    hι.exists_measurable_extend (g := id) measurable_id fun _ => ⟨0⟩
  choose n _ hae using fun j => ae_subseq (near (Φ j)) (tendsto_near (Φ j))
  let g (K : Fld punctured) (j : ℕ × ℕ) : ℝ := limsup (fun k => K (far (Φ j) (n j k))) atTop
  have hg : Measurable g := Measurable.of_eval fun j =>
    Measurable.limsup fun k => measurable_distOn_apply _
  refine ⟨inv ∘ g, hinvm.comp hg, ?_⟩
  filter_upwards [ae_all_iff.2 hae] with T hT
  have e : g (restrictField punctured T) = ι T := by
    funext j
    refine Tendsto.limsup_eq ?_
    simp only [restrict_far]
    simpa using (hT j).const_sub (T (Φ j))
  show inv (g (restrictField punctured T)) = T
  rw [e]
  exact congrFun hinv T

/-! ### The constant -/

theorem shift_apply' {U : Window} (K : Fld U) (c : ℝ) (φ : Test U) :
    shift K c φ = K φ + c * mass φ := by
  show K φ + regular U (fun _ => c) φ = _
  rw [N25_2.regular_apply (locallyIntegrable_const c |>.locallyIntegrableOn _), integral_const_mul]
  rfl

/-- disk tests of mass one, supported off the origin, of small energy -/
theorem exists_bank : ∃ (f : ℕ → Test dWin) (g : ℕ → Test punctured),
    (∀ n, asTest dWin (g n : ℂ → ℝ) = f n) ∧ (∀ n, mass (g n) = mass (f n)) ∧
    (∀ᶠ n in atTop, mass (f n) = 1) ∧
    Tendsto (fun n => greenCov (points dWin) (f n) (f n)) atTop (𝓝 0) := by
  have hρ : (-2 : ℝ) < 0 := by norm_num
  have hw : (CircleWord.reciprocal 0 0 0).legal := by
    refine N34_2.legal_reciprocal hρ 0 0 ?_
    refine N34_2.reciprocal_ordered_of ?_
    rw [sub_zero]
    exact ⟨le_rfl, by unfold fullTurn; positivity⟩
  obtain ⟨hv, -, hI⟩ := N29_2.openingCodeIndex_spec hw
  let a := N29_2.code (N29_2.openingCodeIndex 0 0 0)
  refine ⟨N29_1.diskBankTest 0 0 0 a, N29_1.puncturedBankTest 0 0 0 a, fun n => ?_, fun n => rfl, ?_,
    N29_1.diskBankTest_variance hv hI⟩
  · rw [N2_3R.asTest_eq punc_le]
    ext z
    simp [N2_3R.incl, TestFunction.monoCLM_apply, punc_le]
    rfl
  · have h1 := BankTest.eventually_bankTest_eq_bankFun hv
    rw [hI] at h1
    obtain ⟨-, -, -, -, -, -, hint⟩ := BankTest.bump_spec hv
    rw [hI] at hint
    filter_upwards [h1] with n hn
    refine (N21_3.mass_confPushTest (U := hWin) (V := dWin) _ _).trans ?_
    show (∫ z, (N29_1.halfBankTest a n : ℂ → ℝ) z) = 1
    rw [← BankTest.integral_bankFun hint n]
    exact congrArg (fun F : ℂ → ℝ => ∫ z, F z) hn

/-- The disk field is a measurable function of the word and of the field of the punctured disk
modulo any real period. -/
theorem exists_lift (r q C : ℝ) :
    ∃ ℓ : CircleWord × ModField punctured r → DiskField, Measurable ℓ ∧
      ∀ a : CircleWord, ∀ μ : Measure DiskPair, μ.map Prod.snd = gffLaw dWin (a.harmonic q C) →
        ∀ᵐ y ∂μ, ℓ (a, reduceField r (restrictField punctured y.2)) = y.2 := by
  obtain ⟨E, hE, hrec⟩ := exists_recover
  obtain ⟨f, g, hfg, hmass, h1, hvar⟩ := exists_bank
  obtain ⟨m, hm, hbank⟩ := ae_subseq f hvar
  obtain ⟨N, hN⟩ := h1.exists
  have hres : ∀ (T : DiskField) (n : ℕ), restrictField punctured T (g n) = T (f n) := fun T n => by
    rw [N2_3R.restrictField_apply punc_le, hfg]
  -- the representative which vanishes on one test
  let s (K : Fld punctured) : Fld punctured := shift K (-(K (g N)))
  have hs : Measurable s := measurable_distOn_iff.2 fun φ => by
    simp only [s, shift_apply']
    exact (measurable_distOn_apply φ).add ((measurable_distOn_apply (g N)).neg.mul_const _)
  have hinv : ∀ (K : Fld punctured) (t : ℝ), s (shift K t) = s K := fun K t => by
    refine DFunLike.ext _ _ fun φ => ?_
    simp only [s, shift_apply', hmass, hN]
    ring
  let sb : ModField punctured r → Fld punctured := Quot.lift s (by
    rintro K _ ⟨j, rfl⟩
    exact (hinv K _).symm)
  have hsb : Measurable sb := fun B hB => hs hB
  let H (a : CircleWord) : DiskField := regular dWin (a.harmonic q C)
  have hH : Measurable H := N21_1RestartCore.measurable_harmonicFld q C
  let c (x : CircleWord × Fld punctured) : ℝ :=
    limsup (fun k => x.2 (g (m k)) - H x.1 (f (m k))) atTop
  have hc : Measurable c := Measurable.limsup fun k =>
    ((measurable_distOn_apply (g (m k))).comp measurable_snd).sub
      ((measurable_distOn_apply (f (m k))).comp (hH.comp measurable_fst))
  let F (x : CircleWord × Fld punctured) : DiskField :=
    E (shift x.2 (-(c x)) - restrictField punctured (H x.1)) + H x.1
  have hHx : Measurable fun x : CircleWord × Fld punctured => H x.1 := hH.comp measurable_fst
  have hR : Measurable fun x : CircleWord × Fld punctured => restrictField punctured (H x.1) :=
    (N2_3R.measurable_restrictField punc_le).comp hHx
  have hsub : Measurable fun x : CircleWord × Fld punctured =>
      shift x.2 (-(c x)) - restrictField punctured (H x.1) :=
    measurable_distOn_iff.2 fun φ => by
      have e : (fun x : CircleWord × Fld punctured =>
            (shift x.2 (-(c x)) - restrictField punctured (H x.1)) φ) =
          fun x => x.2 φ + -(c x) * mass φ - restrictField punctured (H x.1) φ := by
        funext x
        rw [← shift_apply']
        rfl
      rw [e]
      exact (((measurable_distOn_apply φ).comp measurable_snd).add (hc.neg.mul_const _)).sub
        ((measurable_distOn_apply φ).comp hR)
  have hF : Measurable F := N21_1RestartCore.measurable_add_fld₂.comp ((hE.comp hsub).prodMk hHx)
  refine ⟨fun x => F (x.1, sb x.2), hF.comp (measurable_fst.prodMk (hsb.comp measurable_snd)),
    fun a μ hμ => ?_⟩
  have hloc := N21_1Pair.locallyIntegrable_diskHarmonic a q C
  have h0 : μ.map (fun y : DiskPair => y.2 - H a) = zb := by
    have h := N25_2.map_eq_gffLaw_zero N21_1Pair.diskWin_admissible
      (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hloc)
    rw [← hμ, Measure.map_map (N25_2.measurable_sub_fld _) measurable_snd] at h
    exact h
  have hgood : ∀ᵐ T ∂μ.map (fun y : DiskPair => y.2 - H a),
      E (restrictField punctured T) = T ∧ Tendsto (fun k => T (f (m k))) atTop (𝓝 0) := by
    rw [h0]
    exact hrec.and hbank
  have hmeas : Measurable fun y : DiskPair => y.2 - H a :=
    (N25_2.measurable_sub_fld _).comp measurable_snd
  filter_upwards [ae_of_ae_map hmeas.aemeasurable hgood] with y hy
  set T : DiskField := y.2 - H a with hT
  have hy2 : y.2 = T + H a := by rw [hT, sub_add_cancel]
  set K : Fld punctured := restrictField punctured y.2 with hK
  set t : ℝ := -(K (g N)) with ht
  have hsK : sb (reduceField r K) = shift K t := rfl
  have hsplit : K = restrictField punctured T + restrictField punctured (H a) := by
    refine DFunLike.ext _ _ fun φ => ?_
    show K φ = restrictField punctured T φ + restrictField punctured (H a) φ
    rw [hK, N2_3R.restrictField_apply punc_le, N2_3R.restrictField_apply punc_le,
      N2_3R.restrictField_apply punc_le, hy2]
    rfl
  have hct : c (a, shift K t) = t := by
    refine Tendsto.limsup_eq ?_
    have h2 : Tendsto (fun k => T (f (m k)) + t) atTop (𝓝 t) := by
      simpa using hy.2.add_const t
    refine h2.congr' ?_
    filter_upwards [hm.eventually h1] with k hk
    show T (f (m k)) + t = shift K t (g (m k)) - H a (f (m k))
    rw [shift_apply', hmass, hk, hK, hres, hy2]
    show T (f (m k)) + t = T (f (m k)) + H a (f (m k)) + t * 1 - H a (f (m k))
    ring
  have hback : shift (shift K t) (-t) = K := by
    refine DFunLike.ext _ _ fun φ => ?_
    simp only [shift_apply']
    ring
  show E (shift (sb (reduceField r K)) (-(c (a, sb (reduceField r K)))) -
    restrictField punctured (H a)) + H a = y.2
  rw [hsK, hct, hback, hsplit, add_sub_cancel_right, hy.1, ← hy2]

/-- **`LiftRead`.** The words of `QLines.LiftRead p L ℓ`, for the period of the seed of `p`. -/
theorem lift_read (p : PairParameters) (_hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2) L) :
    ∃ ℓ : CircleWord × ModField punctured (Seed.r ⟨p.q, p.ρ, 0⟩) → DiskField, Measurable ℓ ∧
      ∀ a : CircleWord, a.legal → ∀ᵐ y ∂L a,
        restrictField punctured (ℓ (a, reduceField (Seed.r ⟨p.q, p.ρ, 0⟩) (restrictField punctured y.2))) =
          restrictField punctured y.2 := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_lift (Seed.r ⟨p.q, p.ρ, 0⟩) p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2)
  refine ⟨ℓ, hℓ, fun a ha => ?_⟩
  have hc := (hL.2 a ha.1).1
  filter_upwards [h a (L a) hc.2] with y hy
  rw [hy]

end IGBlueprint.Lib.N79_2LiftRead


end
end File_LiftRead

section File_Join

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- `StubEvent`. -/
theorem stubEvent (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) : StubEvent p L := by
  have hAlong : StubAlong p ℓ (TopologicalSpace.denseSeq ℂ) :=
    stubAlong_of p ℓ _ (partLine p hp) (partField p hp L hL ℓ hℓ)
      (partFollow_all p _ hp hpg (TopologicalSpace.denseRange_denseSeq ℂ))
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  obtain ⟨Φ, hΦ⟩ := stub_chartMeas p hp
  exact stubEvent_of_parts p hp L hL ℓ hℓ (hcan.mono fun x hx => recConf_record p.ρ hx)
    (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)
    (stub_rel p hp L hL ℓ hℓ) (stub_charts p hp L hL hpg ℓ hℓ) hAlong Φ hΦ
    (stub_goodNull p hp L hL hpg ℓ hℓ Φ hΦ)

/-- `followed_gap`: for almost every gap, every coupling started at that gap follows the rays. -/
theorem followed_gap (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w : ℝ,
      FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  obtain ⟨ℓ, hℓm, hℓae⟩ := IGBlueprint.Lib.N79_2LiftRead.lift_read p hp L hL
  have hℓ : LiftRead p L ℓ := ⟨hℓm, hℓae⟩
  have hstub : StubFollowed p L :=
    stubFollowed_of_event p hp L hL (stubEvent p hp L hL hpg ℓ hℓ)
  have hmerge : MergeFamilies p L :=
    merge_of_field p hp L hL (fieldRaysMerge_of_parts p hp (shortHelpersAll p.q hp.1) familyExists (rayBasics p hp)
      (rayStops p hp hpg) (freshDense p hp) (staysMerged p hp))
  exact followed_gap_of_parts p hp L hL hstub hmerge (ray_turn p hp hpg L hL)
    (IGBlueprint.FollowedGap.stub_gap_ac (planeSeed p) hgood) (IGBlueprint.FollowedGap.stub_gap_inside (planeSeed p) hgood)

/-- **Piece: restart at the first time of gap `x`.** `τ` is the first time the gap is `x` (a stopping time,
`recordStop_levelStop`), where the restart clause of 21.1 applies and the word cut there has gap `x`. If the coupling
started at the gap `x` follows the rays, then every coupling follows them after `τ`, at the points not on the line at
`τ` (the rays move with the chart; q-lines.md MERGE (e)). -/
theorem followed_at_hit (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) (T : ℝ≥0) (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t : ℝ≥0,
      y.1.oneGap (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) = x - 2 * π →
      IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1 < t → radialTip y.1.W t ∈ Ω →
      radialTip y.1.W t ∉ y.1.trace (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : flowing p.q := hp.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  exact IGBlueprint.Lib.N79_1FollowedRestart.ae_follows_after (C := refC p) hq hpg hρ hL hx hΩ hΩD Z T
    (fun w' Ω' hΩ' hΩ'D Z' hZ' => hG w' Ω' hΩ' hΩ'D Z' hZ') hZ w v ho

/-- **Restart at the gap `x`**: after every time at which the gap is `x`, from the first such time. -/
theorem followed_after (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t₀ t : ℝ≥0, y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t →
      radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  have hk : ¬(CircleWord.reciprocal w v p.ρ).killed := by
    set a : CircleWord := CircleWord.reciprocal w v p.ρ with had
    have hk : ¬ a.killed := by
      have hle : ∀ x : ℝ, -2 < a.atGap x := by
        intro x
        have hsub : Subsingleton a.Idx := by
          show Subsingleton (Fin 1)
          infer_instance
        have hu : (Finset.univ : Finset a.Idx) = {⟨0, Nat.one_pos⟩} :=
          Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subsingleton.elim _ _⟩
        unfold CircleWord.atGap
        rw [hu, Finset.sum_singleton]
        split
        · exact hρ
        · norm_num
      rintro (h | h)
      · exact absurd h (not_le.2 (hle _))
      · exact absurd h (not_le.2 (hle _))
    exact hk
  have hcont : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), Continuous y.1.oneGap := by
    have h : ∀ᵐ r ∂radial p.q (0 / Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ), Continuous r.oneGap := by
      filter_upwards [IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0 / Real.sqrt p.q) hq ho hk] with r hr
      exact (hr.1.2 0).sub hr.1.1
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hT := ae_all_iff.2 fun n : ℕ =>
    followed_at_hit p hp L hL x hx hG w v ho Ω hΩ hΩD Z hZ (n : ℝ≥0) hpg
  filter_upwards [hT, hcont] with y hy hc t₀ t hgap ht htΩ hoff
  obtain ⟨n, hn⟩ := exists_nat_gt t₀
  set τ := IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 (n : ℝ≥0) y.1 with hτ
  have hb : y.1.oneGap t₀ = x - 2 * π := by
    unfold Radial.oneGap; linarith
  have hle : τ ≤ t₀ :=
    (IGBlueprint.Lib.N20_1.levelStop_le_iff hc hn).2 ⟨t₀, ⟨zero_le, le_rfl⟩, hb⟩
  have hval : y.1.oneGap τ = x - 2 * π := by
    have hcl : IsClosed (insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π})) :=
      singleton_union ▸ isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage hc))
    have hm : τ ∈ insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π}) :=
      hcl.csInf_mem (insert_nonempty _ _) (OrderBot.bddBelow _)
    rcases mem_insert_iff.1 hm with h | h
    · exact absurd (h ▸ hle) (not_le.2 hn)
    · exact h.2
  exact hy n t hval (hle.trans_lt ht) htΩ
    (fun h => hoff (image_mono (Icc_subset_Icc_right hle) h))

/-- `disk_followed` with the plane graph property as a hypothesis. -/
theorem disk_followed_of_graph (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω))
    (hpg : PlaneGraph (.flow p.q 0 0)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  -- the good gaps, and a countable dense set of them
  set G : Set ℝ := {x | x ∈ Ioo 0 (2 * π) ∧
    ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)} with hG
  have hdense : Ioo 0 (2 * π) ⊆ closure G := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    by_contra hne
    have h0 : volume (U ∩ Ioo 0 (2 * π)) ≠ 0 :=
      ((hU.inter isOpen_Ioo).measure_pos volume ⟨x, hxU, hx⟩).ne'
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (followed_gap p hp L hL hpg)
    refine h0 (measure_mono_null ?_ (ae_iff.1 h1))
    intro y hy h
    exact hne ⟨y, hy.1, hy.2, h hy.2⟩
  obtain ⟨S, hSG, hSc, hGS⟩ : ∃ S : Set ℝ, S ⊆ G ∧ S.Countable ∧ G ⊆ closure S :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have hSd : Ioo 0 (2 * π) ⊆ closure S := hdense.trans (closure_minimal hGS isClosed_closure)
  have hafter : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ x ∈ S, ∀ t₀ t : ℝ≥0,
      y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t → radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t :=
    (ae_ball_iff hSc).2 fun x hx =>
      followed_after p hp L hL x (hSG hx).1 (hSG hx).2 w v ho Ω hΩ hΩD Z hZ hpg
  have hmove : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), y.1.valid ∧ y.1.life ≠ 0 ∧
      ∀ t : ℝ≥0, 0 < t → ∀ D' : Set ℝ, Ioo 0 (2 * π) ⊆ closure D' →
        ∃ s < t, y.1.V 0 s + 2 * π - y.1.W s ∈ D' := by
    have h := IGBlueprint.Lib.N79_1GapMoves.ae_gap_moves (μ := 0 / Real.sqrt p.q) hq hρ ho
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [hafter, hmove] with y hy hm t ht htΩ N hN e he
  have hnorm : ‖radialTip y.1.W t‖ < 1 := by
    have h := (hΩD htΩ).1
    rwa [IGBlueprint.D, mem_ball_zero_iff] at h
  obtain ⟨s, hs, hoff⟩ := IGBlueprint.Lib.N79_1GapMoves.exists_notMem_trace hm.1 hm.2.1 hnorm
  obtain ⟨t₀, ht₀, hS⟩ := hm.2.2 (min s t) (lt_min hs ht) S hSd
  exact hy _ hS t₀ t rfl (ht₀.trans_le (min_le_right _ _)) htΩ
    (hoff t₀ (ht₀.le.trans (min_le_left _ _))) N hN e he

/-- **`disk_followed` of node 79.1**: every ordered disk coupling follows its rays. -/
theorem disk_followed (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 :=
  disk_followed_of_graph p hp L hL w v ho Ω hΩ hΩD Z hZ
    (IGBlueprint.n28_3 p.q 0 0 hp.1 (neg_neg_of_pos (IGBlueprint.Lib.N28_4Fin.chi_pos' hp.1))).2.2.1

end IGBlueprint.QLines
end
end File_Join
