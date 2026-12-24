import IGBlueprint.Lib.N79_1HitFirstTransferRoot
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_2Mark

/-! # P124. Node 79.1, `FirstTransfer`: the bad tails are cut out of the level lines

One field `h`, no probability. Prove `tailCovers`. The words (from `FirstTransferRoot` and the modules it imports):

* `TailCovers p`: for `I` good, any `Rd : Rdr`, `G : ℕ → Fld I.window → Curve` and `h`, IF
  (1) any two `A B` with `I.lineBefore p h true` satisfy `A.Prefix B ∨ B.Prefix A`, and
  (2) for each `n` with `1/((n:ℝ)+1) < I.modulus`: `I.lineBefore p h true (G n h)` and `∃ w, (G n h).finish = pt w ∧
      w.re = I.modulus - 1/((n:ℝ)+1)`,
  THEN for all `J Ψ` with `Closing I J Ψ`, `Easy I J Ψ`, and all `B C` with `I.lineBefore p h true B`, `IsStoppedTail I J Ψ B C`,
  `¬ StartsR p Rd J (restrictField J.window h) C`: `BadTail p I Rd G J h`.
* `BadTail p I Rd G J h`: `∃ Ψ C n a b`, `Closing I J Ψ`, `Easy I J Ψ`, `1/((n:ℝ)+1) < I.modulus`, `0 ≤ a`, `a < b`, `b ≤ 1`,
  `(G n h).part a b = C.map (fun q => pt (Ψ (value q)))`, `C.Simple`, `C.start = J.start true`, `C.finish ∈ J.strip`,
  `C.trace ⊆ J.strip ∪ J.base`, `¬ StartsR p Rd J (restrictField J.window h) C`.
* `IsStoppedTail I J Ψ B C`: `∃ T₀ ∈ Ico 0 1, B.part T₀ 1 = C.map (fun q => pt (Ψ (value q)))` and the four clauses on `C` above.
* `A.Prefix B`: `∃ t ∈ unitInterval, B.part 0 t = A`. `c.Simple`: `InjOn c.run unitInterval`.
  `c.part a b = Curve.ofFun (fun s => c.run (a + (b - a) * s))`.
* `I.lineBefore p h true B` contains `B.Simple` and `B.trace ⊆ I.strip ∪ I.base`, where `I.strip`, `I.base` are the images
  under `pt` of `{re ∈ Ioo 0 I.modulus}` and `{re = 0}`.

Route: `B.trace` is compact and inside `I.strip ∪ I.base`, so the real parts on `B` have a maximum `< I.modulus`. Take `n` with
`I.modulus - 1/((n:ℝ)+1)` above it. The finish of `G n h` is not on `B`, so `G n h` is not a prefix of `B`; by (1) `B` is a prefix
of `G n h`: `B = (G n h).part 0 t`. `t > 0` since `B` is simple (not constant). Then `B.part T₀ 1 = (G n h).part (T₀ * t) t`, so
`a = T₀ * t < b = t`, with the same `C`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem tailCovers (p : IGBlueprint.PairParameters) (hp : p.good) : TailCovers p := by
  -- Reading a prefix at a time is reading the curve at the scaled time.
  have hrun : ∀ (c : IGBlueprint.Curve) (σ s : ℝ), σ ∈ unitInterval → s ∈ unitInterval →
      (c.part 0 σ).run s = c.run (σ * s) := fun c σ s hσ hs => IGBlueprint.Lib.N1_1.part_run c hσ hs
  -- The tail from `a` of the prefix up to `σ` is the piece of the curve from `σ a` to `σ`.
  have hpart : ∀ (c : IGBlueprint.Curve) (σ a : ℝ), σ ∈ unitInterval → a ∈ unitInterval →
      (c.part 0 σ).part a 1 = c.part (σ * a) σ := by
    intro c σ a hσ ha
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun s hs => ?_
    show (c.part 0 σ).run (a + (1 - a) * s) = c.run (σ * a + (σ - σ * a) * s)
    have h1 : a + (1 - a) * s ∈ unitInterval := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hs.1, ha.1]
      · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hs.2)]
    rw [hrun c σ _ hσ h1]
    congr 1; ring
  -- A curve whose trace lies in the closed strip without its right edge has its real parts bounded
  -- by a number strictly below the width, by compactness of the trace.
  have hmax : ∀ (c : IGBlueprint.Curve) (m : ℝ), 0 < m →
      c.trace ⊆ IGBlueprint.pt '' {z : ℂ | z.re ∈ Set.Ioo 0 m} ∪ IGBlueprint.pt '' {z : ℂ | z.re = 0} →
      ∃ M : ℝ, 0 ≤ M ∧ M < m ∧
        ∀ s ∈ unitInterval, ∀ z : ℂ, c.run s = IGBlueprint.pt z → z.re ≤ M := by
    intro c m hm hc
    obtain ⟨f, hf⟩ : ∃ f : IGBlueprint.Sph → ℝ, f = fun x => (IGBlueprint.value x).re := ⟨_, rfl⟩
    have hK : IsCompact c.trace :=
      (show IsCompact unitInterval from isCompact_Icc).image_of_continuousOn
        (IGBlueprint.Lib.N1_2.continuousOn_run c)
    have hpt : ∀ x ∈ c.trace, ∃ z : ℂ, x = IGBlueprint.pt z ∧ 0 ≤ z.re ∧ z.re < m := by
      intro x hx
      rcases hc hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have hz' : 0 < z.re ∧ z.re < m := hz
        exact ⟨z, rfl, hz'.1.le, hz'.2⟩
      · have hz' : z.re = 0 := hz
        exact ⟨z, rfl, hz'.ge, by rw [hz']; exact hm⟩
    have hcont : ContinuousOn f c.trace := by
      intro x hx
      obtain ⟨z, rfl, -, -⟩ := hpt x hx
      refine ContinuousAt.continuousWithinAt ?_
      rw [show IGBlueprint.pt z = ((z : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
      refine Complex.continuous_re.continuousAt.congr (Filter.Eventually.of_forall fun v => ?_)
      rw [hf]; rfl
    have hne : c.trace.Nonempty := ⟨c.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨x, hx, hxmax⟩ := hK.exists_isMaxOn hne hcont
    obtain ⟨z, rfl, hz0, hzm⟩ := hpt x hx
    refine ⟨z.re, hz0, hzm, fun s hs w hw => ?_⟩
    have h1 : f (c.run s) ≤ f (IGBlueprint.pt z) := isMaxOn_iff.1 hxmax (c.run s) ⟨s, hs, rfl⟩
    rw [hw, hf] at h1
    exact h1
  unfold TailCovers
  intro I hI Rd G h hord hG J Ψ hCl hEa B C hB hS hR
  obtain ⟨⟨T₀, hT₀, hBC⟩, hC1, hC2, hC3, hC4⟩ := hS
  have hBs : B.Simple := hB.1
  -- The stopped line ends in the open strip, so the strip has positive width.
  have hm : 0 < I.modulus := by
    obtain ⟨z, hz, -⟩ := hB.2.2.1
    have hz' : 0 < z.re ∧ z.re < I.modulus := hz
    exact hz'.1.trans hz'.2
  obtain ⟨M, hM0, hMm, hMB⟩ := hmax B I.modulus hm hB.2.2.2.1
  -- Choose the level of `G n h` above every real part on `B`.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hMm)
  have hn' : 1 / ((n : ℝ) + 1) < I.modulus := by linarith
  obtain ⟨hGl, w, hw, hwre⟩ := hG n hn'
  rcases hord _ _ hGl hB with ⟨u, hu, hGB⟩ | ⟨t, ht, hBG⟩
  · -- `G n h` is not a prefix of `B`: its finish lies beyond every point of `B`.
    exfalso
    have h1 : B.run u = IGBlueprint.pt w := by
      rw [← hw, ← hGB]
      show B.run u = (B.part 0 u).run 1
      rw [hrun B u 1 hu ⟨zero_le_one, le_rfl⟩, mul_one]
    have := hMB u hu w h1
    linarith
  · -- So `B` is the prefix of `G n h` up to a time `t`, and `t` is positive since `B` is simple.
    have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      have e1 := hrun (G n h) 0 0 ht h0
      have e2 := hrun (G n h) 0 1 ht h1
      rw [zero_mul] at e1 e2
      have e : B.run 0 = B.run 1 := by rw [← hBG, e1, e2]
      exact zero_ne_one (hBs h0 h1 e)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hT : T₀ ∈ unitInterval := ⟨hT₀.1, hT₀.2.le⟩
    have heq : (G n h).part (t * T₀) t = B.part T₀ 1 := by
      rw [← hpart (G n h) t T₀ ht hT, hBG]
    have hGC := heq.trans hBC
    have ha : 0 ≤ t * T₀ := mul_nonneg ht.1 hT₀.1
    have hab : t * T₀ < t := mul_lt_of_lt_one_right htpos hT₀.2
    have hb : t ≤ 1 := ht.2
    unfold BadTail
    exact ⟨Ψ, C, n, t * T₀, t, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption⟩

end IGBlueprint.Root79Line2

