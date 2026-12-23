import IGBlueprint.Lib.N72_8FinGorLkA
import IGBlueprint.Lib.N72_8FinGorLkB
import IGBlueprint.Lib.N72_6FinCarWlk

/-!
# Node 72.8, `LookStep`: no turn at a real point

`no_turn`: a piece of a simple curve `A` from `0` to `∞` goes by the chart `f` to a piece of `X`, calibrated. At each real point of `X` the chart has the turn `0`, and `A` and
`X` are there on the same side of `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated)
open IGBlueprint.Lib.N72_6Fin.Car (Inv Trk Wd pl chart_facts trk_of zero_of run_ne)

variable {A X : Curve} {f : SphereMap} {a : ℂ → ℝ} {U O : Region} {q w l r t z : ℝ}

theorem arc0_of (hs : X.Simple) (hh : halfChord X) : Arc0 X :=
  ⟨hs, hh.1, hh.2.2, fun _ ht e => ht.2.ne (hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hh.2.1.symm))⟩

/-- The value of the turn of the inverse at a real point. -/
theorem inv_turn {y ρ : ℝ} {φ : ℂ → ℂ} {n : ℤ} (E : Ext f a y ρ φ n) {V : Set ℂ} {ψ : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {b : ℂ → ℝ} (N : Inv f a V ψ T b) {z : ℝ}
    (hz : (z : ℂ) ∈ V) (h : ψ z = y) : b z = -(n * (2 * π)) := by
  have : (𝓝[H] (z : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp)
  have h1 : Tendsto b (𝓝[H] (z : ℂ)) (𝓝 (b z)) := (N.bc.continuousAt (N.op.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have hψ : Tendsto ψ (𝓝[H] (z : ℂ)) (𝓝[H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← h]; exact (N.diff.continuousOn.continuousAt (N.op.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (N.op.mem_nhds hz)] with x hx hx' using (N.up x hx' hx).1
  have h2 := ((E.lim y (mem_ball_self E.pos)).comp hψ).neg
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (N.op.mem_nhds hz)] with x hx hx' using (N.up x hx' hx).2.2

/-- **No turn at a real point.** -/
theorem no_turn (hf : ChordChart f U (f (pt 0)) (f pole)) (hU : U ⊆ half) (ha : Lift H (localCoord f) a) (hO : IsOpen O)
    (hre : ∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) (hA : A.Simple) (hAh : halfChord A) (hX : X.Simple) (hXh : halfChord X)
    (hq : 0 ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hl : 0 < l) (hlr : l < r) (hr : r < 1) (hsub : (A.part q w).trace ⊆ O) (e : (A.part q w).map f = X.part l r)
    (hcal : Calibrated f a X A (Ioo l r) (Ioo q w)) {k : ℝ} (hk : 0 < chi k) (ht : t ∈ Ioo l r) (hz : X.run t = realPt z) :
    ∃ (y o ρ : ℝ) (φ : ℂ → ℂ) (κ : ℝ → ℝ), Ext f a y ρ φ 0 ∧ o ∈ Ioo q w ∧ A.run o = realPt y ∧ ContinuousOn κ (Icc q w) ∧ StrictMonoOn κ (Icc q w) ∧
      MapsTo κ (Icc q w) (Ioo 0 1) ∧ κ o = t ∧ (∀ v ∈ Icc q w, X.run (κ v) = f (A.run v)) ∧ (∀ v ∈ Ioo q w, A.run v ≠ pole ∧ A.run v ∈ O) ∧ φ y = z ∧
      ∀ σ : Side, 0 < σ.sign * z → 0 < σ.sign * y := by
  obtain ⟨α, β, hα, hβ, t₀, ht₀, v₀, hv₀, e₀, hc₀⟩ := hcal
  have h01 : ∀ {s : ℝ}, s ∈ Ioo l r → s ∈ Ioo (0 : ℝ) 1 := fun hs => ⟨hl.trans hs.1, hs.2.trans hr⟩
  obtain ⟨κ, K, k1, k2, k3, k4⟩ := trk_of hf hU ha hO hre hA hAh.1 hAh.2.2 (arc0_of hX hXh) hq hqw hw hl hlr hr hsub e hβ hα
  have hW := zero_of (k := k) (o₀ := 0) hk K k3 (h01 ht₀) hv₀ e₀ hc₀
  obtain ⟨h3, hd, hm, hi⟩ := chart_facts hf hU
  -- the time
  obtain ⟨o, ho, hot⟩ := intermediate_value_Icc hqw K.cont (show t ∈ Icc (κ q) (κ w) by rw [k1, k2]; exact Ioo_subset_Icc_self ht)
  have ho' : o ∈ Ioo q w := ⟨lt_of_le_of_ne ho.1 fun h => by rw [← h, k1] at hot; exact ht.1.ne hot, lt_of_le_of_ne ho.2 fun h => by rw [h, k2] at hot; exact ht.2.ne' hot⟩
  have ho1 : o ∈ Ioo (0 : ℝ) 1 := ⟨hq.trans_lt ho'.1, ho'.2.trans_le hw⟩
  have hfo : f (A.run o) = realPt z := by rw [← k3 o ho, hot, hz]
  -- the point
  obtain ⟨y, hy⟩ : ∃ y : ℝ, A.run o = realPt y := by
    rcases N7_3Fin.closed_cases (hAh.2.2 ⟨o, ⟨ho1.1.le, ho1.2.le⟩, rfl⟩) with h | h | ⟨y, h⟩
    · obtain ⟨ζ, hζ, h'⟩ := h
      have h4 := h3 ζ hζ
      rw [h', hfo] at h4
      have h5 : (0 : ℝ) < (localCoord f ζ).im := hm hζ
      rw [← show ((z : ℝ) : ℂ) = localCoord f ζ from OnePoint.coe_injective h4, Complex.ofReal_im] at h5
      exact absurd h5 (lt_irrefl _)
    · exact absurd h (k4 o ho').1
    · exact ⟨y, h⟩
  have hyO : realPt y ∈ O := hy ▸ (k4 o ho').2
  -- the extension
  have hcf : ∀ ζ : ℂ, 0 ≤ ζ.im → ContinuousWithinAt (fun ζ => f (pt ζ)) {ζ : ℂ | 0 ≤ ζ.im} ζ := fun ζ hζ =>
    (hf.1.2 (pt ζ) (N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hζ))).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hw)
  have hfy : f (pt (y : ℂ)) ≠ pole := by
    rw [show pt (y : ℂ) = A.run o from hy.symm, hfo]; exact OnePoint.coe_ne_infty _
  have g1 : ∀ᶠ ζ in 𝓝 (y : ℂ), 0 ≤ ζ.im → f (pt ζ) ≠ pole := eventually_nhdsWithin_iff.1 ((hcf y (by simp)).eventually (isOpen_ne.mem_nhds hfy))
  have g2 : ∀ᶠ ζ in 𝓝 (y : ℂ), pt ζ ∈ O := OnePoint.continuous_coe.continuousAt.eventually (hO.mem_nhds hyO)
  obtain ⟨r₀, hr₀, g3⟩ := Metric.eventually_nhds_iff_ball.1 (g1.and g2)
  obtain ⟨ρ, φ, n, -, E⟩ := exists_ext hd hi hm ha hr₀ (fun ζ hζ h => (N59_2Fin.continuousAt_value' ((g3 ζ hζ).1 h)).comp_continuousWithinAt (f := fun ζ => f (pt ζ)) (hcf ζ h))
    fun x hx => by
      obtain ⟨h5, h6⟩ := g3 _ hx
      obtain ⟨y', hy'⟩ := (N66_1Fin.front_real (h5 (by simp))).1 (hre x h6)
      show (value (f (pt (x : ℂ)))).im = 0
      rw [← hy']; exact Complex.ofReal_im y'
  have hφy : φ y = z := by
    rw [E.eq y (mem_ball_self E.pos) (by simp)]
    show value (f (pt (y : ℂ))) = z
    rw [show pt (y : ℂ) = A.run o from hy.symm, hfo]; rfl
  -- the secants
  obtain ⟨V, ψ, T, b, N, n1, n2, n3⟩ := (hW o ho').lim hk K.arc K.mem
  have p1 : pl X (κ o) = z := by show value (X.run (κ o)) = z; rw [hot, hz]; rfl
  have p2 : pl A o = y := by show value (A.run o) = y; rw [hy]; rfl
  rw [p1] at n1 n2 n3; rw [p2] at n2
  have hb := inv_turn E N n1 n2
  obtain ⟨δ, hδ, n4⟩ := n3 (1 / 2) (by norm_num)
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have ht1 := h01 ht
  have hn : n = 0 := by
    refine N72_6Fin.Car.int_zero ?_
    set o' := o + min δ (1 - o) / 2 with ho'd
    have m0 : 0 < min δ (1 - o) := lt_min hδ (by linarith [ho1.2])
    have m1 := min_le_left δ (1 - o)
    have m2 := min_le_right δ (1 - o)
    set o₂ := o + min (min δ (1 - o)) (w - o) / 2 with ho2
    have m3 : 0 < min (min δ (1 - o)) (w - o) := lt_min m0 (by linarith [ho'.2])
    have m4 := min_le_left (min δ (1 - o)) (w - o)
    have m5 := min_le_right (min δ (1 - o)) (w - o)
    obtain ⟨c1, c2⟩ := n4 o ⟨by linarith, by linarith⟩ o₂ ⟨by linarith, by linarith⟩
    have c3 := N72_7Fin.real_sec hA hAh hβ ho1 (by rw [hy]; exact Complex.ofReal_im y) o₂ ⟨by linarith, by linarith⟩
    have c4 := N72_7Fin.real_sec hX hXh hα ht1 (by rw [hz]; exact Complex.ofReal_im z) (κ o₂) ⟨by rw [← hot]; exact c1, (K.mem ⟨by linarith [ho'.1], by linarith⟩).2⟩
    rw [hb, hot, Int.cast_zero, zero_mul, add_zero] at c2
    have c5 := abs_lt.1 c2
    rw [abs_lt]; constructor <;> linarith [c3.1, c3.2, c4.1, c4.2, c5.1, c5.2]
  subst hn
  have hz0 : y ≠ 0 := fun h => by
    have h1 : A.run o = A.run 0 := by rw [hy, h]; exact (congrArg pt Complex.ofReal_zero).trans hAh.1.symm
    exact ho1.1.ne' (hA ⟨ho1.1.le, ho1.2.le⟩ ⟨le_rfl, zero_le_one⟩ h1)
  have hside : (0 < z → 0 < y) ∧ (z < 0 → y < 0) := by
    set o₂ := o - min δ (o - q) / 2 with ho2
    have m3 : 0 < min δ (o - q) := lt_min hδ (by linarith [ho'.1])
    have m4 := min_le_left δ (o - q)
    have m5 := min_le_right δ (o - q)
    obtain ⟨c1, c2⟩ := n4 o₂ ⟨by linarith, by linarith⟩ o ⟨by linarith, by linarith⟩
    simp only [hb, hot, Int.cast_zero, zero_mul, neg_zero, add_zero] at c2
    have c5 := abs_lt.1 c2
    obtain ⟨d1, d2⟩ := sec_before hA hAh hβ ho1 hy
    obtain ⟨d3, d4⟩ := sec_before hX hXh hα ht1 hz
    have i1 : o₂ ∈ Ico 0 o := ⟨by linarith, by linarith⟩
    have i2 : κ o₂ ∈ Ico 0 t := ⟨(K.mem ⟨by linarith, by linarith [ho'.2]⟩).1.le, by rw [← hot]; exact c1⟩
    constructor <;> intro h
    · by_contra h1
      have h2 := d2 (lt_of_le_of_ne (not_lt.1 h1) hz0) o₂ i1
      have h3 := d3 h _ i2
      linarith [h2.1, h3.2, c5.1]
    · by_contra h1
      have h2 := d1 (lt_of_le_of_ne (not_lt.1 h1) hz0.symm) o₂ i1
      have h3 := d4 h _ i2
      linarith [h2.2, h3.1, c5.2]
  refine ⟨y, o, ρ, φ, κ, E, ho', hy, K.cont, K.mono, K.mem, hot, k3, k4, hφy, fun σ hσ => ?_⟩
  cases σ <;> simp only [Side.sign] at hσ ⊢ <;> first | (have := hside.1 (by linarith); linarith) | (have := hside.2 (by linarith); linarith)

end IGBlueprint.Lib.N72_8Fin
