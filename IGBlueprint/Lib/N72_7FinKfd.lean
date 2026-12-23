import IGBlueprint.Lib.N72_7FinKfdBnd
import IGBlueprint.Lib.N72_7FinFld
import IGBlueprint.Lib.N72_7FinFloChr
import IGBlueprint.Lib.N72_7FinFloDefs
import IGBlueprint.Lib.N72_7FinKfbRet
import IGBlueprint.Lib.N72_7FinKfbReg

/-!
# Node 72.7, `CutStep` and `CutC`: no point on the left of the root cuts the past in two

`Dct`: at a dense set of times before `e` is cut off, a connected part of the past joins the root and the tip and contains no point of the circle between `e` and the root
(the left side of a band, `left_off`). `cut_of`: this gives `Flo.Cut`. `cut_ae`: the law, for `crit K ≤ c < avoid K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole dual_flowing)
open IGBlueprint.Lib.N72_3Fin (Fit rad T Sound to_path marginal ae_all used72)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_5Fin (Pic pic_ae upW)
open IGBlueprint.Lib.N72_7Fin.Fld (F Ph F_cont F_inj F_open Ph_cv Ph_real Ph_cont lift_trace free_anti free_le prz_fit)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.N72_8Fin.Srt (prz)

/-- **A connected part of the past which misses the line to the left of the root**, at a dense set of times. It is a property of the driver only. -/
def Dct (W : Angle) : Prop := ∀ (e : ℝ) (s t : ℝ≥0), e ∈ Ioo (-1 : ℝ) 0 → s < t → Free ⟨W, 0, 0⟩ t e → ∃ v ∈ Ioo s t, ∃ B ⊆ Radial.trace ⟨W, 0, 0⟩ v,
  IsPreconnected B ∧ cis (W 0) ∈ B ∧ radialTip W v ∈ B ∧ ∀ y ∈ Ioo e 0, cis (W 0 + 2 * π * y) ∉ B

theorem Ph_eq {r : Radial} {w : ℂ} {y : ℝ} (h : Ph r w = cis (r.W 0 + 2 * π * y)) : ∃ n : ℤ, w = ((y + n : ℝ) : ℂ) := by
  rw [← Ph_real] at h
  have h1 := mul_left_cancel₀ (show cis (r.W 0) ≠ 0 from Complex.exp_ne_zero _) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  push_cast; linear_combination hn

/-- **The left side of a band**, on the disc. -/
theorem band_part {p : ConeProfile} (hp : Mono p) {x : DiskPair} {v : ℝ≥0} {e₀ : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ} {g : HField} {d : Candidate} {σ : ℝ}
    (h : Pic p (Mt (dual p.K)) x v e₀ l M c n a b g d σ) (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 0)
    (hf : Free x.1 v e) : ∃ B ⊆ x.1.trace v, IsPreconnected B ∧ cis (x.1.W 0) ∈ B ∧ x.1.tip v ∈ B ∧ ∀ y ∈ Ioo e 0, cis (x.1.W 0 + 2 * π * y) ∉ B := by
  obtain ⟨tX, sX, fX⟩ := lift_trace hw hA h0 h.liftAt
  obtain ⟨z1, -, -, -, -, -, z2, -⟩ := h.enc.1
  obtain ⟨-, z3, z4⟩ := z1 .left
  have hsub := (z2 .left).1
  set Y := upW p e₀ l M c n g d .left with hY
  have key : ∀ w : ℂ, F w ∈ Y.trace → ∃ s ≤ v, w = cv x.1 s := fun w hw' => by
    have h1 := hsub hw'
    rw [tX] at h1
    obtain ⟨s, hs, e1⟩ := h1
    exact ⟨s, hs, (F_inj e1).symm⟩
  have hr : Y.trace ⊆ range F := fun q hq => by
    have h1 := hsub hq
    rw [tX] at h1
    obtain ⟨s, -, e1⟩ := h1
    exact ⟨_, e1⟩
  have hc : IsPreconnected (F ⁻¹' Y.trace) := N74_1Full.isConnected_trace.isPreconnected.preimage_of_isOpenMap F_inj (fun O hO => F_open hO) hr
  refine ⟨Ph x.1 '' (F ⁻¹' Y.trace), ?_, hc.image _ (Ph_cont _).continuousOn, ⟨0, ?_, ?_⟩, ⟨cv x.1 v, ?_, Ph_cv hA v⟩, ?_⟩
  · rintro _ ⟨w, hw', rfl⟩
    obtain ⟨s, hs, rfl⟩ := key w hw'
    exact ⟨s, ⟨bot_le, hs⟩, (Ph_cv hA s).symm⟩
  · show F 0 ∈ Y.trace
    rw [← sX, ← z4]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · have := Ph_real x.1 0
    rwa [mul_zero, add_zero, Complex.ofReal_zero] at this
  · show F _ ∈ Y.trace
    rw [← fX, ← z3]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro y hy ⟨w, hw', e1⟩
    obtain ⟨m, rfl⟩ := Ph_eq e1
    obtain ⟨s, hs, e2⟩ := key _ hw'
    obtain ⟨h1, h2⟩ := Flo.window hA he hf hs e2.symm
    have h3 : (m : ℝ) < 1 := by linarith [hy.1]
    have h4 : (-1 : ℝ) < m := by linarith [hy.2, he.1]
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, add_zero] at hw'
    exact left_off hp h hy.2 hw'

/-- **It holds almost surely.** -/
theorem dct_rad (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : Fit p) (hm : Mono p) : ∀ᵐ r ∂rad p, Dct r.W := by
  refine to_path hp (A := fun r => Dct r.W) ?_
  have h2 : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ t φ, Free x.1 t φ → t ≤ T p x.1 := by
    have h3 := free_le hp
    rw [← marginal hp] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [pic_ae h42 hp (mt_full (dual_flowing hp.1.1)), h2] with x ⟨hd, hx⟩ hF e s t he hst hf
  obtain ⟨v, hv, e₀, l, M, c, n, a, b, g, d, σ, h⟩ := hx s t hst (hF t e hf)
  exact ⟨v, hv, band_part hm h ⟨hd.life, hd.valid, hd.zero, hd.cont⟩ hd.gen hd.seed he (free_anti hv.2.le hf)⟩

/-- **The past without the point is connected** (deterministic). -/
theorem cut_of {r : Radial} (hA : AllGen r.W) (h : Dct r.W) : Flo.Cut r := by
  intro t e y he hey hy hf
  set β := cis (r.W 0 + 2 * π * y) with hβ
  have hc : Continuous r.tip := hA.tip0
  have h0 : r.tip 0 = cis (r.W 0) := N38_3Fin.tip_zero hA
  have hx0 : cis (r.W 0) ≠ β := fun h1 => by
    have h2 : Ph r 0 = cis (r.W 0 + 2 * π * y) := by
      have h3 := Ph_real r 0
      rw [mul_zero, add_zero, Complex.ofReal_zero] at h3
      exact h3.trans h1
    obtain ⟨n, hn⟩ := Ph_eq h2
    have h4 : (0 : ℝ) = y + n := by exact_mod_cast hn
    have h5 : (0 : ℝ) < n := by linarith
    have h6 : (n : ℝ) < 1 := by linarith
    have h7 : 0 < n := by exact_mod_cast h5
    have h8 : n < 1 := by exact_mod_cast h6
    omega
  set S := r.trace t \ {β} with hS
  have hxS : cis (r.W 0) ∈ S := ⟨⟨0, ⟨le_rfl, bot_le⟩, h0⟩, hx0⟩
  set C := connectedComponentIn S (cis (r.W 0)) with hC
  have hmem : ∀ u < t, r.tip u ≠ β → r.tip u ∈ C := fun u hu hne => by
    have h1 : ∀ᶠ w in 𝓝 u, r.tip w ≠ β := hc.continuousAt.eventually_ne hne
    obtain ⟨w, hlt, hw'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds h1 : {w | r.tip w ≠ β} ∈ 𝓝[≥] u)
    change u < w at hlt
    obtain ⟨v, hv, B, hBs, hBc, hB0, hBv, hBm⟩ := h e u (min w t) ⟨he, by linarith⟩ (lt_min hlt hu) (free_anti (min_le_right _ _) hf)
    have hvt : v ≤ t := hv.2.le.trans (min_le_right _ _)
    have h5 : IsPreconnected (B ∪ r.tip '' Icc u v) := hBc.union (r.tip v) hBv ⟨v, ⟨hv.1.le, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ hc.continuousOn)
    refine h5.subset_connectedComponentIn (Or.inl hB0) ?_ (Or.inr ⟨u, ⟨le_rfl, hv.1.le⟩, rfl⟩)
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := hBs hz
      exact ⟨⟨q, ⟨hq.1, hq.2.trans hvt⟩, rfl⟩, fun h6 => hBm y ⟨hey, hy⟩ (by rw [mem_singleton_iff] at h6; rw [show cis (r.W 0 + 2 * π * y) = r.tip q from h6.symm]; exact hz)⟩
    · exact ⟨⟨q, ⟨bot_le, hq.2.trans hvt⟩, rfl⟩, hw' ⟨hq.1, hq.2.trans (hv.2.le.trans (min_le_left _ _))⟩⟩
  refine isPreconnected_connectedComponentIn.subset_closure (connectedComponentIn_subset S (cis (r.W 0))) ?_
  rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
  rcases hu.2.lt_or_eq with h1 | rfl
  · exact subset_closure (hmem u h1 hne)
  rcases (bot_le : (0 : ℝ≥0) ≤ u).eq_or_lt with h2 | h2
  · rw [← h2, show r.tip ⊥ = cis (r.W 0) from h0]; exact subset_closure (mem_connectedComponentIn hxS)
  · have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h2⟩
    refine mem_closure_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto r.tip (𝓝[<] u) (𝓝 (r.tip u))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.continuousAt.eventually_ne hne)] with q h3 h4 using hmem q h3 h4

/-- **No point on the left of the root cuts the past in two**, as long as a point further to the left is free. -/
theorem cut_ae (h42 : N72_2Fin.Open42_2L) {K c μ : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) :
    ∀ᵐ r ∂radial K μ (.one 0 0 c), Flo.Cut r := by
  have hc : -2 < c := by unfold crit at h1; linarith
  filter_upwards [Kfb.one_of_rad (μ := μ) hK hc (Q := Dct) (dct_rad h42 (prz_fit hK h1 h2) (prz_mono hK)), Kfb.pre_ae (μ := μ) (by linarith) hc] with r a1 a2
  exact cut_of a2.2.1 a1

/-- **`CutStep`.** -/
theorem cutStep : Flo.CutStep := fun h42 _ _ _ hK h1 h2 => cut_ae h42 hK h1.le h2

/-- **`CutC`.** -/
theorem cutC : Kfb.CutC := fun h42 K _ hK => cut_ae h42 hK le_rfl (N2_7.crit_lt_avoid K)

end IGBlueprint.Lib.N72_7Fin.Kfd
