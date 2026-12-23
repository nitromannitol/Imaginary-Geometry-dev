import IGBlueprint.Lib.N72_7FinKmhBnd
import IGBlueprint.Lib.N72_7FinKfd

/-!
# Node 72.7, `MisHi`: for `8 ≤ K` no point on the right of the root cuts the past in two

`CutR`: the text of `Flo.Cut` on the side of the mark. `cutR_ae`: it holds for `8 ≤ K` at the critical weight. (For `K < 8` it is false: the path crosses its boundary points there.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kmh

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole dual_flowing)
open IGBlueprint.Lib.N72_3Fin (Fit rad T to_path marginal)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_5Fin (Pic pic_ae upW)
open IGBlueprint.Lib.N72_7Fin.Fld (F Ph F_inj F_open Ph_cv Ph_real Ph_cont lift_trace free_anti free_le prz_fit)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.N72_7Fin.Kfd (Mono Mt mt_full Ph_eq prz_mono)
open IGBlueprint.Lib.N72_8Fin.Srt (prz prz_c)

/-- **No point on the right of the root cuts the past in two**, as long as a point `e` further to the right is free. -/
def CutR (r : Radial) : Prop := ∀ (t : ℝ≥0) (y e : ℝ), 0 < y → y < e → e < 1 → Free r t e → IsPreconnected (r.trace t \ {cis (r.W 0 + 2 * π * y)})

/-- A connected part of the past which misses the line to the right of the root, at a dense set of times. (`Kfd.Dct` on the other side.) -/
def DctR (W : Angle) : Prop := ∀ (e : ℝ) (s t : ℝ≥0), e ∈ Ioo (0 : ℝ) 1 → s < t → Free ⟨W, 0, 0⟩ t e → ∃ v ∈ Ioo s t, ∃ B ⊆ Radial.trace ⟨W, 0, 0⟩ v,
  IsPreconnected B ∧ cis (W 0) ∈ B ∧ radialTip W v ∈ B ∧ ∀ y ∈ Ioo 0 e, cis (W 0 + 2 * π * y) ∉ B

theorem free_down {r : Radial} {s : ℝ≥0} {e : ℝ} (h : Free r s e) : Free r s (e - 1) := by
  have h1 : cis (r.W 0 + 2 * π * (e - 1)) = cis (r.W 0 + 2 * π * e) := by
    rw [← Flo.cis_turn (r.W 0 + 2 * π * (e - 1)) 1]; congr 1; push_cast; ring
  unfold Free at h ⊢; rwa [h1]

/-- **The right side of a band**, on the disc. (ADAPTED COPY of `Kfd.band_part`.) -/
theorem band_part {p : ConeProfile} (h8 : 8 ≤ p.K) (hp : Mono p) (hcr : p.c = crit p.K) {x : DiskPair} {v : ℝ≥0} {e₀ : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
    {g : HField} {d : Candidate} {σ : ℝ} (h : Pic p (Mt (dual p.K)) x v e₀ l M c n a b g d σ) (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) {e : ℝ}
    (he : e ∈ Ioo (0 : ℝ) 1) (hf : Free x.1 v e) : ∃ B ⊆ x.1.trace v, IsPreconnected B ∧ cis (x.1.W 0) ∈ B ∧ x.1.tip v ∈ B ∧
      ∀ y ∈ Ioo 0 e, cis (x.1.W 0 + 2 * π * y) ∉ B := by
  obtain ⟨tX, sX, fX⟩ := lift_trace hw hA h0 h.liftAt
  obtain ⟨z1, -, -, -, -, -, z2, -⟩ := h.enc.1
  obtain ⟨-, z3, z4⟩ := z1 .right
  have hsub := (z2 .right).1
  set Y := upW p e₀ l M c n g d .right with hY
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
    obtain ⟨h1, h2⟩ := Flo.window hA (e := e - 1) ⟨by linarith [he.1], by linarith [he.2]⟩ (free_down hf) hs e2.symm
    have h3 : (m : ℝ) < 1 := by linarith [hy.1, he.2]
    have h4 : (-1 : ℝ) < m := by linarith [hy.2]
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, add_zero] at hw'
    exact right_off h8 hp hcr h hy.1 hw'

theorem dctR_rad (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : Fit p) (h8 : 8 ≤ p.K) (hm : Mono p) (hcr : p.c = crit p.K) : ∀ᵐ r ∂rad p, DctR r.W := by
  refine to_path hp (A := fun r => DctR r.W) ?_
  have h2 : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ t φ, Free x.1 t φ → t ≤ T p x.1 := by
    have h3 := free_le hp
    rw [← marginal hp] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [pic_ae h42 hp (mt_full (dual_flowing hp.1.1)), h2] with x ⟨hd, hx⟩ hF e s t he hst hf
  obtain ⟨v, hv, e₀, l, M, c, n, a, b, g, d, σ, h⟩ := hx s t hst (hF t e hf)
  exact ⟨v, hv, band_part h8 hm hcr h ⟨hd.life, hd.valid, hd.zero, hd.cont⟩ hd.gen hd.seed he (free_anti hv.2.le hf)⟩

/-- **The past without the point `β` is connected**, if at a dense set of times a connected part of the past off `β` joins the root and the tip. (The argument of `Kfd.cut_of`.) -/
theorem conn_of {r : Radial} (hA : AllGen r.W) {t : ℝ≥0} {β : ℂ} (hx0 : cis (r.W 0) ≠ β)
    (h : ∀ s u : ℝ≥0, s < u → u ≤ t → ∃ v ∈ Ioo s u, ∃ B ⊆ r.trace v, IsPreconnected B ∧ cis (r.W 0) ∈ B ∧ r.tip v ∈ B ∧ β ∉ B) : IsPreconnected (r.trace t \ {β}) := by
  have hc : Continuous r.tip := hA.tip0
  have h0 : r.tip 0 = cis (r.W 0) := N38_3Fin.tip_zero hA
  set S := r.trace t \ {β} with hS
  have hxS : cis (r.W 0) ∈ S := ⟨⟨0, ⟨le_rfl, bot_le⟩, h0⟩, hx0⟩
  have hmem : ∀ u < t, r.tip u ≠ β → r.tip u ∈ connectedComponentIn S (cis (r.W 0)) := fun u hu hne => by
    have h1 : ∀ᶠ w in 𝓝 u, r.tip w ≠ β := hc.continuousAt.eventually_ne hne
    obtain ⟨w, hlt, hw'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds h1 : {w | r.tip w ≠ β} ∈ 𝓝[≥] u)
    change u < w at hlt
    obtain ⟨v, hv, B, hBs, hBc, hB0, hBv, hBm⟩ := h u (min w t) (lt_min hlt hu) (min_le_right _ _)
    have hvt : v ≤ t := hv.2.le.trans (min_le_right _ _)
    have h5 : IsPreconnected (B ∪ r.tip '' Icc u v) := hBc.union (r.tip v) hBv ⟨v, ⟨hv.1.le, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ hc.continuousOn)
    refine h5.subset_connectedComponentIn (Or.inl hB0) ?_ (Or.inr ⟨u, ⟨le_rfl, hv.1.le⟩, rfl⟩)
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, e1⟩ := hBs hz
      exact ⟨⟨q, ⟨hq.1, hq.2.trans hvt⟩, e1⟩, fun h6 => hBm (by rw [mem_singleton_iff] at h6; rwa [h6] at hz)⟩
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

/-- A point of the lap is not the root. -/
theorem root_ne {r : Radial} {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : cis (r.W 0) ≠ cis (r.W 0 + 2 * π * y) := fun h1 => by
  have h2 : Ph r 0 = cis (r.W 0 + 2 * π * y) := by
    have h3 := Ph_real r 0
    rw [mul_zero, add_zero, Complex.ofReal_zero] at h3
    exact h3.trans h1
  obtain ⟨n, hn⟩ := Ph_eq h2
  have h4 : (0 : ℝ) = y + n := by exact_mod_cast hn
  have h5 : (n : ℝ) < 0 := by linarith [hy.1]
  have h6 : (-1 : ℝ) < n := by linarith [hy.2]
  have h7 : n < 0 := by exact_mod_cast h5
  have h8 : -1 < n := by exact_mod_cast h6
  omega

theorem cutR_of {r : Radial} (hA : AllGen r.W) (h : DctR r.W) : CutR r := fun t y e hy hye he hf => by
  refine conn_of hA (root_ne ⟨hy, hye.trans he⟩) fun s u hsu hut => ?_
  obtain ⟨v, hv, B, h1, h2, h3, h4, h5⟩ := h e s u ⟨hy.trans hye, he⟩ hsu (free_anti hut hf)
  exact ⟨v, hv, B, h1, h2, h3, h4, h5 y ⟨hy, hye⟩⟩

/-- **The law**, for `8 ≤ K`. -/
theorem cutR_ae (h42 : N72_2Fin.Open42_2L) {K μ : ℝ} (h8 : 8 ≤ K) : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), CutR r := by
  have hK : 4 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  filter_upwards [Kfb.one_of_rad (μ := μ) hK hc (Q := DctR) (dctR_rad h42 (prz_fit hK le_rfl (N2_7.crit_lt_avoid K)) h8 (prz_mono hK) (prz_c hK)),
    Kfb.pre_ae (μ := μ) (by linarith) hc] with r a1 a2
  exact cutR_of a2.2.1 a1

end IGBlueprint.Lib.N72_7Fin.Kmh
