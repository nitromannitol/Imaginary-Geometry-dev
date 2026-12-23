import IGBlueprint.Lib.S2_N11_4FrWCut
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N17_2Ends

/-!
# Node 11.4: the box of the departure, for the room after a front and after a rear segment

`im_open`: open parts of the frame are open in the sphere. `front_near`: a front is its crossing near the box.
`tips`: the crossings of a compact family end uniformly inside the tip patch. `cb_unif`: the box coordinate and the disc
coordinate are uniformly comparable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R
open IGBlueprint.Lib.N14_1FinTrcInn (ins ins_sub ins_open box_open)

variable {E : EndBox}

theorem frame_half (hE : E.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : E.F z ∈ half := hE.2.2 ⟨z, hz, rfl⟩

/-- Open parts of the frame are open in the sphere. -/
theorem im_open (hE : E.valid) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ ins) : IsOpen (E.F '' O) := by
  have h1 : IsClosed (E.F '' (EndBox.frame \ O)) :=
    ((N11_3Fin.frame_compact.diff hO).image_of_continuousOn (hE.1.mono diff_subset)).isClosed
  have e : E.F '' O = E.F '' ins ∩ (E.F '' (EndBox.frame \ O))ᶜ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hs hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, h⟩
      exact hw.2 (hE.2.1 hw.1 (ins_sub (hs hz)) h ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      by_contra hn
      exact h ⟨z, ⟨ins_sub hz, fun hzO => hn ⟨z, hzO, rfl⟩⟩, rfl⟩
  rw [e]
  exact (box_open hE).inter h1.isOpen_compl

/-- The box in the disc coordinate. -/
def cb (E : EndBox) (z : ℂ) : ℂ := mob I (E.F z)

theorem cb_cont (hE : E.valid) : ContinuousOn (cb E) EndBox.frame :=
  dsc_cont.comp hE.1 fun _ hz => subset_closure (frame_half hE hz)

theorem cb_inj (hE : E.valid) : InjOn (cb E) EndBox.frame := fun z hz w hw e =>
  hE.2.1 hz hw (dsc_inj (subset_closure (frame_half hE hz)) (subset_closure (frame_half hE hw)) e)

/-- Points of the frame which are close in the disc coordinate are close in the box coordinate. -/
theorem cb_unif (hE : E.valid) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ z ∈ EndBox.frame, ∀ w ∈ EndBox.frame,
    ‖cb E z - cb E w‖ ≤ ℓ → ‖z - w‖ < ρ := by
  by_contra! hcon
  have h0 : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  choose! p hp q hq hpq hlt using fun n : ℕ => hcon _ (h0 n)
  obtain ⟨p', hp', φ, hφ, h1⟩ := N11_3Fin.frame_compact.tendsto_subseq hp
  obtain ⟨q', hq', χ, hχ, h2⟩ := N11_3Fin.frame_compact.tendsto_subseq fun n => hq (φ n)
  have h1' := h1.comp hχ.tendsto_atTop
  have m1 : Tendsto (fun n => cb E (p (φ (χ n)))) atTop (𝓝 (cb E p')) :=
    (cb_cont hE p' hp').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1', Eventually.of_forall fun n => hp _⟩)
  have m2 : Tendsto (fun n => cb E (q (φ (χ n)))) atTop (𝓝 (cb E q')) :=
    (cb_cont hE q' hq').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n => hq _⟩)
  have m3 : Tendsto (fun n => ‖cb E (p (φ (χ n))) - cb E (q (φ (χ n)))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hpq _) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hχ).tendsto_atTop
  have e := tendsto_nhds_unique (m1.sub m2).norm m3
  rw [norm_eq_zero, sub_eq_zero] at e
  have e' := cb_inj hE hp' hq' e
  have h3 := (h1'.sub h2).norm
  rw [e', sub_self, norm_zero] at h3
  exact absurd (ge_of_tendsto h3 (Eventually.of_forall fun n => hlt _)) (not_le.2 hρ)

/-- And conversely. -/
theorem cb_unif' (hE : E.valid) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ z ∈ EndBox.frame, ∀ w ∈ EndBox.frame,
    ‖z - w‖ < ℓ → ‖cb E z - cb E w‖ < ρ := by
  obtain ⟨ℓ, hℓ, h⟩ := Metric.uniformContinuousOn_iff.1
    (N11_3Fin.frame_compact.uniformContinuousOn_of_continuous (cb_cont hE)) ρ hρ
  exact ⟨ℓ, hℓ, fun z hz w hw hzw => by
    have := h z hz w hw (by rwa [dist_eq_norm])
    rwa [dist_eq_norm] at this⟩

section Data

variable {F : BoxData}

/-- A front is its exterior part and its crossing. -/
theorem front_split (hE : F.box.valid) {c : Curve} (hf : F.front c) :
    c.trace = (F.box.toV c).trace ∪ (F.box.crossing c).trace ∧ (F.box.crossing c).finish = c.finish := by
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE c
  have hcC := N11_3Fin.run_cont c
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  constructor
  · conv_lhs => rw [hf.1, k.toW]
    rw [k.toV, k.cross, N11_3Fin.seg_trace hcC N11_3Fin.I0 k.T_mem,
      N11_3Fin.seg_trace hcC N11_3Fin.I0 hσ, N11_3Fin.seg_trace hcC hσ k.T_mem,
      uIcc_of_le k.T_mem.1, uIcc_of_le k.σ_mem.1, uIcc_of_le k.σ_mem.2, ← image_union,
      Icc_union_Icc_eq_Icc k.σ_mem.1 k.σ_mem.2]
  · conv_rhs => rw [hf.1, k.toW]
    rw [k.cross, (N11_3Fin.seg_ends hcC hσ k.T_mem).2, (N11_3Fin.seg_ends hcC N11_3Fin.I0 k.T_mem).2]

/-- Near the box a front is its crossing. -/
theorem front_near (hE : F.box.valid) {c : Curve} (hf : F.front c) {z : ℂ} (hz : z ∈ EndBox.frame)
    (h1 : 1 / 2 ≤ z.re) (h2 : |z.im| ≤ 2) (h : F.box.F z ∈ c.trace) : F.box.F z ∈ (F.box.crossing c).trace := by
  rw [(front_split hE hf).1] at h
  rcases h with h | h
  · exact absurd ⟨z, ⟨hz, h1, h2⟩, rfl⟩ (disjoint_left.1 hf.2.2.2.2.2 h)
  · exact h

variable {N : ℕ} {H : ℝ}

attribute [-instance] curveTopology in
/-- **The ends of the crossings**, uniformly inside the tip patch. -/
theorem tips (hv : boxValid F N H) (hi : Inner F) : ∃ η ∈ Ioo (0:ℝ) 1, ∃ y₀ : ℝ, 0 ≤ y₀ ∧ y₀ < 1 - η ∧
    F.small.n = 1 ∧ F.small.patch 0 = F.box.F '' tipPatch η ∧
    ∀ k ∈ F.K, ∃ y : ℝ, |y| ≤ y₀ ∧ k.finish = F.box.F ⟨2, y⟩ := by
  obtain ⟨η, hη, hn, hp, hK⟩ := hi.corridor
  have hE := hv.1
  have hc := hv.2.2.2.2.2.2.1
  have hcr := hv.2.2.2.2.2.2.2.1
  have hT : IsCompact (Curve.finish '' F.K) := by
    have h := K_compact hc
    rw [N74_1Scale.curveTopology_eq] at h
    exact h.image N17_2Ends.continuous_finish
  set C : Set ℝ := {y | y ∈ Icc (-4:ℝ) 4 ∧ F.box.F ⟨2, y⟩ ∈ Curve.finish '' F.K} with hC
  have hfr : ∀ y ∈ Icc (-4:ℝ) 4, (⟨2, y⟩ : ℂ) ∈ EndBox.frame := fun y hy =>
    ⟨⟨by norm_num, by norm_num⟩, abs_le.2 hy⟩
  have hmk : Continuous fun y : ℝ => (⟨2, y⟩ : ℂ) := by
    have e : (fun y : ℝ => (⟨2, y⟩ : ℂ)) = fun y : ℝ => (2:ℂ) + (y:ℂ) * I := by
      funext y
      exact Complex.ext (by simp) (by simp)
    rw [e]
    fun_prop
  have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset
    ((hE.1.comp hmk.continuousOn hfr).preimage_isClosed_of_isClosed isClosed_Icc hT.isClosed) fun y hy => hy.1
  have hlt : ∀ y ∈ C, |y| < 1 - η := by
    rintro y ⟨hy, k, hk, e⟩
    have h1 := hK k hk
    rw [hp] at h1
    obtain ⟨z, hz, e1⟩ := h1
    have hzf : z ∈ EndBox.frame := by
      refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
      linarith [hz.2, hη.1]
    have e2 := hE.2.1 hzf (hfr y hy) (e1.trans e)
    have := hz.2
    rwa [e2] at this
  have key : ∃ y₀ : ℝ, 0 ≤ y₀ ∧ y₀ < 1 - η ∧ ∀ y ∈ C, |y| ≤ y₀ := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, by linarith [hη.2], by simp [h]⟩
    · obtain ⟨y1, hy1, hm⟩ := hCc.exists_isMaxOn h (continuous_abs.continuousOn (s := C))
      exact ⟨|y1|, abs_nonneg _, hlt y1 hy1, fun y hy => hm hy⟩
  obtain ⟨y₀, h0, h1, h2⟩ := key
  refine ⟨η, hη, y₀, h0, h1, hn, hp, fun k hk => ?_⟩
  obtain ⟨z, ⟨hz, hz2⟩, e⟩ := (hcr k hk).2.2.1
  have ez : z = ⟨2, z.im⟩ := Complex.ext hz2 rfl
  refine ⟨z.im, h2 _ ⟨abs_le.1 hz.2, k, hk, ?_⟩, ?_⟩
  · rw [← ez, e]
  · rw [← ez, e]

/-- The crossings lie in the part `0 ≤ re ≤ 2`, `|im| < 1` of the box. -/
theorem crossing_box (hv : boxValid F N H) {k : Curve} (hk : k ∈ F.K) {z : ℂ} (hz : z ∈ EndBox.frame)
    (h : F.box.F z ∈ k.trace) : z.re ∈ Icc (0:ℝ) 2 ∧ |z.im| < 1 := by
  obtain ⟨w, ⟨⟨hw, h1⟩, h2⟩, e⟩ := (hv.2.2.2.2.2.2.2.1 k hk).2.2.2 h
  have := hv.1.2.1 hw hz e
  subst this
  exact ⟨h2, h1⟩

end Data

end IGBlueprint.Lib.N11_4FrW
