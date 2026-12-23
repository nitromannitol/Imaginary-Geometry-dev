import IGBlueprint.Lib.N72_3FinRooRdg
import IGBlueprint.Lib.N72_3FinRooScb
import IGBlueprint.Lib.N72_3FinRooWin

/-!
# Node 72.3, `RootStep`: the foot is not in a null set

`Ft W x`: the last contact of the disk path with the circle on one side of its root is at the angle `x < 0`, or on the other side at `x + 2π`.
`foot_null`: for a fixed null set almost surely `x` is not in it. At the first visit of this point some circle point is alive; in its chart the point is the last
swallowed point of the chord at all times shortly after, so `tp_null` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.SW (IsWindow chordDriver wch zc)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.ChartInst (aOf)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp)

/-- **The last contacts on both sides.** -/
def Ft (W : Angle) (x : ℝ) : Prop := x ∈ Ioo (-(2 * π)) 0 ∧ (∃ t, radialTip W t = cis (W 0 + x)) ∧
  ∀ (t : ℝ≥0) (y : ℝ), radialCoverTip W t = ((W 0 + y : ℝ) : ℂ) → |y| < 2 * π → (y ≤ 0 → x ≤ y) ∧ (0 ≤ y → y ≤ x + 2 * π)

/-- The last visited point is the last swallowed point. -/
theorem chord_tp {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w ⊤ η) (hw : Continuous w) (hw0 : w 0 = 0) {X : ℝ} (hX : 0 < X) {v₀ v : ℝ≥0}
    (hv : v₀ ≤ v) (h1 : η v₀ = X) (h2 : ∀ s ≤ v, ∀ b : ℝ, η s = b → b ≤ X) : Tp (fun s => w s.toNNReal) v X := by
  refine ⟨fun y _ hy h => (visit_dead hw hw0 hη hX h1).2 ((Alive.of_le (hw.comp continuous_real_toNNReal) h hy.le v.2).mono (NNReal.coe_le_coe.2 hv)), fun y hy => ?_⟩
  by_contra hd
  obtain ⟨s, hs, b, hb, he⟩ := dead_visit hw hw0 hη (hX.trans hy) hd
  linarith [h2 s hs b he]

/-- The points whose image is in a set. -/
def Pb (N : Set ℝ) (A C a σ : ℝ) : Set ℝ := {x | 0 < A ∧ (bang A C a (σ * x) - bang A C a 0 ∈ N ∨ bang A C a (σ * x) - bang A C a 0 - 2 * π ∈ N)}

theorem pb_null {N : Set ℝ} (hN : volume N = 0) (A C a : ℝ) {σ : ℝ} (hσ : σ * σ = 1) : volume (Pb N A C a σ) = 0 := by
  by_cases hA : 0 < A
  swap
  · exact measure_mono_null (fun x hx => absurd hx.1 hA) measure_empty
  have key : ∀ b : ℝ, volume {x | bang A C a (σ * x) - b ∈ N} = 0 := fun b => by
    let f : ℝ → ℝ := fun z => σ * (-C - A * Real.tan ((z + b - a + π) / 2))
    have hd : DifferentiableOn ℝ f (N ∩ {z | z + b ∈ Ioo (a - 2 * π) a}) := fun z hz => by
      have hc : Real.cos ((z + b - a + π) / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩).ne'
      have h1 : DifferentiableAt ℝ (fun z : ℝ => (z + b - a + π) / 2) z := by fun_prop
      have h2 : DifferentiableAt ℝ (fun z : ℝ => Real.tan ((z + b - a + π) / 2)) z := DifferentiableAt.fun_comp' (g := Real.tan) z (Real.differentiableAt_tan.2 hc) h1
      exact (((h2.const_mul A).const_sub (-C)).const_mul σ).differentiableWithinAt
    refine measure_mono_null (t := f '' (N ∩ {z | z + b ∈ Ioo (a - 2 * π) a})) (fun x hx => ?_)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd (measure_mono_null inter_subset_left hN))
    refine ⟨_, ⟨hx, by rw [mem_ofPred_eq, sub_add_cancel]; exact bang_mem _ _ _ _⟩, ?_⟩
    show σ * (-C - A * Real.tan ((bang A C a (σ * x) - b + b - a + π) / 2)) = x
    have e : (bang A C a (σ * x) - b + b - a + π) / 2 = Real.arctan ((-(σ * x) - C) / A) := by unfold bang; ring
    rw [e, Real.tan_arctan, mul_div_cancel₀ _ hA.ne']
    linear_combination x * hσ
  refine measure_mono_null (t := {x | bang A C a (σ * x) - bang A C a 0 ∈ N} ∪ {x | bang A C a (σ * x) - (bang A C a 0 + 2 * π) ∈ N}) (fun x hx => ?_)
    (measure_union_null (key _) (key _))
  rcases hx.2 with h | h
  · exact Or.inl h
  · right; show _ ∈ N; rwa [← sub_sub]

/-- The scale and the shift of a chart. -/
def Ak (w : ℝ) (i : ℚ × ℤ) : ℝ := aOf (i.1 - w - 2 * π * i.2) (2 * π)
def Ck (w : ℝ) (i : ℚ × ℤ) : ℝ := -(Ak w i * Real.cot ((i.1 - w) / 2))

/-- The chords which are used. -/
def Qn (N : Set ℝ) (w : ℝ) (S₁ S₂ : ℚ × ℤ → Set ℝ) (W₀ : ℝ≥0 → ℝ) (_ : ℝ≥0 → ℝ) : Prop :=
  (∃ η, IsGeneratingTrace W₀ ⊤ η ∧ Continuous W₀ ∧ W₀ 0 = 0) ∧
    (∀ i, ∀ v ∈ S₁ i, 0 < v → ∀ x, 0 < x → Tp (fun s => 1 * W₀ s.toNNReal) v x → x ∉ Pb N (Ak w i) (Ck w i) i.1 1) ∧
    ∀ i, ∀ v ∈ S₂ i, 0 < v → ∀ x, 0 < x → Tp (fun s => -1 * W₀ s.toNNReal) v x → x ∉ Pb N (Ak w i) (Ck w i) i.1 (-1)

/-- **The deterministic part.** -/
theorem foot_det {r : Radial} (hw : Whole r) (hA : AllGen r.W) {N : Set ℝ} {S₁ S₂ : ℚ × ℤ → Set ℝ}
    (hS1 : ∀ i (a b : ℝ), 0 ≤ a → a < b → ∃ v ∈ S₁ i, a < v ∧ v < b) (hS2 : ∀ i (a b : ℝ), 0 ≤ a → a < b → ∃ v ∈ S₂ i, a < v ∧ v < b)
    (h : ∀ a T : ℚ, 0 < T → Conk (Qn N (r.W 0) S₁ S₂) r a T) {x : ℝ} (hx : Ft r.W x) : x ∉ N := by
  intro hxN
  obtain ⟨hx0, ⟨t₀, ht₀⟩, hx2⟩ := hx
  have hpi := Real.pi_pos
  -- the first visit
  have hcl : IsClosed {t | radialTip r.W t = cis (r.W 0 + x)} := isClosed_eq hA.tip0 continuous_const
  set s : ℝ≥0 := sInf {t | radialTip r.W t = cis (r.W 0 + x)} with hs
  have hsm : radialTip r.W s = cis (r.W 0 + x) := hcl.csInf_mem ⟨t₀, ht₀⟩ (OrderBot.bddBelow _)
  have hsf : ∀ u < s, radialTip r.W u ≠ cis (r.W 0 + x) := fun u hu he =>
    (csInf_le (OrderBot.bddBelow {t : ℝ≥0 | radialTip r.W t = cis (r.W 0 + x)}) he).not_gt hu
  have hs0 : 0 < s := pos_iff_ne_zero.2 fun h0 => by
    rw [h0] at hsm
    obtain ⟨n, hn⟩ := cover_real_of hA hsm
    rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)] at hn
    have h1 : r.W 0 = r.W 0 + x + 2 * π * n := by exact_mod_cast hn
    have b1 : (0 : ℝ) < n := by by_contra! h; nlinarith [hx0.2]
    have b2 : (n : ℝ) < 1 := by by_contra! h; nlinarith [hx0.1]
    have b3 : 0 < n := by exact_mod_cast b1
    have b4 : n < 1 := by exact_mod_cast b2
    omega
  obtain ⟨b, hb⟩ := live_first hw hA hs0 hsm hsf
  obtain ⟨a, T, hsT, θ, g1, g2, g3⟩ := live_rat hA.cont s.2 hb
  have hT0 : (0 : ℝ) < T := (NNReal.coe_pos.2 hs0).trans hsT
  obtain ⟨A, C, c, W₀, U₀, h4, h5, ⟨k, h6⟩, ⟨⟨η, k1, k2, k3⟩, k4, k5⟩, h7, -⟩ := h a T (by exact_mod_cast hT0) θ g1 g2 g3
  let T' : ℝ≥0 := ⟨T, hT0.le⟩
  have hAp : 0 < A 0 := h4.A_pos 0 ⟨le_rfl, hT0.le⟩
  have eA : A 0 = Ak (r.W 0) (a, k) := h6
  have eC : C 0 = Ck (r.W 0) (a, k) := by
    rw [h4.chordDriver_zero, wch, zc, g1, Real.toNNReal_zero] at h5
    unfold Ck; rw [← eA]; linarith
  obtain ⟨r1, r2, -⟩ := win_read hA (T := T') hT0 g1 g2 g3 h4 h5 k1 k2 k3 h7
  have hsT' : s ≤ T' := NNReal.coe_le_coe.1 hsT.le
  have hcm : StrictMonoOn c (Icc 0 (T : ℝ)) := h4.strictMonoOn_u
  have hcs : 0 < c s := by
    have := hcm ⟨le_rfl, hT0.le⟩ ⟨s.2, hsT.le⟩ (NNReal.coe_pos.2 hs0); rwa [h4.u_zero] at this
  have hcsT : c s < c T := hcm ⟨s.2, hsT.le⟩ ⟨hT0.le, le_rfl⟩ hsT
  -- the visit in the chart
  obtain ⟨n, hn⟩ := cover_real_of hA hsm
  obtain ⟨X, hX⟩ := r2 s hsT' (r.W 0 + x + 2 * π * n) (by rw [hn]; push_cast; ring)
  have e1 := r1 s hsT' X hX
  rw [hn] at e1
  have e2 : x + 2 * π * n = bang (A 0) (C 0) a X - bang (A 0) (C 0) a 0 := by
    have : r.W 0 + x + 2 * π * n = r.W 0 + (bang (A 0) (C 0) a X - bang (A 0) (C 0) a 0) := by exact_mod_cast e1
    linarith
  have hbd : ∀ z, |bang (A 0) (C 0) a z - bang (A 0) (C 0) a 0| < 2 * π := fun z => by
    have m1 := bang_mem (A 0) (C 0) a z
    have m2 := bang_mem (A 0) (C 0) a 0
    rw [abs_lt]; exact ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
  have hXb := abs_lt.1 (hbd X)
  -- all visits in the chart up to the clock time of `T`
  have hvis : ∀ v : ℝ≥0, (v : ℝ) < c T → ∀ z : ℝ, η v = z → ∃ u : ℝ≥0, radialCoverTip r.W u = ((r.W 0 + (bang (A 0) (C 0) a z - bang (A 0) (C 0) a 0) : ℝ) : ℂ) :=
    fun v hv z hz => by
    have h8 : (v : ℝ) ∈ c '' Icc 0 (T : ℝ) := by rw [RadialChordal.u_image h4 ⟨hT0.le, le_rfl⟩]; exact ⟨v.2, hv.le⟩
    obtain ⟨u, hu, hue⟩ := h8
    exact ⟨⟨u, hu.1⟩, r1 ⟨u, hu.1⟩ (NNReal.coe_le_coe.1 hu.2) z (by show η (c u).toNNReal = z; rw [hue, Real.toNNReal_coe, hz])⟩
  have hmono : ∀ y z : ℝ, y < z → bang (A 0) (C 0) a z < bang (A 0) (C 0) a y := fun y z h => bang_lt hAp h
  have hn01 : n = 0 ∨ n = 1 := by
    have b1 : (-1 : ℝ) < n := by by_contra! h; nlinarith [hx0.2, hXb.1]
    have b2 : (n : ℝ) < 2 := by by_contra! h; nlinarith [hx0.1, hXb.2]
    have b3 : -1 < n := by exact_mod_cast b1
    have b4 : n < 2 := by exact_mod_cast b2
    omega
  have hcv : ∀ v : ℝ, c s < v → (c s).toNNReal ≤ v.toNNReal := fun v hv => Real.toNNReal_le_toNNReal hv.le
  rcases hn01 with rfl | rfl
  · rw [Int.cast_zero, mul_zero, add_zero] at e2
    have hX0 : 0 < X := by
      by_contra! hc
      rcases hc.eq_or_lt with h | h
      · rw [h, sub_self] at e2; linarith [hx0.2]
      · linarith [hmono _ _ h, hx0.2]
    obtain ⟨v, hv, hv1, hv2⟩ := hS1 (a, k) (c s) (c T) hcs.le hcsT
    have hv0 : 0 < v := hcs.trans hv1
    refine k4 (a, k) v hv hv0 X hX0 ?_ ?_
    · have h8 := chord_tp k1 k2 k3 hX0 (hcv v hv1) hX fun q hq z hz => ?_
      · rw [Real.coe_toNNReal _ hv0.le] at h8; simpa only [one_mul] using h8
      · obtain ⟨u, hu⟩ := hvis q (by have := NNReal.coe_le_coe.2 hq; rw [Real.coe_toNNReal _ hv0.le] at this; linarith) z hz
        by_contra! hlt
        have h9 := hmono _ _ hlt
        have := (hx2 u _ hu (hbd z)).1 (by linarith [hx0.2])
        linarith
    · refine ⟨by rw [← eA]; exact hAp, Or.inl ?_⟩
      rw [← eA, ← eC, one_mul]
      show bang (A 0) (C 0) a X - bang (A 0) (C 0) a 0 ∈ N
      rwa [← e2]
  · rw [Int.cast_one, mul_one] at e2
    have hX0 : 0 < -X := by
      by_contra! hc
      rcases hc.eq_or_lt with h | h
      · have h' : X = 0 := by linarith
        rw [h', sub_self] at e2; linarith [hx0.1]
      · linarith [hmono 0 X (by linarith), hx0.1]
    obtain ⟨v, hv, hv1, hv2⟩ := hS2 (a, k) (c s) (c T) hcs.le hcsT
    have hv0 : 0 < v := hcs.trans hv1
    have e : ∀ (q : ℝ≥0) (y : ℝ), LP.reflectC (η q) = ((-y : ℝ) : ℂ) ↔ η q = y := fun q y => by
      rw [← LP.reflectC_ofReal]; exact LP.reflectC_injective.eq_iff
    refine k5 (a, k) v hv hv0 (-X) hX0 ?_ ?_
    · have h8 := chord_tp (LP.isGeneratingTrace_reflect k1) k2.neg (by simp [k3]) hX0 (hcv v hv1) ((e _ _).2 hX) fun q hq z hz => ?_
      · rw [Real.coe_toNNReal _ hv0.le] at h8
        have e3 : (fun s : ℝ => -1 * W₀ s.toNNReal) = fun s => (-W₀) s.toNNReal := by funext s; simp
        rw [e3]; exact h8
      · have hz' : η q = ((-z : ℝ) : ℂ) := (e q (-z)).1 (by rw [neg_neg]; exact hz)
        obtain ⟨u, hu⟩ := hvis q (by have := NNReal.coe_le_coe.2 hq; rw [Real.coe_toNNReal _ hv0.le] at this; linarith) (-z) hz'
        by_contra! hlt
        have h9 := hmono (-z) X (by linarith)
        have := (hx2 u _ hu (hbd (-z))).2 (by linarith [hx0.1])
        linarith
    · refine ⟨by rw [← eA]; exact hAp, Or.inr ?_⟩
      rw [← eA, ← eC, neg_one_mul, neg_neg]
      show bang (A 0) (C 0) a X - bang (A 0) (C 0) a 0 - 2 * π ∈ N
      rwa [← e2, add_sub_cancel_right]

/-- **The foot is not in a null set**, force at the gap `2π`. -/
theorem foot_null {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ r ∂OneRadial K c μ w fullTurn, Whole r → ∀ x, Ft r.W x → x ∉ N := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  choose S₁ a1 a2 a3 using fun i : ℚ × ℤ => tp_null hK0 hc h2 1 (pb_null hN (Ak w i) (Ck w i) i.1 (σ := 1) (by norm_num))
  choose S₂ b1 b2 b3 using fun i : ℚ × ℤ => tp_null hK0 hc h2 (-1) (pb_null hN (Ak w i) (Ck w i) i.1 (σ := -1) (by norm_num))
  have hQ : N38_3Fin.Pair K c (Qn N w S₁ S₂) := fun ν hν => by
    filter_upwards [gm_pair hK h1 h2 ν hν, ae_all_iff.2 fun i => a3 i ν hν, ae_all_iff.2 fun i => b3 i ν hν] with f ⟨η, h3, h4, h5, _⟩ h6 h7
    exact ⟨⟨η, h3, h4, h5⟩, h6, h7⟩
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hc hx, rad_known K c μ w hK0 hc _ hQ, N56_1Fin.ae_W_zero (q := K) (ρ := c) (μ := μ) (w := w) hK0 hc hx] with r hA hr h0 hw x hF
  have h0' : r.W 0 = w := h0
  exact foot_det hw hA a2 b2 (by rw [h0']; exact hr) hF

end IGBlueprint.Lib.N72_3Fin.Roo
