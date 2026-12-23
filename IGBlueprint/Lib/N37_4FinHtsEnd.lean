import IGBlueprint.Lib.N37_4FinHtsStg
import IGBlueprint.Lib.N37_4FinHtsGeo
import IGBlueprint.Lib.N37_4FinLawMeaH
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N26_2E

/-!
# Node 37.4, heights at a tip: the heights from the boundary values and the growth

`tip_heights`: if the mean has the values of the exterior mean at the banks of the stages before the tip and grows at most logarithmically
near the tip, then the field of a view at the tip has the heights `-λ` and `λ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

variable {v : SlitView} {C : Window} {e : PlaneRay} {T s₀ t₀ : ℝ} {p : Seed} {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} {M : Fld C} {K : Set ℂ} {B : Window}

/-- **The growth of the field of a view at the tip.** -/
theorem tip_growth (hv : v.valid B) (h0 : (0 : ℝ) ∈ v.I) {w : ℂ} (hw : v.f (realPt 0) = pt w) (hwC : w ∈ points C) (hoff : Disjoint (points v.W) K)
    (hg : ∀ Q ⊆ points C, IsCompact Q → logBound (hvalue M) Q K) (hL : v.lifts L α) {k : ℝ} (hk : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), ‖L z‖ ≤ k) :
    ∃ ρ > 0, chartBound (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) ρ := by
  have hF := view_conf hv
  obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 C.isOpen w hwC
  have hQ : closedBall w (ε / 2) ⊆ points C := (closedBall_subset_ball (half_lt_self hε)).trans hεC
  have h1 : Tendsto (localCoord v.f) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 w) := by
    have h2 := view_lim hv h0
    rw [hw] at h2
    have h3 := (N4_5.continuousAt_value (p := pt w) (OnePoint.coe_ne_infty w)).tendsto.comp h2
    exact h3
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((h1.eventually (closedBall_mem_nhds w (half_pos hε))).and hk)
  rw [Complex.ofReal_zero] at hb
  have hs : halfDisk ρ ⊆ H := fun z hz => hz.1
  refine ⟨ρ, hρ, ?_⟩
  have b1 : chartBound (hvalue M ∘ localCoord v.f) ρ :=
    N26_2.chartBound_of_logBound' (hg _ hQ (isCompact_closedBall _ _)) (hF.1.mono hs) (hF.2.injOn.mono hs) fun z hz =>
      ⟨(hb ⟨hz.2, hz.1⟩).1, disjoint_left.1 hoff (hF.2.mapsTo hz.1)⟩
  have b2 : chartBound α ρ := N43_5Fin.winding_bound hF ⟨hL.2.2.1, hL.2.2.2⟩ ρ
  have b3 : chartBound (fun z => φ * p.σ - p.A * (L z).im - p.b * (L z).re) ρ := fun u hu => by
    refine ⟨|φ * p.σ| + |p.A| * |k| + |p.b| * |k| + 1, by positivity, fun z hz => ?_⟩
    have h3 : ‖L z‖ ≤ |k| := (hb ⟨ball_subset_ball hu.2.le hz.2, hz.1⟩).2.trans (le_abs_self k)
    have h4 := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm (L z)).trans h3) (abs_nonneg p.A)
    have h5 := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (L z)).trans h3) (abs_nonneg p.b)
    have h6 : (0 : ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
    have h7 := abs_sub (φ * p.σ - p.A * (L z).im) (p.b * (L z).re)
    have h8 := abs_sub (φ * p.σ) (p.A * (L z).im)
    rw [abs_mul p.A] at h8
    rw [abs_mul p.b] at h7
    have h9 : (0 : ℝ) ≤ |φ * p.σ| + |p.A| * |k| + |p.b| * |k| + 1 := by positivity
    nlinarith [mul_nonneg h9 h6]
  have b4 := N43_5Fin.chartBound_add (N43_5Fin.chartBound_add b1 b3) (N43_5Fin.chartBound_smul b2 (-p.σ))
  convert b4 using 2 with z
  simp only [Function.comp_apply, viewShift]; ring

/-- **The heights at the tip.** -/
theorem tip_heights (hp : p.good) (hk : flowing p.q) (V : TipBk e T v) (La : Lst e T s₀ t₀) (hv : v.valid B) (hBC : points B ⊆ points C)
    (hext : points v.W ⊆ e.exterior T) (hH : HarmonicDist M (points v.W))
    (hM : ∀ s : ℚ, (s : ℝ) < T → Aft s₀ t₀ s → StgVal p e s (points v.W) fun z => hvalue M z + φ * p.σ)
    (hwC : e.η T ∈ points C) (hoff : Disjoint (points v.W) K) (hg : ∀ Q ⊆ points C, IsCompact Q → logBound (hvalue M) Q K) :
    ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p φ 0 0 L α M := by
  obtain ⟨L, α, hL, hR, hLf, k, hbd⟩ := tip_limits hp V La (valid_self hv) hext φ hM
  refine ⟨L, α, hL, ?_⟩
  have hv' := valid_self hv
  have hWC : v.W ≤ C := hv.1.trans hBC
  obtain ⟨hMh, hMr⟩ := harm_rep v.W.isOpen hWC hH
  -- the field of the view
  obtain ⟨f1, f2⟩ : Harmonic H (hvalue (viewField v p φ L α M)) ∧
      ∀ z ∈ H, hvalue (viewField v p φ L α M) z = hvalue M (localCoord v.f z) + viewShift p φ L α z := by
    have hrep : Represents (restrictField v.W M) (points v.W) (hvalue M) := fun ψ hψ => by
      have e1 := InteractingSLE.GFF.coe_testIncl hWC ψ
      rw [part_apply hWC, hMr _ (by rw [e1]; exact hψ), e1]
    obtain ⟨k1, -, k3⟩ := field_rep (p := p) (φ := φ) hv' hL (M := restrictField v.W M) ⟨_, hMh, hrep⟩
    rw [viewField_restrict hWC hv' hL]
    refine ⟨k1, fun z hz => ?_⟩
    rw [k3 z hz, N26_2.hvalue_eq v.W.isOpen subset_rfl hMh hrep ((view_conf hv').2.mapsTo hz)]
  set u := hvalue (viewField v p φ L α M) with hu
  set w : Word := Word.adjacent 0 0 with hw
  obtain ⟨m1, ⟨Cm, m2⟩, m3⟩ := N4_1.mean_spec' p.q w
  have hG : Harmonic H (u - w.mean p.q) := f1.sub m1
  have hGz : ∀ x ∈ v.I, x ≠ 0 → Tendsto (u - w.mean p.q) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx hx0
    have h2 := m3 x (fun h => hx0 (N15_5Fin.adjacent_marks _ _ h))
    rw [hw, N15_5Fin.heights_adjacent _ _ _ hx0, ← hw] at h2
    have h3 : Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ))
        (𝓝 (if x < 0 then -lam p.q * (1 + 0) else lam p.q * (1 + 0))) := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · rw [ite_eq_left h, add_zero, mul_one]; exact hLf x hx h
      · rw [ite_eq_right (not_lt.2 h.le), add_zero, mul_one]; exact hR x hx h
    have h4 := h3.sub h2
    rw [sub_self] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Pi.sub_apply, f2 z hz]
  have hsh : ∀ (x : ℝ) {z : ℂ}, z ∈ H → z + x ∈ H := fun x z hz => by
    show 0 < (z + x).im
    simpa using (show 0 < z.im from hz)
  have hGs : ∀ x ρ : ℝ, Harmonic (halfDisk ρ) fun z => (u - w.mean p.q) (z + x) := fun x ρ z hz =>
    N4_1.harmonicAt_comp (f := fun z : ℂ => z + x) (hG _ (hsh x hz.1)) (by fun_prop)
  have hts : ∀ x y : ℝ, Tendsto (fun z : ℂ => z + x) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := fun x y => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsh x hz⟩
    push_cast
    exact ((by fun_prop : Continuous fun z : ℂ => z + x).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨hk, V.op, V.oc, V.z0, by show (-2 : ℝ) < 0; norm_num, by show (-2 : ℝ) < 0; norm_num, f1, fun x hx => ?_⟩
  show ∃ ρ > 0, oddAcross ρ fun z => (u - w.mean p.q) (z + x)
  by_cases hx0 : x = 0
  · subst hx0
    -- the tip is a removable point
    obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 V.op 0 V.z0
    obtain ⟨ρ', hρ', hb⟩ := tip_growth (p := p) (φ := φ) hv V.z0 V.tip hwC hoff hg hL hbd
    set ρ := min ρ' ε with hρ
    have hρ0 : 0 < ρ := lt_min hρ' hε
    have hb2 : chartBound (fun z => (u - w.mean p.q) (z + ((0 : ℝ) : ℂ))) ρ := by
      have b1 := N43_5Fin.chartBound_add (N43_5Fin.chartBound_mono hb (min_le_left ρ' ε)) (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_bdd (r := ρ) m2) (-1))
      intro s hs
      obtain ⟨c, hc, h1⟩ := b1 s hs
      refine ⟨c, hc, fun z hz => ?_⟩
      have h2 := h1 z hz
      have h3 : (u - w.mean p.q) (z + ((0 : ℝ) : ℂ)) = hvalue M (localCoord v.f z) + viewShift p φ L α z + -1 * w.mean p.q z := by
        rw [Complex.ofReal_zero, add_zero, Pi.sub_apply, f2 z hz.1]; ring
      show |(u - w.mean p.q) (z + ((0 : ℝ) : ℂ))| ≤ _
      rw [h3]; exact h2
    refine ⟨ρ, hρ0, (N26_2.removable_access ρ hρ0 _ (hGs 0 ρ) hb2 0 ⟨by linarith, hρ0⟩ fun y hy hy0 => ?_).2⟩
    have hyI : y ∈ v.I := hεI (by rw [mem_ball, Real.dist_eq, sub_zero]; exact (abs_lt.2 hy).trans_le (min_le_right _ _))
    exact (hGz (y + 0) (by rwa [add_zero]) (by rwa [add_zero])).comp (hts 0 y)
  · obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 (V.op.sdiff (isClosed_singleton (x := (0 : ℝ)))) x ⟨hx, hx0⟩
    refine ⟨δ / 2, half_pos hδ, N30_4Fin.odd_of_tendsto (hGs x δ) (fun y hy => ?_) ⟨half_pos hδ, half_lt_self hδ⟩⟩
    have h2 : y + x ∈ v.I \ {0} := hδI (by rw [mem_ball, Real.dist_eq, add_sub_cancel_right]; exact abs_lt.2 hy)
    exact (hGz (y + x) h2.1 h2.2).comp (hts x y)

end IGBlueprint.Lib.N37_4Fin
