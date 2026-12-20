import IGBlueprint.Lib.N2_4Law

/-!
# Node 2.4: exposure at the contact through the gap `g_t(y) - V_t`

On a path whose force point `V` (started at `x`) first meets the driver `W` at `τ > 0`, a point
`y > x` is still exposed at `τ` exactly when the gap `Z_t = g_t(y) - V_t` stays bounded below by a
positive constant before `τ` (IG.tex 937-940: "`Z_{τ-} > 0`, by continuation of the real flow for
a positive gap").

* `posFlow_before`: before the contact, `V - W` is the positive real flow of `x`.
* `cflow_sub_eq`: the equation of the gap of two real flows,
  `Z_t = y - x + ∫₀ᵗ (2/X^y - 2/X^x)`.
* `alive_iff_gap`: the pathwise equivalence (Leo's `Alive.of_forall_le_cflow` one way, a
  compactness bound the other way).
* `ae_exposed_iff_gap`: the same on every run of the one-mark word.
* `core3_of_gap`, `core4_of_gap`: the run-level cores of conjuncts 3 and 4 of node 2.4 from the
  same statements written with the gap in place of exposure.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4Gap

open IGBlueprint IGBlueprint.Lib.N2_4 IGBlueprint.Lib.N2_6 InteractingSLE.MartChar.RealFlow

/-- Before the contact, `V - W` is the positive real flow of `x`. -/
theorem posFlow_before {W V : ℝ≥0 → ℝ} (hVc : Continuous V) (hW : Continuous W) {x : ℝ}
    {τ : ℝ≥0} (hpos : ∀ s : ℝ≥0, s < τ → W s < V s)
    (hV : ∀ s : ℝ≥0, s < τ → V s = x + ∫ r in (0 : ℝ)..s, 2 / gapF V W r)
    {s : ℝ} (hst : s < τ) :
    IsPosSol (fun s : ℝ => W s.toNNReal) x s (gapF V W) := by
  refine ⟨(N2_7Life.continuous_gapF hVc hW).continuousOn, fun r hr => ?_⟩
  have hrt : r.toNNReal < τ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1]
    exact hr.2.trans_lt hst
  refine ⟨?_, ?_⟩
  · show 0 < V r.toNNReal - W r.toNNReal
    exact sub_pos.2 (hpos _ hrt)
  · have h := hV _ hrt
    rw [Real.coe_toNNReal _ hr.1] at h
    show V r.toNNReal - W r.toNNReal = x - W r.toNNReal + ∫ u in (0 : ℝ)..r, 2 / gapF V W u
    rw [h]
    ring

/-- **The equation of the gap of two real flows**: for `x ≤ y` with `x` alive at `s`,
`X^y_s - X^x_s = y - x + ∫₀ˢ (2/X^y - 2/X^x)`. -/
theorem cflow_sub_eq {w : ℝ → ℝ} (hw : Continuous w) {x y s : ℝ} (hAx : Alive w x s)
    (hxy : x ≤ y) (hs : 0 ≤ s) :
    cflow w y s - cflow w x s =
      y - x + ∫ r in (0 : ℝ)..s, (2 / cflow w y r - 2 / cflow w x r) := by
  have hAy := hAx.of_le hw hxy hs
  have h1 := ((hAy.isPosSol hw).2 s ⟨hs, le_rfl⟩).2
  have h2 := ((hAx.isPosSol hw).2 s ⟨hs, le_rfl⟩).2
  rw [intervalIntegral.integral_sub ((hAy.continuousOn_inv hw).intervalIntegrable_of_Icc hs)
    ((hAx.continuousOn_inv hw).intervalIntegrable_of_Icc hs)]
  linarith

/-- **Exposure at the contact is a positive gap.** If `V` (from `x`) first meets `W` at `τ > 0`,
then `y > x` is alive at `τ` exactly when `g_t(y) - V_t ≥ c > 0` before `τ`. -/
theorem alive_iff_gap {W V : ℝ≥0 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hVc : Continuous V)
    {x y : ℝ} (hxy : x < y) (hy : 0 < y) {τ : ℝ≥0} (hτ0 : 0 < τ)
    (hpos : ∀ s : ℝ≥0, s < τ → W s < V s)
    (hV : ∀ s : ℝ≥0, s < τ → V s = x + ∫ r in (0 : ℝ)..s, 2 / gapF V W r)
    (hc : V τ = W τ) :
    Alive (fun s : ℝ => W s.toNNReal) y τ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ≥0, s < τ → c ≤ gImg (fun s : ℝ => W s.toNNReal) y s - V s := by
  set w : ℝ → ℝ := fun s : ℝ => W s.toNNReal with hwdef
  have hD : Continuous w := hW.comp continuous_real_toNNReal
  have hτ0' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ0
  have hAx : ∀ s : ℝ, 0 ≤ s → s < τ → Alive w x s := fun s _ hst =>
    ⟨_, posFlow_before hVc hW hpos hV hst⟩
  have hcx : ∀ s : ℝ, 0 ≤ s → s < τ → cflow w x s = V s.toNNReal - W s.toNNReal :=
    fun s hs hst => cflow_eq_of_isPosSol hD (posFlow_before hVc hW hpos hV hst) ⟨hs, le_rfl⟩
  constructor
  · intro hA
    set f : ℝ → ℝ := fun s => cflow w y s - (V s.toNNReal - W s.toNNReal) with hf
    have hfc : ContinuousOn f (Icc 0 τ) :=
      (hA.isPosSol hD).1.sub ((hVc.comp continuous_real_toNNReal).sub hD).continuousOn
    have hfpos : ∀ s ∈ Icc (0 : ℝ) τ, 0 < f s := by
      intro s hs
      rcases hs.2.lt_or_eq with hst | heq
      · have h1 := (cflow_lt_and_sub_le hD (hAx s hs.1 hst) hxy hs.1 ⟨hs.1, le_rfl⟩).1
        rw [hcx s hs.1 hst] at h1
        show 0 < cflow w y s - (V s.toNNReal - W s.toNNReal)
        linarith
      · rw [heq]
        show 0 < cflow w y τ - (V (τ : ℝ).toNNReal - W (τ : ℝ).toNNReal)
        rw [Real.toNNReal_coe, hc, sub_self, sub_zero]
        exact hA.cflow_pos hD ⟨τ.coe_nonneg, le_rfl⟩
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 τ.coe_nonneg) hfc
    refine ⟨f s₀, hfpos s₀ hs₀, fun s hs => ?_⟩
    have h1 : f s₀ ≤ f s :=
      hmin (show (s : ℝ) ∈ Icc (0 : ℝ) τ from ⟨s.coe_nonneg, (NNReal.coe_lt_coe.2 hs).le⟩)
    have h2 : f s = gImg w y s - V s := by
      show cflow w y s - (V (s : ℝ).toNNReal - W (s : ℝ).toNNReal) = w s + cflow w y s - V s
      rw [Real.toNNReal_coe]
      show cflow w y s - (V s - W s) = W (s : ℝ).toNNReal + cflow w y s - V s
      rw [Real.toNNReal_coe]
      ring
    rw [← h2]
    exact h1
  · rintro ⟨c, hc0, hcb⟩
    have hA0 : Alive w y 0 := alive_of_forall_lt hD le_rfl fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0]
      show W (0 : ℝ).toNNReal < y
      rw [Real.toNNReal_zero, hW0]
      exact hy
    have hbelow : ∀ u : ℝ, 0 ≤ u → u < τ → c ≤ cflow w y u := by
      intro u hu hut
      have hut' : u.toNNReal < τ := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu]
        exact hut
      have h1 := hcb _ hut'
      rw [Real.coe_toNNReal _ hu] at h1
      have h2 := hpos _ hut'
      have h3 : gImg w y u = W u.toNNReal + cflow w y u := rfl
      linarith
    refine hA0.of_forall_le_cflow hD le_rfl hc0 fun u hu hAu => ?_
    rcases hu.2.lt_or_eq with hut | heq
    · exact hbelow u hu.1 hut
    · rw [heq] at hAu ⊢
      have hcw : ContinuousWithinAt (cflow w y) (Ico 0 (τ : ℝ)) τ :=
        ((hAu.isPosSol hD).1 τ ⟨τ.coe_nonneg, le_rfl⟩).mono Ico_subset_Icc_self
      have : NeBot (𝓝[Ico 0 (τ : ℝ)] (τ : ℝ)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hτ0'.ne]
        exact ⟨τ.coe_nonneg, le_rfl⟩
      exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun r hr => hbelow r hr.1 hr.2)

/-- **On every run, exposure at the contact is a positive gap**, for every `y > x`. -/
theorem ae_exposed_iff_gap {q ρ x : ℝ} (hx : 0 < x) {e : Experiment} {X : e.space → Stage}
    (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ τ : ℝ≥0, (X ω).toDrive.contact .right 0 τ → ∀ y : ℝ, x < y →
      ((X ω).toDrive.exposed y τ ↔ ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ≥0, s < τ →
        c ≤ gImg (fun s : ℝ => (X ω).W s.toNNReal) y s - (X ω).V .right 0 s) := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae] with ω hp hfg
  intro τ hcon y hxy
  have hcon' := hcon
  unfold Drive.contact at hcon'
  obtain ⟨hτl, hτc, hτne⟩ := hcon'
  obtain ⟨hw0, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -⟩ := hp
  let i0 : Fin (w1 x ρ).right.length := ⟨0, by simp [w1]⟩
  have hWc : Continuous (X ω).W := hfg.1.1
  have hVc : Continuous ((X ω).V .right 0) := hfg.1.2.1 .right 0
  have hW0 : (X ω).W 0 = 0 := hw0
  have hV0 : (X ω).V .right 0 0 = x := hvR0 i0
  have hlt : ∀ v : ℝ≥0, v < τ → (v : ℝ≥0∞) < (X ω).life := fun v hv =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hτl
  have hle : ∀ v : ℝ≥0, v < τ → (X ω).W v ≤ (X ω).V .right 0 v := fun v hv =>
    hwle v (hlt v hv) i0
  have hV : ∀ v : ℝ≥0, v < τ → (X ω).V .right 0 v =
      x + ∫ s in (0 : ℝ)..v, 2 / gapF ((X ω).V .right 0) (X ω).W s := fun v hv =>
    hvReq v (hlt v hv) i0
  have hint : ∀ v : ℝ≥0, v < τ →
      IntervalIntegrable (fun s => 2 / gapF ((X ω).V .right 0) (X ω).W s) volume 0 v := by
    intro v hv
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlt v hv) i0).const_mul (-2))
    show -2 * ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal)⁻¹ =
      2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)
    rw [show (X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal =
      -((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hsw := N2_4Swallow.swallows_of_contact (X ω).toDrive hWc hW0 hVc hx hV0 hτl hle hV hint
    hτc hτne
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 hsw.1
  have hpos : ∀ v : ℝ≥0, v < τ → (X ω).W v < (X ω).V .right 0 v := fun v hv =>
    lt_of_le_of_ne (hle v hv) (hτne v hv).symm
  rw [exposed_iff_alive (X ω).toDrive hWc (by rw [hW0]; exact hx.trans hxy) τ]
  exact alive_iff_gap hWc hW0 hVc hxy (hx.trans hxy) hτ0 hpos hV hτc

/-- The core of conjunct 3 of node 2.4 (`Lib.N2_4Land.conj3_of_core`) from the same statement
with a positive gap in place of exposure. -/
theorem core3_of_gap {q ρ x : ℝ} (hx : 0 < x)
    (hgap : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∀ᵐ ω ∂e.law, ∀ τ : ℝ≥0, (X ω).toDrive.contact .right 0 τ → ∀ y : ℝ, x < y →
        ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ≥0, s < τ →
          c ≤ gImg (fun s : ℝ => (X ω).W s.toNNReal) y s - (X ω).V .right 0 s)
    (e : Experiment) (X : e.space → Stage) (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t →
      ∀ y : ℝ, x < y → (X ω).toDrive.exposed y t := by
  filter_upwards [hgap e X hR, ae_exposed_iff_gap hx hR] with ω h1 h2
  intro t ht y hxy
  exact (h2 t ht y hxy).2 (h1 t ht y hxy)

/-- The core of conjunct 4 of node 2.4 (`Lib.N2_4Law.conj4_of_cdf`) from the same statement
with a positive gap in place of exposure. -/
theorem core4_of_gap {q ρ x : ℝ} (hx : 0 < x)
    (hgap : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, x < y →
        e.law {ω | ∃ t, (X ω).toDrive.contact .right 0 t ∧ ∃ c' : ℝ, 0 < c' ∧
          ∀ s : ℝ≥0, s < t →
            c' ≤ gImg (fun s : ℝ => (X ω).W s.toNNReal) y s - (X ω).V .right 0 s} =
          ENNReal.ofReal (c * ∫ u in (0 : ℝ)..x⁻¹ * (y - x), Lib.N2_4Law.kern q ρ u))
    (e : Experiment) (X : e.space → Stage) (hR : Runs q (w1 x ρ) e.law X) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, x < y →
      e.law {ω | ∃ t, (X ω).toDrive.contact .right 0 t ∧ (X ω).toDrive.exposed y t} =
        ENNReal.ofReal (c * ∫ u in (0 : ℝ)..x⁻¹ * (y - x), Lib.N2_4Law.kern q ρ u) := by
  obtain ⟨c, hc, hcy⟩ := hgap e X hR
  refine ⟨c, hc, fun y hxy => ?_⟩
  rw [← hcy y hxy]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_exposed_iff_gap hx hR] with ω h
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, (h t ht y hxy).1 he⟩,
    fun ⟨t, ht, hg⟩ => ⟨t, ht, (h t ht y hxy).2 hg⟩⟩

end IGBlueprint.Lib.N2_4Gap
