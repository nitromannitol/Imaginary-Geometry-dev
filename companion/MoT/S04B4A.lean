import MoT.S04B1F
import MoT.S04B1I
import MoT.S04L2A

/-!
# B4, part A: laws of paths

* `map_toC_congr`: two processes with almost surely continuous paths and the same law on `ℝ≥0 → ℝ` have the same law on `C(ℝ≥0, ℝ)`;
* `map_eq_of_graph`: if a Borel relation `G` determines the second path from the first, then the law of the second is determined by the law of the first
  (Lusin and Souslin: the image of a Borel set under an injective Borel map is Borel);
* `measurable_inClock`: the path read in its clock is a measurable function of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B4

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

theorem toC_eq {f : ℝ≥0 → ℝ} (h : Continuous f) : Lev.toC f = ⟨f, h⟩ := by
  ext t; exact S04L2.toC_apply h t

theorem aemeasurable_toC {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω => Lev.toC (X · ω)) P := by
  refine S04B1.aemeasurable_path _ fun t => (hX t).congr ?_
  filter_upwards [hc] with ω h
  rw [S04L2.toC_apply h]

theorem pi_congr {X X' : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) : (fun ω t => X t ω) =ᵐ[P] fun ω t => X' t ω := by
  filter_upwards [h] with ω hω
  exact funext hω

theorem map_toC_apply {X₀ : ℝ≥0 → Ω → ℝ} {S₀ : Ω → ℝ≥0} (hm : AEMeasurable (fun ω => (S₀ ω, fun t => X₀ t ω)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X₀ · ω)) (hj : Measurable fun p : ℝ≥0 × HalfPath => (p.1, fun t => p.2 t)) {A : Set (ℝ≥0 × (ℝ≥0 → ℝ))}
    (hA : MeasurableSet A) :
    P.map (fun ω => (S₀ ω, Lev.toC (X₀ · ω))) ((fun p : ℝ≥0 × HalfPath => (p.1, fun t => p.2 t)) ⁻¹' A) =
      P.map (fun ω => (S₀ ω, fun t => X₀ t ω)) A := by
    have h1 : AEMeasurable (fun ω => (S₀ ω, Lev.toC (X₀ · ω))) P :=
      (measurable_fst.comp_aemeasurable hm).prodMk
        (aemeasurable_toC (fun t => (measurable_pi_apply t).comp_aemeasurable (measurable_snd.comp_aemeasurable hm)) hc)
    rw [Measure.map_apply_of_aemeasurable h1 (hj hA), Measure.map_apply_of_aemeasurable hm hA]
    refine measure_congr ?_
    filter_upwards [hc] with ω hω
    have e : ((S₀ ω, fun t => Lev.toC (X₀ · ω) t) : ℝ≥0 × (ℝ≥0 → ℝ)) = (S₀ ω, fun t => X₀ t ω) := Prod.ext rfl (funext fun t => S04L2.toC_apply hω t)
    show (((S₀ ω, fun t => Lev.toC (X₀ · ω) t) : ℝ≥0 × (ℝ≥0 → ℝ)) ∈ A) = ((S₀ ω, fun t => X₀ t ω) ∈ A)
    rw [e]

/-- A random time together with a continuous path: the law on `C(ℝ≥0, ℝ)` follows from the law on `ℝ≥0 → ℝ`. -/
theorem map_toC_congr {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ} {S : Ω → ℝ≥0} {T : Ω' → ℝ≥0}
    (hX : AEMeasurable (fun ω => (S ω, fun t => X t ω)) P) (hY : AEMeasurable (fun ω => (T ω, fun t => Y t ω)) Q)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hYc : ∀ᵐ ω ∂Q, Continuous (Y · ω))
    (h : P.map (fun ω => (S ω, fun t => X t ω)) = Q.map fun ω => (T ω, fun t => Y t ω)) :
    P.map (fun ω => (S ω, Lev.toC (X · ω))) = Q.map fun ω => (T ω, Lev.toC (Y · ω)) := by
  let j : ℝ≥0 × HalfPath → ℝ≥0 × (ℝ≥0 → ℝ) := fun p => (p.1, fun t => p.2 t)
  have hj : Measurable j := measurable_fst.prodMk (measurable_pi_iff.2 fun t => (ContinuousMap.measurable_eval t).comp measurable_snd)
  have hle : (inferInstance : MeasurableSpace (ℝ≥0 × HalfPath)) ≤ MeasurableSpace.comap j inferInstance := by
    have : @Measurable _ (ℝ≥0 × HalfPath) (MeasurableSpace.comap j inferInstance) _ id := by
      have hc : @Measurable _ _ (MeasurableSpace.comap j inferInstance) _ j := comap_measurable j
      have h1 : @Measurable _ _ (MeasurableSpace.comap j inferInstance) _ (Prod.fst ∘ j) := measurable_fst.comp hc
      have h2 : ∀ t : ℝ≥0, @Measurable _ _ (MeasurableSpace.comap j inferInstance) _ ((fun q : ℝ≥0 × (ℝ≥0 → ℝ) => q.2 t) ∘ j) := fun t =>
        ((measurable_pi_apply t).comp measurable_snd).comp hc
      exact @Measurable.prodMk _ _ _ _ _ (_) _ _ h1 (S04B1.measurable_id_of_eval _ h2)
    simpa using this.comap_le
  refine Measure.ext fun A hA => ?_
  obtain ⟨A', hA', rfl⟩ := hle A hA
  rw [map_toC_apply hX hXc hj hA', map_toC_apply hY hYc hj hA', h]

/-- **The law of a solution**, if the solution is determined by the driving path. -/
theorem map_eq_of_graph {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] [StandardBorelSpace E] [StandardBorelSpace F]
    {G : Set (E × F)} (hG : MeasurableSet G) (hinj : ∀ b w w', (b, w) ∈ G → (b, w') ∈ G → w = w')
    {b : Ω → E} {w : Ω → F} {b' : Ω' → E} {w' : Ω' → F} (hb : AEMeasurable b P) (hw : AEMeasurable w P) (hb' : AEMeasurable b' Q)
    (hw' : AEMeasurable w' Q) (h1 : ∀ᵐ ω ∂P, (b ω, w ω) ∈ G) (h2 : ∀ᵐ ω ∂Q, (b' ω, w' ω) ∈ G) (h : P.map b = Q.map b') :
    P.map w = Q.map w' := by
  refine Measure.ext fun A hA => ?_
  have hGA : MeasurableSet (G ∩ Prod.snd ⁻¹' A) := hG.inter (measurable_snd hA)
  have hI : MeasurableSet (Prod.fst '' (G ∩ Prod.snd ⁻¹' A)) := by
    refine hGA.image_of_measurable_injOn measurable_fst ?_
    rintro ⟨b₁, w₁⟩ h₁ ⟨b₂, w₂⟩ h₂ (e : b₁ = b₂)
    subst e
    rw [hinj _ _ _ h₁.1 h₂.1]
  have key : ∀ {b₀ : E} {w₀ : F}, (b₀, w₀) ∈ G → (w₀ ∈ A ↔ b₀ ∈ Prod.fst '' (G ∩ Prod.snd ⁻¹' A)) := by
    intro b₀ w₀ h₀
    constructor
    · exact fun hA => ⟨(b₀, w₀), ⟨h₀, hA⟩, rfl⟩
    · rintro ⟨⟨b₁, w₁⟩, h₁, e : b₁ = b₀⟩
      subst e
      rw [hinj _ _ _ h₀ h₁.1]; exact h₁.2
  rw [Measure.map_apply_of_aemeasurable hw hA, Measure.map_apply_of_aemeasurable hw' hA]
  have e1 : P (w ⁻¹' A) = P (b ⁻¹' (Prod.fst '' (G ∩ Prod.snd ⁻¹' A))) :=
    measure_congr (by filter_upwards [h1] with ω hω using propext (key hω))
  have e2 : Q (w' ⁻¹' A) = Q (b' ⁻¹' (Prod.fst '' (G ∩ Prod.snd ⁻¹' A))) :=
    measure_congr (by filter_upwards [h2] with ω hω using propext (key hω))
  rw [e1, e2, ← Measure.map_apply_of_aemeasurable hb hI, ← Measure.map_apply_of_aemeasurable hb' hI, h]

/-! ## The path in its clock -/

/-- A path on `[0,∞)` read at real times (constant before time zero). -/
def ext (z : HalfPath) (x : ℝ) : ℝ := z x.toNNReal

theorem continuous_ext (z : HalfPath) : Continuous (ext z) := z.continuous.comp continuous_real_toNNReal

variable {γ v : ℝ}

theorem measurable_speed : Measurable fun p : HalfPath × ℝ => S04B1.speed γ v (ext p.1) p.2 := by
  have h : Measurable fun p : HalfPath × ℝ => ext p.1 p.2 :=
    measurable_eval_path.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)
  exact ((h.const_mul γ).exp).const_mul _

theorem measurable_total : Measurable fun z : HalfPath => ∫ y in Ici (0 : ℝ), S04B1.speed γ v (ext z) y :=
  (measurable_speed.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici (0 : ℝ)))).measurable

theorem measurable_clk (y : ℝ≥0) : Measurable fun z : HalfPath => S04B1.clk γ v (ext z) y := by
  have h := (measurable_speed (γ := γ) (v := v)).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) y))
  simp only [S04B1.clk, intervalIntegral.integral_of_le y.coe_nonneg]
  exact h.measurable

/-- The strip time at which the clock shows `t`, `∞` if there is none. -/
def invClk (γ v : ℝ) (t : ℝ≥0) (z : HalfPath) : ℝ≥0∞ :=
  ⨅ n : ℕ, if (t : ℝ) ≤ S04B1.clk γ v (ext z) (TopologicalSpace.denseSeq ℝ≥0 n) then (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤

theorem measurable_invClk (t : ℝ≥0) : Measurable (invClk γ v t) :=
  Measurable.iInf fun _ => Measurable.ite (measurableSet_le measurable_const (measurable_clk _)) measurable_const measurable_const

theorem invClk_eq (hγ : 0 < γ) (hv : 0 < v) {t y : ℝ≥0} {z : HalfPath} (h : S04B1.clk γ v (ext z) y = t) : invClk γ v t z = y := by
  have hs := S04B1.strictMono_clk hγ hv (continuous_ext z)
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (lt_add_of_pos_right y he)
    refine (iInf_le _ q).trans ?_
    rw [ite_eq_left (by rw [← h]; exact hs.monotone h1.le)]
    exact_mod_cast h2.le
  · split_ifs with hq
    · rw [← h] at hq; exact_mod_cast hs.le_iff_le.1 hq
    · exact le_top

theorem invClk_top {t : ℝ≥0} {z : HalfPath} (h : ∀ y : ℝ≥0, S04B1.clk γ v (ext z) y < t) : invClk γ v t z = ⊤ := by
  refine iInf_eq_top.2 fun q => ite_eq_right (not_le.2 (h _))

theorem measurable_inClock (hγ : 0 < γ) (hv : 0 < v) (t : ℝ≥0) : Measurable fun z : HalfPath => S04B1.inClock γ v (Ici 0) (ext z) t := by
  have e : (fun z : HalfPath => S04B1.inClock γ v (Ici 0) (ext z) t) = fun z =>
      if invClk γ v t z = ⊤ then 0 else Real.exp (γ / 2 * z (invClk γ v t z).toNNReal) := by
    funext z
    by_cases h : ∃ y : ℝ≥0, S04B1.clk γ v (ext z) y = t
    · obtain ⟨y, hy⟩ := h
      rw [S04B1.inClock_clk hγ hv (continuous_ext z) y t hy, invClk_eq hγ hv hy, ite_eq_right ENNReal.coe_ne_top]
      simp [S04B1.uu, ext]
    · have hlt : ∀ y : ℝ≥0, S04B1.clk γ v (ext z) y < t := fun y => by
        by_contra hc
        obtain ⟨y', -, h'⟩ := S04B1.surj_clock (S04B1.continuous_clk (continuous_ext z)) S04B1.clk_zero (not_lt.1 hc)
        exact h ⟨y', h'⟩
      rw [invClk_top hlt, ite_eq_left rfl]
      refine S04B1.inClock_of_forall_lt fun x hx => ?_
      have := hlt ⟨x, hx⟩
      exact (S04B1.clock_eq_clk (γ := γ) (v := v) (X := ext z) ⟨x, hx⟩).trans_lt this
  rw [e]
  refine Measurable.ite (measurable_invClk t (measurableSet_singleton _)) measurable_const ?_
  exact ((measurable_eval_path.comp (measurable_id.prodMk (measurable_invClk t).ennreal_toNNReal)).const_mul _).exp

/-- The total clock and the path in its clock, as a function of the path. -/
def read (γ v : ℝ) (z : HalfPath) : ℝ≥0 × (ℝ≥0 → ℝ) :=
  ((∫ y in Ici (0 : ℝ), S04B1.speed γ v (ext z) y).toNNReal, S04B1.inClock γ v (Ici 0) (ext z))

theorem measurable_read (hγ : 0 < γ) (hv : 0 < v) : Measurable (read γ v) :=
  measurable_total.real_toNNReal.prodMk (measurable_pi_iff.2 fun t => measurable_inClock hγ hv t)

end MoT.S04B4
