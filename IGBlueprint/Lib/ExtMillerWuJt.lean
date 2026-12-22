import IGBlueprint.Lib.ExtMillerWuUc
import IGBlueprint.Lib.ExtYuLines
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N5_3FinPair

/-!
# Miller–Wu, intersection dimension: the upper bound for a legal pair of flow lines
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_7Meas

attribute [local instance] sphMetric sph_secondCountable

/-! ### Measurability of the dimension of the common part -/

theorem isClosed_meets₂ {C : Set Sph} (hC : IsClosed C) :
    IsClosed {p : RawCurve × RawCurve | ∃ u : unitInterval × unitInterval, p.1 u.1 ∈ C ∧ p.1 u.1 = p.2 u.2} := by
  have c1 : Continuous fun q : (RawCurve × RawCurve) × (unitInterval × unitInterval) => q.1.1 q.2.1 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have c2 : Continuous fun q : (RawCurve × RawCurve) × (unitInterval × unitInterval) => q.1.2 q.2.2 :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hC' : IsClosed {q : (RawCurve × RawCurve) × (unitInterval × unitInterval) |
      q.1.1 q.2.1 ∈ C ∧ q.1.1 q.2.1 = q.1.2 q.2.2} := (hC.preimage c1).inter (isClosed_eq c1 c2)
  have := isClosedMap_fst_of_compactSpace _ hC'
  convert this using 1
  ext p
  constructor
  · rintro ⟨u, hu⟩; exact ⟨(p, u), hu, rfl⟩
  · rintro ⟨⟨p, u⟩, hu, rfl⟩; exact ⟨u, hu⟩

theorem measurableSet_sub₂ {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) :
    MeasurableSet {c : Curve × Curve | K ∩ (c.1.finiteTrace ∩ c.2.finiteTrace) ⊆ O} := by
  have hC : IsClosed (pt '' (K \ O)) := ((hK.diff hO).image OnePoint.continuous_coe).isClosed
  have e : {c : Curve × Curve | K ∩ (c.1.finiteTrace ∩ c.2.finiteTrace) ⊆ O} =
      ((fun c : Curve × Curve => (c.1.rep, c.2.rep)) ⁻¹' {p : RawCurve × RawCurve |
        ∃ u : unitInterval × unitInterval, p.1 u.1 ∈ pt '' (K \ O) ∧ p.1 u.1 = p.2 u.2})ᶜ := by
    ext c
    constructor
    · rintro h ⟨u, ⟨z, ⟨hzK, hzO⟩, hz⟩, hu⟩
      apply hzO
      refine h ⟨hzK, ?_, ?_⟩
      · show pt z ∈ c.1.trace
        rw [N4_7Dim.trace_eq_range]
        exact ⟨u.1, hz.symm⟩
      · show pt z ∈ c.2.trace
        rw [N4_7Dim.trace_eq_range]
        exact ⟨u.2, hu.symm.trans hz.symm⟩
    · rintro h z ⟨hzK, hz, hz'⟩
      by_contra hzO
      change pt z ∈ c.1.trace at hz
      change pt z ∈ c.2.trace at hz'
      rw [N4_7Dim.trace_eq_range] at hz hz'
      obtain ⟨u, hu⟩ := hz
      obtain ⟨v, hv⟩ := hz'
      exact h ⟨(u, v), ⟨z, ⟨hzK, hzO⟩, hu.symm⟩, hu.trans hv.symm⟩
  rw [e]
  have hr := CurveRepMeasurable.measurable_rep
  exact (((hr.comp measurable_fst).prodMk (hr.comp measurable_snd)) (isClosed_meets₂ hC).measurableSet).compl

theorem measurableSet_dimH_le₂ (d : ℝ) :
    MeasurableSet {c : Curve × Curve | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal d} := by
  have e : {c : Curve × Curve | dimH (c.1.finiteTrace ∩ c.2.finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal d} =
      ⋂ m : ℕ, ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
        {c : Curve × Curve | Kc m ∩ (c.1.finiteTrace ∩ c.2.finiteTrace) ⊆ cover t} ∩ {_c | N4_7Meas.Small q n t} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [show c.1.finiteTrace ∩ c.2.finiteTrace ∩ QuantumZipper.H = IGBlueprint.H ∩ (c.1.finiteTrace ∩ c.2.finiteTrace)
      from inter_comm _ _, H_inter_eq, dimH_iUnion, iSup_le_iff]
    exact forall_congr' fun m =>
      dimH_le_iff ((isCompact_Kc m).inter_right ((isClosed_finiteTrace c.1).inter (isClosed_finiteTrace c.2))) d
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => ?_
  exact (measurableSet_sub₂ (isCompact_Kc m) (isOpen_cover t)).inter (MeasurableSet.const _)

/-! ### A joint law from its rectangles -/

theorem ae_of_rect {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure (X × Y)} [IsProbabilityMeasure ν]
    {L : X → Measure Y} (hL : ∀ᵐ x ∂μ, IsProbabilityMeasure (L x))
    (h : ∀ S B, MeasurableSet S → MeasurableSet B → ν (S ×ˢ B) = ∫⁻ x in S, L x B ∂μ) {E : Set (X × Y)}
    (hE : MeasurableSet E) (ha : ∀ᵐ x ∂μ, ∀ᵐ y ∂L x, (x, y) ∈ E) : ∀ᵐ p ∂ν, p ∈ E := by
  have hν' : IsProbabilityMeasure (ν.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  obtain ⟨κ, hκ, he⟩ := N5_3Fin.exists_kernel (P := μ) (Q := (ν.map Prod.swap).fst) (L := L) (M := (ν.map Prod.swap).condKernel) hL
    (ae_of_all _ fun y => inferInstance) fun S B hS hB => by
      rw [← h S B hS hB, ← Measure.compProd_apply_prod hB hS, Measure.disintegrate,
        Measure.map_apply measurable_swap (hB.prod hS), Set.preimage_swap_prod]
  have e : ν = μ ⊗ₘ κ := Measure.ext_prod fun {S B} hS hB => by
    rw [h S B hS hB, Measure.compProd_apply_prod hS hB]
    exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun x hx => by simp only [hx]))
  rw [e]
  refine (Measure.ae_compProd_iff hE).2 ?_
  filter_upwards [he, ha] with x h1 h2
  rw [h1]; exact h2

/-! ### The exponents -/

/-- The dimension of the intersection. -/
def dI (k ρ : ℝ) : ℝ := 2 - (ρ + k / 2 + 2) * (ρ - k / 2 + 6) / (2 * k)

/-- The critical exponent of the derivative. -/
def rI (k ρ : ℝ) : ℝ := 1 / 2 - (ρ + 2) / k

theorem rsLam_rI {k ρ : ℝ} (hk : 0 < k) : rsLam k (rI k ρ) = dI k ρ := by
  unfold rsLam rI dI; field_simp; ring

theorem crit_rI {k ρ : ℝ} (hk : 0 < k) (x : ℝ) : al k ρ + rsLam k (rI k ρ + x) - gg k (rI k ρ + x) =
    1 + x * (2 - k / 2 + 2 * (ρ + 2)) - k * x ^ 2 := by
  unfold rsLam rI al gg; field_simp; ring

theorem dim_of_exponents {k ρ : ℝ} {A : Set ℂ} (hk : 0 < k) (hk4 : k < 4) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2)
    (h : ∀ n : ℕ, ∀ r, r = rI k ρ + (1 / 2 - rI k ρ) * (1 / ((n : ℝ) + 2)) → 0 ≤ r → 0 ≤ rsZeta k r → 0 < rsLam k r →
      1 < al k ρ + rsLam k r - gg k r → dimH A ≤ ENNReal.ofReal (rsLam k r)) : dimH A ≤ ENNReal.ofReal (dI k ρ) := by
  have h0 : 0 < rI k ρ := by
    unfold rI; rw [sub_pos, div_lt_iff₀ hk]; linarith
  have h1 : rI k ρ < 1 / 2 := by
    unfold rI
    have : 0 < (ρ + 2) / k := by apply div_pos <;> linarith
    linarith
  have ht : Tendsto (fun n : ℕ => rI k ρ + (1 / 2 - rI k ρ) * (1 / ((n : ℝ) + 2))) atTop (𝓝 (rI k ρ)) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using (h2.const_mul (1 / 2 - rI k ρ)).const_add (rI k ρ)
  have hc : Continuous fun r : ℝ => ENNReal.ofReal (rsLam k r) := ENNReal.continuous_ofReal.comp (by unfold rsLam; fun_prop)
  have h3 := (hc.tendsto _).comp ht
  rw [rsLam_rI hk] at h3
  refine ge_of_tendsto' h3 fun n => ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hn' : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith [n.cast_nonneg (α := ℝ)]
  set x := (1 / 2 - rI k ρ) * (1 / ((n : ℝ) + 2)) with hx
  have hx0 : 0 < x := mul_pos (by linarith) hn
  have hx1 : x ≤ (1 / 2 - rI k ρ) * (1 / 2) := mul_le_mul_of_nonneg_left hn' (by linarith)
  have hr1 : rI k ρ + x < 1 / 2 := by linarith
  have hr0 : 0 < rI k ρ + x := by linarith
  refine h n _ rfl hr0.le ?_ ?_ ?_
  · unfold rsZeta; nlinarith [mul_pos hk hr0]
  · unfold rsLam; nlinarith [mul_pos (mul_pos hk hr0) (by linarith : (0:ℝ) < 1 - (rI k ρ + x))]
  · rw [crit_rI hk]
    have h5 : k * x < ρ + 2 := by
      have : 1 / 2 - rI k ρ = (ρ + 2) / k := by unfold rI; ring
      rw [this] at hx1
      have h6 := mul_le_mul_of_nonneg_left hx1 hk.le
      have h7 : k * ((ρ + 2) / k * (1 / 2)) = (ρ + 2) / 2 := by field_simp
      linarith
    nlinarith [mul_pos hx0 (by linarith : (0:ℝ) < ρ + 2 - k * x), mul_pos hx0 (by linarith : (0:ℝ) < 2 - k / 2),
      mul_pos hx0 (by linarith : (0:ℝ) < ρ + 2)]

/-! ### The legal pair -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The upper bound for a legal pair.** -/
theorem upper_legal {κ ρ θ₁ θ₂ : ℝ} {b : Steps} {h : Ω → HField} {ηR ηL : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞} {w : Word}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hρ : -2 < ρ) (hρ₃ : ρ < κ / 2 - 2) (hθ : (θ₂ - θ₁) * QuantumZipper.chiC κ = lam κ * (ρ + 2))
    (hw : w.legal) (ht : (YuWays.tildeWord w ρ).legal) (cL : ∀ s r, 0 ≤ r → (b.word κ 0 θ₂).cum s r = w.cum s r)
    (cR : ∀ s r, 0 ≤ r → (b.word κ 0 θ₁).cum s r = (YuWays.tildeWord w ρ).cum s r)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hR : IsFlowLine κ b.value b.changes 0 θ₁ P h ηR ζR)
    (hL : IsFlowLine κ b.value b.changes 0 θ₂ P h ηL ζL) (mL : AEMeasurable (fun ω => completedTrace (ηL ω) (ζL ω)) P)
    (mR : AEMeasurable (fun ω => completedTrace (ηR ω) (ζR ω)) P) :
    ∀ᵐ ω ∂P, dimH ((completedTrace (ηL ω) (ζL ω)).finiteTrace ∩ (completedTrace (ηR ω) (ζR ω)).finiteTrace ∩
      QuantumZipper.H) ≤ ENNReal.ofReal (dI κ ρ) := by
  have hord : ordinary κ := ⟨hκ, hκ4.le⟩
  have hwr := N5_2.ready_of_legal hw
  have hpr : IsProbabilityMeasure (chordal κ w) := StageLaw.isProbabilityMeasure_chordal hκ hw.1
  have hH := N5_3Fin.exists_holder hord hw ht hρ .right
  have hG := N5_3Fin.legal_good hord hw
  have mm := mL.prodMk mR
  have hpν : IsProbabilityMeasure (P.map fun ω => (completedTrace (ηL ω) (ζL ω), completedTrace (ηR ω) (ζR ω))) :=
    (Measure.isProbabilityMeasure_map_iff mm).2 inferInstance
  refine (ae_all_iff.2 fun n : ℕ => ?_).mono fun ω h1 => dim_of_exponents hκ hκ4 hρ hρ₃ h1
  by_cases hr : 0 ≤ rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2)) ∧ 0 ≤ rsZeta κ (rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2))) ∧
      0 < rsLam κ (rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2))) ∧ 1 < al κ ρ + rsLam κ (rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2))) - gg κ (rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2)))
  swap
  · exact ae_of_all _ fun ω r e h1 h2 h3 h4 => (hr ⟨e ▸ h1, e ▸ h2, e ▸ h3, e ▸ h4⟩).elim
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have key := ae_of_rect (μ := chordal κ w) (L := holderDraw κ (YuWays.tildeWord w ρ) .right ρ) (hH.mono fun c hc => hc.1)
    (fun S B hS hB => by
      rw [Measure.map_apply_of_aemeasurable mm (hS.prod hB)]
      exact (ExtYu.lines_joint hκ hκ4 hb hρ hθ hw ht cL cR hh hR hL hB).2 S hS)
    (measurableSet_dimH_le₂ (rsLam κ (rI κ ρ + (1 / 2 - rI κ ρ) * (1 / ((n : ℝ) + 2))))) (by
      filter_upwards [hH, hG, chordal_drv hκ hκ4.le hwr hw h1 h2 h3 h4] with c c1 c2 ⟨w', η, c3, c4⟩
      exact upper_given hκ hκ4.le hρ (by linarith) hρ₃ h3 c2 c3 c4 ht c1)
  filter_upwards [ae_of_ae_map mm key] with ω h5 r e _ _ _ _
  rw [e]; exact h5

end IGBlueprint.Lib.ExtMillerWu
