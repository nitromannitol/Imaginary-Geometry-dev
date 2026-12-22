import IGBlueprint.Lib.N27_5FinHRVal
import IGBlueprint.Lib.N27_5FinConC
import IGBlueprint.Lib.N27_5FinConE

/-!
# Node 27.5, the conic side: the field of the chord and the field on the sheet

`log_turn`: the logarithm of a tip chart is the one of the sheet, moved by the deck index at the tip. `field_match`: the
field of the matched chord is the field `sheetF` read in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (capOf mapOf capOf_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs phys Lg zet contAt_S0 zero_mem_S0)

variable {e : PlaneRay} {T s : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {l : Sheet} {B : Window}
  {m : ℤ} {p : Seed}

/-- **The logarithm of a tip chart and the one of the sheet.** -/
theorem log_turn (C : Tip (e.trace s) o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (ho : o.a.w = -e.U s)
    (hg : e.geometricTo T) (hs : s ≤ T) (hl : l.over B) (hB : ∀ u ∈ H, chartMap e s o G u + l.z ∈ points B)
    (hmem : e.η s + l.z ∈ points B) (hmk : l.log (e.η s + l.z) = deck m (e.tipLog s)) :
    ∀ u ∈ H, phiL (e.trace s) ℓ₁ u = l.log (chartMap e s o G u + l.z) + (-m : ℤ) * (2 * π * Complex.I) := by
  have hA := C.aC_lift L
  have hΛ : ContinuousOn (fun u => l.log (chartMap e s o G u + l.z)) H :=
    hl.1.continuousOn.comp (C.phys_diff.continuousOn.add continuousOn_const) hB
  obtain ⟨n₁, n₂, -, h2⟩ := N27_5FinHR.turns C L (Φ := chartMap e s o G) (fun _ _ => rfl) hA hΛ fun u hu => by
    rw [hl.2 _ (hB u hu), add_sub_cancel_right]
  have hne : e.η s ≠ 0 := fun h => by
    have h1 := hl.2 _ hmem
    rw [add_sub_cancel_right, h] at h1; exact Complex.exp_ne_zero _ h1
  have hat : e.atTip s := (hg.2.2.2 s hs).2.1
  have hzet : Tendsto (zet ℓ₁) (𝓝[H] 0) (𝓝[H] (o.a.w : ℂ)) := by
    have hz0 : zet ℓ₁ 0 = (o.a.w : ℂ) := by
      unfold zet; rw [L.n1]; linear_combination (-(o.a.w : ℂ)) * Complex.I_sq
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => C.zet_mem L hz⟩
    have := (contAt_S0 L.zet_diff (zero_mem_S0 C.chart.pos)).tendsto
    rw [hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (phiL (e.trace s) ℓ₁) (𝓝[H] 0) (𝓝 (e.tipLog s)) := by
    have h3 := N27_1Fin.tipLg_lim hat hne
    have h4 : Tendsto (Lg (capOf (e.trace s)) (mapOf (e.trace s))) (𝓝[H] (o.a.w : ℂ)) (𝓝 (e.tipLog s)) := by
      rw [capOf_trace hg hs, mapOf_trace hg hs, ho]; exact h3
    exact h4.comp hzet
  have t2 : Tendsto (chartMap e s o G) (𝓝[H] 0) (𝓝 (e.η s)) := by
    have h3 := (Complex.continuous_exp.tendsto _).comp t1
    rw [N29_1.exp_tipLog hat hne] at h3
    exact h3.congr' (eventually_mem_nhdsWithin.mono fun u hu => C.exp_phiL L hu)
  have t3 : Tendsto (fun u => l.log (chartMap e s o G u + l.z)) (𝓝[H] 0) (𝓝 (l.log (e.η s + l.z))) :=
    ((hl.1.continuousOn.continuousAt (B.isOpen.mem_nhds hmem)).tendsto).comp (t2.add_const _)
  have hNe : (𝓝[H] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : closure H = {z : ℂ | 0 ≤ z.im} := by
      show closure {z : ℂ | 0 < z.im} = _
      exact Complex.closure_setOfPred_lt_im 0
    rw [this]; show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have t4 := t1.sub t3
  have t5 : Tendsto (fun u => phiL (e.trace s) ℓ₁ u - l.log (chartMap e s o G u + l.z)) (𝓝[H] 0)
      (𝓝 (n₂ * (2 * π * Complex.I))) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu => by
      show _ = phiL (e.trace s) ℓ₁ u - l.log (chartMap e s o G u + l.z)
      rw [h2 u hu]; ring)
  have h5 := tendsto_nhds_unique t5 t4
  intro u hu
  rw [h2 u hu, h5, hmk]
  simp only [deck, fullTurn]
  push_cast
  ring

/-- The additive term of the chart on the sheet. -/
theorem tmG_sheet {K : Set ℂ} {u w : ℂ}
    (h : phiL K ℓ₁ u = l.log w + (-m : ℤ) * (2 * π * Complex.I)) :
    tmG p K ℓ₁ ℓ₂ ℓ₃ u = l.insertion p w + m * p.r + -chi p.q * (aC K ℓ₁ ℓ₂ ℓ₃ u + m * fullTurn) := by
  have hr : p.r = (p.A + p.σ) * fullTurn := by
    have : fullTurn ≠ 0 := by unfold fullTurn; positivity
    unfold Seed.A; field_simp; ring
  have hσ : p.σ = chi p.q := rfl
  have h1 : (phiL K ℓ₁ u).im = (l.log w).im - m * fullTurn := by
    rw [h]; simp [fullTurn]; ring
  have h2 : (phiL K ℓ₁ u).re = (l.log w).re := by rw [h]; simp
  unfold tmG Sheet.insertion
  rw [h1, h2, hr, hσ]
  ring

/-- A field with a continuous function added. -/
theorem add_regular {O U : Window} (hO : O ≤ U) {g : ℂ → ℝ} (hg : ContinuousOn g (points O)) (h : Fld U) :
    restrictField O h + regular O g = pullAdd O (fun z => z) g h := by
  refine N25_2.fld_ext fun φ => ?_
  have hp : N21_2Fin.IsPush (fun z => z) O φ (asTest U φ) := by
    refine ⟨fun y hy => ?_, fun z _ => ?_⟩
    · rw [N4_7.asTest_apply hO]; exact φ.zero_on_compl fun h => hy ⟨y, h, rfl⟩
    · rw [N4_7.asTest_apply hO]; simp
  refine Eq.trans ?_ (hp.apply differentiableOn_id (injOn_id _) (fun _ hz => hO hz) hg h).symm
  show restrictField O h φ + regular O g φ = _
  rw [N2_3R.restrictField_apply hO, N25_2.regular_apply (hg.locallyIntegrableOn O.isOpen.measurableSet)]

/-- The field on the sheet as a field read once. -/
theorem sheetF_eq (hl : l.over B) {W : Window} (hBW : ∀ w ∈ points B, w - l.z ∈ points W) (f : Fld W) :
    sheetF p l m B f = pullAdd B (fun w => w + -l.z) (fun w => l.insertion p w + m * p.r) f := by
  have hc := N28_2Fin.continuousOn_insertion hl p
  have hm : MapsTo (fun w => w + -l.z) (points B) (points W) := fun w hw => by
    have := hBW w hw; rwa [sub_eq_add_neg] at this
  have dm : DifferentiableOn ℂ (fun w => w + -l.z) (points B) := (differentiable_id.add_const _).differentiableOn
  have im : InjOn (fun w => w + -l.z) (points B) := (add_left_injective _).injOn
  unfold sheetF
  set f₀ : Fld B := moveField B (-l.z) 0 f with hf₀
  have h1 : l.field B p f₀ = pullAdd B (fun z => z) (l.insertion p) f₀ := N27_5FinHR.field_eq le_rfl hl p f₀
  have h2 : l.field B p f₀ + regular B (fun _ => m * p.r) =
      pullAdd B (fun z => z) (fun _ => m * p.r) (l.field B p f₀) := by
    rw [← add_regular le_rfl continuousOn_const, N28_2Fin.restrict_self]
  have h3 : pullAdd B (fun z => z) (fun _ => m * p.r) (pullAdd B (fun z => z) (l.insertion p) f₀) =
      pullAdd B (fun z => z) (fun w => l.insertion p w + m * p.r) f₀ :=
    N4_6FieldCompose.pullAdd_comp (f := fun z => z) (g := fun z => z) differentiableOn_id (injOn_id _)
      (fun _ hz => hz) hc differentiableOn_id (injOn_id _) (fun _ hz => hz) continuousOn_const f₀
  have h4 : pullAdd B (fun z => z) (fun w => l.insertion p w + m * p.r) (pullAdd B (fun w => w + -l.z) (fun _ => 0) f)
      = pullAdd B (fun w => w + -l.z) (fun w => 0 + (l.insertion p w + m * p.r)) f :=
    N4_6FieldCompose.pullAdd_comp (g := fun z => z) dm im hm continuousOn_const differentiableOn_id (injOn_id _)
      (fun _ hz => hz) (hc.add continuousOn_const) f
  rw [h2, h1, h3, hf₀]
  exact h4.trans (N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun w _ => zero_add _)

/-- **The field of the matched chord on the sheet.** -/
theorem field_match {U : Window} {a D : ℝ} (C : Tip (e.trace s) o G k₀ δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (hl : l.over B)
    (hlog : ∀ u ∈ H, phiL (e.trace s) ℓ₁ u = l.log (chartMap e s o G u + l.z) + (-m : ℤ) * (2 * π * Complex.I))
    (hB : ∀ u ∈ H, chartMap e s o G u + l.z ∈ points B) {W : Window} (hWU : W ≤ U)
    (hBW : ∀ w ∈ points B, w - l.z ∈ points W) {h : Fld U} {g : HField}
    (hM : restrictField (mid a D) g = pullAdd (mid a D) (chartMap e s o G) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) h)
    {O : Window} (hO : points O ⊆ points (mid a D)) :
    restrictField O g = pullAdd O (fun u => chartMap e s o G u + l.z)
      (fun v => -chi p.q * (aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn)) (sheetF p l m B (restrictField W h)) := by
  have hMH : ∀ u ∈ points (mid a D), u ∈ H := fun u hu => mid_up hu
  have hOH : points O ⊆ H := fun u hu => hMH u (hO hu)
  have hMle : mid a D ≤ hWin := N27_5FinHR.mid_le a D
  have dΦ : DifferentiableOn ℂ (chartMap e s o G) H := C.phys_diff
  have iΦ : InjOn (chartMap e s o G) H := C.phys_inj
  have ht : ContinuousOn (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) H := N27_5FinHR.tmG_contH C L p
  have hc := N28_2Fin.continuousOn_insertion hl p
  have hAc := (C.aC_lift L).1
  have mW : MapsTo (chartMap e s o G) H (points W) := fun u hu => by
    have := hBW _ (hB u hu); rwa [add_sub_cancel_right] at this
  -- the left side
  have e1 : restrictField O g = pullAdd O (chartMap e s o G) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) h := by
    rw [← N28_2Fin.restrict_restrict (B := O) (O := mid a D) hO hMle g, hM]
    exact N27_5FinHR.restrict_pull hO (dΦ.mono hMH) (iΦ.mono hMH) (fun u hu => hWU (mW (hMH u hu))) (ht.mono hMH) h
  have e2 : pullAdd O (chartMap e s o G) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) h =
      pullAdd O (chartMap e s o G) (tmG p (e.trace s) ℓ₁ ℓ₂ ℓ₃) (restrictField W h) := by
    rw [← N27_3Fin.pullAdd_self hWU, N4_6FieldCompose.pullAdd_comp (f := fun z => z) (a := fun _ => 0)
      differentiableOn_id (injOn_id _) (fun _ hz => hWU hz) continuousOn_const (dΦ.mono hOH) (iΦ.mono hOH)
      (mW.mono_left hOH) (ht.mono hOH)]
    exact (N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun _ _ => zero_add _).symm
  -- the right side
  have hm : MapsTo (fun w => w + -l.z) (points B) (points W) := fun w hw => by
    have := hBW w hw; rwa [sub_eq_add_neg] at this
  have e3 := N4_6FieldCompose.pullAdd_comp (W := O) (f := fun w => w + -l.z)
    (a := fun w => l.insertion p w + m * p.r) (g := fun u => chartMap e s o G u + l.z)
    (b := fun v => -chi p.q * (aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn))
    (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn hm (hc.add continuousOn_const)
    ((dΦ.mono hOH).add_const _) (fun u hu v hv h => iΦ (hOH hu) (hOH hv) (add_right_cancel h))
    (fun u hu => hB u (hOH hu)) (continuousOn_const.mul ((hAc.mono hOH).add continuousOn_const))
    (restrictField W h)
  rw [e1, e2, sheetF_eq hl hBW, e3]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) fun u hu => ?_
  · show _ = chartMap e s o G u + l.z + -l.z; ring
  · exact tmG_sheet (hlog u (hOH hu))

end IGBlueprint.Lib.N27_5Fin
