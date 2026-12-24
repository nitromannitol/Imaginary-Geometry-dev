import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.QuotientField
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N62_8FinBkLine

/-!
# The flow line heights of a boundary line at all times off the real line

Also after the line has touched the real line. The heights are those of the held stage, restarted after the last touch,
seen from the start of the line and moved back by the translation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N42_1Fin

/-- The boundary line has flow line heights at every interior time at which it is in the
half-plane. -/
theorem line_banked_everywhere (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∈ H →
      Banked k h (boundaryPassage k θ (b.line k x θ h)) r := by
  have := prob_law hk hb
  obtain ⟨S, hS, hR⟩ := exists_read_carrier hk.1
  obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, hlaw', hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have a1 := ae_timeCarrier hk.1 hw.1 hS.1 hS.2.2
  rw [← hlaw.2] at a1
  have a2 := IGBlueprint.Lib.N40_1Fin.ae_reg hk hw
  rw [← hlaw'.2] at a2
  filter_upwards [ae_of_ae_map hlaw.1 a1, ae_of_ae_map hlaw'.1 a2, hae, line_facts hk hb hw hF]
    with h h1 h2 ⟨_, _, h3, h4, _⟩ ⟨⟨τ, R⟩, _, _⟩
  have he : fromRoot k x θ h = h' h := translate_eq (hT h)
  have hX : Reg (b.word k x θ) (X h) := h2.1
  have h1' : (b.word k x θ, (X h, fromRoot k x θ h)) ∈ timeCarrier k S := by rw [he]; exact h1
  have h5 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ h → (X h).η t + x = Γ h t := fun t ht => by rw [h4 t ht.le]; ring
  -- the clock of the line, read on the stage
  have R' : Rides (boundaryPassage k θ (b.line k x θ h)) (fun t => (X h).η t + x) (X h).life τ := by
    rw [h3]
    exact ⟨R.I, R.mono, R.cont, R.zero, R.lt, R.surj, fun u hu => (R.pos u hu).trans (h5 _ (R.lt u hu)).symm,
      R.path.congr fun t ht => h5 t ht, fun s hs t ht hst => R.inj hs ht (by
        have h6 : (X h).η s + x = (X h).η t + x := hst
        rwa [h5 s hs, h5 t ht] at h6), R.sec, R.start⟩
  intro r hr hrH
  set p := boundaryPassage k θ (b.line k x θ h) with hp
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  have h0 : (X h).η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hX.gen
    simpa using h0
  have hp0 : p.pos 0 = x := by
    rw [R'.pos 0 ⟨le_rfl, one_pos⟩, R'.zero]
    show (X h).η 0 + _ = _
    rw [h0, zero_add]
  have hτ0 : 0 < τ r := by
    have := R'.mono ⟨le_rfl, one_pos⟩ hr' hr.1
    rwa [R'.zero] at this
  -- the line seen from its root
  have A : Rides (movedBy p x) (X h).η (X h).life τ := by
    refine ⟨R'.I, R'.mono, R'.cont, R'.zero, R'.lt, R'.surj, fun u hu => ?_, hX.cont.continuousOn,
      hX.inj.mono fun t (ht : (t : ℝ≥0∞) < (X h).life) => le_of_lt ht, ?_, fun s hs => ?_⟩
    · show p.pos u - x = (X h).η (τ u)
      rw [R'.pos u hu]; exact add_sub_cancel_right _ _
    · have h6 := R'.sec
      refine ⟨h6.1, fun q hq => ?_⟩
      show ArgOf (p.arg q.1 q.2) (p.pos q.2 - x - (p.pos q.1 - x))
      rw [sub_sub_sub_cancel_right]; exact h6.2 q hq
    · show p.arg 0 s = (p.pos s - x - (p.pos 0 - x)).arg
      rw [sub_sub_sub_cancel_right]; exact R'.start s hs
  have hrX : (X h).η (τ r) ∈ H := by
    have h6 : 0 < (p.pos r).im := hrH
    rw [R'.pos r hr'] at h6
    show 0 < ((X h).η (τ r)).im
    simpa using h6
  -- a neighbourhood in the half-plane
  have n1 : (X h).η ⁻¹' H ∈ 𝓝 (τ r) := hX.cont.continuousAt (QuantumZipper.isOpen_H.mem_nhds hrX)
  obtain ⟨a, c, hac, n2⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hτ0⟩ ⟨τ r + 1, lt_add_one _⟩).1 n1
  obtain ⟨j, j1, j2⟩ := rat_between (max_lt hac.1 hτ0)
  obtain ⟨c', c1, c2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (R'.lt r hr')
  obtain ⟨i, i1, i2⟩ := rat_between (lt_min hac.2 (ENNReal.coe_lt_coe.1 c1))
  have hq0 : 0 < (j : ℝ).toNNReal := (le_max_right _ _).trans_lt j1
  have hql : (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < (X h).life := (ENNReal.coe_lt_coe.2 j2).trans (R'.lt r hr')
  have hTl : (((i : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < (X h).life :=
    (ENNReal.coe_lt_coe.2 (i2.trans_le (min_le_right _ _))).trans c2
  have hup : ∀ s : ℝ≥0, (j : ℝ).toNNReal < s → s ≤ (i : ℝ).toNNReal → (X h).η s ∈ H := fun s hs hsT =>
    n2 ⟨(le_max_left _ _).trans_lt (j1.trans hs), hsT.trans_lt (i2.trans_le (min_le_left _ _))⟩
  obtain ⟨Rs, ho, hbr⟩ := later_facts hX hS.2.1 h1' rfl hq0 hql
  have key : Banked k (fromRoot k x θ h) (movedBy p x) r :=
    stage_banked hX Rs hbr ho A rfl hTl (hR _ (timeCarrier_at h1' rfl (hτ0.trans i1) hTl)) hup hr j2 i1
  -- an interval of times of the line in the half-plane
  obtain ⟨u₁, hu₁, hτu⟩ := A.surj (i : ℝ).toNNReal hTl
  have hru : r < u₁ := (R'.mono.lt_iff_lt hr' hu₁).1 (by rw [hτu]; exact i1)
  obtain ⟨u₀, hu₀, hτu₀⟩ := A.surj (j : ℝ).toNNReal hql
  have hur : u₀ < r := (R'.mono.lt_iff_lt hu₀ hr').1 (by rw [hτu₀]; exact j2)
  have hsub : ∀ s ∈ Ioo u₀ u₁, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨hu₀.1.trans_lt hs.1, hs.2.trans hu₁.2⟩
  have hup' : ∀ s ∈ Ioo u₀ u₁, p.pos s ∈ H := fun s hs => by
    have hs' : s ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (hsub s hs)
    have h6 : (X h).η (τ s) ∈ H := by
      refine hup _ ?_ ?_
      · have := R'.mono hu₀ hs' hs.1
        rwa [hτu₀] at this
      · have := R'.mono hs' hu₁ hs.2
        rw [hτu] at this; exact this.le
    show 0 < (p.pos s).im
    rw [R'.pos s hs']
    have h7 : 0 < ((X h).η (τ s)).im := h6
    simpa using h7
  -- the translation
  have hW : MapsTo (fun z : ℂ => z + x) (points hWin) (points hWin) := fun z hz => by
    have h6 : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h6
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + x) (points hWin) := by fun_prop
  have hi : InjOn (fun z : ℂ => z + x) (points hWin) := fun z _ w _ hzw => add_right_cancel hzw
  refine banked_carry (V := hWin) (W := hWin) (f := fun z => z + x) (T := fun _ _ => 0) (β := fun _ => 0)
    (c := θ * chi k) (v := movedBy p x) (u := r) (I := Ioo u₀ u₁) (t := id) le_rfl hd hi hW continuousOn_const ?_
    (fun z _ => tendsto_const_nhds) ?_ ?_ (Ioo_mem_nhds hur hru) rfl key
  · refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    rw [add_sub_add_right_eq_sub, div_self (sub_ne_zero.2 hzw.symm)]
    have := argOf_of_pos one_pos
    rwa [Complex.ofReal_one] at this
  · have h6 : restrictField hWin (fromRoot k x θ h) = fromRoot k x θ h := IGBlueprint.Lib.N21_2.restrictField_self _
    rw [h6]
    have h7 := IGBlueprint.Lib.N21_2Fin.pullAdd_shift hd hi hW (g := fun z => -chi k * 0) (g' := fun _ => θ * chi k)
      continuousOn_const 0 (-(θ * chi k)) (fun z _ => by dsimp only; ring) h
    rw [IGBlueprint.Lib.N25_2Pin.shift_zero, zero_sub, neg_neg] at h7
    exact h7
  · have hI : p.I = Ioo 0 1 := R'.I
    refine ⟨fun s hs => by rw [hI]; exact hsub s hs, fun s hs => ?_, strictMonoOn_id, continuousOn_id,
      fun s hs => ⟨?_, ?_⟩, fun s _ t _ _ => ?_⟩
    · show s ∈ p.I
      rw [hI]; exact hsub s hs
    · have h6 : 0 < (p.pos s).im := hup' s hs
      show 0 < (p.pos s - x).im
      simpa using h6
    · exact sub_add_cancel _ _
    · show -θ * chi k + θ * chi k + chi k * p.arg s t = 0 + chi k * (p.arg s t + 0)
      ring

end IGBlueprint.PrintedIV
