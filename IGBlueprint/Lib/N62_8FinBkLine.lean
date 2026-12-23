import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N62_8FinBkEx
import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N27_4Fin

/-!
# Node 62.8: the flow line heights on gate lines

`ae_line_stage`: a line of step data is the path of a regular stage, and its field has all its boundary heights at rational
times. `ae_line_banked`: it has the flow line heights on every gate arc. `banked_gate`: the same at a visit which is carried
by a gate chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin

variable {k : ℝ}

/-- The field of a line, seen from its root. -/
def fromRoot (k x θ : ℝ) (h : HField) : HField := pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h

theorem ae_line_stage (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, ∃ (X : Stage) (τ : ℝ → ℝ≥0), Reg (b.word k x θ) X ∧
      (∀ (j : ℚ) (t : ℝ≥0), (j : ℝ).toNNReal = t → 0 < t → (t : ℝ≥0∞) < X.life →
        Reads k (X.reword (b.word k x θ) t) (X.active k (fromRoot k x θ h) t)) ∧
      Rides (boundaryPassage k θ (b.line k x θ h)) (fun t => X.η t + x) X.life τ := by
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, hlaw', hae⟩ := N5_2Fin.flow_stage hk.1 hF
  have a1 := ae_reads hk.1 hw.1
  rw [← hlaw.2] at a1
  have a2 := N40_1Fin.ae_reg hk hw
  rw [← hlaw'.2] at a2
  filter_upwards [ae_of_ae_map hlaw.1 a1, ae_of_ae_map hlaw'.1 a2, hae, line_facts hk hb hw hF]
    with h h1 h2 ⟨_, _, h3, h4, _⟩ ⟨⟨τ, R⟩, _, _⟩
  have he : fromRoot k x θ h = h' h := translate_eq (hT h)
  refine ⟨X h, τ, h2.1, fun j t hj ht0 ht => by rw [he]; exact h1 j t hj ht0 ht, ?_⟩
  have h5 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ h → (X h).η t + x = Γ h t := fun t ht => by rw [h4 t ht.le]; ring
  rw [h3]
  exact ⟨R.I, R.mono, R.cont, R.zero, R.lt, R.surj, fun u hu => (R.pos u hu).trans (h5 _ (R.lt u hu)).symm,
    R.path.congr fun t ht => h5 t ht, fun s hs t ht hst => R.inj hs ht (by
      have h6 : (X h).η s + x = (X h).η t + x := hst
      rwa [h5 s hs, h5 t ht] at h6), R.sec, R.start⟩

/-- A passage moved by a real number and with offset zero. -/
def movedBy (p : Passage) (x : ℝ) : Passage := ⟨p.I, fun u => p.pos u - x, p.arg, 0⟩

/-- **The flow line heights of a line.** -/
theorem line_banked {b : Steps} {x θ : ℝ} {h : HField} (hw : (b.word k x θ).ready) {X : Stage} {τ : ℝ → ℝ≥0}
    (hX : Reg (b.word k x θ) X)
    (hR : ∀ (j : ℚ) (t : ℝ≥0), (j : ℝ).toNNReal = t → 0 < t → (t : ℝ≥0∞) < X.life →
      Reads k (X.reword (b.word k x θ) t) (X.active k (fromRoot k x θ h) t))
    (R : Rides (boundaryPassage k θ (b.line k x θ h)) (fun t => X.η t + x) X.life τ) {u : ℝ}
    (hu : (boundaryPassage k θ (b.line k x θ h)).gateArc u) :
    Banked k h (boundaryPassage k θ (b.line k x θ h)) u := by
  set p := boundaryPassage k θ (b.line k x θ h) with hp
  obtain ⟨S, hS1, hS2, hS3⟩ := R.arc_up hu
  obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn (show (τ u : ℝ) < S from NNReal.coe_lt_coe.2 hS1)
  set t := (j : ℝ).toNNReal with ht
  have hj0 : (0 : ℝ) < j := (NNReal.coe_nonneg _).trans_lt hj1
  have htj : (t : ℝ) = j := Real.coe_toNNReal _ hj0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hj0
  have htS : t < S := NNReal.coe_lt_coe.1 (htj ▸ hj2)
  have htl : (t : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 htS).trans hS2
  obtain ⟨u₁, hu₁, hτu⟩ := R.surj t htl
  have huu : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2.1⟩
  have hlt : u < u₁ := (R.mono.lt_iff_lt huu hu₁).1 (by rw [hτu]; exact NNReal.coe_lt_coe.1 (htj ▸ hj1))
  have hu₁0 : 0 < u₁ := hu.1.trans hlt
  have hsub : Icc 0 u₁ ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hu₁.2⟩
  have h0 : X.η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hX.gen
    simpa using h0
  have hp0 : p.pos 0 = x := by
    rw [R.pos 0 ⟨le_rfl, one_pos⟩, R.zero]
    show X.η 0 + _ = _
    rw [h0, zero_add]
  -- the line seen from its root
  have key : Banked k (fromRoot k x θ h) (movedBy p x) u := by
    refine reg_banked hw.1 hX ht0 htl.le (fun s hs => ?_) (hR j t rfl ht0 htl) (φ := fun s => (τ s : ℝ)) hu₁0
      (NNReal.continuous_coe.comp_continuousOn (R.cont.mono hsub))
      (fun s hs r hr hsr => NNReal.coe_lt_coe.2 (R.mono (hsub hs) (hsub hr) hsr)) (by simp only [R.zero]; rfl)
      (by simp only [hτu]) (fun s hs => ?_) ?_ (fun s hs => ?_) rfl ⟨hu.1, hlt⟩
    · have := hS3 s ⟨hs.1, hs.2.trans htS.le⟩
      have h1 : 0 < (X.η s + (x : ℂ)).im := this
      simpa using h1
    · show p.pos s - x = X.η (τ s : ℝ).toNNReal
      rw [Real.toNNReal_coe, R.pos s (hsub hs)]; exact add_sub_cancel_right _ _
    · have h1 := R.sec
      refine ⟨h1.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩, fun q hq => ?_⟩
      have h2 := h1.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
      show ArgOf (p.arg q.1 q.2) (p.pos q.2 - x - (p.pos q.1 - x))
      rw [sub_sub_sub_cancel_right]; exact h2
    · show p.arg 0 s = (p.pos s - x).arg
      rw [R.start s ⟨hs.1, hs.2.trans_lt hu₁.2⟩, hp0]
  -- the translation
  have hW : MapsTo (fun z : ℂ => z + x) (points hWin) (points hWin) := fun z hz => by
    have h1 : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h1
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + x) (points hWin) := by fun_prop
  have hi : InjOn (fun z : ℂ => z + x) (points hWin) := fun z _ w _ hzw => add_right_cancel hzw
  have hup : ∀ s ∈ Ioo 0 u₁, p.pos s ∈ H := fun s hs => by
    rw [R.pos s (hsub ⟨hs.1.le, hs.2.le⟩)]
    refine hS3 _ ⟨?_, ?_⟩
    · have := R.mono ⟨le_rfl, one_pos⟩ (hsub ⟨hs.1.le, hs.2.le⟩) hs.1
      rwa [R.zero] at this
    · have := R.mono (hsub ⟨hs.1.le, hs.2.le⟩) hu₁ hs.2
      rw [hτu] at this; exact this.le.trans htS.le
  refine banked_carry (V := hWin) (W := hWin) (f := fun z => z + x) (T := fun _ _ => 0) (β := fun _ => 0) (c := θ * chi k)
    (v := movedBy p x) (u := u) (I := Ioo 0 u₁) (t := id) le_rfl hd hi hW continuousOn_const ?_
    (fun z _ => tendsto_const_nhds) ?_ ?_ (Ioo_mem_nhds hu.1 hlt) rfl key
  · refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    rw [add_sub_add_right_eq_sub, div_self (sub_ne_zero.2 hzw.symm)]
    have := argOf_of_pos one_pos
    rwa [Complex.ofReal_one] at this
  · have h1 : restrictField hWin (fromRoot k x θ h) = fromRoot k x θ h := N21_2.restrictField_self _
    rw [h1]
    have h2 := N21_2Fin.pullAdd_shift hd hi hW (g := fun z => -chi k * 0) (g' := fun _ => θ * chi k) continuousOn_const 0
      (-(θ * chi k)) (fun z _ => by dsimp only; ring) h
    rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h2
    exact h2
  · refine ⟨fun s hs => ⟨hs.1, hs.2.trans hu₁.2⟩, fun s hs => ?_, strictMonoOn_id, continuousOn_id, fun s hs => ⟨?_, ?_⟩,
      fun s _ r _ _ => ?_⟩
    · show s ∈ p.I
      exact ⟨hs.1, hs.2.trans hu₁.2⟩
    · have h1 : 0 < (p.pos s).im := hup s hs
      show 0 < (p.pos s - x).im
      simpa using h1
    · exact sub_add_cancel _ _
    · show -θ * chi k + θ * chi k + chi k * p.arg s r = 0 + chi k * (p.arg s r + 0)
      ring

theorem ae_line_banked (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ u, (boundaryPassage k θ (b.line k x θ h)).gateArc u →
      Banked k h (boundaryPassage k θ (b.line k x θ h)) u := by
  have := N42_1Fin.prob_law hk hb
  filter_upwards [ae_line_stage hk hb hw] with h ⟨X, τ, h1, h2, h3⟩ u hu
  exact line_banked hw h1 h2 h3 hu

end IGBlueprint.Lib.N62_8Fin
