import IGBlueprint.Lib.PrintedP4LineBanked
import IGBlueprint.Lib.PrintedP4LineRealB

/-!
# The flow line heights of a boundary line where it touches the real line

A side chart at such a point lies in the component of the complement of the path that reaches infinity. At a slightly
later time of the stage the boundary of the half-plane there is a boundary arc of that component, the reading rule of
the stage gives the heights on it, and they are moved to the chart through the conformal germ. The constant is fixed by
the height at a nearby time at which the path is in the half-plane. The heights at all interior times of the path of a
stage follow in this way; the assumption that the line is on the real line is not used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N42_1Fin

namespace IGBlueprint.PrintedIV

/-- The boundary line has flow line heights also at the interior times at which it is on the real line. -/
theorem line_banked_real (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∉ H →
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
  intro r hr _
  set p := boundaryPassage k θ (b.line k x θ h) with hp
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
  have key : Banked k (fromRoot k x θ h) (movedBy p x) r :=
    IGBlueprint.Lib.P4LineReal.banked_all hX hw.1 hS.2.1 hR h1' A rfl hr
  -- back to the start of the line
  intro σ rr Φ L α ρ sc hΦ
  set Ψ : ℂ → ℂ := fun z => Φ z - x with hΨ
  have hΨm : MapsTo Ψ (halfDisk rr) (points hWin) := fun z hz => by
    have h6 : 0 < (Φ z).im := hΦ hz
    show 0 < (Φ z - (x : ℂ)).im
    simpa using h6
  have sc' : SideChart (movedBy p x) σ r rr Ψ L α ρ := by
    refine ⟨sc.pos, sc.cont.sub continuousOn_const, fun z hz v hv h => sc.inj hz hv (sub_left_injective h),
      sc.diff.sub_const _, ⟨sc.pair.1, fun z hz v hv hzv => ?_⟩, sc.diag, sc.at_, sc.time, sc.mono, fun t ht => ?_⟩
    · have h6 := sc.pair.2 z hz v hv hzv
      simp only [hΨ, sub_sub_sub_cancel_right]; exact h6
    · refine ⟨(sc.mem t ht).1, ?_⟩
      show Φ t - x = p.pos (ρ t) - x
      rw [(sc.mem t ht).2]
  obtain ⟨r', hr', hB⟩ := key σ rr Ψ L α ρ sc' hΨm
  refine ⟨r', hr', fun s hs t ht hst => ?_⟩
  have hv := hB s hs t ht hst
  have hsub : halfDisk r' ⊆ halfDisk rr := IGBlueprint.Lib.P4LineReal.half_mono' hr'.2
  have hαc : ContinuousOn α (halfDisk rr) := diag_cont (half_convex rr) (half_open rr)
    (half_nonempty sc.pos) sc.diff (sc.inj.mono half_base) (pairLift_mono sc.pair half_base)
    sc.diag
  have hW : MapsTo (fun z : ℂ => z + x) (points hWin) (points hWin) := fun z hz => by
    have h6 : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h6
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + x) (points hWin) := by fun_prop
  have hi : InjOn (fun z : ℂ => z + x) (points hWin) := fun z _ v _ h => add_right_cancel h
  have hf : restrictField hWin (fromRoot k x θ h) =
      shift (coordField hWin (fun z => z + x) (fun _ => 0) (chi k) h) (θ * chi k) := by
    have h6 : restrictField hWin (fromRoot k x θ h) = fromRoot k x θ h := IGBlueprint.Lib.N21_2.restrictField_self _
    rw [h6]
    have h7 := IGBlueprint.Lib.N21_2Fin.pullAdd_shift hd hi hW (g := fun z => -chi k * 0) (g' := fun _ => θ * chi k)
      continuousOn_const 0 (-(θ * chi k)) (fun z _ => by dsimp only; ring) h
    rw [IGBlueprint.Lib.N25_2Pin.shift_zero, zero_sub, neg_neg] at h7
    exact h7
  have htr := IGBlueprint.Lib.P4LineReal.bv_translate (T := Ψ) (Φ := Φ) (a := α) (h := h)
    (h' := fromRoot k x θ h) (f := fun z => z + x) (c := θ * chi k) (σ := chi k) (r := r')
    (sc'.diff.mono hsub) (sc'.inj.mono (hsub.trans half_base)) (hΨm.mono_left hsub) (hαc.mono hsub)
    hd hi hW hf (fun z _ => by simp only [hΨ, sub_add_cancel]) hv
  have e1 : bankHeight k p σ L ρ s t = bankHeight k (movedBy p x) σ L ρ s t + -(θ * chi k) := by
    have h6 : p.offset = -θ * chi k := rfl
    have h7 : (movedBy p x).offset = 0 := rfl
    have h8 : (movedBy p x).arg = p.arg := rfl
    simp only [bankHeight, h6, h7, h8]; ring
  rw [e1]; exact htr

end IGBlueprint.PrintedIV
