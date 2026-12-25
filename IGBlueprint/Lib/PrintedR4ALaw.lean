import IGBlueprint.Lib.PrintedR4ALimit
import IGBlueprint.Lib.PrintedR4ADet
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-!
# The law of the drive of the line, before the coupling

There is one probability space which carries continuous stopped paths of the state `(W, V_L, V_R)`
with the laws of the ordinary drive weighted by the density at the stopping times. Under this law
the state does not approach a state below the threshold at a finite lifetime at which the target
has kept a height.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ α β : ℝ} {z : ℂ}
  {a : ℝ≥0} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {B : ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a}

/-- The state of a drive: the driving value and the force points. -/
abbrev DState (nL nR : ℕ) : Type := ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)

/-- The imaginary part of the flow of `z`, read on a stopped path of the state. -/
def stateIm (z : ℂ) (p : C(ℝ≥0, DState nL nR) × ℝ≥0) : ℝ :=
  (fwdMap (fun r : ℝ => (p.1 (min r.toNNReal p.2)).1 - (p.1 0).1) p.2 z).im

theorem measurable_stateIm (z : ℂ) : Measurable (stateIm (nL := nL) (nR := nR) z) := by
  have hev : Measurable fun q : C(ℝ≥0, DState nL nR) × ℝ≥0 => q.1 q.2 :=
    continuous_eval.measurable
  have h := InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param
    (α := C(ℝ≥0, DState nL nR) × ℝ≥0)
    (W := fun a r => (a.1 (min r.toNNReal a.2)).1 - (a.1 0).1)
    (fun a => (continuous_fst.comp (a.1.continuous.comp
      (continuous_real_toNNReal.min continuous_const))).sub continuous_const)
    (fun t => (measurable_fst.comp (hev.comp (measurable_fst.prodMk
      (measurable_const.min measurable_snd)))).sub
        (measurable_fst.comp (hev.comp (measurable_fst.prodMk measurable_const))))
    (fun a => by simp)
    (τ := fun a => (a.2 : ℝ)) (NNReal.continuous_coe.measurable.comp measurable_snd)
    (fun a => a.2.coe_nonneg) (y := fun _ => z) measurable_const
  exact Complex.measurable_im.comp h.1

/-- The states below the threshold. -/
def belowThreshold (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : Set (DState nL nR) :=
  {p | ¬ ForceWord.ThresholdCondition ρL ρR p.1 p.2.1 p.2.2}

/-- The limit law of the stopped states. -/
structure LimitDrive (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (M : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → ℝ≥0)
    (z : ℂ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (x₀ : DState nL nR)
    (Q : Measure (SkelObs (DState nL nR))) (Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR))
    (c : ℕ → SkelObs (DState nL nR) → ℝ≥0) (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) : Prop where
  prob : IsProbabilityMeasure Q
  mZ : ∀ n, Measurable (Z n)
  mc : ∀ n, Measurable (c n)
  mY : ∀ n, Measurable (Y n)
  mσ : ∀ n, Measurable (σ n)
  stopped : ∀ n, ∀ᵐ o ∂P, ∀ t, Y n o t = killedState X VL VR ζ (min t (σ n o)) o
  law : ∀ n, Q.map (fun y => (Z n y, fun k => c (min k n) y))
    = (doleans P M (σ n)).map (fun o => (Y n o, fun k => σ (min k n) o))
  consistent : ∀ᵐ y ∂Q, Consistent Z c y
  start : ∀ᵐ y ∂Q, ∀ n, Z n y 0 = x₀
  mono : ∀ o, Monotone fun n => σ n o
  lt : ∀ᵐ o ∂P, ∀ n, (σ n o : ℝ≥0∞) < ζ o
  sol : ∀ᵐ o ∂P, ∀ n, ∃ u, IsForwardSol (fun s : ℝ => X s.toNNReal o) z (σ n o) u
  exhaust : ∀ᵐ o ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ o →
    z ∉ fwdHull (fun s : ℝ => X s.toNNReal o) t → ∃ n, t ≤ σ n o
  int : ∀ n, Integrable (fun o => M (σ n o) o) P
  away : ∀ K : Set (DState nL nR), IsCompact K → K ⊆ belowThreshold ρL ρR → ∀ (n : ℕ) (δ : ℝ),
    0 < δ → ∀ᵐ y ∂Q, ∀ t : ℝ≥0, 0 < t → t ≤ n → (t : ℝ≥0∞) = limLife c y →
      (∀ J, δ ≤ stateIm z (Z J y, c J y)) →
      ∀ L ∈ K, ¬ Tendsto (fun s => limPath Z s y) (𝓝[<] t) (𝓝 L)

/-- **The limit law exists.** -/
theorem exists_limitDrive (hF : CfFacts κ P 𝓕 X ζ U u₀) (hD : CfDrive P 𝓕 X VL VR ζ)
    (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (he : Function.Surjective e) (hz : 0 < z.im)
    (haz : ‖z‖ ≤ a)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o))
    (hBr : ∀ᵐ o ∂P, Continuous fun t => Br t o) :
    ∃ Q Z c Y, LimitDrive P X VL VR ζ (dens κ α β z a u₀ X VL VR ζ U)
      (winSeq P X VL VR ζ vL₀ vR₀ T e) z ρL ρR (0, vL₀, vR₀) Q Z c Y := by
  have := hF.prob
  set σ := winSeq P X VL VR ζ vL₀ vR₀ T e with hσdef
  set M := dens κ α β z a u₀ X VL VR ζ U with hMdef
  have hopt := fun n => opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz n
  have h𝓕 : 𝓕 ≤ usualAugmentation 𝓕 P := InteractingSLE.Ito.le_usualAugmentation 𝓕 P
  have hXm : ∀ t, Measurable (killedState X VL VR ζ t) := fun t =>
    (measurable_killedState hD t).mono (𝓕.le t) le_rfl
  have hlt := winSeq_lt (e := e) hD hS
  have hhead : ∀ᵐ o ∂P, (0 : ℝ≥0∞) < ζ o :=
    (hlt.mono fun o h => lt_of_le_of_lt zero_le (h 0))
  have h0 : ∀ᵐ o ∂P, killedState X VL VR ζ 0 o = (0, vL₀, vR₀) := by
    filter_upwards [hhead, hI, hS.startL, hS.startR] with o h1 h2 h3 h4
    have hX0 : X 0 o = 0 := h2.1
    simp only [killedState, ENNReal.coe_zero, if_pos h1, hX0]
    exact Prod.ext rfl (Prod.ext (funext h3) (funext h4))
  have hcont : ∀ n, ∀ᵐ o ∂P, ContinuousOn (fun t => killedState X VL VR ζ t o) (Iic (σ n o)) := by
    intro n
    filter_upwards [hlt, hD.path] with o h1 h2
    have hsub : Iic (σ n o) ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) < ζ o} := fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (h1 n)
    refine ContinuousOn.congr (f := fun t => (X t o, (fun i => VL i t o), fun i => VR i t o))
      ?_ fun s hs => if_pos (hsub hs)
    exact (h2.2.1.mono hsub).prodMk
      ((continuousOn_pi.2 fun i => (h2.2.2.1 i).mono hsub).prodMk
        (continuousOn_pi.2 fun i => (h2.2.2.2.1 i).mono hsub))
  have had : ∀ n (t : ℝ≥0) (A : Set (DState nL nR)), MeasurableSet A →
      MeasurableSet[usualAugmentation 𝓕 P t]
        {o | t < σ n o ∧ killedState X VL VR ζ t o ∈ A} := by
    intro n t A hA
    have h1 : MeasurableSet[usualAugmentation 𝓕 P t] {o | σ n o ≤ t} := by
      have h := (hopt n).1 t
      simpa only [WithTop.coe_le_coe] using h
    have e1 : {o | t < σ n o ∧ killedState X VL VR ζ t o ∈ A}
        = {o | σ n o ≤ t}ᶜ ∩ killedState X VL VR ζ t ⁻¹' A := by
      ext o
      simp [not_le]
    rw [e1]
    exact h1.compl.inter (h𝓕 t _ (measurable_killedState hD t hA))
  obtain ⟨Q, Z, c, Y, hQ, hZ, hc, hY, hstop, hlaw, hae⟩ := exists_stopped_law (P := P)
    (𝓖 := usualAugmentation 𝓕 P) (M := M) (X := killedState X VL VR ζ) (σ := σ) hXm
    (dens_zero_ae hF hE hz) (fun t o => dens_nonneg t o) (fun n => (hopt n).1)
    (fun o => winSeq_mono o) (fun n => (hopt n).2) had h0 hcont
  have hτ : ∀ n, Measurable fun o => (σ n o : ℝ≥0∞) := by
    intro n
    have h1 : Measurable fun o => ((σ n o : ℝ≥0) : WithTop ℝ≥0) :=
      (hopt n).1.measurable.mono (hopt n).1.measurableSpace_le le_rfl
    exact (@measurable_coe_nnreal_ennreal).comp ((WithTop.measurable_untopD (0 : ℝ≥0)).comp h1)
  have hσm : ∀ n, Measurable (σ n) := fun n => (hτ n).ennreal_toNNReal
  have hcons : ∀ᵐ y ∂Q, Consistent Z c y := hae.mono fun y h => ⟨h.1, h.2.2⟩
  have hsol : ∀ᵐ o ∂P, ∀ J, ∃ u, IsForwardSol (fun s : ℝ => X s.toNNReal o) z (σ J o) u := by
    filter_upwards [winSeq_window (e := e) hD hS] with o ho J
    obtain ⟨q, hq⟩ := ho J _ le_rfl
    have hzS : z ∈ winS z q.1.1 q.1.2 := by
      refine ⟨hz, ?_, ?_⟩
      · have h1 : (a : ℝ) ≤ (q.1.2 : ℝ) := q.2.2
        have h2 : (0 : ℝ) ≤ (q.1.2 : ℝ) := Nat.cast_nonneg _
        unfold winR
        linarith
      · have hmem : z ∈ winCut z q.1.1 := by
          unfold winCut cutSet
          rcases Nat.eq_zero_or_pos q.1.1.length with h | h
          · exact Or.inr ⟨0, le_refl (0 : ℝ), by simp [h, polyV]⟩
          · exact Or.inl (mem_biUnion (Finset.mem_range.2 h) (left_mem_segment ℝ _ _))
        rw [infDist_zero_of_mem hmem]
        positivity
    exact (hq.clear z hzS).1
  refine ⟨Q, Z, c, Y, ⟨hQ, hZ, hc, hY, hσm, hstop, hlaw, hcons, hae.mono fun y h => h.2.1,
    fun o => winSeq_mono o, hlt, hsol, ?_, fun J => (hopt J).2.int _ (hopt J).1 fun _ => le_rfl,
    ?_⟩⟩
  · exact (winSeq_exhaust (e := e) hD hS he).mono fun o h t ht htz => h t ht htz hz
  intro K hK hKN n δ hδ
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun y t _ _ _ _ L hL => absurd hL (notMem_empty L)
  -- the imaginary part read on the stopped path is that of the flow of the drive
  have hIm : ∀ J, ∀ᵐ o ∂P, stateIm z (Y J o, σ J o)
      = (fwdMap (fun s : ℝ => X s.toNNReal o) (σ J o) z).im := by
    intro J
    filter_upwards [hstop J, hlt, h0, hI] with o h1 h2 h3 h4
    have hX0 : X 0 o = 0 := h4.1
    have hval : ∀ s : ℝ≥0, s ≤ σ J o → (Y J o s).1 = X s o := fun s hs => by
      rw [h1 s, min_eq_left hs, killedState,
        if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (h2 J))]
    have h00 : (Y J o 0).1 = 0 := (hval 0 zero_le).trans hX0
    unfold stateIm
    rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := fun s : ℝ => X s.toNNReal o)]
    intro r hr
    have hr' : r.toNNReal ≤ σ J o := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left hr', h00, sub_zero]
    exact hval _ hr'
  refine ae_limit_notMem (P := P) (M := M) (Y := Y) (σ := σ) (Q := Q) hZ hc hY hσm
    (fun t o => dens_nonneg t o) (fun J => (hopt J).2.int _ (hopt J).1 fun _ => le_rfl) hlaw
    hcons (measurable_stateIm z) (fun d hd => ?_) hK n hδ ?_
  · refine ⟨Real.exp (2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log d)), fun J A hA hAd => ?_⟩
    refine integral_dens_sq_winSeq (e := e) hF hD hE hS hz J hd hA ?_
    filter_upwards [hAd, hIm J] with o h1 h2 hoA
    exact (h1 hoA).trans_eq h2
  · have hstop' := ae_all_iff.2 hstop
    have hIm' := ae_all_iff.2 hIm
    filter_upwards [hI, hBr, hsol, hlt, winSeq_exhaust (e := e) hD hS he, hstop', hIm'] with
      o h1 h2 h3 h4 h5 h6 h7
    obtain ⟨ε, hε, h⟩ := eventually_away h1 h2 hz (σ := fun J => σ J o) (winSeq_mono o) h4 h3
      (fun t ht htz => h5 t ht htz hz) hK hKne hKN n hδ
    refine ⟨ε, hε, h.mono fun J hJ hn hd => ?_⟩
    have e1 : Y J o (σ J o) = (X (σ J o) o, (fun i => VL i (σ J o) o), fun i => VR i (σ J o) o) := by
      rw [h6 J, min_self, killedState, if_pos (h4 J)]
    rw [e1]
    exact hJ hn (hd.trans_eq (h7 J))

end IGBlueprint.PrintedIV.R4A
