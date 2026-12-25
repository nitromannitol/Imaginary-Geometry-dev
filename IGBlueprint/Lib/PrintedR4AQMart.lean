import IGBlueprint.Lib.PrintedR4APInt

/-!
# The martingale under the limit law

In the filtration which records the drive and the announcing times passed so far, the
characteristic functional of the limit drive, stopped before the `J`-th time and when the hull
comes close to the support of the test function, has equal integrals. This is the identity of the
ordinary side, moved by the law of the stopped paths.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {κ α β θ : ℝ} {z : ℂ}
  {a : ℝ≥0} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a}
  {Q : Measure (SkelObs (DState nL nR))}
  {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}

/-! ### The filtration of the limit drive and its times -/

/-- The type of what is known at a time: the state so far and the times passed so far. -/
abbrev QKey (nL nR : ℕ) (s : ℝ≥0) : Type :=
  (Iic s → DState nL nR × Prop) × (ℕ → ℝ≥0) × (ℕ → Prop)

/-- What is known at time `s`. -/
def qKey (Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR))
    (c : ℕ → SkelObs (DState nL nR) → ℝ≥0) (s : ℝ≥0) (y : SkelObs (DState nL nR)) :
    QKey nL nR s :=
  (fun u => qKilled Z c u y, fun j => Min.min (c j y) s, fun j => c j y ≤ s)

theorem measurable_qKey (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (s : ℝ≥0) :
    Measurable (qKey Z c s) := by
  unfold qKey
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun u => measurable_qKilled hZ hc u
  · exact measurable_pi_iff.2 fun j => (hc j).min measurable_const
  · exact measurable_pi_iff.2 fun j => measurableSet_setOf.1
      (measurableSet_le (hc j) measurable_const)

/-- The filtration of the limit drive with its times. -/
def qG (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (SkelObs (DState nL nR))) where
  seq s := MeasurableSpace.comap (qKey Z c s) inferInstance
  mono' s t hst := by
    set g : QKey nL nR t → QKey nL nR s := fun x =>
      (fun u => x.1 ⟨u.1, le_trans u.2 hst⟩, fun j => Min.min (x.2.1 j) s,
        fun j => if s = t then x.2.2 j else x.2.1 j ≤ s) with hg
    have hgm : Measurable g := by
      refine (measurable_pi_iff.2 fun u => ?_).prodMk
        ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_))
      · exact (measurable_pi_apply (⟨u.1, le_trans u.2 hst⟩ : Iic t)).comp measurable_fst
      · exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).min
          measurable_const
      · by_cases h : s = t
        · simp only [if_pos h]
          exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
        · simp only [if_neg h]
          exact measurableSet_setOf.1 (measurableSet_le
            ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
            measurable_const)
    have he : qKey Z c s = g ∘ qKey Z c t := by
      funext y
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => propext ?_))
      · show Min.min (c j y) s = Min.min (Min.min (c j y) t) s
        rw [min_assoc, min_eq_right hst]
      · show c j y ≤ s ↔ (if s = t then c j y ≤ t else Min.min (c j y) t ≤ s)
        split_ifs with h
        · rw [h]
        · have hlt : s < t := lt_of_le_of_ne hst h
          rw [min_le_iff, or_iff_left (not_le.2 hlt)]
    show MeasurableSpace.comap (qKey Z c s) inferInstance
      ≤ MeasurableSpace.comap (qKey Z c t) inferInstance
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hgm.comap_le
  le' s := (measurable_qKey hZ hc s).comap_le

theorem qFilt_le_qG (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (t : ℝ≥0) :
    qFilt hZ hc t ≤ qG hZ hc t := by
  refine iSup₂_le fun s hs => ?_
  refine le_trans ?_ ((qG hZ hc).mono hs)
  have h : Measurable[qG hZ hc s] (qKilled Z c s) := by
    have hk : Measurable[qG hZ hc s] (qKey Z c s) := comap_measurable _
    exact (measurable_pi_apply (⟨s, self_mem_Iic⟩ : Iic s)).comp (measurable_fst.comp hk)
  exact h.comap_le

theorem adaptedBefore_qG (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n))
    {g : DState nL nR → ℝ} (hg : Measurable g) :
    AdaptedBefore (qG hZ hc) (limLife c) fun t y => g (limPath Z t y) := fun t A hA =>
  qFilt_le_qG hZ hc t _ (adaptedBefore_qFilt hZ hc hg t A hA)

theorem isST_c (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (j : ℕ) :
    IsST (qG hZ hc) (c j) := by
  intro s
  have hk : Measurable[qG hZ hc s] (qKey Z c s) := comap_measurable _
  have h : Measurable[qG hZ hc s] fun y => c j y ≤ s :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp hk))
  have e : {y | (c j y : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {y | c j y ≤ s} := by
    ext y
    exact WithTop.coe_le_coe
  rw [e]
  exact (@measurableSet_setOf _ (qG hZ hc s) _).2 h

/-! ### What is known, from the path stopped at the `J`-th time -/

/-- What is known at time `s` before the `J`-th time, from the stopped path and the times. -/
def keyJ (J : ℕ) (s : ℝ≥0) (p : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) : QKey nL nR s :=
  (fun u => (p.1 u, True), fun j => if j < J then Min.min (p.2 j) s else s,
    fun j => j < J ∧ p.2 j ≤ s)

theorem measurable_keyJ (J : ℕ) (s : ℝ≥0) : Measurable (keyJ (nL := nL) (nR := nR) J s) := by
  refine (measurable_pi_iff.2 fun u => ?_).prodMk
    ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_))
  · exact ((continuous_eval_const (u : ℝ≥0)).measurable.comp measurable_fst).prodMk
      measurable_const
  · by_cases h : j < J
    · simp only [if_pos h]
      exact ((measurable_pi_apply j).comp measurable_snd).min measurable_const
    · simp only [if_neg h]
      exact measurable_const
  · by_cases h : j < J
    · simp only [h, true_and]
      exact measurableSet_setOf.1 (measurableSet_le
        ((measurable_pi_apply j).comp measurable_snd) measurable_const)
    · simp only [h, false_and]
      exact measurable_const

theorem qKey_eq_keyJ {y : SkelObs (DState nL nR)} (h : Consistent Z c y) {J : ℕ} {s : ℝ≥0}
    (hs : s < c J y) : qKey Z c s y = keyJ J s (Z J y, fun k => c (Min.min k J) y) := by
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun j => ?_)
    (funext fun j => propext ?_))
  · have hu : (u : ℝ≥0) < c J y := lt_of_le_of_lt u.2 hs
    have hl : ((u : ℝ≥0) : ℝ≥0∞) < limLife c y := lt_limLife_iff.2 ⟨J, hu⟩
    have hp : limPath Z (u : ℝ≥0) y = Z J y u := limPath_eq h hu.le
    show qKilled Z c u y = (Z J y u, True)
    rw [qKilled, killedState, if_pos hl, eq_true hl, hp]
  · show Min.min (c j y) s = if j < J then Min.min (c (Min.min j J) y) s else s
    split_ifs with hj
    · rw [min_eq_left hj.le]
    · exact min_eq_right (hs.le.trans (h.1 (not_lt.1 hj)))
  · show c j y ≤ s ↔ j < J ∧ c (Min.min j J) y ≤ s
    constructor
    · intro hj
      have hjJ : j < J := by
        by_contra hn
        exact absurd (hs.trans_le (h.1 (not_lt.1 hn))) (not_lt.2 hj)
      exact ⟨hjJ, by rwa [min_eq_left hjJ.le]⟩
    · rintro ⟨hjJ, hj⟩
      rwa [min_eq_left hjJ.le] at hj

/-! ### The identity under the limit law -/

/-- **The characteristic functional of the limit drive**, stopped before the `J`-th time and when
the hull comes close to the support of the test function, has equal integrals. -/
theorem integral_limit_canon
    (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    {x₀ : DState nL nR}
    (hL : LimitDrive P X VL VR ζ
      (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR))
      (winSeq P X VL VR ζ vL₀ vR₀ T e) z ρL ρR x₀ Q Z c Y)
    (J k : ℕ) (φ : TestOn upperHalfPlaneOpens) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set (SkelObs (DState nL nR))} (hA : MeasurableSet[qG hL.mZ hL.mc s] A) :
    ∫ y in A, (canonVal κ α β θ ρL ρR z φ
          (Z J y, Min.min t (Min.min (c J y) (gaugeT (tsupport φ) k (Z J y))))
        - canonVal κ α β θ ρL ρR z φ
          (Z J y, Min.min s (Min.min (c J y) (gaugeT (tsupport φ) k (Z J y))))) ∂Q = 0 := by
  have := hF.prob
  have := hL.prob
  have hE := extData_stU (κ := κ) (ρL := ρL) (ρR := ρR) hD hS.startL hS.startR
  set σ : ℕ → Ω → ℝ≥0 := winSeq P X VL VR ζ vL₀ vR₀ T e with hσdef
  set 𝓤 := usualAugmentation 𝓕 P with h𝓤
  set D := dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) with hDdef
  set cv := canonVal κ α β θ ρL ρR z φ with hcv
  have hψm : Measurable (φ : ℂ → ℝ) := φ.contDiff.continuous.measurable
  have hKm : tsupport (φ : ℂ → ℝ) ⊆ H := φ.tsupport_subset
  have hgm := measurable_gaugeT (nL := nL) (nR := nR) (K := tsupport φ) (k := k) hKm
  obtain ⟨B, hB, hBA⟩ := hA
  have hAm : MeasurableSet A := by
    rw [← hBA]
    exact measurable_qKey hL.mZ hL.mc s hB
  -- the integrand as a function of the stopped path and the times
  set E : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) :=
    keyJ J s ⁻¹' B ∩ {p | s < Min.min (p.2 J) (gaugeT (tsupport φ) k p.1)} with hEdef
  set F : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) → ℂ := E.indicator fun p =>
    cv (p.1, Min.min t (Min.min (p.2 J) (gaugeT (tsupport φ) k p.1))) - cv (p.1, s) with hFdef
  have hRm : Measurable fun p : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
      Min.min (p.2 J) (gaugeT (tsupport φ) k p.1) :=
    ((measurable_pi_apply J).comp measurable_snd).min (hgm.comp measurable_fst)
  have hEm : MeasurableSet E :=
    (measurable_keyJ J s hB).inter (measurableSet_lt measurable_const hRm)
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ hEm
    exact (measurable_canonVal (F := Prod.fst) measurable_fst (measurable_const.min hRm) hψm).sub
      (measurable_canonVal (F := Prod.fst) measurable_fst measurable_const hψm)
  -- the limit side
  have hQ : ∀ᵐ y ∂Q, F (Z J y, fun j => c (Min.min j J) y)
      = A.indicator (fun y =>
          cv (Z J y, Min.min t (Min.min (c J y) (gaugeT (tsupport φ) k (Z J y))))
          - cv (Z J y, Min.min s (Min.min (c J y) (gaugeT (tsupport φ) k (Z J y))))) y := by
    filter_upwards [hL.consistent] with y hy
    set R : ℝ≥0 := Min.min (c J y) (gaugeT (tsupport φ) k (Z J y)) with hRdef
    have hR' : Min.min (c (Min.min J J) y) (gaugeT (tsupport φ) k (Z J y)) = R := by
      rw [min_self]
    by_cases hsR : s < R
    · have hsc : s < c J y := hsR.trans_le (min_le_left _ _)
      have hmem : (Z J y, fun j => c (Min.min j J) y) ∈ E ↔ y ∈ A := by
        rw [← hBA, mem_preimage, qKey_eq_keyJ hy hsc]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        show s < Min.min (c (Min.min J J) y) (gaugeT (tsupport φ) k (Z J y))
        rw [hR']
        exact hsR
      by_cases hyA : y ∈ A
      · rw [hFdef, indicator_of_mem (hmem.2 hyA), indicator_of_mem hyA]
        rw [hR']
        show _ = cv (Z J y, Min.min t R) - cv (Z J y, Min.min s R)
        rw [min_eq_left hsR.le]
      · rw [hFdef, indicator_of_notMem (mt hmem.1 hyA), indicator_of_notMem hyA]
    · have hnot : (Z J y, fun j => c (Min.min j J) y) ∉ E := fun h => by
        have h2 : s < Min.min (c (Min.min J J) y) (gaugeT (tsupport φ) k (Z J y)) := h.2
        rw [hR'] at h2
        exact hsR h2
      have hRs : R ≤ s := not_lt.1 hsR
      rw [hFdef, indicator_of_notMem hnot]
      refine (indicator_apply_eq_zero.2 fun _ => ?_).symm
      rw [min_eq_right hRs, min_eq_right (hRs.trans hst), sub_self]
  -- the ordinary side
  have hσ : IsST 𝓤 (σ J) := (opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz J).1
  have hσζ : ∀ᵐ o ∂P, (σ J o : ℝ≥0∞) < ζ o := hL.lt.mono fun o ho => ho J
  have hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a (σ J) :=
    ⟨hσ, hσζ, hS.startL, hS.startR, hS.gauge⟩
  have hsol : ∀ᵐ o ∂P, ∃ u, IsForwardSol (fun q : ℝ => X q.toNNReal o) z (σ J o) u :=
    hL.sol.mono fun o ho => ho J
  obtain ⟨ρ, hρ, hρY⟩ := exists_isST_gaugeT (Y := Y J) hD hX (hL.stopped J) (K := tsupport φ) hKm k
  set keyP : Ω → QKey nL nR s := fun o =>
    (fun u => (stS (goodSet P X VL VR ζ vL₀ vR₀ (σ J)) (σ J) X VL VR u o, True),
      fun j => if j < J then Min.min (σ j o) s else s, fun j => j < J ∧ σ j o ≤ s) with hkeyP
  have hkeyPm : Measurable[𝓤 s] keyP := by
    let _ : MeasurableSpace Ω := 𝓤 s
    have hSm : ∀ u : Iic s, Measurable[𝓤 s]
        (stS (goodSet P X VL VR ζ vL₀ vR₀ (σ J)) (σ J) X VL VR u) := fun u =>
      ((stS_facts hD hX).1 u).mono (𝓤.mono u.2) le_rfl
    have hσj : ∀ j, IsST 𝓤 (σ j) := fun j =>
      (opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz j).1
    refine (measurable_pi_iff.2 fun u => (hSm u).prodMk measurable_const).prodMk
      ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_))
    · by_cases h : j < J
      · simp only [if_pos h]
        have hm : IsST 𝓤 fun o => Min.min (σ j o) s :=
          IsST.min (hσj j) (isStoppingTime_const 𝓤 s)
        have h1 : Measurable[IsStoppingTime.measurableSpace hm] fun o => Min.min (σ j o) s :=
          WithTop.measurable_untopA.comp hm.measurable
        exact h1.mono (IsStoppingTime.measurableSpace_le_of_le_const hm
          fun o => WithTop.coe_le_coe.2 (min_le_right _ _)) le_rfl
      · simp only [if_neg h]
        exact measurable_const
    · by_cases h : j < J
      · simp only [h, true_and]
        have h1 := hσj j s
        have e1 : {o | (σ j o : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {o | σ j o ≤ s} := by
          ext o
          exact WithTop.coe_le_coe
        rw [e1] at h1
        exact measurableSet_setOf.1 h1
      · simp only [h, false_and]
        exact measurable_const
  set C : Set Ω := keyP ⁻¹' B ∩ {o | s < Min.min (σ J o) (ρ o)} with hCdef
  have hC : MeasurableSet[𝓤 s] C := by
    refine (hkeyPm hB).inter ?_
    have h1 := (IsST.min hσ hρ) s
    have e1 : {o | ((Min.min (σ J o) (ρ o) : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
        = {o | s < Min.min (σ J o) (ρ o)}ᶜ := by
      ext o
      rw [mem_compl_iff, mem_setOf_eq, mem_setOf_eq, not_lt]
      exact WithTop.coe_le_coe
    rw [e1] at h1
    exact h1.of_compl
  have hCm : MeasurableSet C := 𝓤.le s _ hC
  have hP : ∀ᵐ o ∂P, F (Y J o, fun j => σ (Min.min j J) o)
      = C.indicator (fun o =>
          cv (Y J o, Min.min t (Min.min (σ J o) (gaugeT (tsupport φ) k (Y J o))))
          - cv (Y J o, s)) o := by
    filter_upwards [goodSet_ae hD hX, hL.stopped J, hρY] with o ho hYo hρo
    set R : ℝ≥0 := Min.min (σ J o) (gaugeT (tsupport φ) k (Y J o)) with hRdef
    have hR' : Min.min (σ (Min.min J J) o) (gaugeT (tsupport φ) k (Y J o)) = R := by
      rw [min_self]
    have hRρ : Min.min (σ J o) (ρ o) = R := by rw [hρo]
    by_cases hsR : s < R
    · have hsσ : s < σ J o := hsR.trans_le (min_le_left _ _)
      have hkey : keyJ J s (Y J o, fun j => σ (Min.min j J) o) = keyP o := by
        refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun j => ?_)
          (funext fun j => propext ?_))
        · have huσ : (u : ℝ≥0) ≤ σ J o := le_trans u.2 hsσ.le
          have huζ : ((u : ℝ≥0) : ℝ≥0∞) < ζ o :=
            lt_of_le_of_lt (ENNReal.coe_le_coe.2 huσ) (goodPath_of_mem ho).2.2.2
          have h1 : Y J o u = stS (goodSet P X VL VR ζ vL₀ vR₀ (σ J)) (σ J) X VL VR u o := by
            rw [hYo u, min_eq_left huσ, killedState, if_pos huζ]
            simp only [stS, stp_of_le ho huσ]
          show (Y J o u, True) = (_, True)
          rw [h1]
        · show (if j < J then Min.min (σ (Min.min j J) o) s else s)
            = if j < J then Min.min (σ j o) s else s
          split_ifs with hj
          · rw [min_eq_left hj.le]
          · rfl
        · show (j < J ∧ σ (Min.min j J) o ≤ s) ↔ (j < J ∧ σ j o ≤ s)
          exact and_congr_right fun hj => by rw [min_eq_left hj.le]
      have hmem : (Y J o, fun j => σ (Min.min j J) o) ∈ E ↔ o ∈ C := by
        show keyJ J s (Y J o, fun j => σ (Min.min j J) o) ∈ B ∧
            s < Min.min (σ (Min.min J J) o) (gaugeT (tsupport φ) k (Y J o))
          ↔ keyP o ∈ B ∧ s < Min.min (σ J o) (ρ o)
        rw [hkey, hR', hRρ]
      by_cases hoC : o ∈ C
      · rw [hFdef, indicator_of_mem (hmem.2 hoC), indicator_of_mem hoC]
        simp only [hR']
        rfl
      · rw [hFdef, indicator_of_notMem (mt hmem.1 hoC), indicator_of_notMem hoC]
    · have hnot : (Y J o, fun j => σ (Min.min j J) o) ∉ E := fun h => by
        have h2 : s < Min.min (σ (Min.min J J) o) (gaugeT (tsupport φ) k (Y J o)) := h.2
        rw [hR'] at h2
        exact hsR h2
      have hoC : o ∉ C := fun h => by
        have h2 : s < Min.min (σ J o) (ρ o) := h.2
        rw [hRρ] at h2
        exact hsR h2
      rw [hFdef, indicator_of_notMem hnot, indicator_of_notMem hoC]
  -- the change of law
  have h0 := integral_dens_canon (α := α) (β := β) (θ := θ) (e := e) hF hD hS hz J k φ hsol
    (hL.stopped J) (hL.mY J) hρ hρY hst hC (fun o ho => ho.2)
  have hpair : Measurable fun y => (Z J y, fun j => c (Min.min j J) y) :=
    (hL.mZ J).prodMk (measurable_pi_iff.2 fun j => hL.mc _)
  have hpair' : Measurable fun o => (Y J o, fun j => σ (Min.min j J) o) :=
    (hL.mY J).prodMk (measurable_pi_iff.2 fun j => hL.mσ _)
  have hDm : AEMeasurable (fun o => ENNReal.ofReal (D (σ J o) o)) P :=
    (hL.int J).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← integral_indicator hAm, ← integral_congr_ae hQ,
    ← integral_map hpair.aemeasurable hFm.aestronglyMeasurable, hL.law J,
    integral_map hpair'.aemeasurable hFm.aestronglyMeasurable, doleans,
    integral_withDensity_eq_integral_toReal_smul₀ hDm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← h0, ← integral_indicator hCm]
  refine integral_congr_ae (hP.mono fun o ho => ?_)
  dsimp only
  rw [ho, ENNReal.toReal_ofReal (dens_nonneg _ _)]
  by_cases hoC : o ∈ C
  · rw [indicator_of_mem hoC, indicator_of_mem hoC, Complex.real_smul]
  · rw [indicator_of_notMem hoC, indicator_of_notMem hoC, smul_zero]

end IGBlueprint.PrintedIV.R4A
