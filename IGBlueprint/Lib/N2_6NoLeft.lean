import IGBlueprint.Lib.N2_6Glue
import IGBlueprint.Lib.N2_5SeedPath

/-!
# Node 2.6 without a left mark

The printed proof starts with distinct outer marks `V₋, V₊`; when the word has no left mark a
zero-weight mark at the seed `0⁻` is added (IG.tex, the zero geometric marks of node 2.6). This file:

* `exit_moment_ev`: the clock moments at the localizing times (`exit_moment_seq`) for an arbitrary
  integrated evolution with a left mark, not only for the evolution of a run;
* `seedProc`: the processes of a run of a word without left marks, extended by a seed coordinate;
* `n2_6_noLeft_of_coord`: node 2.6 when `w.left = []`, given the seed coordinate
  (`N2_5.SeedCoordStatement`, through `N2_5.seedMark_of_coord`);
* `n2_6_of_coord`: node 2.6 in both cases, given the seed coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

variable {nL nR : ℕ}

/-! ### Parameters from weight vectors -/

/-- The exponent. -/
def pF (q : ℝ) (ρR : Fin nR → ℝ) : ℝ := min 1 ((1 - 2 * (2 + ∑ i, ρR i) / q) / 2)

/-- The margin. -/
def mF (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ :=
  min (1 - 2 * (2 + ∑ i, ρR i) / q - pF q ρR) (2 * (2 + ∑ j, ρL j) / q)

/-- The left inflation. -/
def θF (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ :=
  (4 * ∑ j, |ρL j| * (nL : ℝ) + 1) / (q * mF q ρL ρR)

/-- The log weight. -/
def kF (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ := q * pF q ρR * mF q ρL ρR / 8

/-- The parameters of the observable at level `ε`. -/
def DF (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (iP : Fin nR) (jM : Fin nL) (ε : ℝ) :
    ObsData nL nR :=
  ⟨q, pF q ρR, ε, θF q ρL ρR, kF q ρL ρR, ρR, ρL, iP, jM⟩

theorem paramsF {q : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hq : 0 < q)
    (hc : 2 * (2 + ∑ i, ρR i) < q) (ho : -2 < ∑ j, ρL j) :
    0 < pF q ρR ∧ pF q ρR ≤ 1 ∧ pF q ρR < 1 - 2 * (2 + ∑ i, ρR i) / q ∧
      0 < 2 * (2 + ∑ j, ρL j) / q ∧ 0 < mF q ρL ρR ∧ 0 < θF q ρL ρR ∧ 0 < kF q ρL ρR ∧
      ∀ j, 4 * |ρL j| * (nL : ℝ) ≤ θF q ρL ρR * (q * mF q ρL ρR) := by
  have ha : 0 < 1 - 2 * (2 + ∑ i, ρR i) / q := by
    have : 2 * (2 + ∑ i, ρR i) / q < 1 := (div_lt_one hq).2 hc
    linarith
  have hp : 0 < pF q ρR := lt_min one_pos (half_pos ha)
  have hp2 : pF q ρR ≤ (1 - 2 * (2 + ∑ i, ρR i) / q) / 2 := min_le_right _ _
  have hb : 0 < 2 * (2 + ∑ j, ρL j) / q := div_pos (by linarith) hq
  have hm : 0 < mF q ρL ρR := lt_min (by linarith) hb
  have hqm : 0 < q * mF q ρL ρR := mul_pos hq hm
  have hθ : 0 < θF q ρL ρR := div_pos (by positivity) hqm
  have hk : 0 < kF q ρL ρR := div_pos (mul_pos (mul_pos hq hp) hm) (by norm_num)
  refine ⟨hp, min_le_left _ _, by linarith, hb, hm, hθ, hk, fun j => ?_⟩
  have e : θF q ρL ρR * (q * mF q ρL ρR) = 4 * ∑ j, |ρL j| * (nL : ℝ) + 1 :=
    div_mul_cancel₀ _ hqm.ne'
  have hs : |ρL j| * (nL : ℝ) ≤ ∑ j, |ρL j| * (nL : ℝ) :=
    Finset.single_le_sum (f := fun j => |ρL j| * (nL : ℝ))
      (fun j _ => by positivity) (Finset.mem_univ j)
  rw [e]
  linarith

/-! ### The clock moments for an integrated evolution -/

/-- **(L5) The clock moments at the localizing times**, for an integrated evolution with a left
mark. -/
theorem exit_moment_ev {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (S : Proc Ω nL nR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution S.q S.xL S.xR S.ρL S.ρR P F S.W S.VL S.VR
      S.B S.ζ)
    (hord : InteractingSLE.IsOrderedForceWord S.xL S.xR)
    (hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR)
    (hq : 0 < S.q) (hc : 2 * (2 + ∑ i, S.ρR i) < S.q) (ho : -2 < ∑ j, S.ρL j)
    (iP : Fin nR) (hiP : ∀ i, i ≤ iP) (jM : Fin nL) (hjM : ∀ j, j ≤ jM) :
    ∃ (C : ℝ) (f : ℝ → ℕ → Ω → ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ n, AEMeasurable (f ε n) P) ∧
      (∀ ε : ℝ, 0 < ε → ∀ n, ∫⁻ ω, ENNReal.ofReal (f ε n ω) ∂P ≤ ENNReal.ofReal C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (T : NNReal) (M : ℝ), ∀ᵐ ω ∂P, S.ζ ω = ⊤ →
        clockEvent (S.W · ω) (S.VR iP · ω) (S.VL jM · ω) ε T M →
        ∀ᶠ n in Filter.atTop, M ≤ f ε n ω := by
  obtain ⟨hp, hp1, hpA, hB, -, hθ, hk0, hθl⟩ := paramsF (ρL := S.ρL) hq hc ho
  have hJ : 0 < nL := Nat.lt_of_le_of_lt (Nat.zero_le _) jM.isLt
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hthr hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F P)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂P, S.Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, S.Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : P Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F P 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F P)
      (S.Bg G) P := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F P
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ S.W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VL j) := fun j => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F P) S.ζ
      (S.VR i) := fun i => InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F P t] (S.B t) :=
    fun t => hBA.2.1 t
  have hxR : ∀ i, 0 ≤ S.xR i ∧ S.xR i ≤ S.xR iP := fun i => ⟨hord.2.2.2 i, hord.2.2.1 (hiP i)⟩
  have hxL : ∀ j, S.xL jM ≤ S.xL j ∧ S.xL j ≤ 0 := fun j => ⟨hord.1 (hjM j), hord.2.1 j⟩
  refine ⟨(1 + ∑ i, |S.ρR i| + ∑ j, |S.ρL j| / 2 * (1 + θF S.q S.ρL S.ρR)) / kF S.q S.ρL S.ρR,
    fun ε n => S.fS (DF S.q S.ρL S.ρR iP jM ε) G T ε n, ?_, ?_, ?_⟩
  · -- measurability
    intro ε _ n
    show AEMeasurable (S.fS (DF S.q S.ρL S.ρR iP jM ε) G T ε n) P
    by_cases hl : S.lev (DF S.q S.ρL S.ρR iP jM ε) ε n
    · rw [Proc.fS_pos hl]
      have hZm := Proc.measurable_Zs (D := DF S.q S.ρL S.ρR iP jM ε) (ε := ε) (n := n) hG hGm0
        hWA hVLA hVRA hBm hBg hTG
      exact ((Real.measurable_log.comp
        ((contDiff_oG (DF S.q S.ρL S.ρR iP jM ε) (n := 0)).continuous.measurable.comp hZm)).sub_const
          _).aemeasurable
    · rw [Proc.fS_neg hl]
      exact aemeasurable_const
  · -- the moment bound
    intro ε hε n
    show ∫⁻ ω, ENNReal.ofReal (S.fS (DF S.q S.ρL S.ρR iP jM ε) G T ε n ω) ∂P ≤ _
    by_cases hl : S.lev (DF S.q S.ρL S.ρR iP jM ε) ε n
    · rw [Proc.fS_pos hl]
      exact Proc.lintegral_clock_le (D := DF S.q S.ρL S.ρR iP jM ε) hq hG hGm0 hWA hVLA hVRA hBm
        hBg hTG hl.2 hxR hxL rfl rfl rfl rfl hiP hjM hp hp1 hε hl.1 hθ hpA hB hJ hθl rfl hk0
    · rw [Proc.fS_neg hl]
      simp only [ENNReal.ofReal_zero, lintegral_zero, zero_le]
  · -- domination of the clock event
    intro ε hε T₀ M
    filter_upwards [hGae] with ω hω hζ hev
    obtain ⟨hgω, hex⟩ := hGgood ω hω
    have hpath := hgω.1
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ ω := fun t => by
      rw [hζ]; exact ENNReal.coe_lt_top
    have hP : Monotone (S.VR iP · ω) := fun s t hst => Proc.VR_mono hpath iP hst (hlt t)
    have hM : Antitone (S.VL jM · ω) := fun s t hst => Proc.VL_anti hpath jM hst (hlt t)
    obtain ⟨hw0, hvL0, hvR0, -⟩ := hpath
    have eW0 : S.W 0 ω = 0 := hw0
    have eP0 : S.VR iP 0 ω = S.xR iP := hvR0 iP
    have eM0 : S.VL jM 0 ω = S.xL jM := hvL0 jM
    have hP0 := (hxR iP).1
    have hM0 := (hxL jM).2
    obtain ⟨t, htT, hr, hcM⟩ := hev
    have hr0 : ε < ratio (S.W · ω) (S.VR iP · ω) (S.VL jM · ω) 0 := hr 0 zero_le
    have e0 : ratio (S.W · ω) (S.VR iP · ω) (S.VL jM · ω) 0 = S.xR iP / (S.xR iP - S.xL jM) := by
      show (S.VR iP 0 ω - S.W 0 ω) / (S.VR iP 0 ω - S.VL jM 0 ω) = _
      rw [eW0, eP0, eM0, sub_zero]
    rw [e0] at hr0
    have hGpos : 0 < S.xR iP - S.xL jM := by
      rcases (sub_nonneg.2 (hM0.trans hP0)).lt_or_eq with h | h
      · exact h
      · rw [← h, div_zero] at hr0
        linarith
    have hNpos : 0 < S.xR iP := by
      have h1 := (lt_div_iff₀ hGpos).1 hr0
      have h2 := mul_pos hε hGpos
      linarith
    have hε1 : ε ≤ 1 := by
      have : S.xR iP / (S.xR iP - S.xL jM) ≤ 1 := (div_le_one hGpos).2 (by linarith)
      linarith
    have h0 : S.VL jM 0 ω < S.VR iP 0 ω := by
      rw [eP0, eM0]; linarith
    have hz0U : S.z0 ∈ obsRegion (DF S.q S.ρL S.ρR iP jM ε) := by
      refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
      · show 0 < S.xR iP - S.xL jM
        exact hGpos
      · show 0 < S.xR iP - (0 + Real.sqrt S.q * 0)
        simp only [mul_zero, add_zero, sub_zero]
        exact hNpos
      · show 0 < S.xR iP - S.xR i + ε * (S.xR iP - S.xL jM)
        have h1 := (hxR i).2
        have h2 := mul_pos hε hGpos
        linarith
      · show 0 < S.xR iP - S.xL j
        have h1 := (hxL j).2
        linarith
    have hgauge : gauge (DF S.q S.ρL S.ρR iP jM ε) S.z0 < -ε := by
      show -((S.xR iP - (0 + Real.sqrt S.q * 0)) / (S.xR iP - S.xL jM)) < -ε
      simp only [mul_zero, add_zero, sub_zero]
      linarith
    have hlev : ∀ᶠ n in atTop, S.lev (DF S.q S.ρL S.ρR iP jM ε) ε n :=
      (eventually_notMem_exitSet (isOpen_obsRegion _) (compl_obsRegion_nonempty _) hz0U
        hgauge).mono fun n hn => ⟨hε1, hn⟩
    have hTev : ∀ t : ℝ≥0, ∃ k, t ≤ T k ω := fun t => hex t (hlt t)
    have hL4 := Proc.eventually_exitTime_le_sig (S := S) (D := DF S.q S.ρL S.ρR iP jM ε)
      hG rfl rfl hε hiP hω hζ hTev (hTm ω) hP hM h0 T₀
    filter_upwards [hlev, hL4] with n hn1 hn2
    show M ≤ S.fS (DF S.q S.ρL S.ρR iP jM ε) G T ε n ω
    rw [Proc.fS_pos hn1]
    dsimp only
    have hc1 : M ≤ clock (S.VR iP · ω) (S.VL jM · ω)
        (exitTime (S.W · ω) (S.VR iP · ω) (S.VL jM · ω) ε T₀) :=
      clock_le_exit hP hM h0.le ⟨t, htT, hr, hcM⟩
    have hc2 : clock (S.VR iP · ω) (S.VL jM · ω)
        (exitTime (S.W · ω) (S.VR iP · ω) (S.VL jM · ω) ε T₀) ≤
        clock (S.VR iP · ω) (S.VL jM · ω) (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) :=
      clock_mono hP hM h0.le hn2
    have hσT : S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω ≤ T n ω :=
      Proc.sig_le_T (DF S.q S.ρL S.ρR iP jM ε) ε n n ω
    have eL : S.Lam G (T n) (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω =
        S.cof (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω :=
      Proc.Lam_of_le hω hσT
    have eZ : oG (DF S.q S.ρL S.ρR iP jM ε) (S.Zs (DF S.q S.ρL S.ρR iP jM ε) G T ε n ω) =
        S.VR iP (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω -
          S.VL jM (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω := by
      unfold Proc.Zs
      rw [eL]
      rfl
    have eZ0 : oG (DF S.q S.ρL S.ρR iP jM ε) S.z0 = S.VR iP 0 ω - S.VL jM 0 ω := by
      rw [eP0, eM0]
      rfl
    have hpos0 : 0 < S.VR iP 0 ω - S.VL jM 0 ω := by linarith
    have hmono' : S.VR iP 0 ω - S.VL jM 0 ω ≤
        S.VR iP (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω -
          S.VL jM (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω := by
      linarith [hP (zero_le : (0 : ℝ≥0) ≤ S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω),
        hM (zero_le : (0 : ℝ≥0) ≤ S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω)]
    have eclock : clock (S.VR iP · ω) (S.VL jM · ω)
        (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) =
        Real.log (S.VR iP (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω -
          S.VL jM (S.sig (DF S.q S.ρL S.ρR iP jM ε) G T ε n n ω) ω) -
        Real.log (S.VR iP 0 ω - S.VL jM 0 ω) := by
      unfold clock
      exact Real.log_div (by linarith) hpos0.ne'
    rw [eZ, eZ0, ← eclock]
    linarith

/-! ### A run without left marks, with the seed coordinate -/

/-- The processes of a run of a word without left marks, with the coordinate `V` as a
zero-weight left mark at `0`. -/
def seedProc {Ω : Type} (q : ℝ) (w : Word) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ)
    (V : ℝ≥0 → Ω → ℝ) : Proc Ω (w.left.length + 1) w.right.length where
  q := q
  xL := (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ)
  xR := w.xR
  ρL := (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ)
  ρR := w.ρR
  W t ω := (X ω).W t
  VL := (Fin.cons V (fun i t ω => (X ω).left w i t) : Fin (w.left.length + 1) → ℝ≥0 → Ω → ℝ)
  VR i t ω := (X ω).right w i t
  B := B
  ζ ω := (X ω).life

/-- **Node 2.6 when the word has no left mark**, given the seed coordinate. -/
theorem n2_6_noLeft_of_coord (hS : N2_5.SeedCoordStatement) (q : ℝ) (w : Word) (hq : 0 < q)
    (hw : w.ready) (hr : w.total .right < avoid q) (x : ℝ) (hx : IsGreatest (w.sites .right) x)
    (hL : w.left = []) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  have hc : 2 * (2 + ∑ i, w.ρR i) < q := by
    rw [total_right] at hr
    unfold avoid at hr
    linarith
  have h0 : w.left.length = 0 := by rw [hL]; rfl
  have hz : ∀ j : Fin (w.left.length + 1), j = 0 := fun j =>
    Fin.ext (by have := j.isLt; rw [Fin.val_zero]; omega)
  refine n2_6_of_clockBound q w hq hw x hx fun i hxi _ e X hR => ?_
  have hiPlt : w.right.length - 1 < w.right.length := by
    have := i.isLt
    omega
  have hiP : ∀ j : Fin w.right.length, j ≤ ⟨w.right.length - 1, hiPlt⟩ := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  have hmem : w.xR ⟨w.right.length - 1, hiPlt⟩ ∈ w.sites .right :=
    ⟨w.ρR ⟨w.right.length - 1, hiPlt⟩, List.mem_iff_get.2 ⟨⟨w.right.length - 1, hiPlt⟩, rfl⟩⟩
  have hle : w.xR ⟨w.right.length - 1, hiPlt⟩ ≤ w.xR i := by
    rw [hxi]
    exact hx.2 hmem
  have heq : w.xR i = w.xR ⟨w.right.length - 1, hiPlt⟩ :=
    le_antisymm (hw.1.2.2.1 (hiP i)) hle
  obtain ⟨F, B, hPm, hE⟩ := hR.2.1
  haveI := hPm
  have hneg : ∀ j : Fin w.left.length, w.xL j < 0 := fun j => absurd j.isLt (by omega)
  obtain ⟨V, hE'⟩ := (N2_5.seedMark_of_coord hS).2 q hq w.xL w.xR w.ρL w.ρR hw.1 hneg e.law F
    _ _ _ B _ hE
  have hE2 : InteractingSLE.IsIntegratedSLEEvolution (seedProc q w X B V).q
      (seedProc q w X B V).xL (seedProc q w X B V).xR (seedProc q w X B V).ρL
      (seedProc q w X B V).ρR e.law F (seedProc q w X B V).W (seedProc q w X B V).VL
      (seedProc q w X B V).VR (seedProc q w X B V).B (seedProc q w X B V).ζ := hE'
  have hxL0 : ∀ j, (seedProc q w X B V).xL j = 0 := fun j => by
    rw [hz j]
    rfl
  have hρL0 : ∀ j, (seedProc q w X B V).ρL j = 0 := fun j => by
    rw [hz j]
    rfl
  have hord : InteractingSLE.IsOrderedForceWord (seedProc q w X B V).xL
      (seedProc q w X B V).xR :=
    ⟨fun a b _ => le_of_eq (by rw [hxL0 a, hxL0 b]), fun j => (hxL0 j).le, hw.1.2.2.1,
      hw.1.2.2.2⟩
  have hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition (seedProc q w X B V).ρL
      (seedProc q w X B V).ρR 0 (seedProc q w X B V).xL (seedProc q w X B V).xR := by
    rintro (h | h)
    · have hs : ∑ j ∈ Finset.univ.filter (fun j => (seedProc q w X B V).xL j = 0),
          (seedProc q w X B V).ρL j = 0 :=
        Finset.sum_eq_zero fun j _ => hρL0 j
      linarith
    · exact hw.2 (Or.inr h)
  have ho : -2 < ∑ j, (seedProc q w X B V).ρL j := by
    have hs : ∑ j, (seedProc q w X B V).ρL j = 0 := Finset.sum_eq_zero fun j _ => hρL0 j
    rw [hs]
    norm_num
  obtain ⟨C, f, hfm, hmom, hlim⟩ := exit_moment_ev (seedProc q w X B V) hE2 hord hthr hq hc ho
    ⟨w.right.length - 1, hiPlt⟩ hiP 0 (fun j => le_of_eq (hz j))
  refine clockBound_of_seq (fun ω t => (seedProc q w X B V).VL 0 t ω) C ?_ f hfm hmom ?_
  · filter_upwards [hE2.2.2.2.2] with ω hp hl
    have hpath : (seedProc q w X B V).Path ω := hp
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seedProc q w X B V).ζ ω := fun t => by
      show (t : ℝ≥0∞) < (X ω).life
      rw [hl]; exact ENNReal.coe_lt_top
    refine ⟨?_, fun s t hst => Proc.VL_anti hpath 0 hst (hlt t), fun t => ?_⟩
    · obtain ⟨-, -, -, -, hvLc, -⟩ := hpath
      exact continuousOn_univ.1 ((hvLc 0).mono fun t _ => hlt t)
    · obtain ⟨-, -, -, -, -, -, -, hLw, -⟩ := hpath
      exact hLw t (hlt t) 0
  · intro ε hε T M
    filter_upwards [hlim ε hε T M,
      ae_right_eq hR i ⟨w.right.length - 1, hiPlt⟩ (hiP i) heq] with ω h1 h2 hl hev
    rw [h2 hl] at hev
    exact h1 hl hev

/-- **Node 2.6**, given the seed coordinate. -/
theorem n2_6_of_coord (hS : N2_5.SeedCoordStatement) (q : ℝ) (w : Word) (hq : 0 < q)
    (hw : w.ready) (hr : w.total .right < avoid q) (hl : -2 < w.total .left)
    (x : ℝ) (hx : IsGreatest (w.sites .right) x) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  by_cases hL : w.left = []
  · exact n2_6_noLeft_of_coord hS q w hq hw hr x hx hL
  · exact n2_6_of_left q w hq hw hr hl x hx hL

end IGBlueprint.Lib.N2_6
