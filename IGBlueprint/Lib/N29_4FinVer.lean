import IGBlueprint.Lib.N29_4FinCapInf
import IGBlueprint.Lib.StageLaw

/-! # Node 29.4: adapted versions and the choice of the good event -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ} {t : ℝ≥0} {f g : Ω → ℝ}

/-- `f` agrees almost surely with an observation at time `t`. -/
def Ver (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (t : ℝ≥0) (f : Ω → ℝ) : Prop :=
  ∃ g, Measurable[nullAugmented F P t] g ∧ f =ᵐ[P] g

theorem Ver.of (h : Measurable[nullAugmented F P t] f) : Ver P F t f := ⟨f, h, ae_eq_rfl⟩

theorem Ver.congr (h : Ver P F t f) (hfg : f =ᵐ[P] g) : Ver P F t g := by
  obtain ⟨g', h1, h2⟩ := h; exact ⟨g', h1, hfg.symm.trans h2⟩

theorem Ver.sub (hf : Ver P F t f) (hg : Ver P F t g) : Ver P F t fun ω => f ω - g ω := by
  obtain ⟨f', h1, h2⟩ := hf
  obtain ⟨g', h3, h4⟩ := hg
  exact ⟨fun ω => f' ω - g' ω, h1.sub h3, by filter_upwards [h2, h4] with ω a b; rw [a, b]⟩

theorem meas_lim {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ} (h : ∀ n, Measurable (f n)) :
    Measurable fun ω => limUnder atTop fun n => f n ω :=
  (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem Ver.lim {f : ℕ → Ω → ℝ} (h : ∀ n, Ver P F t (f n))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : Ver P F t g := by
  choose f' h1 h2 using h
  refine ⟨fun ω => limUnder atTop fun n => f' n ω,
    @meas_lim Ω (nullAugmented F P t) f' h1, ?_⟩
  filter_upwards [hl, ae_all_iff.2 h2] with ω h3 h4
  simp only [h4] at h3
  exact h3.limUnder_eq.symm

/-- A measurable conull set inside an almost sure event is an event of every time. -/
theorem good_set {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∃ G, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, p ω := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  exact ⟨Nᶜ, h2.compl, by rwa [compl_compl], fun ω hω => by by_contra h; exact hω (h1 h)⟩

theorem good_mem (hG : MeasurableSet G) (h0 : P Gᶜ = 0) (t : ℝ≥0) : MeasurableSet[nullAugmented F P t] G := by
  have := (measurableSet_nullAugmented_of_null (𝓕 := F) hG.compl h0 t).compl
  rwa [compl_compl] at this

theorem ver_of_sets (h : ∀ c : ℚ, ∃ B, MeasurableSet[nullAugmented F P t] B ∧ ∀ᵐ ω ∂P, f ω < c ↔ ω ∈ B) :
    Ver P F t f := by
  choose B hB1 hB2 using h
  obtain ⟨G, hG, hG0, hGp⟩ := good_set (ae_all_iff.2 hB2)
  have hGt := good_mem (F := F) hG hG0 t
  refine ⟨fun ω => if ω ∈ G then f ω else 0, ?_, ?_⟩
  · have hb : Real.measurableSpace = .generateFrom (⋃ a : ℚ, {Iio (a : ℝ)}) :=
      Real.borel_eq_generateFrom_Iio_rat
    rw [hb]
    refine @measurable_generateFrom _ _ (nullAugmented F P t) _ _ fun s hs => ?_
    obtain ⟨c, rfl⟩ := mem_iUnion.1 hs
    have e1 : (fun ω => if ω ∈ G then f ω else 0) ⁻¹' Iio (c : ℝ) = (G ∩ B c) ∪ (Gᶜ ∩ {_ω | (0 : ℝ) < c}) := by
      ext ω
      by_cases hω : ω ∈ G
      · simp [hω, hGp ω hω c]
      · simp [hω]
    rw [e1]
    exact (hGt.inter (hB1 c)).union (hGt.compl.inter (MeasurableSet.const _))
  · have : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
    filter_upwards [this] with ω hω
    simp [hω]

/-! ### The path observables -/

section
variable (hX : ∀ᵐ ω ∂P, (X ω).valid) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t)
include hX hA

theorem ηmeas (t : ℝ≥0) : ∀ s ≤ t, Measurable[nullAugmented F P t] fun ω => (X ω).η s := fun s hs =>
  (hA s).mono ((le_nullAugmented F P s).trans ((nullAugmented F P).mono hs)) le_rfl

theorem ver_VV (hw : w.legal) (t : ℝ≥0) (i : Ix w) : Ver P F t fun ω => VV (X ω) w t i := by
  obtain ⟨G, hG, hG0, hGp⟩ := good_set hX
  refine ⟨_, @measurable_mark Ω (nullAugmented F P t) X G t (good_mem hG hG0 t) hGp (ηmeas hX hA t)
    (sd w i) _ (sign_xx hw i), ?_⟩
  have : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  filter_upwards [this] with ω hω
  simp [hω, VV]

theorem ver_cap (t : ℝ≥0) : Ver P F t fun ω => ((X ω).cap t : ℝ) := by
  obtain ⟨G, hG, hG0, hGp⟩ := good_set hX
  refine ⟨_, @measurable_cap Ω (nullAugmented F P t) X G t (good_mem hG hG0 t) hGp (ηmeas hX hA t), ?_⟩
  have : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  filter_upwards [this] with ω hω
  simp [hω]

omit hA in
/-- **The first coefficient is adapted.** -/
theorem ver_Abar {hf : Ω → HField} {Mf : ChordMeans Ω} (hm : IsMeanProcess P F X hf Mf) (t : ℝ≥0)
    (hl : ∀ᵐ ω ∂P, Tendsto (Fk q w b (Mf ω t)) atTop (𝓝 (Abar q w b (Mf ω t)))) :
    Ver P F t fun ω => Abar q w b (Mf ω t) := by
  set f : ℕ → Ω → ℝ := fun k ω =>
    if h : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ) then
      -((k : ℝ) * (condExp (F t) P (fun y => hf y (tst _ h)) ω / mass - K0 q w b)) / (2 * cc q) else 0 with hfdef
  refine Ver.lim (f := f) (fun k => Ver.of ?_) ?_
  · simp only [hfdef]
    split_ifs with h
    · have h1 : Measurable[nullAugmented F P t] (condExp (F t) P fun y => hf y (tst _ h)) :=
        stronglyMeasurable_condExp.measurable.mono (le_nullAugmented F P t) le_rfl
      exact (((h1.div_const _).sub_const _).const_mul _).neg.div_const _
    · exact measurable_const
  · have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ h : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ),
        (X ω).survives (tst _ h) t → Mf ω t (tst _ h) = condExp (F t) P (fun y => hf y (tst _ h)) ω := by
      refine ae_all_iff.2 fun k => ?_
      by_cases h : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ)
      · filter_upwards [hm t (tst _ h)] with ω hω _ using hω
      · exact ae_of_all _ fun ω h' => absurd h' h
    filter_upwards [hl, h1, hX] with ω h2 h3 ha
    refine h2.congr' ?_
    obtain ⟨M, hM⟩ := (isCompact_Icc.image (ha.1.norm)).isBounded.bddAbove (s := (fun s => ‖(X ω).η s‖) '' Icc 0 t)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * max M 1)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hkM : 2 * max M 1 < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
    have h4 : closedBall (((k : ℝ) : ℂ) * Complex.I) 1 ⊆ (hWin : Set ℂ) :=
      ball_win (by rw [kI_im]; linarith [le_max_right M 1])
    have h5 := h3 k h4 (tst_survives h4 (ball_ext ha (M := max M 1) (le_max_right _ _) (fun s hs =>
      (hM ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)) (by simpa using hkM)))
    simp only [hfdef, dif_pos h4]
    unfold Fk Mb
    rw [dif_pos h4, h5]

end

/-- Dyadic times. -/
def dy (p : ℕ × ℕ) : ℝ≥0 := (p.1 : ℝ≥0) / 2 ^ p.2

theorem meas_dyadic (hG : ∀ t, MeasurableSet[nullAugmented F P t] G) {f : Ω → ℝ≥0 → ℝ}
    (hf : ∀ ω ∈ G, Continuous (f ω)) (hd : ∀ p, Measurable[nullAugmented F P (dy p)]
      fun ω => if ω ∈ G then f ω (dy p) else 0) (t : ℝ≥0) :
    Measurable[nullAugmented F P t] fun ω => if ω ∈ G then f ω t else 0 := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
  · have := hd (0, 0)
    have e1 : dy (0, 0) = t := by rw [← h0]; simp [dy]
    rwa [e1] at this
  · refine @measurable_of_tendsto_metrizable _ _ (nullAugmented F P t) _ _ _ _
      (fun (n : ℕ) ω => if ω ∈ G then f ω (StageLaw.dB n t) else 0) _ (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · exact (hd (StageLaw.dIdx n t, n)).mono ((nullAugmented F P).mono (StageLaw.dB_lt h0 n).le) le_rfl
    · by_cases hω : ω ∈ G
      · simp only [hω, if_true]
        exact ((hf ω hω).tendsto t).comp ((StageLaw.tendsto_dB h0).mono_right nhdsWithin_le_nhds)
      · simp only [hω, if_false]; exact tendsto_const_nhds

/-- **The good event and the preliminary structure.** -/
theorem pre_of (hX : ∀ᵐ ω ∂P, (X ω).valid) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t) (hw : w.legal)
    (hc : ∀ᵐ ω ∂P, Continuous (Wb ω))
    (hi : ∀ᵐ ω ∂P, ∀ t, Wb ω t ∈ Icc ((X ω).edge .left t) ((X ω).edge .right t))
    (hW : ∀ t, Ver P F t fun ω => Wb ω t) (hAl : ∀ t, Ver P F t fun ω => Al X w Wb e ω t)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∃ G, Pre P F X w G Wb e ∧ ∀ ω ∈ G, p ω := by
  choose gW hW1 hW2 using hW
  choose gA hA1 hA2 using hAl
  obtain ⟨G, hG, hG0, hGp⟩ := good_set (hX.and (hc.and (hi.and (hp.and
    ((ae_all_iff.2 fun p => hW2 (dy p)).and (ae_all_iff.2 fun p => hA2 (dy p)))))))
  have hGt := good_mem (F := F) hG hG0
  refine ⟨G, ⟨hG, hG0, fun ω hω => (hGp ω hω).1, hA, fun ω hω => (hGp ω hω).2.1,
    fun ω hω => (hGp ω hω).2.2.1, ?_, ?_⟩, fun ω hω => (hGp ω hω).2.2.2.1⟩
  · refine meas_dyadic hGt (fun ω hω => (hGp ω hω).2.1) fun p => ?_
    have : (fun ω => if ω ∈ G then Wb ω (dy p) else 0) = fun ω => if ω ∈ G then gW (dy p) ω else 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp only [hω, if_true]; exact (hGp ω hω).2.2.2.2.1 p
      · simp only [hω, if_false]
    rw [this]
    exact Measurable.ite (m := nullAugmented F P (dy p)) (hGt _) (hW1 _) measurable_const
  · refine meas_dyadic hGt (fun ω hω => Ap_cont (hGp ω hω).1 hw (hGp ω hω).2.1 _) fun p => ?_
    have : (fun ω => if ω ∈ G then Al X w Wb e ω (dy p) else 0) =
        fun ω => if ω ∈ G then gA (dy p) ω else 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp only [hω, if_true]; exact (hGp ω hω).2.2.2.2.2 p
      · simp only [hω, if_false]
    rw [this]
    exact Measurable.ite (m := nullAugmented F P (dy p)) (hGt _) (hA1 _) measurable_const

end IGBlueprint.Lib.N29_4Fin
