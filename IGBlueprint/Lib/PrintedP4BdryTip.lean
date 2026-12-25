import IGBlueprint.Lib.PrintedP4BdryTipDef

/-!
# The tip of a flow line from the boundary: the driver, the chart and the rest of the line

`UnionBdryTipGermFull` follows from `BdryTipFuture`. Proved here: the field `h'`, a driver which is
continuous at all times (the driver has a limit at a finite lifetime), and that small half disks of the
chart lie in the complement of the other traces.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- A forward hull at time `t` only sees the driver on a slightly longer interval; no continuity is needed. -/
theorem fwdHull_eq_of_eqOn_lt {W W' : ℝ → ℝ} {t r : ℝ} (htr : t < r) (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) r, W s = W' s) :
    QuantumZipper.fwdHull W t = QuantumZipper.fwdHull W' t := by
  have key : ∀ {V V' : ℝ → ℝ}, (∀ s ∈ Set.Icc (0 : ℝ) r, V s = V' s) → ∀ z,
      QuantumZipper.swallowTime V' z ≤ ENNReal.ofReal t →
      QuantumZipper.swallowTime V z ≤ ENNReal.ofReal t := by
    intro V V' hVV z hz
    refine sSup_le ?_
    rintro _ ⟨T, ⟨-, u, hu⟩, rfl⟩
    by_contra hc
    have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff'.1 (not_le.1 hc)).1
    have htm : t < min T r := lt_min htT htr
    have hm : QuantumZipper.IsForwardSol V z (min T r) u :=
      ⟨hu.1.mono (Set.Icc_subset_Icc le_rfl (min_le_left _ _)),
        fun s hs => hu.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    have hm' := QuantumZipper.isForwardSol_congr_drive
      (fun s hs => hVV s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hm
    have hle : ENNReal.ofReal (min T r) ≤ QuantumZipper.swallowTime V' z :=
      le_sSup ⟨_, ⟨ht.trans htm.le, u, hm'⟩, rfl⟩
    exact not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htm)).2 htm) (hle.trans hz)
  unfold QuantumZipper.fwdHull
  ext z
  exact and_congr_right fun _ => ⟨key (fun s hs => (h s hs).symm) z, key h z⟩

/-- The driver up to the lifetime, held at its limit afterwards. -/
def heldDriver (w : ℝ≥0 → ℝ) (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  if (t : ℝ≥0∞) < ζ then w t else if ζ = 0 then 0 else limUnder (𝓝[<] ζ.toNNReal) w

theorem heldDriver_spec {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} (hw0 : w 0 = 0)
    (hc : ContinuousOn w {t | (t : ℝ≥0∞) < ζ})
    (hlim : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ → ∃ w₀, Tendsto w (𝓝[<] T) (𝓝 w₀)) :
    Continuous (heldDriver w ζ) ∧ heldDriver w ζ 0 = 0 := by
  induction ζ using ENNReal.recTopCoe with
  | top =>
    have h1 : heldDriver w ⊤ = w := funext fun t => if_pos ENNReal.coe_lt_top
    have h2 : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := eq_univ_of_forall fun _ => ENNReal.coe_lt_top
    rw [h2] at hc
    rw [h1]
    exact ⟨continuousOn_univ.1 hc, hw0⟩
  | coe T =>
    rcases eq_or_ne T 0 with rfl | hT
    · have h1 : heldDriver w ((0 : ℝ≥0) : ℝ≥0∞) = fun _ => 0 := by
        funext t
        unfold heldDriver
        rw [if_neg (by simp), if_pos ENNReal.coe_zero]
      rw [h1]
      exact ⟨continuous_const, rfl⟩
    have hT0 : 0 < T := pos_iff_ne_zero.2 hT
    obtain ⟨w₀, h0⟩ := hlim T hT0 rfl
    haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
    have hbefore : ∀ t : ℝ≥0, t < T → heldDriver w (T : ℝ≥0∞) t = w t := fun t ht =>
      if_pos (ENNReal.coe_lt_coe.2 ht)
    have hafter : ∀ t : ℝ≥0, T ≤ t → heldDriver w (T : ℝ≥0∞) t = w₀ := by
      intro t ht
      unfold heldDriver
      rw [if_neg (not_lt.2 (ENNReal.coe_le_coe.2 ht)), if_neg (by simpa using hT),
        ENNReal.toNNReal_coe, h0.limUnder_eq]
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, ?_⟩
    swap
    · rw [hbefore 0 hT0, hw0]
    rcases lt_trichotomy t T with ht | rfl | ht
    · have h1 : ContinuousAt w t := hc.continuousAt
        (Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs => ENNReal.coe_lt_coe.2 hs)
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact (hbefore s hs).symm
    · show Tendsto _ (𝓝 t) (𝓝 (heldDriver w (t : ℝ≥0∞) t))
      rw [hafter t le_rfl, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
      constructor
      · refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hbefore s hs).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hafter s hs).symm
    · refine (continuousAt_const (y := w₀)).congr ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hafter s (le_of_lt hs)).symm

/-- **The rest of the line, read in its own chart, is the graph of the field there.** This is the one
part of `UnionBdryTipGermFull` which is not proved here: a restart of a line from `ℝ` at a stop which
depends on the other lines. -/
def BdryTipFuture : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    HasLawOn P h b.law →
  ∀ (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool),
    (∀ j, AEMeasurable (σ j) P) → (∀ j, AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
    (∀ j l : Fin N, j < l → ξ j = ξ l → w j = false → w l = false → ∀ᵐ ω ∂P, ρ j ω ≤ ρ l ω) →
    (∀ (j l : Fin N) (i : Fin p), j < l → ξ j = .inl i → ξ l = .inl i →
      ∀ᵐ ω ∂P, σ j ω ≤ σ l ω) →
  ∀ (j : Fin N) (i : Fin p), ξ j = .inl i → (∀ l : Fin N, j < l → ξ l ≠ .inl i) →
    ∀ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ),
      (∀ ω, InteractingSLE.IsTranslateAddConst (x i) (φ i * chi k) (h ω) (h' ω)) →
      (∀ᵐ ω ∂P, Continuous (W ω) ∧ W ω 0 = 0 ∧
        InteractingSLE.IsGeneratingTrace (W ω) (ζ i ω) (fun t => η i ω t - x i)) →
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) = σ j ω → (s : ℝ≥0∞) < ζ i ω → η i ω s ∈ H →
        η i ω s ∉ otherSeenBdry η z γ k θ ξ σ ρ w i ω →
          ∀ᶠ m : ℕ in atTop,
            ((bdryStage (W ω) (η i ω) (ζ i ω) (x i)).liftedFuture s).through (outerCircle ((1/2 : ℝ)^m)) =
              capGraph k (Word.bare, (1/2 : ℝ)^m, ⟨hCap (2*(1/2 : ℝ)^m), restrictField (hCap (2*(1/2 : ℝ)^m))
                ((bdryStage (W ω) (η i ω) (ζ i ω) (x i)).active k (h' ω) s)⟩)

/-- **A line from the boundary at its tip**, given the rest of the line in its chart. -/
theorem unionBdryTipGermFull_of_future (H0 : BdryTipFuture) : UnionBdryTipGermFull := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ wh hσ hρ hσζ hord1 hord2 hmono hmonoσ j i hj hlast
  obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hη i
  have hae := hC.1.2.2.2.2
  set W' : Ω → ℝ≥0 → ℝ := fun ω => heldDriver (fun t => W t ω) (ζ i ω) with hW'
  have hdr : ∀ᵐ ω ∂P, Continuous (W' ω) ∧ W' ω 0 = 0 ∧
      InteractingSLE.IsGeneratingTrace (W' ω) (ζ i ω) (fun t => η i ω t - x i) := by
    filter_upwards [hae, hgen,
      InteractingSLE.Theorem14.GW2JDetR7.ae_terminal_bad_prefix hk.1 hC.1] with ω hp hg hl
    obtain ⟨h1, h2⟩ := heldDriver_spec (w := fun t => W t ω) (ζ := ζ i ω) hp.1 hp.2.2.2.1
      fun T hT0 hTζ => by
        obtain ⟨w₀, vL₀, vR₀, hconv, -⟩ := hl T hT0 hTζ
        exact ⟨w₀, (continuous_fst.tendsto _).comp hconv⟩
    refine ⟨h1, h2, hg.1, hg.2.1, fun t ht => ?_⟩
    obtain ⟨r, htr, hrζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have hcg : QuantumZipper.fwdHull (fun s : ℝ => W' ω s.toNNReal) t =
        QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t := by
      refine fwdHull_eq_of_eqOn_lt (r := (r : ℝ)) (by exact_mod_cast htr) t.2 fun s hs => ?_
      have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
      exact if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsr) hrζ)
    rw [hcg]
    exact hg.2.2 t ht
  refine ⟨h', W', hT, hdr, ?_⟩
  have hclosed : ∀ ω, IsClosed (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) := fun ω =>
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      unfold fullSeen
      rcases ξ l with a | a
      · exact isClosed_closure
      · show IsClosed (if wh l then _ else _)
        split_ifs <;> exact isClosed_closure
  have hfut := H0 (Ω := Ω) (p := p) (q := q) (N := N) P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ wh hσ hρ hσζ hord1 hord2 hmono hmonoσ j i hj hlast h' W' hT hdr
  filter_upwards [hdr, hfut] with ω hd hf s hs hsζ hsH hsT
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have htend := hd.2.2.tendsto_fwdMapInv_tip hd.1.continuousOn hd.2.1 hsζ
  have hopen : IsOpen ((fun w : ℂ => w + (x i : ℂ)) ⁻¹' (H \ otherSeenBdry η z γ k θ ξ σ ρ wh i ω)) :=
    (hHo.sdiff (hclosed ω)).preimage (continuous_id.add continuous_const)
  have hmem : η i ω s - (x i : ℂ) ∈
      (fun w : ℂ => w + (x i : ℂ)) ⁻¹' (H \ otherSeenBdry η z γ k θ ξ σ ρ wh i ω) := by
    rw [mem_preimage, sub_add_cancel]
    exact ⟨hsH, hsT⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (htend.eventually (hopen.mem_nhds hmem))
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * (1/2 : ℝ)^m < δ := by
    have h1 : Tendsto (fun m : ℕ => 2 * (1/2 : ℝ)^m) atTop (𝓝 (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hδ
  have hchart : ∀ᶠ m : ℕ in atTop, ∀ w ∈ halfDisk (2 * (1/2 : ℝ)^m),
      (bdryStage (W' ω) (η i ω) (ζ i ω) (x i)).unzip s w + (x i : ℂ) ∈
        H \ otherSeenBdry η z γ k θ ξ σ ρ wh i ω := by
    filter_upwards [hsmall] with m hm w hw
    exact hsub ⟨Metric.ball_subset_ball hm.le hw.2, hw.1⟩
  exact hchart.and (hf s hs hsζ hsH hsT)

end IGBlueprint.PrintedIV

