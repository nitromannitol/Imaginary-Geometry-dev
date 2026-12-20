import IGBlueprint.Lib.LbHit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2

/-- Localize the last gap simultaneously at a shrinking positive lower
barrier, the Brownian level, and the total variation of its drift.
On each path which never hits zero the resulting times escape to infinity. -/
theorem lower_gap_localizations {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {S B d : ℝ≥0 → Ω → ℝ} {G : Set Ω}
    (hG : MeasurableSet[F 0] G) (hSa : StronglyAdapted F S) (hSc : ∀ x, Continuous (S · x))
    (hBa : StronglyAdapted F B) (hBc : ∀ x, Continuous (B · x)) (hB0 : ∀ x, B 0 x = 0)
    (hd : IsStronglyProgressive F d) (hdi : ∀ x ∈ G, ∀ T : ℝ≥0,
      IntervalIntegrable (fun u => d u.toNNReal x) volume 0 T)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hstart : ∀ n x, ε n ≤ S 0 x) :
    ∃ σ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime F fun x => (σ n x:WithTop ℝ≥0)) ∧
      (∀ n x, σ n x ≤ n) ∧ (∀ n x, x ∉ G → σ n x = 0) ∧
      (∀ n x, x ∈ G → ∀ t ≤ σ n x, ε n ≤ S t x ∧ |B t x| ≤ n ∧
        (∫ u in (0:ℝ)..(t:ℝ), |d u.toNNReal x|) ≤ n) ∧
      ∀ x ∈ G, (∀ t, 0 < S t x) → Tendsto (fun n => σ n x) atTop atTop := by
  let I := fun (t : ℝ≥0) (x : Ω) => ∫ u in (0:ℝ)..(t:ℝ), |d u.toNNReal x|
  have habs : IsStronglyProgressive F (fun t x => |d t x|) := fun i =>
    (continuous_abs.measurable.comp (hd i).measurable).stronglyMeasurable
  have hIm (t : ℝ≥0) : Measurable[F t] (I t) :=
    InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive habs t
  have hIc (x : Ω) (hx : x ∈ G) : Continuous (I · x) :=
    IGBlueprint.Lib.LbHit.continuous_prim fun T hT => by
      have hh := (hdi x hx T.toNNReal).abs
      rwa [Real.coe_toNNReal _ hT] at hh
  let φ := fun n t x => if x ∈ G then max (ε n-S t x) (max (|B t x|-(n:ℝ)) (I t x-n)) else -1
  have hφm (n : ℕ) (t : ℝ≥0) : Measurable[F t] (φ n t) := by
    letI : MeasurableSpace Ω := F t
    exact Measurable.ite (F.mono zero_le _ hG)
      ((measurable_const.sub (hSa t).measurable).max (((hBa t).measurable.abs.sub_const _).max ((hIm t).sub_const _))) measurable_const
  have hφc (n : ℕ) (x : Ω) : Continuous (φ n · x) := by
    by_cases hx : x ∈ G
    · simp only [φ,if_pos hx]
      exact (continuous_const.sub (hSc x)).max (((hBc x).abs.sub continuous_const).max ((hIc x hx).sub continuous_const))
    · simpa [φ,hx] using (continuous_const : Continuous (fun _ : ℝ≥0 => (-1:ℝ)))
  let σ := fun n x => if x ∈ G then hittingBtwn (φ n) (Ici 0) 0 n x else 0
  have hσ (n : ℕ) : IsStoppingTime F fun x => (σ n x:WithTop ℝ≥0) := by
    have hH := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := F)
      (U := φ n) (hφm n) (hφc n) (isClosed_Ici (a := (0:ℝ))) (n:ℝ≥0)
    intro t
    have hm : MeasurableSet[F t] G := F.mono zero_le (G : Set Ω) hG
    have he : {x | (σ n x:WithTop ℝ≥0) ≤ t} =
        (G ∩ {x | ((hittingBtwn (φ n) (Ici 0) 0 (n:ℝ≥0) x : ℝ≥0) : WithTop ℝ≥0) ≤ t}) ∪ Gᶜ := by
      ext x
      by_cases hx : x ∈ G <;> simp [σ,hx]; exact WithTop.coe_le_coe.2 zero_le
    rw [he]
    exact (hm.inter (hH t)).union hm.compl
  have hσT (n : ℕ) (x : Ω) : σ n x ≤ n := by
    unfold σ
    split_ifs
    · exact hittingBtwn_le _
    · exact zero_le
  have hσG (n : ℕ) (x : Ω) (hx : x ∉ G) : σ n x = 0 := by simp [σ,hx]
  have hbounds (n : ℕ) (x : Ω) (hx : x ∈ G) (t : ℝ≥0) (ht : t ≤ σ n x) :
      ε n ≤ S t x ∧ |B t x| ≤ n ∧ I t x ≤ n := by
    have h0 : φ n 0 x ≤ 0 := by
      simp only [φ,if_pos hx,hB0,abs_zero,zero_sub,I,NNReal.coe_zero,intervalIntegral.integral_same,max_le_iff]
      exact ⟨sub_nonpos.2 (hstart n x),neg_nonpos.mpr (Nat.cast_nonneg _),neg_nonpos.mpr (Nat.cast_nonneg _)⟩
    have hh := IGBlueprint.Lib.ChartIto.le_zero_of_le_hitting (hφc n x) h0 (show t ≤ hittingBtwn (φ n) (Ici 0) 0 n x from by simpa [σ,hx] using ht)
    simp only [φ,if_pos hx,max_le_iff,sub_nonpos] at hh
    exact hh
  refine ⟨σ,hσ,hσT,hσG,hbounds,?_⟩
  intro x hx hpos
  apply tendsto_atTop.2
  intro T
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := T))) (hSc x).continuousOn
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn (hBc x).continuousOn
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_bound_of_continuousOn (hIc x hx).continuousOn
  have hE := (hε0.eventually (Iio_mem_nhds (hpos t)))
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max (max R A) (T:ℝ))
  filter_upwards [hE,hN] with n hn hN
  have hTn : T ≤ n := by exact_mod_cast ((le_max_right (max R A) (T:ℝ)).trans_lt hN).le
  by_contra hh
  have hσlt : hittingBtwn (φ n) (Ici 0) 0 n x < T := by
    have he : σ n x < T := lt_of_not_ge hh
    simpa [σ,hx] using he
  obtain ⟨u,hu,hv⟩ := (hittingBtwn_lt_iff T hTn).1 hσlt
  simp only [φ,if_pos hx,mem_Ici,le_max_iff] at hv
  rcases hv with hv|hv|hv
  · have hh : S t x ≤ S u x := hmin ⟨hu.1,hu.2.le⟩
    linarith
  · have hh := hR u ⟨hu.1,hu.2.le⟩
    rw [Real.norm_eq_abs] at hh
    linarith [le_max_left R A,le_max_left (max R A) (T:ℝ)]
  · have hh := hA u ⟨hu.1,hu.2.le⟩
    rw [Real.norm_eq_abs] at hh
    linarith [le_max_right R A,le_max_left (max R A) (T:ℝ),le_abs_self (I u x)]

end IGBlueprint.Lib.N35_2
