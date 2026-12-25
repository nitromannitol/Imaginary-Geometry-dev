import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Lib.PrintedR4AExhaust
import IGBlueprint.Lib.PrintedR4ACrossings
import InteractingSLE.Spec.Coupling.Assembly11Drv
import InteractingSLE.Spec.Ito.Measurability
import QuantumZipper.Proofs.Thm11.ForwardClock
import QuantumZipper.Proofs.Zipper.F1Side

/-!
# Stopping times which exhaust the lifetime of a singular line

Lemma 0 of the proof that a singular line has a limit at a finite end of its lifetime: there are
stopping times `T m` of the drive filtration with `T m < ζ` which increase to `ζ`.

The coupling is stated at stopping times before `ζ` only, and `SingularPath` alone does not forbid a
finite `ζ` at which the driving function has no limit. So the times are built from processes of
which one is unbounded in each way the lifetime can end: the size of the drive and of `1 / Im ξ`,
the numbers of crossings of the drive, and, for each group of force points of weight at most `-2`,
the inverse of the gap between the drive and the group.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

/-! ### Suprema over rational times -/

/-- The supremum of `f` over the rational times before `t`. -/
def ratSup (f : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ i, ⨆ _ : ratTime i < t, f (ratTime i)

theorem ratSup_mono (f : ℝ≥0 → ℝ≥0∞) : Monotone (ratSup f) := fun _ _ htu =>
  iSup_mono fun i => iSup_le fun h => le_iSup_of_le (lt_of_lt_of_le h htu) le_rfl

theorem le_ratSup {f : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0} {i : ℕ} (h : ratTime i < t) :
    f (ratTime i) ≤ ratSup f t :=
  le_iSup_of_le i (le_iSup_of_le h le_rfl)

theorem measurable_ratSup {Ω : Type*} [MeasurableSpace Ω] {f : ℝ≥0 → Ω → ℝ≥0∞} {t : ℝ≥0}
    (hf : ∀ s, s < t → Measurable (f s)) : Measurable fun ω => ratSup (fun s => f s ω) t :=
  Measurable.iSup fun i => by
    by_cases h : ratTime i < t
    · simpa only [iSup_pos h] using hf _ h
    · simp only [iSup_neg h]
      exact measurable_const

theorem coe_lt_exists {s : ℝ≥0} {Z : ℝ≥0∞} (h : (s : ℝ≥0∞) < Z) :
    ∃ t : ℝ≥0, s < t ∧ (t : ℝ≥0∞) < Z := by
  obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  exact ⟨t, ENNReal.coe_lt_coe.1 h1, h2⟩

theorem continuousOn_before {g : ℝ≥0 → ℝ} {Z : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → ContinuousOn g (Iic t)) :
    ContinuousOn g {s : ℝ≥0 | (s : ℝ≥0∞) < Z} := by
  intro s hs
  obtain ⟨t, hst, ht⟩ := coe_lt_exists hs
  exact ((h t ht).continuousAt (Iic_mem_nhds hst)).continuousWithinAt

theorem ratSup_ne_top {f : ℝ≥0 → ℝ≥0∞} {g : ℝ≥0 → ℝ} {t : ℝ≥0} (hg : ContinuousOn g (Iic t))
    (hf : ∀ s, s < t → f s = ENNReal.ofReal (g s)) : ratSup f t ≠ ∞ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (hg.mono fun x hx => hx.2)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun i => iSup_le fun h => ?_)
  rw [hf _ h]
  exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem g ⟨zero_le, h.le⟩))

/-- If the supremum stays below `C` at all times before `Z`, then `g ≤ C` before `Z`. -/
theorem le_of_ratSup_le {f : ℝ≥0 → ℝ≥0∞} {g : ℝ≥0 → ℝ} {Z : ℝ≥0∞} {C : ℝ≥0}
    (hg : ContinuousOn g {s : ℝ≥0 | (s : ℝ≥0∞) < Z})
    (hf : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Z → f s = ENNReal.ofReal (g s))
    (hC : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → ratSup f t ≤ C) :
    ∀ p : ℝ≥0, (p : ℝ≥0∞) < Z → g p ≤ C := by
  intro p hp
  by_contra hlt
  rw [not_le] at hlt
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < Z} := isOpen_lt ENNReal.continuous_coe
    continuous_const
  have hat : ContinuousAt g p := hg.continuousAt (hopen.mem_nhds hp)
  obtain ⟨u, hpu, hu⟩ := coe_lt_exists hp
  have hev : ∀ᶠ s in 𝓝 p, (C : ℝ) < g s := hat.eventually (eventually_gt_nhds hlt)
  obtain ⟨u', hpu', hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨u, hpu⟩
  obtain ⟨i, hi1, hi2⟩ := exists_ratTime (lt_min hpu' hpu)
  have hiZ : (ratTime i : ℝ≥0∞) < Z :=
    lt_trans (ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hi2 (min_le_right _ _))) hu
  have hgi : (C : ℝ) < g (ratTime i) := hsub ⟨hi1.le, lt_of_lt_of_le hi2 (min_le_left _ _)⟩
  obtain ⟨t, hit, ht⟩ := coe_lt_exists hiZ
  have h1 : f (ratTime i) ≤ C := (le_ratSup hit).trans (hC t ht)
  rw [hf _ hiZ, ← ENNReal.ofReal_coe_nnreal] at h1
  exact absurd ((ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).1 h1) (not_le.2 hgi)

theorem crossCount_congr {w w' : ℝ≥0 → ℝ} {a b : ℝ} {t : ℝ≥0} (h : ∀ s, s < t → w s = w' s) :
    crossCount w a b t = crossCount w' a b t := by
  have key : ∀ n, HasCrossings w a b t n ↔ HasCrossings w' a b t n := by
    intro n
    constructor
    · rintro ⟨s, h1, h2, h3⟩
      exact ⟨s, h1, h2, fun k => by rw [← h _ (h2 k)]; exact h3 k⟩
    · rintro ⟨s, h1, h2, h3⟩
      exact ⟨s, h1, h2, fun k => by rw [h _ (h2 k)]; exact h3 k⟩
  unfold crossCount
  exact iSup_congr fun n => by rw [propext (key n)]

/-! ### One side of the force points, read by the gaps to the drive -/

section Gaps

variable {n : ℕ} {d : Fin n → ℝ≥0 → ℝ} {ρ : Fin n → ℝ} {Z : ℝ≥0∞}

/-- The gap of the point `k` is positive while the next point is off the drive and the line is not at
the threshold, if the weights up to `k` sum to at most `-2`. -/
theorem gap_pos (hd0 : ∀ i s, 0 ≤ d i s) (hmono : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Z → Monotone fun i => d i s)
    (hthr : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Z → ¬ (∑ i ∈ Finset.univ.filter (fun i => d i s = 0), ρ i) ≤ -2)
    {k : Fin n} (hk : (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < Z) (hnext : ∀ i : Fin n, (i : ℕ) = k + 1 → 0 < d i s) : 0 < d k s := by
  refine lt_of_le_of_ne (hd0 k s) fun h0 => hthr s hs ?_
  have hset : Finset.univ.filter (fun i => d i s = 0) = Finset.univ.filter (fun i => i ≤ k) := by
    refine Finset.filter_congr fun i _ => ⟨fun hi => ?_, fun hi => ?_⟩
    · by_contra hik
      rw [not_le] at hik
      have hk1 : (k : ℕ) + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hik) i.isLt
      have h1 := hnext ⟨k + 1, hk1⟩ rfl
      have h2 : d ⟨k + 1, hk1⟩ s ≤ d i s := hmono s hs (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hik))
      exact absurd hi (lt_of_lt_of_le h1 h2).ne'
    · exact le_antisymm ((hmono s hs hi).trans h0.symm.le) (hd0 i s)
  rw [hset]
  exact hk

/-- The condition at time `s`: the next point has stayed at distance `δ` since `r`. -/
def FarSince (d : Fin n → ℝ≥0 → ℝ) (k : Fin n) (r : ℝ≥0) (δ : ℝ) (s : ℝ≥0) : Prop :=
  r ≤ s ∧ ∀ j, r ≤ ratTime j → ratTime j ≤ s → ∀ i : Fin n, (i : ℕ) = k + 1 → δ ≤ d i (ratTime j)

/-- The inverse gap of the point `k` at times when the next point has stayed far. -/
def gapVal (d : Fin n → ℝ≥0 → ℝ) (ρ : Fin n → ℝ) (k : Fin n) (r : ℝ≥0) (δ : ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  if (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2 ∧ FarSince d k r δ s then
    ENNReal.ofReal (d k s)⁻¹ else 0

theorem measurable_gapVal {Ω : Type*} [MeasurableSpace Ω] {D : Fin n → ℝ≥0 → Ω → ℝ} (ρ : Fin n → ℝ)
    (k : Fin n) (r : ℝ≥0) (δ : ℝ) {s : ℝ≥0} (hD : ∀ i u, u ≤ s → Measurable (D i u)) :
    Measurable fun ω => gapVal (fun i u => D i u ω) ρ k r δ s := by
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (hD k s le_rfl).inv) measurable_const
  have e : {ω | (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2 ∧
        FarSince (fun i u => D i u ω) k r δ s} =
      {_ω | (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2 ∧ r ≤ s} ∩
        ⋂ j, ⋂ _ : r ≤ ratTime j, ⋂ _ : ratTime j ≤ s, ⋂ i : Fin n, ⋂ _ : (i : ℕ) = k + 1,
          {ω | δ ≤ D i (ratTime j) ω} := by
    ext ω
    simp only [FarSince, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    tauto
  rw [e]
  refine (MeasurableSet.const _).inter ?_
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hj =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hD i _ hj)

theorem ratSup_gapVal_ne_top (hd0 : ∀ i s, 0 ≤ d i s)
    (hmono : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Z → Monotone fun i => d i s)
    (hthr : ∀ s : ℝ≥0, (s : ℝ≥0∞) < Z → ¬ (∑ i ∈ Finset.univ.filter (fun i => d i s = 0), ρ i) ≤ -2)
    (k : Fin n) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < Z)
    (hdc : ∀ i, ContinuousOn (d i) (Iic t)) : ratSup (gapVal d ρ k (ratTime j) δ) t ≠ ∞ := by
  set r := ratTime j with hr
  by_cases hk : (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2
  swap
  · have h0 : ratSup (gapVal d ρ k r δ) t = 0 := by
      refine le_antisymm (iSup_le fun i => iSup_le fun _ => ?_) zero_le
      rw [gapVal, if_neg fun h => hk h.1]
    rw [h0]
    exact ENNReal.zero_ne_top
  set K : Set ℝ≥0 := {s | s ∈ Icc r t ∧ ∀ u ∈ Icc r s, ∀ i : Fin n, (i : ℕ) = k + 1 → δ ≤ d i u}
    with hK
  have hKc : IsCompact K := by
    have e : K = Icc r t ∩ ⋂ x ∈ Iic (1 : ℝ≥0), ⋂ i : Fin n, ⋂ _ : (i : ℕ) = k + 1,
        (Icc r t ∩ (fun s => d i (r + x * (s - r))) ⁻¹' Ici δ) := by
      have hin : ∀ x : ℝ≥0, x ≤ 1 → ∀ s, r ≤ s → r + x * (s - r) ≤ s := by
        intro x hx s hs
        calc r + x * (s - r) ≤ r + 1 * (s - r) := by gcongr
          _ = s := by rw [one_mul, add_tsub_cancel_of_le hs]
      ext s
      simp only [hK, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_Iic, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun x hx i hi => ⟨h1, h2 _ ⟨le_self_add, hin x hx s h1.1⟩ i hi⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu i hi => ?_⟩
        have hx : (u - r) / (s - r) ≤ 1 := div_le_one_of_le₀ (tsub_le_tsub_right hu.2 r) zero_le
        have e : r + (u - r) / (s - r) * (s - r) = u := by
          rcases eq_or_ne (s - r) 0 with h0 | h0
          · have : u = r := le_antisymm (hu.2.trans (tsub_eq_zero_iff_le.1 h0)) hu.1
            rw [h0, mul_zero, add_zero, this]
          · rw [div_mul_cancel₀ _ h0, add_tsub_cancel_of_le hu.1]
        have := (h2 _ hx i hi).2
        rwa [e] at this
    rw [e]
    refine isCompact_Icc.inter_right (isClosed_biInter fun x hx => isClosed_iInter fun i =>
      isClosed_iInter fun _ => ?_)
    have hmaps : MapsTo (fun s => r + x * (s - r)) (Icc r t) (Iic t) := by
      intro s hs
      refine mem_Iic.2 (le_trans ?_ hs.2)
      calc r + x * (s - r) ≤ r + 1 * (s - r) := by
            have : x ≤ 1 := hx
            gcongr
        _ = s := by rw [one_mul, add_tsub_cancel_of_le hs.1]
    have hcont : ContinuousOn (fun s : ℝ≥0 => r + x * (s - r)) (Icc r t) :=
      (continuous_const.add (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    exact ((hdc i).comp hcont hmaps).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hpos : ∀ s ∈ K, 0 < d k s := by
    intro s hs
    have hsZ : (s : ℝ≥0∞) < Z := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.1.2) ht
    exact gap_pos hd0 hmono hthr hk hsZ fun i hi =>
      lt_of_lt_of_le hδ (hs.2 s ⟨hs.1.1, le_rfl⟩ i hi)
  obtain ⟨C, hC⟩ := hKc.bddAbove_image (f := fun s => (d k s)⁻¹)
    (((hdc k).mono fun s hs => hs.1.2).inv₀ fun s hs => (hpos s hs).ne')
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun i => iSup_le fun hit => ?_)
  rw [gapVal]
  split_ifs with h
  swap
  · exact zero_le
  obtain ⟨-, hrs, hfar⟩ := h
  set s := ratTime i with hs
  refine ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ ⟨⟨hrs, hit.le⟩, fun u hu i' hi' => ?_⟩))
  rcases eq_or_lt_of_le hu.1 with rfl | hru
  · exact hfar j le_rfl hrs i' hi'
  rcases eq_or_lt_of_le hu.2 with h | hus
  · rw [h]
    exact hfar i hrs le_rfl i' hi'
  by_contra hlt
  rw [not_le] at hlt
  have hat : ContinuousAt (d i') u := (hdc i').continuousAt (Iic_mem_nhds (hus.trans hit))
  obtain ⟨u', huu', hsub⟩ := exists_Ico_subset_of_mem_nhds (hat.eventually (eventually_lt_nhds hlt))
    ⟨s, hus⟩
  obtain ⟨m, hm1, hm2⟩ := exists_ratTime (lt_min huu' hus)
  have h1 : d i' (ratTime m) < δ := hsub ⟨hm1.le, lt_of_lt_of_le hm2 (min_le_left _ _)⟩
  exact absurd (hfar m (hru.trans hm1).le (lt_of_lt_of_le hm2 (min_le_right _ _)).le i' hi')
    (not_le.2 h1)

/-- If every gap has a limit at `T` and the limits are at the threshold, one of the inverse gaps is
unbounded. -/
theorem exists_ratSup_gapVal_unbounded (hd0 : ∀ i s, 0 ≤ d i s) {T : ℝ≥0} (hT : 0 < T)
    (hmono : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (T : ℝ≥0∞) → Monotone fun i => d i s)
    (hthr : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (T : ℝ≥0∞) →
      ¬ (∑ i ∈ Finset.univ.filter (fun i => d i s = 0), ρ i) ≤ -2)
    {e : Fin n → ℝ} (he : ∀ i, Tendsto (d i) (𝓝[<] T) (𝓝 (e i)))
    (hlim : (∑ i ∈ Finset.univ.filter (fun i => e i = 0), ρ i) ≤ -2) :
    ∃ (k : Fin n) (j N : ℕ), ∀ C : ℝ≥0, ∃ t, t < T ∧
      (C : ℝ≥0∞) < ratSup (gapVal d ρ k (ratTime j) (1 / (N + 1))) t := by
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
  have hlt : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have he0 : ∀ i, 0 ≤ e i := fun i => ge_of_tendsto' (he i) fun s => hd0 i s
  have hemono : Monotone e := fun i i' hii =>
    le_of_tendsto_of_tendsto (he i) (he i') (hlt.mono fun s hs =>
      hmono s (ENNReal.coe_lt_coe.2 hs) hii)
  set S := Finset.univ.filter (fun i => e i = 0) with hS
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hlim
    norm_num at hlim
  set k := S.max' hSne with hk
  have hek : e k = 0 := (Finset.mem_filter.1 (S.max'_mem hSne)).2
  have hSk : S = Finset.univ.filter (fun i => i ≤ k) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, S.le_max' i hi⟩
    · intro hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        le_antisymm ((hemono (Finset.mem_filter.1 hi).2).trans hek.le) (he0 i)⟩
  have hρk : (∑ i ∈ Finset.univ.filter (fun i => i ≤ k), ρ i) ≤ -2 := hSk ▸ hlim
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ᶠ s in 𝓝[<] T, ∀ i : Fin n, (i : ℕ) = k + 1 → 1 / (N + 1 : ℝ) ≤ d i s := by
    by_cases hk1 : (k : ℕ) + 1 < n
    · set k' : Fin n := ⟨k + 1, hk1⟩ with hk'
      have hk'S : k' ∉ S := fun h => by
        have h1 : (k' : ℕ) ≤ k := S.le_max' k' h
        exact absurd h1 (Nat.not_succ_le_self _)
      have hpos : 0 < e k' := lt_of_le_of_ne (he0 k') fun h =>
        hk'S (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine ⟨N, ((he k').eventually (eventually_gt_nhds hN)).mono fun s hs i hi => ?_⟩
      have : i = k' := Fin.ext hi
      rw [this]
      exact hs.le
    · refine ⟨0, Eventually.of_forall fun s i hi => ?_⟩
      exact absurd (hi ▸ i.isLt) hk1
  obtain ⟨a, haT, ha⟩ := (nhdsLT_basis_of_exists_lt ⟨0, hT⟩).eventually_iff.1 hN
  obtain ⟨j, hj1, hj2⟩ := exists_ratTime haT
  refine ⟨k, j, N, fun C => ?_⟩
  have hsmall : ∀ᶠ s in 𝓝[<] T, d k s < 1 / (C + 1 : ℝ) :=
    (hek ▸ he k).eventually (eventually_lt_nhds (by positivity))
  obtain ⟨b, hbT, hb⟩ := (nhdsLT_basis_of_exists_lt ⟨0, hT⟩).eventually_iff.1 hsmall
  obtain ⟨i, hi1, hi2⟩ := exists_ratTime (max_lt hbT hj2)
  set s := ratTime i with hs
  have hsZ : (s : ℝ≥0∞) < (T : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hi2
  have hrs : ratTime j ≤ s := (lt_of_le_of_lt (le_max_right _ _) hi1).le
  have hfar : FarSince d k (ratTime j) (1 / (N + 1)) s := by
    refine ⟨hrs, fun m hm1 hm2 i' hi' => ha ⟨lt_of_lt_of_le hj1 hm1, lt_of_le_of_lt hm2 hi2⟩ i' hi'⟩
  have hpos : 0 < d k s := gap_pos hd0 hmono hthr hρk hsZ fun i' hi' =>
    lt_of_lt_of_le (by positivity) (ha ⟨lt_of_lt_of_le hj1 hrs, hi2⟩ i' hi')
  have hds : d k s < 1 / (C + 1 : ℝ) := hb ⟨lt_of_le_of_lt (le_max_left _ _) hi1, hi2⟩
  obtain ⟨t, ht1, ht2⟩ := exists_ratTime hi2
  refine ⟨ratTime t, ht2, lt_of_lt_of_le ?_ (le_ratSup ht1)⟩
  rw [gapVal, if_pos ⟨hρk, hfar⟩, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hpos)]
  have h1 : (C + 1 : ℝ) < (d k s)⁻¹ := by
    have := (inv_lt_inv₀ (by positivity) hpos).2 hds
    rwa [one_div, inv_inv] at this
  linarith

end Gaps

/-! ### The force points have limits where the drive is bounded -/

theorem exists_tendsto_force {w v : ℝ≥0 → ℝ} {x C : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (heq : ∀ t : ℝ≥0, t < T →
      IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 t ∧
      v t = x + ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))
    (hle : ∀ t, t < T → v t ≤ w t) (hvc : ContinuousOn v (Iio T)) (hw : ∀ t, t < T → |w t| ≤ C) :
    ∃ c, Tendsto v (𝓝[<] T) (𝓝 c) := by
  have hdiff : ∀ s t : ℝ≥0, s ≤ t → t < T →
      v t - v s = ∫ u in (s : ℝ)..t, 2 / (v u.toNNReal - w u.toNNReal) ∧
      IntervalIntegrable (fun u : ℝ => 2 / (v u.toNNReal - w u.toNNReal)) volume s t := by
    intro s t hst ht
    have hi : ∀ r : ℝ≥0, r < T →
        IntervalIntegrable (fun u : ℝ => 2 / (v u.toNNReal - w u.toNNReal)) volume 0 r := by
      intro r hr
      have := (heq r hr).1.const_mul (-2)
      refine this.congr fun u _ => ?_
      rw [show v u.toNNReal - w u.toNNReal = -(w u.toNNReal - v u.toNNReal) by ring, div_neg,
        div_eq_mul_inv, neg_mul]
    have h1 := hi s (lt_of_le_of_lt hst ht)
    have h2 := hi t ht
    refine ⟨?_, h1.symm.trans h2⟩
    rw [(heq t ht).2, (heq s (lt_of_le_of_lt hst ht)).2,
      ← intervalIntegral.integral_interval_sub_left h2 h1]
    ring
  have hanti : ∀ s t : ℝ≥0, s ≤ t → t < T → v t ≤ v s := by
    intro s t hst ht
    have h := (hdiff s t hst ht).1
    have h0 : (∫ u in (s : ℝ)..t, 2 / (v u.toNNReal - w u.toNNReal)) ≤ 0 := by
      have : (∫ u in (s : ℝ)..t, 2 / (v u.toNNReal - w u.toNNReal)) ≤ ∫ _ in (s : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.2 hst) (hdiff s t hst ht).2
          intervalIntegrable_const fun u hu => ?_
        have huT : u.toNNReal < T :=
          lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hu.2) ht
        exact div_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2 (hle _ huT))
      simpa using this
    linarith
  set B := max |x| (C + 1) with hB
  have hv0 : v 0 = x := by
    have := (heq 0 hT).2
    simpa using this
  have hbound : ∀ t : ℝ≥0, t < T → -B - 2 * T ≤ v t := by
    intro t ht
    set A : Set ℝ≥0 := {s | s ∈ Icc 0 t ∧ -B ≤ v s} with hA
    have hA0 : (0 : ℝ≥0) ∈ A := by
      refine ⟨⟨le_rfl, zero_le⟩, ?_⟩
      rw [hv0]
      have h1 := neg_abs_le x
      have h2 : |x| ≤ B := le_max_left _ _
      linarith
    have hAc : IsCompact A := by
      have hcl : IsClosed (Icc 0 t ∩ v ⁻¹' Ici (-B)) :=
        (hvc.mono fun s hs => lt_of_le_of_lt hs.2 ht).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Ici
      exact isCompact_Icc.of_isClosed_subset hcl fun s hs => hs.1
    obtain ⟨a, haA, hamax⟩ := hAc.exists_isGreatest ⟨0, hA0⟩
    have hat : a ≤ t := haA.1.2
    have h := (hdiff a t hat ht).1
    have h0 : -(2 * ((t : ℝ) - a)) ≤ ∫ u in (a : ℝ)..t, 2 / (v u.toNNReal - w u.toNNReal) := by
      have : (∫ _ in (a : ℝ)..t, (-2 : ℝ)) ≤ ∫ u in (a : ℝ)..t, 2 / (v u.toNNReal - w u.toNNReal) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_le_coe.2 hat)
          intervalIntegrable_const (hdiff a t hat ht).2 fun u hu => ?_
        have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2.le
        have hau : a < u.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hu.1
        have huT : u.toNNReal < T := lt_of_le_of_lt hut ht
        have hvu : v u.toNNReal < -B := by
          by_contra hc
          exact absurd (hamax ⟨⟨zero_le, hut⟩, not_lt.1 hc⟩) (not_le.2 hau)
        have h1 : v u.toNNReal - w u.toNNReal ≤ -1 := by
          have h2 := (abs_le.1 (hw _ huT)).1
          have h3 : C + 1 ≤ B := le_max_right _ _
          linarith
        rw [le_div_iff_of_neg (by linarith)]
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h1 : -B ≤ v a := haA.2
    have h2 : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht.le
    have h3 : (0 : ℝ) ≤ a := a.coe_nonneg
    linarith
  have hmono : MonotoneOn (fun s => -v s) (Ioo 0 T) := fun s _ t ht hst =>
    neg_le_neg (hanti s t hst ht.2)
  have hbdd : BddAbove ((fun s => -v s) '' Ioo 0 T) := by
    refine ⟨B + 2 * T, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have := hbound s hs.2
    simp only
    linarith
  have h := hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hT) hbdd
  exact ⟨_, by simpa using h.neg⟩

/-! ### Lemma 0 -/

open InteractingSLE

theorem measurable_killed_of_adaptedBefore {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓕 ζ X)
    (hζ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω}) (s : ℝ≥0) :
    Measurable[𝓕 s] fun ω => if (s : ℝ≥0∞) < ζ ω then X s ω else 0 := by
  intro A hA
  have e : (fun ω => if (s : ℝ≥0∞) < ζ ω then X s ω else 0) ⁻¹' A =
      {ω | (s : ℝ≥0∞) < ζ ω ∧ X s ω ∈ A} ∪
        ({ω | (s : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ A}) := by
    ext ω
    by_cases h : (s : ℝ≥0∞) < ζ ω <;> simp [h]
  rw [e]
  exact (hX s A hA).union ((hζ s).compl.inter (MeasurableSet.const _))

theorem exists_stoppingTimes_singularPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hX : IsMeasurableKilledDriving W VL VR ζ)
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} (hz : 0 < z.im)
    (hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω)) :
    ∃ T : ℕ → Ω → ℝ≥0∞,
      (∀ m, IsStoppingTime (drivingFiltration P hX) (T m : Ω → WithTop ℝ≥0)) ∧
      (∀ ω, Monotone fun m => T m ω) ∧
      ∀ᵐ ω ∂P, 0 < ζ ω → (∀ m, T m ω < ζ ω) ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, (t : ℝ≥0∞) < T m ω := by
  set 𝓕 := drivingFiltration P hX with h𝓕
  have hRC : 𝓕.IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  have hle : killedDrivingFiltration hX ≤ 𝓕 := Ito.le_usualAugmentation _ _
  have hW : AdaptedBefore 𝓕 ζ W :=
    Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_W hX)
  have hVL : ∀ i, AdaptedBefore 𝓕 ζ (VL i) := fun i =>
    Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VL hX i)
  have hVR : ∀ i, AdaptedBefore 𝓕 ζ (VR i) := fun i =>
    Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VR hX i)
  have hζ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    intro t
    have e : {ω | (t : ℝ≥0∞) < ζ ω} = {ω | (t : ℝ≥0∞) < ζ ω ∧ W t ω ∈ univ} := by
      ext ω
      exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
    rw [e]
    exact hW t univ MeasurableSet.univ
  -- the paths, set to zero from `ζ` on
  set Wk : ℝ≥0 → Ω → ℝ := fun s ω => if (s : ℝ≥0∞) < ζ ω then W s ω else 0 with hWk
  set dL : Fin nL → ℝ≥0 → Ω → ℝ := fun i s ω =>
    |Wk s ω - (if (s : ℝ≥0∞) < ζ ω then VL i s ω else 0)| with hdL
  set dR : Fin nR → ℝ≥0 → Ω → ℝ := fun i s ω =>
    |Wk s ω - (if (s : ℝ≥0∞) < ζ ω then VR i s ω else 0)| with hdR
  have mWk : ∀ s, Measurable[𝓕 s] (Wk s) := measurable_killed_of_adaptedBefore hW hζ
  have mdL : ∀ i s, Measurable[𝓕 s] (dL i s) := fun i s =>
    continuous_abs.measurable.comp
      ((mWk s).sub (measurable_killed_of_adaptedBefore (hVL i) hζ s))
  have mdR : ∀ i s, Measurable[𝓕 s] (dR i s) := fun i s =>
    continuous_abs.measurable.comp
      ((mWk s).sub (measurable_killed_of_adaptedBefore (hVR i) hζ s))
  -- the Loewner map at `z`
  set Bad : Set Ω := {ω | ¬ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω}} with hBad
  have hBad0 : P Bad = 0 := by
    have : ∀ᵐ ω ∂P, ω ∉ Bad := hpath.mono fun ω h hb => hb h.2.2.2.1
    simpa [ae_iff] using this
  set G : Set Ω := (toMeasurable P Bad)ᶜ with hG
  have hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable P Bad h)
  have hGm : MeasurableSet[𝓕 0] G :=
    (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable P Bad)
      (by rw [measure_toMeasurable]; exact hBad0) 0).compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have : P (toMeasurable P Bad) = 0 := by rw [measure_toMeasurable]; exact hBad0
    exact compl_mem_ae_iff.2 this
  set g : ℝ≥0 → Ω → ℂ := fun s ω =>
    if ω ∈ Ito.aliveSet W ζ G z s then QuantumZipper.fwdMap (Ito.rpath (W · ω)) s z else 0 with hg
  have mg : ∀ s, Measurable[𝓕 s] (g s) := fun s => Ito.measurable_fwdMap_alive hW hGc hGm hz s
  set f0 : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal ((s : ℝ) + |Wk s ω| + ((g s ω).im)⁻¹) with hf0
  have mf0 : ∀ s, Measurable[𝓕 s] (f0 s) := fun s =>
    ENNReal.measurable_ofReal.comp ((measurable_const.add
      (continuous_abs.measurable.comp (mWk s))).add
      (Complex.measurable_im.comp (mg s)).inv)
  -- the family of processes
  let ι := Unit ⊕ (ℚ × ℚ) ⊕ (Fin nL × ℕ × ℕ) ⊕ (Fin nR × ℕ × ℕ)
  let N : ι → ℝ≥0 → Ω → ℝ≥0∞ := fun c t ω =>
    match c with
    | .inl _ => ratSup (fun s => f0 s ω) t
    | .inr (.inl q) => if q.1 < q.2 then crossCount (fun s => Wk s ω) q.1 q.2 t else 0
    | .inr (.inr (.inl c)) =>
        ratSup (gapVal (fun i s => dL i s ω) ρL c.1 (ratTime c.2.1) (1 / (c.2.2 + 1))) t
    | .inr (.inr (.inr c)) =>
        ratSup (gapVal (fun i s => dR i s ω) ρR c.1 (ratTime c.2.1) (1 / (c.2.2 + 1))) t
  have : Nonempty ι := ⟨.inl ()⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have mN : ∀ (c : ι) (t : ℝ≥0), Measurable[𝓕 t] (N c t) := by
    intro c t
    rcases c with _ | q | c | c
    · exact @measurable_ratSup Ω (𝓕 t) f0 t fun s hs => (mf0 s).mono (𝓕.mono hs.le) le_rfl
    · simp only [N]
      split_ifs
      · exact @measurable_crossCount Ω (𝓕 t) Wk q.1 q.2 t fun s hs =>
          (mWk s).mono (𝓕.mono hs.le) le_rfl
      · exact measurable_const
    · exact @measurable_ratSup Ω (𝓕 t) (fun s ω =>
        gapVal (fun i u => dL i u ω) ρL c.1 (ratTime c.2.1) (1 / (c.2.2 + 1)) s) t fun s hs =>
        @measurable_gapVal _ Ω (𝓕 t) dL ρL c.1 _ _ s fun i u hu =>
          (mdL i u).mono (𝓕.mono (hu.trans hs.le)) le_rfl
    · exact @measurable_ratSup Ω (𝓕 t) (fun s ω =>
        gapVal (fun i u => dR i u ω) ρR c.1 (ratTime c.2.1) (1 / (c.2.2 + 1)) s) t fun s hs =>
        @measurable_gapVal _ Ω (𝓕 t) dR ρR c.1 _ _ s fun i u hu =>
          (mdR i u).mono (𝓕.mono (hu.trans hs.le)) le_rfl
  have monoN : ∀ (c : ι) (ω : Ω), Monotone fun t => N c t ω := by
    intro c ω
    rcases c with _ | q | c | c
    · exact ratSup_mono _
    · simp only [N]
      split_ifs
      · exact crossCount_mono _ _ _
      · exact monotone_const
    · exact ratSup_mono _
    · exact ratSup_mono _
  -- facts on a good path
  have path : ∀ ω, ω ∈ G → SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (ζ ω) →
      (∀ j (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → N (e j) t ω ≠ ∞) ∧
      (0 < ζ ω → ∃ j, ∀ C : ℝ≥0, ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω ∧ (C : ℝ≥0∞) < N (e j) t ω) := by
    intro ω hωG hp
    obtain ⟨hw0, hvl0, hvr0, hwc, hvlc, hvrc, hord, heqs, -, -, hthr, -, hend⟩ := hp
    have hbefore : ∀ {s t : ℝ≥0}, s ≤ t → (t : ℝ≥0∞) < ζ ω → (s : ℝ≥0∞) < ζ ω :=
      fun h ht => lt_of_le_of_lt (ENNReal.coe_le_coe.2 h) ht
    have eW : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → Wk s ω = W s ω := fun s hs => by simp [hWk, hs]
    have eL : ∀ i (s : ℝ≥0), (s : ℝ≥0∞) < ζ ω → dL i s ω = |W s ω - VL i s ω| := fun i s hs => by
      simp [hdL, eW s hs, hs]
    have eR : ∀ i (s : ℝ≥0), (s : ℝ≥0∞) < ζ ω → dR i s ω = |W s ω - VR i s ω| := fun i s hs => by
      simp [hdR, eW s hs, hs]
    have cW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ContinuousOn (fun s => Wk s ω) (Iic t) :=
      fun t ht => (hwc.mono fun s hs => hbefore hs ht).congr fun s hs => eW s (hbefore hs ht)
    have cL : ∀ i (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → ContinuousOn (fun s => dL i s ω) (Iic t) :=
      fun i t ht => ((hwc.mono fun s hs => hbefore hs ht).sub
        ((hvlc i).mono fun s hs => hbefore hs ht)).abs.congr fun s hs => eL i s (hbefore hs ht)
    have cR : ∀ i (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → ContinuousOn (fun s => dR i s ω) (Iic t) :=
      fun i t ht => ((hwc.mono fun s hs => hbefore hs ht).sub
        ((hvrc i).mono fun s hs => hbefore hs ht)).abs.congr fun s hs => eR i s (hbefore hs ht)
    have mL : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → Monotone fun i => dL i s ω := by
      intro s hs i i' hii
      obtain ⟨ha, hle, -, -⟩ := hord s hs
      simp only [eL _ s hs]
      rw [abs_of_nonneg (sub_nonneg.2 (hle i)), abs_of_nonneg (sub_nonneg.2 (hle i'))]
      exact sub_le_sub_left (ha hii) _
    have mR : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → Monotone fun i => dR i s ω := by
      intro s hs i i' hii
      obtain ⟨-, -, hle, hm⟩ := hord s hs
      simp only [eR _ s hs]
      rw [abs_of_nonpos (sub_nonpos.2 (hle i)), abs_of_nonpos (sub_nonpos.2 (hle i'))]
      exact neg_le_neg (sub_le_sub_left (hm hii) _)
    have tL : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω →
        ¬ (∑ i ∈ Finset.univ.filter (fun i => dL i s ω = 0), ρL i) ≤ -2 := by
      intro s hs h
      refine (hthr s hs).1 (Or.inl ?_)
      have hset : Finset.univ.filter (fun i => VL i s ω = W s ω) =
          Finset.univ.filter (fun i => dL i s ω = 0) :=
        Finset.filter_congr fun i _ => by rw [eL i s hs, abs_eq_zero, sub_eq_zero, eq_comm]
      rw [hset]
      exact h
    have tR : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω →
        ¬ (∑ i ∈ Finset.univ.filter (fun i => dR i s ω = 0), ρR i) ≤ -2 := by
      intro s hs h
      refine (hthr s hs).1 (Or.inr ?_)
      have hset : Finset.univ.filter (fun i => VR i s ω = W s ω) =
          Finset.univ.filter (fun i => dR i s ω = 0) :=
        Finset.filter_congr fun i _ => by rw [eR i s hs, abs_eq_zero, sub_eq_zero, eq_comm]
      rw [hset]
      exact h
    -- the Loewner map along the path
    set ξ : ℝ≥0 → ℂ := fun s => QuantumZipper.fwdMap (Ito.rpath (W · ω)) s z with hξ
    have loew : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        (∀ s, s ≤ t → g s ω = ξ s) ∧ (∀ s, s ≤ t → 0 < (ξ s).im) ∧
        ContinuousOn (fun s => (ξ s).im) (Iic t) := by
      intro t ht
      have hex : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω →
          ∃ u, QuantumZipper.IsForwardSol (Ito.rpath (W · ω)) z s u := fun s hs =>
        QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull s.coe_nonneg hz (hthr s hs).2
      obtain ⟨u, hu⟩ := hex t ht
      set V : ℝ → ℝ := fun r => W (min r.toNNReal t) ω with hV
      have hVc : Continuous V := by
        refine (hwc.mono fun s hs => hbefore hs ht).comp_continuous
          (continuous_real_toNNReal.min continuous_const) fun r => ?_
        exact mem_Iic.2 (min_le_right _ _)
      have huV : QuantumZipper.IsForwardSol V z t u := by
        refine ⟨hu.1, fun r hr => ⟨(hu.2 r hr).1, ?_⟩⟩
        have : V r = Ito.rpath (W · ω) r := by
          simp only [hV, Ito.rpath]
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
        rw [this]
        exact (hu.2 r hr).2
      have hmem : ∀ s : ℝ≥0, s ≤ t → (s : ℝ) ∈ Icc (0 : ℝ) t := fun s hs =>
        ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
      have hξu : ∀ s, s ≤ t → ξ s = u s := fun s hs =>
        QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu (hmem s hs)
      refine ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩
      · have ha : ω ∈ Ito.aliveSet W ζ G z s := ⟨hωG, hbefore hs ht, hex s (hbefore hs ht)⟩
        simp only [hg, if_pos ha, hξ]
      · rw [hξu s hs]
        exact QuantumZipper.FwdClock.sol_im_pos hVc hz huV (hmem s hs)
      · have : ContinuousOn (fun s : ℝ≥0 => (u s).im) (Iic t) :=
          Complex.continuous_im.comp_continuousOn
            (hu.1.comp NNReal.continuous_coe.continuousOn fun s hs => hmem s hs)
        exact this.congr fun s hs => by simp only [hξu s hs]
    set g0 : ℝ≥0 → ℝ := fun s => (s : ℝ) + |W s ω| + ((ξ s).im)⁻¹ with hg0
    have cg0 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ContinuousOn g0 (Iic t) := fun t ht =>
      (NNReal.continuous_coe.continuousOn.add (hwc.mono fun s hs => hbefore hs ht).abs).add
        ((loew t ht).2.2.inv₀ fun s hs => ((loew t ht).2.1 s hs).ne')
    have ef0 : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → f0 s ω = ENNReal.ofReal (g0 s) := by
      intro s hs
      simp only [hf0, hg0]
      rw [eW s hs, (loew s hs).1 s le_rfl]
    refine ⟨fun j t ht => ?_, fun hpos => ?_⟩
    · generalize e j = c
      rcases c with _ | q | c | c
      · exact ratSup_ne_top (cg0 t ht) fun s hs => ef0 s (hbefore hs.le ht)
      · simp only [N]
        split_ifs with hq
        · exact crossCount_ne_top (by exact_mod_cast hq) (cW t ht)
        · exact ENNReal.zero_ne_top
      · exact ratSup_gapVal_ne_top (fun i s => abs_nonneg _) mL tL c.1 c.2.1 (by positivity) ht
          (fun i => cL i t ht)
      · exact ratSup_gapVal_ne_top (fun i s => abs_nonneg _) mR tR c.1 c.2.1 (by positivity) ht
          (fun i => cR i t ht)
    by_contra hcon
    push Not at hcon
    have hbd : ∀ c : ι, ∃ C : ℝ≥0, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → N c t ω ≤ C := by
      intro c
      obtain ⟨j, rfl⟩ := he c
      exact hcon j
    obtain ⟨C, hC⟩ := hbd (.inl ())
    have hg0C : ∀ p : ℝ≥0, (p : ℝ≥0∞) < ζ ω → g0 p ≤ C :=
      le_of_ratSup_le (continuousOn_before cg0) ef0 hC
    have hinv : ∀ p : ℝ≥0, (p : ℝ≥0∞) < ζ ω → 0 ≤ ((ξ p).im)⁻¹ := fun p hp =>
      inv_nonneg.2 ((loew p hp).2.1 p le_rfl).le
    have hfin : ζ ω ≠ ∞ := by
      intro h
      have hp : ((C + 1 : ℝ≥0) : ℝ≥0∞) < ζ ω := h ▸ ENNReal.coe_lt_top
      have h1 := hg0C _ hp
      have h2 := hinv _ hp
      have h3 := abs_nonneg (W (C + 1) ω)
      simp only [hg0, NNReal.coe_add, NNReal.coe_one] at h1
      linarith
    set T : ℝ≥0 := (ζ ω).toNNReal with hTdef
    have hTζ : (T : ℝ≥0∞) = ζ ω := ENNReal.coe_toNNReal hfin
    have hT : 0 < T := by
      rw [← ENNReal.coe_pos, hTζ]
      exact hpos
    have hlt : ∀ {s : ℝ≥0}, s < T → (s : ℝ≥0∞) < ζ ω := fun h => hTζ ▸ ENNReal.coe_lt_coe.2 h
    have hWC : ∀ s : ℝ≥0, s < T → |W s ω| ≤ C := by
      intro s hs
      have h1 := hg0C _ (hlt hs)
      have h2 := hinv _ (hlt hs)
      have h3 := s.coe_nonneg
      simp only [hg0] at h1
      linarith
    have hIm : ∀ s : ℝ≥0, s < T → 1 / (C + 1 : ℝ) ≤ (ξ s).im := by
      intro s hs
      have h1 := hg0C _ (hlt hs)
      have h3 := s.coe_nonneg
      have h4 := abs_nonneg (W s ω)
      have h5 := (loew s (hlt hs)).2.1 s le_rfl
      simp only [hg0] at h1
      have h6 : ((ξ s).im)⁻¹ ≤ C + 1 := by linarith
      rw [one_div]
      exact inv_le_of_inv_le₀ h5 h6
    have hwcT : ContinuousOn (fun s => W s ω) (Iio T) := hwc.mono fun s hs => hlt hs
    obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun s => W s ω) (𝓝[<] T) (𝓝 c) := by
      refine exists_tendsto_of_crossCount hT hwcT hWC fun a b hab => ?_
      obtain ⟨D, hD⟩ := hbd (.inr (.inl (a, b)))
      refine ⟨D, fun t ht => ?_⟩
      have h := hD t (hlt ht)
      simp only [N, if_pos hab] at h
      rwa [crossCount_congr (w' := fun s => W s ω) fun s hs => eW s (hlt (hs.trans ht))] at h
    have hvl : ∀ i, ∃ a, Tendsto (fun s => VL i s ω) (𝓝[<] T) (𝓝 a) := fun i =>
      exists_tendsto_force (w := fun s => W s ω) (x := xL i) (C := C) hT
        (fun t ht => (heqs t (hlt ht)).1 i) (fun t ht => (hord t (hlt ht)).2.1 i)
        ((hvlc i).mono fun s hs => hlt hs) hWC
    have hvr : ∀ i, ∃ a, Tendsto (fun s => VR i s ω) (𝓝[<] T) (𝓝 a) := by
      intro i
      obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun s => -VR i s ω) (𝓝[<] T) (𝓝 a) := by
        refine exists_tendsto_force (w := fun s => -W s ω) (x := -xR i) (C := C) hT
          (fun t ht => ?_) (fun t ht => neg_le_neg ((hord t (hlt ht)).2.2.1 i))
          (((hvrc i).mono fun s hs => hlt hs).neg) (fun s hs => by rw [abs_neg]; exact hWC s hs)
        obtain ⟨h1, h2⟩ := (heqs t (hlt ht)).2 i
        beta_reduce at h1 h2
        refine ⟨h1.neg.congr fun s _ => ?_, ?_⟩
        · simp only [Pi.neg_apply]
          rw [← inv_neg]
          congr 1
          ring
        · have : (fun s : ℝ => 2 / (-VR i s.toNNReal ω - -W s.toNNReal ω)) =
              fun s : ℝ => -(2 / (VR i s.toNNReal ω - W s.toNNReal ω)) := by
            funext s
            rw [← div_neg]
            congr 1
            ring
          rw [this, intervalIntegral.integral_neg, h2]
          ring
      exact ⟨-a, by simpa using ha.neg⟩
    choose aL haL using hvl
    choose aR haR using hvr
    rcases hend T hT hTζ with h0 | h0
    · have hne : (𝓝[<] (T : ℝ)).NeBot := inferInstance
      have hev : ∀ᶠ r in 𝓝[<] (T : ℝ), 1 / (C + 1 : ℝ) ≤
          (QuantumZipper.fwdMap (fun s : ℝ => W s.toNNReal ω) r z).im := by
        have hpos' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
        filter_upwards [Ioo_mem_nhdsLT hpos'] with r hr
        have hrT : r.toNNReal < T := by
          rw [Real.toNNReal_lt_iff_lt_coe hr.1.le]
          exact hr.2
        have := hIm _ hrT
        simp only [hξ, Real.coe_toNNReal r hr.1.le] at this
        exact this
      have h1 : (1 : ℝ) / (C + 1) ≤ 0 := ge_of_tendsto h0 hev
      have h2 : (0 : ℝ) < 1 / (C + 1) := by positivity
      linarith
    have htri : Tendsto (fun t => (W t ω, fun i => VL i t ω, fun i => VR i t ω)) (𝓝[<] T)
        (𝓝 (c, aL, aR)) :=
      hc.prodMk_nhds ((tendsto_pi_nhds.2 haL).prodMk_nhds (tendsto_pi_nhds.2 haR))
    have hev : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
    rcases h0 c aL aR htri with hth | hth
    · have hlim : ∀ i, Tendsto (fun s => dL i s ω) (𝓝[<] T) (𝓝 |c - aL i|) := fun i =>
        (hc.sub (haL i)).abs.congr' (hev.mono fun s hs => (eL i s (hlt hs)).symm)
      have hsum : (∑ i ∈ Finset.univ.filter (fun i => |c - aL i| = 0), ρL i) ≤ -2 := by
        have hset : Finset.univ.filter (fun i => |c - aL i| = 0) =
            Finset.univ.filter (fun i => aL i = c) :=
          Finset.filter_congr fun i _ => by rw [abs_eq_zero, sub_eq_zero, eq_comm]
        rw [hset]
        exact hth
      obtain ⟨k, j, M, h⟩ := exists_ratSup_gapVal_unbounded (d := fun i s => dL i s ω) (ρ := ρL)
        (fun i s => abs_nonneg _) hT (fun s hs => mL s (hTζ ▸ hs)) (fun s hs => tL s (hTζ ▸ hs))
        hlim hsum
      obtain ⟨D, hD⟩ := hbd (.inr (.inr (.inl (k, j, M))))
      obtain ⟨t, ht, hlt'⟩ := h D
      exact absurd (hD t (hlt ht)) (not_le.2 hlt')
    · have hlim : ∀ i, Tendsto (fun s => dR i s ω) (𝓝[<] T) (𝓝 |c - aR i|) := fun i =>
        (hc.sub (haR i)).abs.congr' (hev.mono fun s hs => (eR i s (hlt hs)).symm)
      have hsum : (∑ i ∈ Finset.univ.filter (fun i => |c - aR i| = 0), ρR i) ≤ -2 := by
        have hset : Finset.univ.filter (fun i => |c - aR i| = 0) =
            Finset.univ.filter (fun i => aR i = c) :=
          Finset.filter_congr fun i _ => by rw [abs_eq_zero, sub_eq_zero, eq_comm]
        rw [hset]
        exact hth
      obtain ⟨k, j, M, h⟩ := exists_ratSup_gapVal_unbounded (d := fun i s => dR i s ω) (ρ := ρR)
        (fun i s => abs_nonneg _) hT (fun s hs => mR s (hTζ ▸ hs)) (fun s hs => tR s (hTζ ▸ hs))
        hlim hsum
      obtain ⟨D, hD⟩ := hbd (.inr (.inr (.inr (k, j, M))))
      obtain ⟨t, ht, hlt'⟩ := h D
      exact absurd (hD t (hlt ht)) (not_le.2 hlt')
  have good : ∀ᵐ ω ∂P, ω ∈ G ∧ SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω) := hGae.and hpath
  refine exists_stoppingTimes_exhausting (P := P) (𝓕 := 𝓕) hζ (M := fun j t ω => N (e j) t ω)
    (fun j t => Measurable.ite (hζ t) (mN (e j) t) measurable_const)
    (Eventually.of_forall fun ω j s t hst _ => monoN (e j) ω hst)
    (good.mono fun ω h => (path ω h.1 h.2).1) (good.mono fun ω h => (path ω h.1 h.2).2)

end IGBlueprint.PrintedIV

