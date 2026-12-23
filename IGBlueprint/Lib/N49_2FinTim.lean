import IGBlueprint.Lib.N49_2FinLaw
import IGBlueprint.Lib.N49_1FinKnw

/-!
# Node 49.2, step `TimeStep`: the times of the cuts

`hitT y ℓ`: the first time at which the continuous function `y` has the value `ℓ`, and at most one. `gy`: the distance of the gap from its start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (known_of)

/-! ### The first time of a value -/

section Hit

/-- The first time at which `y` has the value `ℓ`, and at most one. -/
def hitT (y : ℝ≥0 → ℝ) (ℓ : ℝ) : ℝ≥0 := sInf (insert 1 {t | y t = ℓ})

/-- A dense sequence of times. -/
def qq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

variable {y y' : ℝ≥0 → ℝ} {ℓ : ℝ}

theorem hit_mem (hy : Continuous y) : hitT y ℓ = 1 ∨ y (hitT y ℓ) = ℓ := by
  have hc : IsClosed (insert 1 {t | y t = ℓ}) := by
    rw [insert_eq]; exact isClosed_singleton.union (isClosed_eq hy continuous_const)
  exact hc.csInf_mem ⟨1, Or.inl rfl⟩ (OrderBot.bddBelow _)

theorem hit_le_one : hitT y ℓ ≤ 1 := csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

theorem hit_le (hy : Continuous y) (h0 : y 0 = 0) (hℓ : 0 < ℓ) {t : ℝ≥0} : hitT y ℓ ≤ t ↔ 1 ≤ t ∨ ∃ u ≤ t, ℓ ≤ y u := by
  constructor
  · intro h
    rcases hit_mem (ℓ := ℓ) hy with h1 | h1
    · exact Or.inl (h1 ▸ h)
    · exact Or.inr ⟨_, h, h1.ge⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact hit_le_one.trans h
    · obtain ⟨x, hx, e⟩ := intermediate_value_Icc (zero_le (a := u)) hy.continuousOn (show ℓ ∈ Icc (y 0) (y u) from ⟨h0 ▸ hℓ.le, h⟩)
      exact (csInf_le (s := insert 1 {t | y t = ℓ}) (OrderBot.bddBelow _) (Or.inr e)).trans (hx.2.trans hu)

theorem ex_iff (hy : Continuous y) {t : ℝ≥0} : (∃ u ≤ t, ℓ ≤ y u) ↔ ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < y (min t (qq m)) := by
  constructor
  · rintro ⟨u, hu, h⟩ k
    have hp : (0:ℝ) < ((k:ℝ)+1)⁻¹ := by positivity
    have h1 : Continuous fun x => y (min t x) := hy.comp (continuous_const.min continuous_id)
    obtain ⟨x, hx, m, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (isOpen_Ioi.preimage h1)
      ⟨u, (by show ℓ - ((k:ℝ)+1)⁻¹ < y (min t u); rw [min_eq_right hu]; linarith)⟩
    exact ⟨m, hx⟩
  · intro h
    obtain ⟨u, hu, hm⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := t)).exists_isMaxOn ⟨0, le_rfl, zero_le⟩ hy.continuousOn
    refine ⟨u, hu.2, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, h1⟩ := h k
    have h2 : y (min t (qq m)) ≤ y u := hm ⟨zero_le, min_le_left _ _⟩
    rw [one_div] at hk
    linarith

/-- The value of the time depends on the function up to this time. -/
theorem hit_det (hy : Continuous y) (hy' : Continuous y') (h0 : y 0 = 0) (h0' : y' 0 = 0) (hℓ : 0 < ℓ) {t : ℝ≥0} (e : ∀ u ≤ t, y u = y' u)
    (h : hitT y ℓ ≤ t) : hitT y' ℓ ≤ t := by
  rw [hit_le hy h0 hℓ] at h
  rw [hit_le hy' h0' hℓ]
  exact h.imp_right fun ⟨u, hu, h1⟩ => ⟨u, hu, e u hu ▸ h1⟩

theorem meas_hit {X : Type} [MeasurableSpace X] {P : Measure X} {Y : X → ℝ≥0 → ℝ} (hY : ∀ t, Measurable fun x => Y x t)
    (hc : ∀ᵐ x ∂P, Continuous (Y x) ∧ Y x 0 = 0) (hℓ : 0 < ℓ) : AEMeasurable (fun x => hitT (Y x) ℓ) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Iic (δ := NullMeasurableSpace X P) (f := fun x => hitT (Y x) ℓ) fun t => ?_)
  have h1 : MeasurableSet {x | 1 ≤ t ∨ ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} := by
    refine (MeasurableSet.const _).union ?_
    have : {x | ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} = ⋂ k : ℕ, ⋃ m, {x | ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} := by
      ext x; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    have h2 : MeasurableSet {x | ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} := by
      rw [this]
      exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => measurableSet_lt measurable_const (hY _)
    exact h2
  refine ⟨_, h1, ?_⟩
  filter_upwards [hc] with x hx
  refine propext ?_
  show hitT (Y x) ℓ ≤ t ↔ _
  rw [hit_le hx.1 hx.2 hℓ, ex_iff hx.1]

end Hit

/-! ### The gap of the root -/

variable {K : ℝ} {s : Side} {u : ℂ} {r : Radial}

/-- The distance of the gap from its start. -/
def gy (s : Side) (r : Radial) (t : ℝ≥0) : ℝ := s.select (2*π - gq (ix s) r t) (gq (ix s) r t)

theorem gy_iff (n : ℕ) (t : ℝ≥0) : gq (ix s) r t = lvl s n ↔ gy s r t = ((n:ℝ)+1)⁻¹ := by
  cases s
  · show _ = 2*π - ((n:ℝ)+1)⁻¹ ↔ 2*π - _ = _
    constructor <;> intro h <;> linarith
  · exact Iff.rfl

theorem tl_eq (g : HField) (n : ℕ) : tl K s u n g = hitT (gy s (RR K s u g)) ((n:ℝ)+1)⁻¹ := by
  unfold tl hitT
  simp only [gy_iff]

theorem FineR.gy_cont (h : FineR s u r) : Continuous (gy s r) := by
  have h1 : Continuous (gq (ix s) r) := (h.cV _).sub h.cW
  cases s
  · exact continuous_const.sub h1
  · exact h1

theorem FineR.gy_zero (h : FineR s u r) : gy s r 0 = 0 := by
  have h1 : gq (ix s) r 0 = s.select (2*π) 0 := by
    show r.V (ix s) 0 - r.W 0 = _
    rw [h.mark, h.start, show cotInt (gq (ix s) r) 0 = 0 from intervalIntegral.integral_same]; ring
  unfold gy; rw [h1]
  cases s <;> simp [Side.select]

/-- The gap leaves its start at once. -/
theorem FineR.gy_pos (h : FineR s u r) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ t < δ, 0 < gy s r t := by
  have h1 := (h.free δ).1
  rw [ae_restrict_iff' measurableSet_Icc] at h1
  have h2 : (volume : Measure ℝ) (Ioo 0 (δ:ℝ)) ≠ 0 := by rw [Real.volume_Ioo]; simpa using hδ.ne'
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Ioo 0 (δ:ℝ), gq (ix s) r x.toNNReal ∈ Ioo 0 (2*π) := by
    have h3 : ∃ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo 0 (δ:ℝ) := frequently_ae_iff.2 h2
    obtain ⟨x, a, b⟩ := (h3.and_eventually h1).exists
    exact ⟨x, a, b ⟨a.1.le, a.2.le⟩⟩
  refine ⟨x.toNNReal, (Real.toNNReal_lt_iff_lt_coe hx.1.le).2 hx.2, ?_⟩
  unfold gy
  cases s
  · show 0 < 2*π - _; linarith [hx'.2]
  · exact hx'.1

theorem lv_pos (n : ℕ) : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity

theorem lv_anti {n m : ℕ} (h : n ≤ m) : ((m:ℝ)+1)⁻¹ ≤ ((n:ℝ)+1)⁻¹ := by
  have : (n:ℝ) ≤ m := by exact_mod_cast h
  gcongr

theorem times_det (h : FineR s u r) : (∀ᶠ n : ℕ in atTop, gy s r (hitT (gy s r) ((n:ℝ)+1)⁻¹) = ((n:ℝ)+1)⁻¹) ∧
    Antitone (fun n : ℕ => hitT (gy s r) ((n:ℝ)+1)⁻¹) ∧ Tendsto (fun n : ℕ => hitT (gy s r) ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  have hc := h.gy_cont
  have h0 := h.gy_zero
  have key : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ n : ℕ in atTop, hitT (gy s r) ((n:ℝ)+1)⁻¹ < δ := fun δ hδ => by
    obtain ⟨t, ht, hp⟩ := h.gy_pos hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hp
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    refine ((hit_le hc h0 (lv_pos n)).2 (Or.inr ⟨t, le_rfl, ?_⟩)).trans_lt ht
    rw [one_div] at hN
    exact (lv_anti hn).trans hN.le
  refine ⟨?_, fun n m hnm => ?_, ?_⟩
  · filter_upwards [key 1 one_pos] with n hn
    exact (hit_mem hc).resolve_left hn.ne
  · refine (hit_le hc h0 (lv_pos m)).2 ?_
    exact ((hit_le hc h0 (lv_pos n)).1 le_rfl).imp_right fun ⟨x, hx, h1⟩ => ⟨x, hx, (lv_anti hnm).trans h1⟩
  · rw [NNReal.nhds_zero_basis.tendsto_right_iff]
    exact fun δ hδ => key δ hδ

theorem meas_oneMark (hK : 0 < K) (hu : u ∈ H) (x : ℝ≥0) : Measurable fun g => oneMark (RR K s u g) (ix s) x := by
  have hm := measurable_RR hK s hu
  refine Measurable.of_eval fun z => ?_
  exact ((measurable_pi_apply (min x z)).comp (N20_1T.measurable_W.comp hm)).prodMk
    ((measurable_pi_apply (min x z)).comp ((measurable_pi_apply (ix s)).comp (N20_1Z.measurable_V.comp hm)))

/-- **The step `TimeStep`.** -/
theorem timeStep (F : FineRStep) : TimeStep := by
  intro K s hK u hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hF := F K s hK u hu
  have hm := measurable_RR hK0 s hu
  have hY : ∀ t, Measurable fun g => gy s (RR K s u g) t := fun t => by
    have h1 : Measurable fun g => gq (ix s) (RR K s u g) t := ((N35_2Fin.measurable_V _ t).comp hm).sub ((N35_2Fin.measurable_W t).comp hm)
    cases s
    · exact measurable_const.sub h1
    · exact h1
  constructor
  · intro n
    have hA : AEMeasurable (tl K s u n) (JR K s) := by
      have := meas_hit (P := JR K s) hY (hF.mono fun g h => ⟨h.gy_cont, h.gy_zero⟩) (lv_pos n)
      exact this.congr (ae_of_all _ fun g => (tl_eq g n).symm)
    refine ⟨hA, fun t x htx => ?_⟩
    refine known_of (meas_oneMark hK0 hu x) (hA.nullMeasurable measurableSet_Iic) (G := fun g => FineR s u (RR K s u g)) hF
      (fun g hg => ?_) fun g g' hg hg' e h => ?_
    · have h1 : Continuous fun z : ℝ≥0 => min x z := continuous_const.min continuous_id
      exact (hg.cW.comp h1).prodMk ((hg.cV _).comp h1)
    · have h : tl K s u n g ≤ t := h
      show tl K s u n g' ≤ t
      rw [tl_eq] at h ⊢
      refine hit_det hg.gy_cont hg'.gy_cont hg.gy_zero hg'.gy_zero (lv_pos n) (fun z hz => ?_) h
      have h1 := congrFun e z
      simp only [oneMark, min_eq_right (hz.trans htx.le), Prod.mk.injEq] at h1
      unfold gy gq
      rw [h1.1, h1.2]
  · filter_upwards [hF] with g hg
    simp only [tl_eq, gy_iff]
    exact times_det hg

end IGBlueprint.Lib.N49_2Fin
