import IGBlueprint.Lib.N49_2FinNstDefs
import IGBlueprint.Lib.N49_2FinNstRec
import IGBlueprint.Lib.N49_2FinTim

/-!
# Node 49.2: the time of `rootCut` is a stop of the branch

`tcut K s u ε g`: the first time at which the gap of the mark of the root is `ε` away from its start. `tcut_stop`: it is a stop of the branch, and
almost surely it is attained and positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (known_of)

/-! ### The first time of a value which is taken -/

section Hit

/-- The first time at which `y` has the value `ℓ`. -/
def hitU (y : ℝ≥0 → ℝ) (ℓ : ℝ) : ℝ≥0 := sInf {t | y t = ℓ}

variable {y : ℝ≥0 → ℝ} {ℓ : ℝ}

theorem hitU_mem (hy : Continuous y) (h : ∃ t, y t = ℓ) : y (hitU y ℓ) = ℓ :=
  (isClosed_eq hy continuous_const).csInf_mem h (OrderBot.bddBelow _)

theorem hitU_le (hy : Continuous y) (h0 : y 0 = 0) (hℓ : 0 < ℓ) (h : ∃ t, y t = ℓ) {t : ℝ≥0} : hitU y ℓ ≤ t ↔ ∃ u ≤ t, ℓ ≤ y u := by
  constructor
  · exact fun h1 => ⟨_, h1, (hitU_mem hy h).ge⟩
  · rintro ⟨u, hu, h1⟩
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc (zero_le (a := u)) hy.continuousOn (show ℓ ∈ Icc (y 0) (y u) from ⟨h0 ▸ hℓ.le, h1⟩)
    exact (csInf_le (s := {t | y t = ℓ}) (OrderBot.bddBelow _) e).trans (hx.2.trans hu)

theorem meas_hitU {X : Type} [MeasurableSpace X] {P : Measure X} {Y : X → ℝ≥0 → ℝ} (hY : ∀ t, Measurable fun x => Y x t)
    (hc : ∀ᵐ x ∂P, (Continuous (Y x) ∧ Y x 0 = 0) ∧ ∃ t, Y x t = ℓ) (hℓ : 0 < ℓ) : AEMeasurable (fun x => hitU (Y x) ℓ) P := by
  refine NullMeasurable.aemeasurable (measurable_of_Iic (δ := NullMeasurableSpace X P) (f := fun x => hitU (Y x) ℓ) fun t => ?_)
  have h2 : MeasurableSet {x | ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} := by
    have : {x | ∀ k : ℕ, ∃ m, ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} = ⋂ k : ℕ, ⋃ m, {x | ℓ - ((k:ℝ)+1)⁻¹ < Y x (min t (qq m))} := by
      ext x; simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => measurableSet_lt measurable_const (hY _)
  refine ⟨_, h2, ?_⟩
  filter_upwards [hc] with x hx
  refine propext ?_
  show hitU (Y x) ℓ ≤ t ↔ _
  rw [hitU_le hx.1.1 hx.1.2 hℓ hx.2, ex_iff hx.1.1]

end Hit

/-! ### The time of the cut -/

variable {K : ℝ} {s : Side} {u : ℂ} {ε : ℝ}

/-- The time of `rootCut`. -/
def tcut (K : ℝ) (s : Side) (u : ℂ) (ε : ℝ) (g : HField) : ℝ≥0 := sInf {t | gq (ix s) (RR K s u g) t = s.select (fullTurn - ε) ε}

theorem rootCut_eq (g : HField) : rootCut s K u ε g = cr K s u g (tcut K s u ε g) := rfl

theorem gy_iff' {r : Radial} (t : ℝ≥0) : gq (ix s) r t = s.select (fullTurn - ε) ε ↔ gy s r t = ε := by
  cases s
  · show _ = 2*π - ε ↔ 2*π - _ = _
    constructor <;> intro h <;> linarith
  · exact Iff.rfl

theorem tcut_eq (g : HField) : tcut K s u ε g = hitU (gy s (RR K s u g)) ε := by
  unfold tcut hitU; simp only [gy_iff']

theorem sel_mem (hε : ε ∈ Ioo 0 fullTurn) : s.select (fullTurn - ε) ε ∈ Ioo 0 fullTurn := by
  obtain ⟨h1, h2⟩ := hε
  cases s
  · exact ⟨by show 0 < fullTurn - ε; linarith, by show fullTurn - ε < _; linarith⟩
  · exact ⟨h1, h2⟩

/-- What holds at the time of the cut. -/
theorem tcut_ae (h35 : Open35_3) (hK : narrow K) (hu : u ∈ H) (hε : ε ∈ Ioo 0 fullTurn) :
    ∀ᵐ g ∂JR K s, FineR s u (RR K s u g) ∧ ∃ t, gy s (RR K s u g) t = ε := by
  filter_upwards [fineRStep h35 K s hK u hu, hits (s := s) h35 hK hu (sel_mem (s := s) hε)] with g h1 ⟨t, h2⟩
  exact ⟨h1, t, (gy_iff' t).1 h2⟩

theorem tcut_gap {g : HField} (h : FineR s u (RR K s u g) ∧ ∃ t, gy s (RR K s u g) t = ε) :
    gq (ix s) (RR K s u g) (tcut K s u ε g) = s.select (fullTurn - ε) ε := by
  rw [gy_iff', tcut_eq]; exact hitU_mem h.1.gy_cont h.2

theorem tcut_pos {g : HField} (hε : ε ∈ Ioo 0 fullTurn) (h : FineR s u (RR K s u g) ∧ ∃ t, gy s (RR K s u g) t = ε) : 0 < tcut K s u ε g := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := (gy_iff' _).1 (tcut_gap h)
  rw [h0, h.1.gy_zero] at h1
  exact hε.1.ne h1

/-- **The time of the cut is a stop of the branch.** -/
theorem tcut_stop (h35 : Open35_3) (hK : narrow K) (hu : u ∈ H) (hε : ε ∈ Ioo 0 fullTurn) :
    radialStop (JR K s) (RR K s u) (ix s) (tcut K s u ε) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hF := tcut_ae (s := s) h35 hK hu hε
  have hm := measurable_RR hK0 s hu
  have hY : ∀ t, Measurable fun g => gy s (RR K s u g) t := fun t => by
    have h1 : Measurable fun g => gq (ix s) (RR K s u g) t := ((N35_2Fin.measurable_V _ t).comp hm).sub ((N35_2Fin.measurable_W t).comp hm)
    cases s
    · exact measurable_const.sub h1
    · exact h1
  have hA : AEMeasurable (tcut K s u ε) (JR K s) := by
    have := meas_hitU (P := JR K s) hY (hF.mono fun g h => ⟨⟨h.1.gy_cont, h.1.gy_zero⟩, h.2⟩) hε.1
    exact this.congr (ae_of_all _ fun g => (tcut_eq g).symm)
  refine ⟨hA, fun t x htx => ?_⟩
  refine known_of (meas_oneMark hK0 hu x) (hA.nullMeasurable measurableSet_Iic)
    (G := fun g => FineR s u (RR K s u g) ∧ ∃ t, gy s (RR K s u g) t = ε) hF (fun g hg => ?_) fun g g' hg hg' e h => ?_
  · have h1 : Continuous fun z : ℝ≥0 => min x z := continuous_const.min continuous_id
    exact (hg.1.cW.comp h1).prodMk ((hg.1.cV _).comp h1)
  · have h : tcut K s u ε g ≤ t := h
    show tcut K s u ε g' ≤ t
    rw [tcut_eq, hitU_le hg.1.gy_cont hg.1.gy_zero hε.1 hg.2] at h
    rw [tcut_eq, hitU_le hg'.1.gy_cont hg'.1.gy_zero hε.1 hg'.2]
    obtain ⟨z, hz, h2⟩ := h
    refine ⟨z, hz, ?_⟩
    have h1 := congrFun e z
    simp only [oneMark, min_eq_right (hz.trans htx.le), Prod.mk.injEq] at h1
    unfold gy gq at h2 ⊢
    rwa [← h1.1, ← h1.2]

end IGBlueprint.Lib.N49_2Fin
