import IGBlueprint.Lib.N61_3FinMap

/-!
# Node 61.3: staying in the cap is a measurable event

`EE n g q ρ`: read at a dense sequence of times, the path stays in the cap up to the first full fusion. `ee_of_inn`, `inn_of_ee`: this is `Inn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM)

variable {b : CircleWord} {r : Radial} {n : ℕ} {g ρ : ℝ} {q : Prm} {s : ℝ≥0}

/-- A dense sequence of times. -/
def dq (i : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 i

theorem dq_dense : DenseRange dq := TopologicalSpace.denseRange_denseSeq ℝ≥0

/-- It vanishes exactly at the full fusions of `n` marks. -/
def fz (n : ℕ) (r : Radial) (t : ℝ≥0) : ℝ :=
  (∑ i ∈ Finset.range n, |r.V i t - r.W t|) * ∑ i ∈ Finset.range n, |r.V i t - r.W t - 2 * π|

/-- The time `s` is not after the first full fusion. -/
def Bf (n : ℕ) (r : Radial) (s : ℝ≥0) : Prop := ∃ δ : ℚ, 0 < (δ : ℝ) ∧ ∀ j, dq j < s → (δ : ℝ) ≤ fz n r (dq j)

/-- The region at the driver `0`. -/
def Rg (g : ℝ) (q : Prm) (ρ : ℝ) : Set ℂ := closure (chO g g '' Reg q ρ)

/-- **The path stays in the cap.** -/
def EE (n : ℕ) (g : ℝ) (q : Prm) (ρ : ℝ) : Set Radial := {r | ∀ i, Bf n r (dq i) → cis (-r.W 0) * tipM (dq i) r.W ∈ Rg g q ρ}

theorem meas_W (s : ℝ≥0) : Measurable fun r : Radial => r.W s := (measurable_pi_apply s).comp N20_1T.measurable_W

theorem meas_V (i : ℕ) (s : ℝ≥0) : Measurable fun r : Radial => r.V i s :=
  LbFin.measurable_V_apply i s

theorem meas_fz (n : ℕ) (s : ℝ≥0) : Measurable fun r : Radial => fz n r s := by
  have h : ∀ i, Measurable fun r : Radial => r.V i s - r.W s := fun i => (meas_V i s).sub (meas_W s)
  exact (Finset.measurable_sum _ fun i _ => (h i).abs).mul (Finset.measurable_sum _ fun i _ => ((h i).sub_const _).abs)

theorem meas_EE (n : ℕ) (g : ℝ) (q : Prm) (ρ : ℝ) : MeasurableSet (EE n g q ρ) := by
  have h1 : ∀ s, MeasurableSet {r : Radial | Bf n r s} := fun s => by
    have e : {r : Radial | Bf n r s} = ⋃ δ : ℚ, ⋃ _ : 0 < (δ : ℝ), ⋂ j : ℕ, ⋂ _ : dq j < s, {r | (δ : ℝ) ≤ fz n r (dq j)} := by
      ext r; simp [Bf]
    rw [e]
    exact MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (meas_fz n _)
  have e : EE n g q ρ = ⋂ i, ({r : Radial | Bf n r (dq i)}ᶜ ∪ {r | cis (-r.W 0) * tipM (dq i) r.W ∈ Rg g q ρ}) := by
    ext r; simp [EE, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun i => (h1 _).compl.union ?_
  have h2 : Measurable fun r : Radial => cis (-r.W 0) * tipM (dq i) r.W :=
    (N22_1Fin.continuous_cis.measurable.comp (meas_W 0).neg).mul ((measurable_tipM _).comp N20_1T.measurable_W)
  exact h2 isClosed_closure.measurableSet

/-! ### Comparison with `Inn` -/

/-- What is used of the path. -/
structure Fz (b : CircleWord) (r : Radial) : Prop where
  gen : IGBlueprint.Lib.N23_1Fin.AllGen r.W
  cont : ∀ i : b.Idx, Continuous (r.V i.val)
  gap : ∀ (i : b.Idx) t, r.gap b i t = r.V i.val t - r.W t
  W0 : r.W 0 = b.w
  fused : ∃ t, r.allFused b t
  tip : Continuous r.tip

theorem Rn.fz (h : Rn b r) : Fz b r := ⟨h.gen, fun i => (h.mrk i).cont, h.gap, h.W0, h.fused.imp fun _ => Or.inl, h.whole.tip_cont⟩

theorem Fz.eq (h : Fz b r) (t : ℝ≥0) : fz b.data.length r t = N51_1Fin.ffz b r t := by
  unfold N51_1Fin.ffz
  simp only [h.gap]
  unfold IGBlueprint.Lib.N61_3Fin.fz fullTurn
  rw [Finset.sum_range fun i => |r.V i t - r.W t|, Finset.sum_range fun i => |r.V i t - r.W t - 2 * π|]

theorem Fz.cont' (h : Fz b r) : Continuous (N51_1Fin.ffz b r) := by
  have h1 : ∀ i : b.Idx, Continuous (r.gap b i) := fun i => by
    have : r.gap b i = fun t => r.V i.val t - r.W t := funext (h.gap i)
    rw [this]; exact (h.cont i).sub h.gen.cont
  exact (continuous_finsetSum _ fun i _ => (h1 i).abs).mul (continuous_finsetSum _ fun i _ => ((h1 i).sub continuous_const).abs)

theorem Fz.at (h : Fz b r) : N51_1Fin.ffz b r (r.firstFull b) = 0 := by
  have hcl : IsClosed {t | r.allFused b t} := by
    have e : {t | r.allFused b t} = N51_1Fin.ffz b r ⁻¹' {0} := by ext t; exact N51_1Fin.ffz_zero.symm
    rw [e]; exact isClosed_singleton.preimage h.cont'
  exact N51_1Fin.ffz_zero.2 (hcl.csInf_mem h.fused (OrderBot.bddBelow _))

theorem Fz.pos (_h : Fz b r) {t : ℝ≥0} (ht : t < r.firstFull b) : 0 < N51_1Fin.ffz b r t := by
  have h0 : 0 ≤ N51_1Fin.ffz b r t := by unfold N51_1Fin.ffz; positivity
  exact h0.lt_of_ne fun h1 => absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | r.allFused b t} from N51_1Fin.ffz_zero.1 h1.symm)) (not_le.2 ht)

theorem rg_iff (hg : g ∈ Ioo 0 (2 * π)) {m M : ℝ} (hq : Ok g m M q) (h : Fz b r) (s : ℝ≥0) :
    cis (-r.W 0) * tipM s r.W ∈ Rg g q ρ ↔ r.tip s ∈ chO g (b.w + g) '' Reg q ρ := by
  have h1 : tipM s r.W = r.tip s := N20_1T.tipM_eq h.gen.cont (h.gen.gen0 s)
  have h2 : Rg g q ρ = chO g g '' Reg q ρ := (creg_compact hg hq).isClosed.closure_eq
  have h3 : ∀ w, chO g (b.w + g) w = cis b.w * chO g g w := fun w => by unfold chO; rw [N36_2Fin.Rad.cis_add, mul_assoc]
  rw [h1, h2, h.W0]
  constructor
  · rintro ⟨w, hw, e⟩
    exact ⟨w, hw, by rw [h3, e, ← mul_assoc, N36_2Fin.Rad.cis_mul_neg, one_mul]⟩
  · rintro ⟨w, hw, e⟩
    exact ⟨w, hw, by rw [← e, h3, ← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul]⟩

theorem ee_of_inn (hg : g ∈ Ioo 0 (2 * π)) {m M : ℝ} (hq : Ok g m M q) (h : Fz b r) (hin : Inn g q ρ b r) : r ∈ EE b.data.length g q ρ := by
  rintro i ⟨δ, hδ, h1⟩
  refine (rg_iff hg hq h _).2 (hin _ (not_lt.1 fun h2 => ?_))
  have ho : IsOpen {x : ℝ≥0 | x < dq i ∧ N51_1Fin.ffz b r x < δ} := isOpen_Iio.inter (isOpen_Iio.preimage h.cont')
  obtain ⟨j, hj1, hj2⟩ := dq_dense.exists_mem_open ho ⟨_, h2, h.at ▸ hδ⟩
  exact absurd (h1 j hj1) (not_le.2 ((h.eq _).trans_lt hj2))

theorem inn_of_ee (hg : g ∈ Ioo 0 (2 * π)) {m M : ℝ} (hq : Ok g m M q) (h : Fz b r) (hT : 0 < r.firstFull b)
    (hE : r ∈ EE b.data.length g q ρ) : Inn g q ρ b r := by
  have hc : IsClosed {s : ℝ≥0 | r.tip s ∈ chO g (b.w + g) '' Reg q ρ} :=
    (creg_compact hg hq).isClosed.preimage h.tip
  have h1 : range dq ∩ Iio (r.firstFull b) ⊆ {s : ℝ≥0 | r.tip s ∈ chO g (b.w + g) '' Reg q ρ} := by
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    refine (rg_iff hg hq h _).1 (hE i ?_)
    obtain ⟨x, hx, hx'⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := dq i)).exists_isMinOn ⟨0, by simp⟩ h.cont'.continuousOn
    obtain ⟨δ, h2, h3⟩ := exists_rat_btwn (h.pos (hx.2.trans_lt hi))
    exact ⟨δ, h2, fun j hj => (h.eq _).symm ▸ h3.le.trans (hx' ⟨zero_le, hj.le⟩)⟩
  intro s hs
  refine closure_minimal h1 hc ?_
  have h2 : Iio (r.firstFull b) ⊆ closure (range dq ∩ Iio (r.firstFull b)) := by
    rw [inter_comm]; exact Dense.open_subset_closure_inter dq_dense isOpen_Iio
  have h3 := closure_minimal h2 isClosed_closure
  have h4 : (Iio (r.firstFull b)).Nonempty := ⟨0, hT⟩
  rw [closure_Iio' h4] at h3
  exact h3 hs

end IGBlueprint.Lib.N61_3Fin
