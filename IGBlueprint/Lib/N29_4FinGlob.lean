import IGBlueprint.Lib.N29_4FinCapInf
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom

/-! # Node 29.4: the global capacity clock -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ} {f : Ω → ℝ≥0 → ℝ}

/-- The final package: no charge, flat observations, Loewner drivers, unbounded capacity. -/
structure Glob (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (q : ℝ) (w : Word) (b : ℝ)
    (G : Set Ω) (Wb : Ω → ℝ≥0 → ℝ) : Prop where
  core : Core P F X q w b G Wb fun _ => 0
  flat : FlatW X G Wb
  chain : Chain X G Wb
  ends : Ends X G ∅

/-- A process read in the capacity clock. -/
def Qp (X : Ω → HalfPath) (G : Set Ω) (f : Ω → ℝ≥0 → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then f ω (Rh X G ∅ u ω) else 0

/-- Observations constant on capacity levels. -/
def Flat (X : Ω → HalfPath) (G : Set Ω) (f : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ ω ∈ G, ∀ r t, (X ω).cap r = (X ω).cap t → f ω r = f ω t

namespace Glob
variable (h : Glob P F X q w b G Wb)
include h

theorem cap_Rh (hω : ω ∈ G) (u : ℝ≥0) : (X ω).cap (Rh X G ∅ u ω) = u := by
  obtain ⟨t, ht⟩ := h.ends.2 ω hω u
  have ht' : u < (X ω).cap t := ht.resolve_right (notMem_empty _)
  have ha := h.core.val ω hω
  have h1 := N29_4Fin.cap_Rh h.ends hω ha (s := t) (fun _ hx => absurd hx (notMem_empty _)) u
  rw [min_eq_left ht'.le] at h1
  have h2 : Rh X G ∅ u ω ≤ t := by
    by_contra h3
    rw [min_eq_right (not_le.1 h3).le] at h1
    exact ht'.ne h1.symm
  rwa [min_eq_left h2] at h1

theorem Qp_cap (hω : ω ∈ G) (hf : Flat X G f) (t : ℝ≥0) : Qp X G f ((X ω).cap t) ω = f ω t := by
  unfold Qp; rw [if_pos hω]; exact hf ω hω _ _ (h.cap_Rh hω _)

theorem Qp_cont (hf : Flat X G f) (hc : ∀ ω ∈ G, Continuous (f ω)) (ω : Ω) :
    Continuous fun u => Qp X G f u ω := by
  unfold Qp
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    refine continuous_iff_continuousAt.2 fun u => ?_
    obtain ⟨t, ht⟩ := h.ends.2 ω hω u
    have ht' : u < (X ω).cap t := ht.resolve_right (notMem_empty _)
    have h1 := clock_cont h.ends hω (h.core.val ω hω) (s := t) (fun _ hx => absurd hx (notMem_empty _))
      (hc ω hω).continuousOn (hf ω hω)
    refine h1.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds ht'] with v hv
    congr 1
    refine min_eq_left ?_
    by_contra h3
    have h4 := cap_mono (h.core.val ω hω) (not_le.1 h3).le
    rw [h.cap_Rh hω] at h4
    exact absurd h4 (not_le.2 hv)
  · simp only [hω, if_false]; exact continuous_const

section
variable (hF : F.IsRightContinuous) (hw : w.legal)

/-- The clock filtration. -/
def Fc : Filtration ℝ≥0 mΩ := N1_1.tcFilt (h.core.Rh_st hF h.ends) (Rh_mono h.ends)

include hw in
theorem Qp_meas (hf : ∀ M, A0 w ≤ M → Reg P F G (Sg X w G Wb (fun _ => 0) M) f) (u : ℝ≥0) :
    Measurable[h.Fc hF u] (Qp X G f u) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (A0 w)
  have h1 : ∀ n : ℕ, Measurable[h.Fc hF u] fun ω =>
      St G (Sg X w G Wb (fun _ => 0) ((n₀ + n : ℕ) : ℝ)) f (Rh X G ∅ u ω) ω := fun n =>
    (hf _ (hn₀.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))).tc _ _ u
  refine @measurable_of_tendsto_metrizable _ _ (h.Fc hF u) _ _ _ _ _ _ h1 (tendsto_pi_nhds.2 fun ω => ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨M₀, hM₀⟩ := h.core.exhaust hw ω (Rh X G ∅ u ω)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge M₀
  filter_upwards [eventually_ge_atTop n₁] with n hn
  unfold Qp St
  by_cases hω : ω ∈ G
  · rw [if_pos hω, if_pos hω, min_eq_left (hM₀ _ (hn₁.trans ?_))]
    have : (n₁ : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  · rw [if_neg hω, if_neg hω]

theorem GmF (u : ℝ≥0) : MeasurableSet[h.Fc hF u] G := by
  have h1 := (Reg.const (S := fun _ => (0 : ℝ≥0)) (P := P) (F := F) h.core.Gt 1).tc
    (h.core.Rh_st hF h.ends) (Rh_mono h.ends) u
  have h2 := h1 (measurableSet_singleton 1)
  have e1 : (fun ω => St G (fun _ => (0 : ℝ≥0)) (fun _ _ => (1 : ℝ)) (Rh X G ∅ u ω) ω) ⁻¹' {1} = G := by
    ext ω
    by_cases hω : ω ∈ G <;> simp [St, hω]
  rwa [e1] at h2

/-- The capacity at a stopping time is a stopping time of the clock. -/
theorem cap_st {S : Ω → ℝ≥0} (hS : ST (nullAugmented F P) S) (n : ℝ≥0) :
    IsStoppingTime (h.Fc hF) fun ω => (((if ω ∈ G then (X ω).cap (S ω) else n : ℝ≥0)) : WithTop ℝ≥0) := by
  intro u
  have h1 : MeasurableSet[h.Fc hF u] {ω | ((S ω : ℝ≥0) : WithTop ℝ≥0) ≤ (Rh X G ∅ u ω : ℝ≥0)} :=
    hS.measurableSet_stopping_time_le (h.core.Rh_st hF h.ends u)
  have e1 : {ω | (((if ω ∈ G then (X ω).cap (S ω) else n : ℝ≥0)) : WithTop ℝ≥0) ≤ u} =
      (G ∩ {ω | ((S ω : ℝ≥0) : WithTop ℝ≥0) ≤ (Rh X G ∅ u ω : ℝ≥0)}) ∪ (Gᶜ ∩ {_ω | n ≤ u}) := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hω : ω ∈ G
    · simp only [hω, if_true, true_and, not_true, false_and, or_false]
      exact (le_Rh_iff h.ends hω (h.core.val ω hω) (fun _ hx => absurd hx (notMem_empty _)) u).symm
    · simp [hω]
  show MeasurableSet[h.Fc hF u] {ω | (((if ω ∈ G then (X ω).cap (S ω) else n : ℝ≥0)) : WithTop ℝ≥0) ≤ u}
  rw [e1]
  exact ((h.GmF hF u).inter h1).union ((h.GmF hF u).compl.inter (MeasurableSet.const _))

end

/-- **The clock driver generates the hulls** at every time. -/
theorem drv (hω : ω ∈ G) (hWc : ∀ ω ∈ G, Continuous (Wb ω)) (T : ℝ≥0) :
    Drv (X ω) (Bessel.realPath (Qp X G Wb) ω) (Wb ω) T := by
  obtain ⟨u, hu⟩ := h.chain ω hω T
  have ha := h.core.val ω hω
  have hfl : Flat X G Wb := fun ω hω => h.flat ω hω
  have hc : Continuous (Bessel.realPath (Qp X G Wb) ω) := Bessel.continuous_realPath (h.Qp_cont hfl hWc) ω
  have hval : ∀ t, Bessel.realPath (Qp X G Wb) ω ((X ω).cap t) = Wb ω t := fun t => by
    rw [MartChar.realPath_coe]; exact h.Qp_cap hω hfl t
  have hEq : EqOn u (Bessel.realPath (Qp X G Wb) ω) (Icc 0 ((X ω).cap T : ℝ)) := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := exists_time ha hr
    rw [hu.eq t ht, hval]
  have hsub : ∀ t ≤ T, EqOn u (Bessel.realPath (Qp X G Wb) ω) (Icc 0 ((X ω).cap t : ℝ)) := fun t ht =>
    hEq.mono (Icc_subset_Icc le_rfl (by exact_mod_cast cap_mono ha ht))
  exact {
    val := ha
    c := hc
    z := by rw [← hEq ⟨le_rfl, NNReal.coe_nonneg _⟩]; exact hu.z
    eq := fun t _ => hval t
    hullE := fun t ht => by
      rw [hu.hullE t ht]
      exact QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hu.c hc (NNReal.coe_nonneg _) (hsub t ht)
    mapE := fun t ht z hz => by
      rw [hu.mapE t ht hz]
      show QuantumZipper.fwdMap u _ z + u _ = QuantumZipper.fwdMap _ _ z + _
      rw [QuantumZipper.fwdMap_congr_drive hu.c hc hz.1 (NNReal.coe_nonneg _) (hsub t ht), hsub t ht ⟨NNReal.coe_nonneg _, le_rfl⟩]
    mem := hu.mem }

theorem geomL_eq (hw : w.legal) (hWc : ∀ ω ∈ G, Continuous (Wb ω)) (hω : ω ∈ G) (t : ℝ≥0) (i : Fin w.left.length) :
    geomL (Qp X G Wb) w.xL i ((X ω).cap t) ω = VV (X ω) w t (Sum.inl i) := by
  have h1 := (h.drv hω hWc t).mark_eq (s := .left) le_rfl (sign_xx hw (Sum.inl i))
  have e1 : (fun r => Side.left.sign * Bessel.realPath (Qp X G Wb) ω r) =
      Bessel.realPath (fun t ω => -Qp X G Wb t ω) ω := by
    funext r; simp [Side.sign, Bessel.realPath]
  have e2 : Side.left.sign * xx w (Sum.inl i) = -w.xL i := by simp [Side.sign, xx, Word.xL]
  rw [e1, e2] at h1
  unfold geomL
  rw [← h1]
  simp [Side.sign, VV, sd]

theorem geomR_eq (hw : w.legal) (hWc : ∀ ω ∈ G, Continuous (Wb ω)) (hω : ω ∈ G) (t : ℝ≥0) (i : Fin w.right.length) :
    geomR (Qp X G Wb) w.xR i ((X ω).cap t) ω = VV (X ω) w t (Sum.inr i) := by
  have h1 := (h.drv hω hWc t).mark_eq (s := .right) le_rfl (sign_xx hw (Sum.inr i))
  have e1 : (fun r => Side.right.sign * Bessel.realPath (Qp X G Wb) ω r) = Bessel.realPath (Qp X G Wb) ω := by
    funext r; simp [Side.sign]
  have e2 : Side.right.sign * xx w (Sum.inr i) = w.xR i := by simp [Side.sign, xx, Word.xR]
  rw [e1, e2] at h1
  unfold geomR
  rw [← h1]
  simp [Side.sign, VV, sd]

end Glob

end IGBlueprint.Lib.N29_4Fin
