import IGBlueprint.Lib.N11_1RepNearVar
import IGBlueprint.Lib.N11_1RepNearFin
import IGBlueprint.Lib.N11_1RepBank
import IGBlueprint.Lib.N11_1RepSum

/-! # Node 11.1, `Near`: the law of finitely many values in the gates -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open IGBlueprint.Lib.N11_1FinAff (Gs)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells mem_cells isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCap (Mv mv_exists)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e : Curve} {K : Measure HField} {m : ℂ → ℝ}

/-- The physical domain off the record. -/
def Qd (P : Partition n) (e : Curve) : Set ℂ := fc P.d '' off (e.map P.core)

/-- The mean in the gate. -/
def Ei (k : ℝ) (P : Partition n) (m : ℂ → ℝ) (i : Fin n) (z : ℂ) : ℝ := m (gp P i z) - chi k * lf P i z

theorem off_H (c : Curve) : off c ⊆ H := sdiff_subset

theorem Qd_open (h : P.valid N B δ) (e : Curve) : IsOpen (Qd P e) :=
  (QuantumZipper.CA.univalentOPH (isOpen_ofc _) ((fc_diff h.1).mono (off_H _))
    ((fc_inj h.1).mono (off_H _))).open_target

theorem Qd_dm (e : Curve) : Qd P e ⊆ dm P.d := image_mono (off_H _)

theorem Qd_H (h : P.valid N B δ) (e : Curve) : Qd P e ⊆ H := (Qd_dm e).trans (dm_H h.1)

/-- The record misses the gates. -/
theorem gate_miss (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ tall) : pt (gp P i z) ∉ (e.map P.core).trace := fun h1 => by
  refine disjoint_left.1 hd h1 (mem_iUnion.2 ⟨i, z, withRails_eq ▸ hz, ?_⟩)
  exact gate_pt h i hz

theorem gate_off (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ box J 0 1) : gp P i z ∈ off (e.map P.core) :=
  ⟨gp_up h i hz, gate_miss h hd i (box_tall hz)⟩

theorem gate_Qd (h : P.valid N B δ) (hd : Disjoint (e.map P.core).trace P.excluded) (i : Fin n) {z : ℂ}
    (hz : z ∈ box J 0 1) : gf P i z ∈ Qd P e :=
  ⟨_, gate_off h hd i hz, (gf_eq h i (box_tall hz)).symm⟩

theorem cells_one : cells 1 4 = J := by
  ext x
  simp [mem_cells, mem_J]

theorem cpt_one : N11_1FinCov.cpt (((0 : Fin 1) : ℕ) : ℝ) = rCenter := by
  apply Complex.ext <;> simp [N11_1FinCov.cpt, rCenter]

theorem slab_J : points slab ⊆ box (cells 1 (31 / 10)) 0 1 := fun z hz => by
  refine ⟨mem_cells.2 ⟨0, ?_⟩, hz.2⟩
  have h1 : 1 < z.re ∧ z.re < 3 := hz.1
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, abs_lt]
  constructor <;> linarith [h1.1, h1.2]

theorem Lam_val {M : ℕ} (ψ : Fin M → HTest) (u : Fin M → ℝ) (y : ℂ) : Lam ψ u y = ∑ a, u a * ψ a y := by
  classical
  have key : ∀ s : Finset (Fin M), (∑ a ∈ s, u a • ψ a : HTest) y = ∑ a ∈ s, u a * ψ a y := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  exact key Finset.univ

theorem Mv_sum {f : ℂ → ℂ} {S : Set ℂ} {M : ℕ} {φ ψ : Fin M → HTest} (h : ∀ a, Mv f S (φ a) (ψ a))
    (v : Fin M → ℝ) : Mv f S (Lam φ v) (Lam ψ v) := by
  classical
  have h0 : Mv f S 0 0 := ⟨by
    have : ((0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _, by
    have : ((0 : HTest) : ℂ → ℝ) = 0 := rfl
    rw [this, tsupport_zero]; exact empty_subset _, fun z _ => zero_mul _⟩
  have key : ∀ s : Finset (Fin M), Mv f S (∑ a ∈ s, v a • φ a) (∑ a ∈ s, v a • ψ a) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).comb ih (v i)
  exact key Finset.univ

end IGBlueprint.Lib.N11_1RepNear
