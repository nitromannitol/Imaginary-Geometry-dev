import MoT.S33P3AB
import MoT.Pf.S27_F1a

/-!
# 33.P3a, part C: the circle disks of a forest, listed by disconnection

`exists_ker`: a measurable random measure which is finite on the pieces of a countable partition is an s-finite kernel. The marked jumps of a forest are
such a measure, as the size of a jump is read from its disk (`Fit`). So their image under `(v, V) ↦ (τ_v(0), l(V), V)` is Borel (`exists_circles`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3A

open MoT.For

theorem exists_ker {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {M : Ω → Measure X} (hM : Measurable M) {c : X → ℕ} (hc : Measurable c) :
    ∃ κ : Kernel Ω X, IsSFiniteKernel κ ∧ ∀ ω, (∀ n, M ω (c ⁻¹' {n}) < ⊤) → κ ω = M ω := by
  let κ₀ : Kernel Ω X := ⟨M, hM⟩
  have hD : ∀ n, MeasurableSet (c ⁻¹' {n}) := fun n => hc (measurableSet_singleton n)
  let A : ℕ × ℕ → Set Ω := fun p => {ω | M ω (c ⁻¹' {p.1}) ∈ Ico (p.2 : ℝ≥0∞) (p.2 + 1)}
  have hA : ∀ p, MeasurableSet (A p) := fun p => (Measure.measurable_coe (hD p.1)).comp hM measurableSet_Ico
  let κ₁ : ℕ × ℕ → Kernel Ω X := fun p => Kernel.piecewise (hA p) (κ₀.restrict (hD p.1)) 0
  have hκ : ∀ p, IsFiniteKernel (κ₁ p) := fun p => by
    refine ⟨⟨p.2 + 1, by finiteness, fun ω => ?_⟩⟩
    simp only [κ₁, Kernel.piecewise_apply]
    split_ifs with hh
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]; exact hh.2.le
    · simp
  refine ⟨Kernel.sum κ₁, Kernel.isSFiniteKernel_sum, fun ω hf => ?_⟩
  ext s hs
  rw [Kernel.sum_apply' _ _ hs, ENNReal.tsum_prod']
  have e1 : ∀ n, ∑' j, κ₁ (n, j) ω s = M ω (s ∩ c ⁻¹' {n}) := fun n => by
    set b := M ω (c ⁻¹' {n}) with hb
    have hb' : b ≠ ⊤ := (hf n).ne
    have key : ∀ j : ℕ, ω ∈ A (n, j) ↔ j = ⌊b.toNNReal⌋₊ := fun j => by
      show b ∈ Ico (j : ℝ≥0∞) (j + 1) ↔ _
      rw [eq_comm, Nat.floor_eq_iff (zero_le)]
      conv_lhs => rw [← ENNReal.coe_toNNReal hb']
      rw [mem_Ico]
      norm_cast
    rw [tsum_eq_single ⌊b.toNNReal⌋₊]
    · simp only [κ₁, Kernel.piecewise_apply, ite_eq_left ((key _).2 rfl)]
      rw [Kernel.restrict_apply, Measure.restrict_apply hs]; rfl
    · intro j hj
      simp only [κ₁, Kernel.piecewise_apply, ite_eq_right (fun hh => hj ((key j).1 hh))]
      simp
  simp only [e1]
  rw [← measure_iUnion (fun a b hab => disjoint_left.2 fun x hx hx' => hab (hx.2.symm.trans hx'.2)) fun n => hs.inter (hD n), ← inter_iUnion]
  congr 1
  exact inter_eq_left.2 fun x _ => mem_iUnion.2 ⟨c x, rfl⟩

variable {γ : ℝ} {e : Side}

/-! ## The record -/

theorem measurable_rec : Measurable fun F : Forest γ e => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _

theorem measurable_path (t : ℝ≥0) : Measurable fun F : Forest γ e => F.path t := (measurable_pi_apply t).comp measurable_rec.fst.fst

theorem measurable_marks : Measurable fun F : Forest γ e => Lev.markMeasure (Lev.jumps F.path) F.disk := measurable_rec.fst.snd

/-- The forests with a regular path. -/
def cad (γ : ℝ) (e : Side) : Set (Forest γ e) := {F | IsCadlag F.path}

theorem measurableSet_cad : MeasurableSet (cad γ e) := measurableSet_setOfPred.2 measurable_rec.snd

theorem marks_zero {J : Set ℝ≥0} {S : Type} [MeasurableSpace S] {m : ℝ≥0 → S} {B : Set (ℝ≥0 × S)} (hB : MeasurableSet B) :
    Lev.markMeasure J m B = 0 ↔ ∀ v ∈ J, (v, m v) ∉ B := by
  rw [Lev.markMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero, Subtype.forall]
  refine forall₂_congr fun v hv => ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases h : (v, m v) ∈ B <;> simp [h]

theorem marks_fin {J : Set ℝ≥0} {S : Type} [MeasurableSpace S] {m : ℝ≥0 → S} {B : Set (ℝ≥0 × S)} (hB : MeasurableSet B)
    (hf : {v | v ∈ J ∧ (v, m v) ∈ B}.Finite) : Lev.markMeasure J m B < ⊤ := by
  have h1 : {v : J | ((v : ℝ≥0), m v) ∈ B}.Finite :=
    Set.Finite.of_finite_image (f := Subtype.val) (hf.subset (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩)) Subtype.val_injective.injOn
  rw [Lev.markMeasure, Measure.sum_apply _ hB, tsum_eq_sum (s := h1.toFinset) fun v hv => ?_]
  · refine ENNReal.sum_lt_top.2 fun v _ => ?_
    exact measure_lt_top _ _
  · rw [Measure.dirac_apply' _ hB]
    have h2 : ((v : ℝ≥0), m v) ∉ B := fun h => hv (h1.mem_toFinset.2 h)
    simp [h2]

/-- The number of the band of a marked jump: by time and size. -/
def band (R : RDisk γ → ℝ≥0∞) (q : ℝ≥0 × RDisk γ) : ℕ := Nat.pair ⌊q.1⌋₊ ⌊((R q.2).toReal)⁻¹⌋₊

theorem measurable_band {R : RDisk γ → ℝ≥0∞} (hR : Measurable R) : Measurable (band R) := by
  have h1 : Measurable fun q : ℝ≥0 × RDisk γ => (⌊q.1⌋₊, ⌊((R q.2).toReal)⁻¹⌋₊) :=
    (Nat.measurable_floor.comp measurable_fst).prodMk (Nat.measurable_floor.comp (hR.comp measurable_snd).ennreal_toReal.inv)
  exact (measurable_of_countable fun p : ℕ × ℕ => Nat.pair p.1 p.2).comp h1

/-- The bands of a forest are finite. -/
theorem Fit.fin {R : RDisk γ → ℝ≥0∞} (hR : Measurable R) {F : Forest γ e} (H : Fit R F) (n : ℕ) :
    Lev.markMeasure (Lev.jumps F.path) F.disk (band R ⁻¹' {n}) < ⊤ := by
  refine marks_fin (measurable_band hR (measurableSet_singleton n)) ?_
  refine (Pf.S27_F1.finite_jumps H.1 (ε := 1 / ((n.unpair.2 : ℝ) + 1)) (by positivity) (n.unpair.1 + 1)).subset ?_
  rintro v ⟨hv, hb⟩
  have h1 : n.unpair = (⌊v⌋₊, ⌊(Lev.jump F.path v)⁻¹⌋₊) := by
    rw [H.2 v hv, ← show band R (v, F.disk v) = n from hb, band, Nat.unpair_pair]
  have h0 : 0 < Lev.jump F.path v := hv
  rw [h1]
  refine ⟨(Nat.lt_floor_add_one v).le, ?_⟩
  rw [abs_of_pos h0, one_div, inv_lt_comm₀ (by positivity) h0]
  exact Nat.lt_floor_add_one _

/-- **The circle disks by disconnection**: one Borel function of the forest, right for all forests with `Fit`, and `Fit` is a Borel property. -/
theorem exists_circles {R : RDisk γ → ℝ≥0∞} (hR : Measurable R) : MeasurableSet {F : Forest γ e | Fit R F} ∧
    ∃ G : Forest γ e → Measure (ℝ≥0 × ℝ × RDisk γ), Measurable G ∧ ∀ F, Fit R F →
      G F = Measure.sum fun v : Lev.jumps F.path => Measure.dirac (Lev.circleTime F.path v 0, Lev.jump F.path v, F.disk v) := by
  obtain ⟨κ, hκ, hκM⟩ := exists_ker (measurable_marks (γ := γ) (e := e)) (measurable_band hR)
  have hc : ∀ F ∈ cad γ e, IsCadlag F.path := fun F h => h
  have m1 : Measurable fun q : Forest γ e × ℝ≥0 × RDisk γ => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
  have mR : Measurable fun q : Forest γ e × ℝ≥0 × RDisk γ => (R q.2.2).toReal := (hR.comp measurable_snd.snd).ennreal_toReal
  let J : Forest γ e × ℝ≥0 × RDisk γ → ℝ := fun q => if q.1 ∈ cad γ e then Lev.jump q.1.path q.2.1 else 0
  have mJ : Measurable J := (measurable_jump measurable_path measurableSet_cad hc).comp m1
  let T : Forest γ e × ℝ≥0 × RDisk γ → ℝ≥0 × ℝ × RDisk γ := fun q =>
    (if q.1 ∈ cad γ e then Lev.circleTime q.1.path q.2.1 0 else 0, (R q.2.2).toReal, q.2.2)
  have mT : Measurable T := ((measurable_circleTime measurable_path measurableSet_cad hc).comp m1).prodMk (mR.prodMk measurable_snd.snd)
  have hB : MeasurableSet {q | J q = (R q.2.2).toReal}ᶜ := (measurableSet_eq_fun mJ mR).compl
  let κ' : Kernel (Forest γ e) (Forest γ e × ℝ≥0 × RDisk γ) := Kernel.id ×ₖ κ
  have hκ' : ∀ F, κ' F = (κ F).map (Prod.mk F) := fun F => by
    show (Kernel.id ×ₖ κ) F = _
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  have hbad : ∀ F, (∀ n, Lev.markMeasure (Lev.jumps F.path) F.disk (band R ⁻¹' {n}) < ⊤) → F ∈ cad γ e →
      (κ' F {q | J q = (R q.2.2).toReal}ᶜ = 0 ↔ ∀ v ∈ Lev.jumps F.path, Lev.jump F.path v = (R (F.disk v)).toReal) := fun F h1 h2 => by
    rw [hκ', Measure.map_apply measurable_prodMk_left hB, hκM F h1, marks_zero (measurable_prodMk_left hB)]
    refine forall₂_congr fun v _ => ?_
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_not, J, h2, ite_true]
  refine ⟨?_, κ'.map T, Kernel.measurable _, fun F H => ?_⟩
  · have h1 : {F : Forest γ e | Fit R F} = (cad γ e ∩ ⋂ n, {F | Lev.markMeasure (Lev.jumps F.path) F.disk (band R ⁻¹' {n}) < ⊤}) ∩
        {F | κ' F {q | J q = (R q.2.2).toReal}ᶜ = 0} := by
      ext F
      constructor
      · intro H
        exact ⟨⟨H.1, mem_iInter.2 fun n => H.fin hR n⟩, (hbad F (fun n => H.fin hR n) H.1).2 H.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (hbad F (fun n => mem_iInter.1 h2 n) h1).1 h3⟩
    rw [h1]
    exact (measurableSet_cad.inter (MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe (measurable_band hR (measurableSet_singleton n))).comp measurable_marks) measurable_const)).inter
        ((Kernel.measurable_coe κ' hB) (measurableSet_singleton 0))
  · rw [Kernel.map_apply _ mT, hκ', Measure.map_map mT measurable_prodMk_left, hκM F fun n => H.fin hR n, Lev.markMeasure,
      Measure.map_sum (mT.comp measurable_prodMk_left).aemeasurable]
    congr 1
    funext v
    rw [Measure.map_dirac' (mT.comp measurable_prodMk_left)]
    simp only [Function.comp_apply, T, show F ∈ cad γ e from H.1, ite_true, H.2 v v.2]

end MoT.S33P3A
