import MoT.S13GF
import MoT.S13GG
import MoT.S12E1C

/-!
# 13.G, part H: the lengths on the two sides of the chord agree; measures on curves

`seam_agree`: from `Matched` (equal positions at the common times) and `Thin` on ONE side, the two measures on the times of the chord are equal.
`seamM μ W`, `rayM μ ν`: a measure on the times of the chord as a measure on the plane, measures on the times of the two rays as a measure on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open S05M5

variable {γ : ℝ} {h : HField} {W : Curve} {s : Side} {d e : CutData} {p : Piece}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- Every interval of times of the chord has a time off the ray `s`. -/
def Dense1 (W : Curve) (s : Side) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, W.run t ∉ shore s

theorem Side1.dense (H : Side1 γ h W s d) (hd : Dense1 W s) (τ : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (Ioo a b ∩ Tm d τ).Nonempty := by
  have hI : ∀ {t}, t ∈ Ioo a b → t ∈ Icc (0 : ℝ) 1 := fun h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
  rcases side_cases s τ with rfl | rfl
  · obtain ⟨t, ht, h1⟩ := dense_ray H.good hd ha hab hb
    exact ⟨t, ht, (H.times_ray (hI ht)).2 h1⟩
  · obtain ⟨t, ht, h1⟩ := hd a b ha hab hb
    exact ⟨t, ht, (H.times_chord (hI ht)).2 h1⟩

theorem Side1.fin (H : Side1 γ h W s d) (hd : Dense1 W s) (τ : Side) {t : ℝ} (ht : t < 1) : M γ d τ (Iio t) < ⊤ := by
  obtain ⟨t', h1, h2⟩ := H.dense hd τ (le_max_right t 0) (max_lt ht one_pos) le_rfl
  obtain ⟨i, x, hx, rfl⟩ := H.mem_times τ h2
  exact (measure_mono (Iio_subset_Iio ((le_max_left _ _).trans h1.1.le))).trans_lt (H.pos_fin i τ hx)

/-- **The two lengths on the chord are equal.** -/
theorem seam_agree (A : Side1 γ h W s d) (B : Side1 γ h W s.opp e) (hM : Matched γ d s.opp e s) (hd : Dense1 W s) :
    M γ d s.opp = M γ e s := by
  refine agree (O := Tm d s.opp) (P := Tm e s) Banks.isOpen_times Banks.isOpen_times (A.banks s.opp).times_sub (B.banks s).times_sub
    (fun a b ha hab hb => A.dense hd s.opp ha hab hb) (A.banks s.opp).supp (B.banks s).supp (A.banks s.opp).atom (B.banks s).atom
    (fun t ht ht' => ?_) (fun t ht => ?_) (B.M_total s)
  · obtain ⟨i, x, hx, rfl⟩ := A.mem_times s.opp ht
    obtain ⟨j, y, hy, e1⟩ := B.mem_times s ht'
    have h1 := (hM.2.2 i j x y i.2 j.2 hx hy).1 ⟨(A.info i).1.trans (B.info j).1.symm, e1.symm⟩
    rw [A.pos_eq i _ hx, B.pos_eq j _ hy, e1] at h1
    exact h1
  · obtain ⟨i, x, hx, rfl⟩ := A.mem_times s.opp ht
    exact A.pos_fin i _ hx

/-- So the times off the other ray are dense, too. -/
theorem dense_opp (A : Side1 γ h W s d) (B : Side1 γ h W s.opp e) (hM : M γ d s.opp = M γ e s) (hd : Dense1 W s) : Dense1 W s.opp := by
  intro a b ha hab hb
  by_contra hcon
  push Not at hcon
  have h1 := (A.banks s.opp).pos (A.dense hd s.opp ha hab hb)
  have h2 : M γ e s (Ioo a b) = 0 := by
    refine measure_mono_null (t := (Tm e s)ᶜ) (fun t ht => show t ∉ Tm e s from fun ht' => ?_) (B.banks s).supp
    have h3 := B.times_chord (t := t) ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    rw [opp_opp] at h3
    exact h3.1 ht' (hcon t ht)
  have h3 : 0 < M γ d s.opp (Ioo a b) := h1
  rw [hM, h2] at h3; exact lt_irrefl _ h3

/-! ## Measures on curves -/

theorem embed_pt : MeasurableEmbedding pt := OnePoint.isOpenEmbedding_coe.measurableEmbedding
theorem embed_real : MeasurableEmbedding realPt := embed_pt.comp Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding

/-- A measure on the times of the chord, on the plane. -/
def seamM (μ : Measure ℝ) (W : Curve) : Measure ℂ := (μ.map W.run).comap pt

/-- Measures on the times of the two rays, on the line. -/
def rayM (ρ : Side → Measure ℝ) : Measure ℝ := ((ρ .left).map (rayCurve .left).run + (ρ .right).map (rayCurve .right).run).comap realPt

theorem map_eq {C : Curve} {μ : Measure ℝ} {O : Set ℝ} (h0 : μ Oᶜ = 0) {A : Set Sph} (hA : MeasurableSet A) {E : Set ℝ}
    (hi : ∀ t ∈ O, (C.run t ∈ A ↔ t ∈ E)) : μ.map C.run A = μ E := by
  rw [Measure.map_apply (N17_2Window.continuous_run C).measurable hA]
  refine measure_congr ?_
  have h1 : ∀ᵐ t ∂μ, t ∈ O := h0
  filter_upwards [h1] with t ht
  exact propext (hi t ht)

theorem seamM_eq {μ : Measure ℝ} {O : Set ℝ} (h0 : μ Oᶜ = 0) {A : Set ℂ} (hA : MeasurableSet A) {E : Set ℝ}
    (hi : ∀ t ∈ O, (W.run t ∈ pt '' A ↔ t ∈ E)) : seamM μ W A = μ E := by
  rw [seamM, embed_pt.comap_apply]; exact map_eq h0 (embed_pt.measurableSet_image.2 hA) hi

theorem rayM_eq {ρ : Side → Measure ℝ} {O : Side → Set ℝ} (h0 : ∀ σ, ρ σ (O σ)ᶜ = 0) {A : Set ℝ} (hA : MeasurableSet A) (σ : Side) {E : Set ℝ}
    (hi : ∀ t ∈ O σ, ((rayCurve σ).run t ∈ realPt '' A ↔ t ∈ E)) (hn : ∀ t ∈ O σ.opp, (rayCurve σ.opp).run t ∉ realPt '' A) : rayM ρ A = ρ σ E := by
  have hA' := embed_real.measurableSet_image.2 hA
  have h1 := map_eq (h0 σ) hA' hi
  have h2 : (ρ σ.opp).map (rayCurve σ.opp).run (realPt '' A) = 0 :=
    (map_eq (E := ∅) (h0 σ.opp) hA' fun t ht => iff_of_false (hn t ht) (notMem_empty t)).trans measure_empty
  rw [rayM, embed_real.comap_apply, Measure.add_apply]
  cases σ
  · rw [h1]; exact (congrArg _ h2).trans (add_zero _)
  · rw [h1]; exact (congrArg (· + _) h2).trans (zero_add _)

/-- The points under a bank are the points of the wall. -/
theorem bank_set {C : Curve} {F : SphereMap} {τ : Side} {a b : ℝ} {u : ℝ → ℝ} (hr : RunsAlong F τ C a b u) {B : Set ℝ} (hB : B ⊆ Ioi 0) :
    F '' (realPt '' raySet τ B) = C.run '' (u '' B) := by
  rw [raySet, image_image, image_image, image_image]
  exact image_congr fun x hx => hr.2.2.2.2.2.2 x (hB hx)

theorem meas_run {C : Curve} (hC : C.Simple) {E : Set ℝ} (hE : E ⊆ Icc 0 1) (hm : MeasurableSet E) : MeasurableSet (C.run '' E) :=
  hm.image_of_continuousOn_injOn (N17_2Window.continuous_run C).continuousOn (hC.mono hE)

/-- The points of a ray at the times inside. -/
theorem ray_pt (σ : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ a ∈ σ.ray, (rayCurve σ).run t = realPt a := by
  obtain ⟨a, ha, e⟩ : (rayCurve σ).run t ∈ σ.physicalRay := ray_open σ ▸ mem_image_of_mem _ ht
  exact ⟨a, ha, e.symm⟩

theorem ray_disj {σ : Side} {a : ℝ} (h : a ∈ σ.ray) : a ∉ σ.opp.ray := by
  have h1 : 0 < σ.sign * a := h
  intro h2
  have h2 : 0 < σ.opp.sign * a := h2
  cases σ <;> simp only [Side.sign, Side.opp] at h1 h2 <;> linarith

end MoT.S13G
