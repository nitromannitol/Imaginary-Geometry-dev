import IGBlueprint.S76WeldingData
import IGBlueprint.Lib.N76_5Premise

/-! The bead configuration of a wedge, on a set of finite intensity, is a Poisson configuration;
with uniqueness and the Mecke formula as named premises. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.N765

/-- `L₀` is the only probability law whose counts on disjoint sets of finite intensity are
independent Poisson. For a finite `M` this is proved in `N76_5Library`. -/
def PoissonUnique {X : Type*} [MeasurableSpace X] (M : Measure X) (L₀ : Measure (Measure X)) :
    Prop :=
  ∀ L : Measure (Measure X), IsProbabilityMeasure L →
    (∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → (∀ i, M (A i) ≠ ⊤) →
      L.map (fun (N : Measure X) (i : Fin n) => N (A i)) =
        (Measure.pi fun i => poissonMeasure (M (A i)).toNNReal).map
          fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞)) → L = L₀

/-- The point of the bead `n`: its time and field. -/
def beadPoint (D : BeadSequence) (n : ℕ) : ℝ × Fld quantumStrip := ((D n).1, (D n).2.field)

/-- The beads with point in `S`, as a counting measure. -/
def beadConfig (S : Set (ℝ × Fld quantumStrip)) (D : BeadSequence) :
    Measure (ℝ × Fld quantumStrip) :=
  (Measure.sum fun n => Measure.dirac (beadPoint D n)).restrict S

theorem measurable_beadPoint (n : ℕ) : Measurable fun D : BeadSequence => beadPoint D n := by
  have hf : Measurable fun B : QuantumBead => B.field :=
    (measurable_fst.comp measurable_snd).comp
      (comap_measurable fun b : QuantumBead => (b.strip, b.field, b.bank))
  exact (measurable_fst.comp (measurable_pi_apply n)).prodMk
    (hf.comp (measurable_snd.comp (measurable_pi_apply n)))

theorem beadConfig_apply {S B : Set (ℝ × Fld quantumStrip)} (hS : MeasurableSet S)
    (hB : MeasurableSet B) (D : BeadSequence) :
    beadConfig S D B = ({n | beadPoint D n ∈ B ∩ S}.encard : ℝ≥0∞) := by
  rw [beadConfig, Measure.restrict_apply hB, Measure.sum_apply _ (hB.inter hS),
    ← ENNReal.tsum_set_one, tsum_subtype {n | beadPoint D n ∈ B ∩ S} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun n => ?_
  rw [Measure.dirac_apply' _ (hB.inter hS)]
  rfl

theorem measurable_beadConfig {S : Set (ℝ × Fld quantumStrip)} (hS : MeasurableSet S) :
    Measurable (beadConfig S) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : (fun D => beadConfig S D B) =
      fun D => ∑' n, (B ∩ S).indicator (fun _ => (1 : ℝ≥0∞)) (beadPoint D n) := by
    funext D
    rw [beadConfig, Measure.restrict_apply hB, Measure.sum_apply _ (hB.inter hS)]
    exact tsum_congr fun n => by rw [Measure.dirac_apply' _ (hB.inter hS)]; rfl
  rw [h]
  exact Measurable.ennreal_tsum fun n =>
    (measurable_const.indicator (hB.inter hS)).comp (measurable_beadPoint n)

/-- The counts of beads in a set of finite intensity are finite and Poisson. -/
def BeadCounts (P : Measure BeadSequence) (N : Measure (Fld quantumStrip)) : Prop :=
  ∀ A : Set (ℝ × Fld quantumStrip), MeasurableSet A → (volume.restrict (Ioi 0)).prod N A < ⊤ →
    (∀ᵐ D ∂P, {n | beadPoint D n ∈ A}.Finite) ∧
    HasLawOn P (fun D => {n | beadPoint D n ∈ A}.encard.toNat)
      (poissonMeasure ((volume.restrict (Ioi 0)).prod N A).toNNReal)

/-- **The bead configuration on a set of finite intensity has the Poisson law.** -/
theorem beadConfig_law {γ W : ℝ} {P : Measure BeadSequence} (h : quantumWedge γ W P) :
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧ BeadCounts P N ∧
      ∀ S : Set (ℝ × Fld quantumStrip), MeasurableSet S → (volume.restrict (Ioi 0)).prod N S < ⊤ →
        (∀ᵐ D ∂P, beadConfig S D univ < ⊤) ∧
        ∀ L₀, PoissonUnique (((volume.restrict (Ioi 0)).prod N).restrict S) L₀ →
          P.map (beadConfig S) = L₀ := by
  obtain ⟨hP, N, hN, -, hc⟩ := h
  refine ⟨N, hN, fun A hA hfin => ?_, fun S hS hfin => ⟨?_, fun L₀ hU => ?_⟩⟩
  · have h1 := hc 1 (fun _ => A) (fun _ => hA) (fun i k hik => (hik (Subsingleton.elim i k)).elim)
      (fun _ => hfin)
    exact ⟨h1.1.mono fun D hD => hD 0, h1.2.2 0⟩
  · have h1 := (hc 1 (fun _ => S) (fun _ => hS) (fun i k hik => (hik (Subsingleton.elim i k)).elim)
      (fun _ => hfin)).1
    filter_upwards [h1] with D hD
    have hDf : {n | beadPoint D n ∈ S}.Finite := hD 0
    rw [beadConfig_apply hS .univ, univ_inter]
    exact_mod_cast hDf.encard_lt_top
  refine hU _ ((Measure.isProbabilityMeasure_map_iff (measurable_beadConfig hS).aemeasurable).2 hP)
    fun j A hA hd _ => ?_
  have hA' : ∀ i, MeasurableSet (A i ∩ S) := fun i => (hA i).inter hS
  have hd' : Pairwise fun i k => Disjoint (A i ∩ S) (A k ∩ S) := fun i k hik =>
    (hd hik).mono inter_subset_left inter_subset_left
  have hlt : ∀ i, (volume.restrict (Ioi 0)).prod N (A i ∩ S) < ⊤ := fun i =>
    lt_of_le_of_lt (measure_mono inter_subset_right) hfin
  obtain ⟨hfinite, hind, hlaw⟩ := hc j (fun i => A i ∩ S) hA' hd' hlt
  have hC : ∀ i, AEMeasurable (fun D => {n | beadPoint D n ∈ A i ∩ S}.encard.toNat) P := fun i =>
    (hlaw i).1
  have hcounts : Measurable fun (M : Measure (ℝ × Fld quantumStrip)) (i : Fin j) => M (A i) :=
    measurable_pi_iff.2 fun i => Measure.measurable_coe (hA i)
  have hcast : Measurable fun (k : Fin j → ℕ) (i : Fin j) => (k i : ℝ≥0∞) := measurable_of_countable _
  have hmass : ∀ i, (((volume.restrict (Ioi 0)).prod N).restrict S) (A i) =
      (volume.restrict (Ioi 0)).prod N (A i ∩ S) := fun i => Measure.restrict_apply (hA i)
  have hjoint := (iIndepFun_iff_map_fun_eq_pi_map hC).1 hind
  have hae : (fun D (i : Fin j) => beadConfig S D (A i)) =ᵐ[P]
      (fun (k : Fin j → ℕ) (i : Fin j) => (k i : ℝ≥0∞)) ∘
        fun D i => {n | beadPoint D n ∈ A i ∩ S}.encard.toNat := by
    filter_upwards [hfinite] with D hD
    funext i
    have hDi : {n | beadPoint D n ∈ A i ∩ S}.Finite := hD i
    rw [beadConfig_apply hS (hA i), Function.comp_apply]
    conv_lhs => rw [← ENat.coe_toNat hDi.encard_lt_top.ne]
    exact ENat.toENNReal_coe _
  rw [Measure.map_map hcounts (measurable_beadConfig hS)]
  change P.map (fun D (i : Fin j) => beadConfig S D (A i)) = _
  rw [Measure.map_congr hae,
    ← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable (aemeasurable_pi_iff.2 hC), hjoint]
  congr 2
  funext i
  rw [hmass i]
  exact (hlaw i).2

end IGBlueprint.N765
