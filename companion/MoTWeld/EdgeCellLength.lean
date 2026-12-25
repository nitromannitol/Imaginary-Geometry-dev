import MoTWeld.EdgeCell

/-!
# One half-disk at the edge of the strip: the lengths converge

* `cell_apx`: the densities with the inward averages converge on the smaller interval.
* `cell_lim`: the limit is the length `edgeLen` of the strip field.
* `cell_len`: both together, for `stripLengthApprox`.
-/

set_option autoImplicit false
noncomputable section

/-- The inward average is measurable in the center. (Stated before the wide `open`s, with which the elaboration does not end.) -/
theorem MoT.Weld.Edge.measurable_inw (g : IGBlueprint.Fld IGBlueprint.quantumStrip) (ε : ℝ) :
    Measurable fun y : ℝ => IGBlueprint.inwardAverage g y ε :=
  IGBlueprint.Lib.N76_1Readings.measurable_inwardAverage.comp
    (f := fun y : ℝ => (g, y, ε)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.Anc MoT.S03A2 MoT.S03A1B
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Edge

variable {γ x r : ℝ} {E : Fld (ballW x r)} {u : ℂ → ℝ} {g : Fld quantumStrip}

/-- The approximants with the inward averages of `g`. -/
def inw (γ : ℝ) (g : Fld quantumStrip) (A : ℝ → Set ℝ) : ℝ → Measure ℝ :=
  AllRadii.apx volume A (γ / 2) (γ ^ 2 / 4) fun ε y => inwardAverage g y ε

theorem inw_restrict {A : ℝ → Set ℝ} {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hA : K ⊆ A ε) :
    (inw γ g A ε).restrict K = (stripLengthApprox γ g ε).restrict K := by
  unfold inw
  rw [AllRadii.apx_restrict hK hA]
  unfold stripLengthApprox weight
  rw [ite_eq_left hε, restrict_withDensity hK.measurableSet]
  simp only [show ∀ t : ℝ, γ * t / 2 = γ / 2 * t from fun t => by ring]

/-- The centers with room for the circle in the disk. -/
def room (x r ε : ℝ) : Set ℝ := {y ∈ iv x r | Metric.closedBall (y : ℂ) ε ⊆ points (ballW x r)}

theorem iv_sub (hr : 0 < r) : iv x (r / 2) ⊆ iv x r := Ioo_subset_Ioo (by linarith) (by linarith)

theorem cell_room {h : Fld (halfBallW x r)} (hr : 0 < r) (H : IsCell γ x r h E u) {K : Set ℝ} (hK : K ⊆ iv x (r / 2)) (hKc : IsCompact K) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ room x r ε) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun y : ℝ => quantumCircle E (y : ℂ) ε) K := by
  have h := AllRadii.patch_ev H.patch (image_mono (hK.trans (iv_sub hr))) (hKc.image Complex.continuous_ofReal)
  constructor
  · filter_upwards [h.2] with ε hε y hy using ⟨iv_sub hr (hK hy), hε _ (mem_image_of_mem _ hy)⟩
  · filter_upwards [h.1] with ε hε
    exact hε.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _)

theorem cell_near (hr : 0 < r) (hr1 : r ≤ 1) (H : IsCell γ x r (restrictField (halfBallW x r) g) E u) {v : ℂ → ℝ} (hv : Continuous v)
    (hvu : ∀ z ∈ halfA x (r / 2), v z = u z) {K : Set ℝ} (hK : K ⊆ iv x (r / 2)) (hKc : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ K, |inwardAverage g y ε - quantumCircle E (y : ℂ) ε - v y| ≤ η := by
  have hvc : ContinuousOn v {z : ℂ | 0 ≤ z.im ∧ z.im < π} := hv.continuousOn
  obtain ⟨δ, hδ, -, k1⟩ := cell_avg hr hr1 H hv hvu hKc hK
  filter_upwards [Ioo_mem_nhdsGT hδ.1, eventually_small (StripSum.sc_small hvc hKc hη)] with ε a b y hy
  rw [(k1 y hy ε a).2, add_sub_cancel_left]
  exact b y hy

/-- The circles of `E`. -/
def qc (E : Fld (ballW x r)) (ε y : ℝ) : ℝ := quantumCircle E (y : ℂ) ε

theorem measurable_qc (E : Fld (ballW x r)) (ε : ℝ) : Measurable (qc E ε) :=
  (measurable_circle E ε).comp Complex.measurable_ofReal

theorem length_qc (E : Fld (ballW x r)) : localLength γ (iv x r) E = AllRadii.apx volume (room x r) (γ / 2) (γ ^ 2 / 4) (qc E) :=
  AllRadii.localLength_eq γ (iv x r) E

theorem cell_apx (hr : 0 < r) (hr1 : r ≤ 1) (H : IsCell γ x r (restrictField (halfBallW x r) g) E u) {v : ℂ → ℝ} (hv : Continuous v)
    (hvu : ∀ z ∈ halfA x (r / 2), v z = u z) {ν : Measure ℝ}
    (h0 : vagueLocal (iv x r) (AllRadii.apx volume (room x r) (γ / 2) (γ ^ 2 / 4) (qc E)) ν) :
    vagueLocal (iv x (r / 2)) (inw γ g (room x r)) (weight (ν.restrict (iv x (r / 2))) fun y => Real.exp (γ / 2 * v y)) := by
  have hI : IsOpen (iv x (r / 2)) := isOpen_Ioo
  have h1 : vagueLocal (iv x (r / 2)) (AllRadii.apx volume (room x r) (γ / 2) (γ ^ 2 / 4) (qc E)) (ν.restrict (iv x (r / 2))) :=
    AllRadii.vagueLocal_iff.2 fun e he => (AllRadii.vagueLocal_iff.1 h0 e he).restrict hI (iv_sub hr)
  exact AllRadii.vague_add (R := qc E) (R' := fun ε y => inwardAverage g y ε) (v := fun y : ℝ => v y) hI
    (fun K hK hKc => (cell_room hr H hK hKc).1) (measurable_qc E) (measurable_inw g)
    (fun K hK hKc => (cell_room hr H hK hKc).2) (hv.comp Complex.continuous_ofReal).continuousOn
    (fun K hK hKc η hη => cell_near hr hr1 H hv hvu hK hKc hη) h1

theorem cell_lim (hr : 0 < r) (hr1 : r ≤ 1) (H : IsCell γ x r (restrictField (halfBallW x r) g) E u) {v : ℂ → ℝ}
    (hvu : ∀ z ∈ halfA x (r / 2), v z = u z) (hg : EdgeEvent γ univ g) : (edgeLen γ univ g).restrict (iv x (r / 2)) =
      weight ((edgeLen γ (iv x r) (restrictField (halfBallW x r) E)).restrict (iv x (r / 2))) fun y => Real.exp (γ / 2 * v y) := by
  have hI : MeasurableSet (iv x (r / 2)) := measurableSet_Ioo
  have e1 : edgeLen γ (iv x r) (restrictField (halfBallW x r) g) = (edgeLen γ univ g).restrict (iv x r) :=
    (edge_loc (EvenField.half_strip hr1) (flat_half x r) (subset_univ _) hg).2
  have e2 : edgeLen γ (iv x r) (restrictField (halfBallW x r) E + regular (halfBallW x r) u) = _ :=
    (edge_weyl (flat_half x r) H.event (H.cont.mono (edge_sub x r))).2
  rw [← H.eq, e1] at e2
  have e3 := congrArg (fun m : Measure ℝ => m.restrict (iv x (r / 2))) e2
  simp only [Measure.restrict_restrict hI, inter_eq_left.2 (iv_sub hr)] at e3
  rw [e3]
  unfold weight
  rw [restrict_withDensity hI]
  refine withDensity_congr_ae ((ae_restrict_iff' hI).2 (ae_of_all _ fun y hy => ?_))
  have : v y = u y := hvu y ⟨mem_iv.1 hy, by simp⟩
  simp only [this]

/-- **The strip lengths converge near `x`**, and the limit is the length of the strip field. -/
theorem cell_len (hr : 0 < r) (hr1 : r ≤ 1) (H : IsCell γ x r (restrictField (halfBallW x r) g) E u) {v : ℂ → ℝ} (hv : Continuous v)
    (hvu : ∀ z ∈ halfA x (r / 2), v z = u z) (hg : EdgeEvent γ univ g) :
    vagueLocal (iv x (r / 2)) (stripLengthApprox γ g) ((edgeLen γ univ g).restrict (iv x (r / 2))) := by
  rw [cell_lim hr hr1 H hvu hg]
  have h0 := H.len
  unfold LengthLimit at h0
  rw [length_qc] at h0
  have h2 := cell_apx hr hr1 H hv hvu h0
  refine AllRadii.vagueLocal_iff.2 fun e he => (AllRadii.vagueLocal_iff.1 h2 e he).congr fun K hKc hK => ?_
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (inw γ g (room x r) ε).restrict K = (stripLengthApprox γ g ε).restrict K := by
    filter_upwards [(cell_room hr H hK hKc).1, Ioo_mem_nhdsGT one_pos] with ε a b using inw_restrict hKc b a
  exact he.eventually h3

end MoT.Weld.Edge
