import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S03A2M
import MoT.S05M6
import MoT.SrfGroup

/-!
# 13.P2, part A: invariant sets of fields, and chains without a bead in such a set

* `Inv γ E`: the set `E` of fields does not depend on the chart of the bead.
* `inner_kernel`: if an invariant set `E` is universally measurable and `μ` is a law of a field, there is a Borel invariant `Z ⊆ E` which contains almost every
  field of `E`. (Average over all dilations.)
* `Free E`: the chains without a bead in `E`; a measurable set of chains if `E` is Borel and invariant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P2

variable {γ : ℝ}

/-! ## Dilations of the chart -/

/-- The dilation `z ↦ s z` as a change of chart. -/
def dl (γ s : ℝ) (h : HField) : HField := chg γ hWin (mulChart (s : ℂ)) h

theorem dl_dl {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : HField) : dl γ s (dl γ t h) = dl γ (t * s) h := by
  unfold dl
  rw [chg_comp γ (conf_mul_half ht) (conf_mul_half hs)]
  congr 1; funext z; simp [mulChart, mul_assoc]

theorem of_eq_iff (h h' : HField) : Bead.of γ h = Bead.of γ h' ↔ ∃ s : ℝ, 0 < s ∧ h' = dl γ s h :=
  (DBead.mk_eq_iff γ _ _).trans ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrArg Prod.fst e⟩,
    fun ⟨a, ha, e⟩ => ⟨a, ha, Prod.ext e (funext fun i => i.elim0)⟩⟩

/-- Field and dilation together; the dilation is written `e^t`. -/
theorem measurable_exp_dl (γ : ℝ) : Measurable fun q : HField × ℝ => dl γ (Real.exp q.2) q.1 :=
  S05M6.measurable_chg_family γ (F := fun t : ℝ => mulChart ((Real.exp t : ℝ) : ℂ)) (fun t => conf_mul_half (Real.exp_pos t))
    fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z

theorem measurable_area (γ : ℝ) : Measurable (qArea γ : HField → Measure ℂ) := ((S03A2M.choice_borel γ).1 hWin).1

/-! ## Invariant sets -/

/-- A set of fields which does not depend on the chart. -/
def Inv (γ : ℝ) (E : Set HField) : Prop := ∀ a : ℝ, 0 < a → ∀ h, dl γ a h ∈ E ↔ h ∈ E

theorem Inv.of_eq {E : Set HField} (hE : Inv γ E) {g g' : HField} (h : Bead.of γ g = Bead.of γ g') : g ∈ E ↔ g' ∈ E := by
  obtain ⟨a, ha, rfl⟩ := (of_eq_iff g g').1 h
  exact (hE a ha g).symm

/-- **A Borel invariant kernel.** -/
theorem inner_kernel {E : Set HField} (hE : Inv γ E) (hu : LQGMetric.UMeasurableSet E) (μ : Measure HField) [SFinite μ] :
    ∃ Z ⊆ E, MeasurableSet Z ∧ Inv γ Z ∧ ∀ᵐ h ∂μ, h ∈ E → h ∈ Z := by
  have hm := measurable_exp_dl γ
  obtain ⟨A, hAE, hA, hAe⟩ := (hu.nullMeasurableSet ((μ.prod volume).map fun q : HField × ℝ => dl γ (Real.exp q.2) q.1)).exists_measurable_subset_ae_eq
  refine ⟨{h | ∀ᵐ t : ℝ, dl γ (Real.exp t) h ∈ A}, fun h hh => ?_, ?_, fun a ha h => ?_, ?_⟩
  · have hh' : ∀ᵐ t : ℝ, dl γ (Real.exp t) h ∈ A := hh
    obtain ⟨t, ht⟩ := hh'.exists
    exact (hE _ (Real.exp_pos t) h).1 (hAE ht)
  · have h1 : MeasurableSet {q : HField × ℝ | dl γ (Real.exp q.2) q.1 ∉ A} := hm hA.compl
    have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h1
    exact h2 (measurableSet_singleton 0)
  · have h1 : ∀ t : ℝ, dl γ (Real.exp t) (dl γ a h) = dl γ (Real.exp (Real.log a + t)) h := fun t => by
      rw [dl_dl (Real.exp_pos t) ha, Real.exp_add, Real.exp_log ha]
    show (∀ᵐ t : ℝ, dl γ (Real.exp t) (dl γ a h) ∈ A) ↔ _
    simp only [h1]
    have h2 := (measurePreserving_add_left (volume : Measure ℝ) (Real.log a))
    have h3 := (MeasurableEquiv.addLeft (Real.log a)).measurableEmbedding.ae_map_iff (p := fun t : ℝ => dl γ (Real.exp t) h ∈ A)
      (μ := (volume : Measure ℝ))
    have h4 : (volume : Measure ℝ).map (MeasurableEquiv.addLeft (Real.log a)) = volume := h2.map_eq
    rw [h4] at h3
    exact h3.symm
  · have h1 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable hAe)
    filter_upwards [h1] with h hh hE'
    filter_upwards [hh] with t ht
    exact (iff_of_eq ht).2 ((hE _ (Real.exp_pos t) h).2 hE')

/-! ## Chains without a bead in a set -/

/-- No entry has its bead in `B`. -/
def RawFree {X : Type} (B : Set X) (r : RawChain X) : Prop := ∀ i l b, r i = some (l, b) → b ∉ B

theorem rawFree_same {X : Type} {B : Set X} {r s : RawChain X} (h : SameChain r s) (hr : RawFree B r) : RawFree B s := by
  obtain ⟨e, h1, -⟩ := h
  intro i l b hb
  have hi : (s i).isSome := by rw [hb]; rfl
  obtain ⟨n, hn⟩ := e.surjective ⟨i, hi⟩
  have h2 := h1 n
  obtain ⟨⟨l', b'⟩, hb'⟩ := Option.isSome_iff_exists.1 n.2
  have h4 : s (e n).1 = some (l, b) := by rw [hn]; exact hb
  have h3 : b' = b := by simpa [h4, hb'] using h2
  exact h3 ▸ hr _ _ _ hb'

theorem measurableSet_rawFree {X : Type} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet {r : RawChain X | RawFree B r} := by
  have h1 : {r : RawChain X | RawFree B r} = ⋂ i, (fun r : RawChain X => r i) ⁻¹' (some '' {q : ℝ × X | q.2 ∈ B})ᶜ := by
    ext r
    simp only [RawFree, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, Prod.exists, not_exists, not_and]
    exact ⟨fun h i l b hb e => h i l b e.symm hb, fun h i l b e hb => h i l b hb e.symm⟩
  rw [h1]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i)
    (MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hB, rfl⟩)))

/-- The beads of a set of fields. -/
def beadSet (γ : ℝ) (E : Set HField) : Set (Bead γ) := {b | ∃ h ∈ E, Bead.of γ h = b}

theorem Inv.mem_beadSet {E : Set HField} (hE : Inv γ E) (h : HField) : Bead.of γ h ∈ beadSet γ E ↔ h ∈ E :=
  ⟨fun ⟨_, hg, e⟩ => (hE.of_eq e).1 hg, fun hh => ⟨h, hh, rfl⟩⟩

theorem measurableSet_beadSet {E : Set HField} (hE : Inv γ E) (hm : MeasurableSet E) : MeasurableSet (beadSet γ E) := by
  show MeasurableSet (DBead.mk γ ⁻¹' beadSet γ E)
  have h1 : (DBead.mk γ ⁻¹' beadSet γ E : Set (Dec hWin 0)) = Prod.fst ⁻¹' E := by
    ext ⟨h, c⟩
    rw [Subsingleton.elim c Fin.elim0]
    exact hE.mem_beadSet h
  rw [h1]; exact measurable_fst hm

/-- **The chains of surfaces without a bead in `E`.** -/
def Free (γ : ℝ) (E : Set HField) : Set (Chain (Bead γ)) :=
  {x | Quotient.liftOn x (RawFree (beadSet γ E)) fun _ _ h => propext ⟨rawFree_same h, rawFree_same h.symm⟩}

theorem measurableSet_free {E : Set HField} (hE : Inv γ E) (hm : MeasurableSet E) : MeasurableSet (Free γ E) :=
  measurableSet_quotient.2 (measurableSet_rawFree (measurableSet_beadSet hE hm))

theorem mem_free {E : Set HField} (hE : Inv γ E) (r : RawChain HField) : plainBeads γ r ∈ Free γ E ↔ RawFree E r := by
  show RawFree (beadSet γ E) (r.map (Bead.of γ)) ↔ _
  constructor
  · intro h i l g hg hgE
    exact h i l (Bead.of γ g) (by simp [RawChain.map, hg]) ((hE.mem_beadSet g).2 hgE)
  · intro h i l b hb hbE
    simp only [RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hb
    obtain ⟨l', g, hg, -, rfl⟩ := hb
    exact h i l' g hg ((hE.mem_beadSet g).1 hbE)

end MoT.S13P2
