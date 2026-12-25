import MoT.S11M2B
import MoT.Sk11Def
import MoT.S05M6
import MoT.S03A2M
import MoT.S07CN

/-!
# 11.M2, part G: the event for the data (driver read backwards, time, field) and its transfer between two samples of one law
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

/-! ## The event for the data -/

/-- Driver read backwards from the terminal time, the time, the terminal field. -/
abbrev Data : Type := ((ℝ≥0 → ℝ) × ℝ≥0) × HField

/-- The driver of the reverse flow. -/
def VV (p : Data) (s : ℝ) : ℝ := p.1.1 (p.1.2 - min s.toNNReal p.1.2) - p.1.1 p.1.2

/-- The field `F_{0,T}^* K₀`. -/
def HH (γ w : ℝ) (p : Data) : HField := chg γ hWin (revMap (VV p) p.1.2) (fieldK γ w p.2)

def Evt (γ w : ℝ) (p : Data) : Prop := ∀ t : ℚ, 0 < t → (t : ℝ) < p.1.2 → Ev (VV p) t (qLenOn γ offTwo (HH γ w p))

theorem VV_cont {p : Data} (h : Continuous p.1.1) : Continuous (VV p) :=
  (h.comp (continuous_const.sub (continuous_real_toNNReal.min continuous_const))).sub continuous_const

theorem VV_eq (p : Data) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) p.1.2) : VV p s = p.1.1 (p.1.2 - s.toNNReal) - p.1.1 p.1.2 := by
  rw [VV, min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

theorem flat_offTwo : FlatEdge hWin offTwo :=
  ⟨(Set.toFinite _).isClosed.isOpen_compl, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem meas_len (γ : ℝ) : Measurable (qLenOn γ offTwo) := by
  have h := ((S03A2M.choice_borel γ).2 hWin offTwo flat_offTwo).1
  have e : (edgeLen γ offTwo : HField → Measure ℝ) = qLenOn γ offTwo := funext fun h => edgeLen_half γ offTwo h
  rwa [e] at h

theorem meas_fieldK (γ w : ℝ) : Measurable (fieldK γ w) :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (S03F1.measurable_eval φ).add_const _

/-- Data with a continuous driver. -/
abbrev DC : Type := {p : Data // Continuous p.1.1}

section
variable {α : Type} [MeasurableSpace α]

/-- The pullback of a random field by a random chart. -/
theorem meas_pull (γ : ℝ) {F : α → ℂ → ℂ} {k : α → HField} (hc : ∀ a, Conf (F a) hWin hWin)
    (hF : ∀ z ∈ points hWin, Measurable fun a => F a z) (hk : Measurable k) : Measurable fun a => chg γ hWin (F a) (k a) := by
  have h1 := S05M6.measurable_chg_family γ hc hF
  have h2 : Measurable fun a => (k a, a) := hk.prodMk measurable_id
  have h3 := h1.comp h2
  exact h3

end

/-- The event is Borel on continuous drivers. -/
theorem meas_evt (γ w : ℝ) : ∃ A : Set Data, MeasurableSet A ∧ ∀ p : Data, Continuous p.1.1 → (p ∈ A ↔ Evt γ w p) := by
  let D : Type := DC
  have hv : Measurable (Subtype.val : D → Data) := measurable_subtype_coe
  have hd : Measurable fun q : D => q.1.1.1 := measurable_fst.comp (measurable_fst.comp hv)
  have hT : Measurable fun q : D => q.1.1.2 := measurable_snd.comp (measurable_fst.comp hv)
  have hev : Measurable (Function.uncurry fun (r : ℝ≥0) (q : D) => q.1.1.1 r) :=
    measurable_uncurry_of_continuous_of_measurable (fun q => q.2) fun r => (measurable_pi_apply r).comp hd
  have hm : ∀ s, Measurable fun q : D => VV q.1 s := fun s => by
    have h1 : Measurable fun q : D => (q.1.1.2 - min s.toNNReal q.1.1.2, q) := (hT.sub (measurable_const.min hT)).prodMk measurable_id
    exact (hev.comp h1).sub (hev.comp (hT.prodMk measurable_id))
  have hc : ∀ q : D, Continuous (VV q.1) := fun q => VV_cont q.2
  have hH : Measurable fun q : D => HH γ w q.1 := by
    have h1 : Measurable fun q : D => fieldK γ w q.1.2 := (meas_fieldK γ w).comp (measurable_snd.comp hv)
    exact meas_pull γ (F := fun q : D => revMap (VV q.1) q.1.1.2) (fun q => S07C.revMap_conf (hc q) (NNReal.coe_nonneg _))
      (fun z hz => S07C.meas_F hm hc (measurable_subtype_coe.comp hT) (fun q => NNReal.coe_nonneg _) hz) h1
  have hE : Measurable fun q : D => Evt γ w q.1 := by
    unfold Evt
    refine Measurable.forall fun t => meas_imp fun ht => ?_
    refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_subtype_coe.comp hT))).imp ?_
    have h2 : Measurable fun q : D => qLenOn γ offTwo (HH γ w q.1) := (meas_len γ).comp hH
    exact meas_Ev hm hc (by exact_mod_cast ht.le) h2
  obtain ⟨A, hA, e⟩ := measurableSet_setOfPred.2 hE
  exact ⟨A, hA, fun p hp => Set.ext_iff.1 e ⟨p, hp⟩⟩

/-- **Transfer** of the event between two samples of one law. -/
theorem transfer {γ w : ℝ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {μ : Measure Data}
    {X : Ω' → Data} {Y : Ω → Data} (hX : HasLawOn P' X μ) (hY : HasLawOn P Y μ) (cX : ∀ᵐ ω ∂P', Continuous (X ω).1.1)
    (cY : ∀ᵐ ω ∂P, Continuous (Y ω).1.1) (h : ∀ᵐ ω ∂P', Evt γ w (X ω)) : ∀ᵐ ω ∂P, Evt γ w (Y ω) := by
  obtain ⟨A, hA, e⟩ := meas_evt γ w
  have h1 : ∀ᵐ p ∂μ, p ∈ A := by
    rw [← hX.2]
    refine (ae_map_iff hX.1 hA).2 ?_
    filter_upwards [cX, h] with ω h1 h2 using (e _ h1).2 h2
  rw [← hY.2] at h1
  filter_upwards [cY, ae_of_ae_map hY.1 h1] with ω h2 h3 using (e _ h2).1 h3

end MoT.S11M2
