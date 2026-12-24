import IGBlueprint.Lib.N79_1FedRwfDor
import IGBlueprint.Lib.N79_1FedConWrd
import IGBlueprint.Lib.N79_1FedConCht
import IGBlueprint.Lib.N62_7FinFac

/-!
# `RawFlat` of node 79.1: the root is moved to 0

`base d x`: the door seen from the root `x`. Being a door (`on_base`), the contacts (`at_base`), the field (`read_base`) and the good contacts (`fit_move`) go over.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedCon (mem_disc)

attribute [-instance] curveTopology

/-- The door seen from the root `x`. -/
def base (d : Door) (x : ℝ) : Door := { d with Θ := fun ζ => d.Θ ζ - x }

theorem tr_cont (x : ℝ) : Continuous (translate (x : ℂ)) := N30_2Trace.continuous_translate _
theorem tr_inj (x : ℝ) : Function.Injective (translate (x : ℂ)) := N5_2L.translate_injective _
theorem tr_pt (x : ℝ) (z : ℂ) : translate (x : ℂ) (pt z) = pt (z + x) := rfl

theorem mem_wall {c : Curve} {x o ρ : ℝ} {z : ℂ} : z ∈ wallOf (c.map (translate (x : ℂ))) o ρ ↔ z - x ∈ wallOf c (o - x) ρ := by
  have e : pt z = translate (x : ℂ) (pt (z - x)) := by rw [tr_pt, sub_add_cancel]
  unfold wallOf
  rw [mem_ofPred_eq, mem_ofPred_eq, N6_3Fin.map_trace_of (tr_cont x), e, (tr_inj x).mem_set_image, mem_closedBall_iff_norm, mem_closedBall_iff_norm]
  rw [show z - (x : ℂ) - ((o - x : ℝ) : ℂ) = z - o by push_cast; ring]

theorem on_base {d : Door} {c : Curve} {x o ρ : ℝ} (h : d.On (wallOf (c.map (translate (x : ℂ))) o ρ) o ρ) :
    (base d x).On (wallOf c (o - x) ρ) (o - x) ρ where
  pos := h.pos
  cont := h.cont.sub continuousOn_const
  inj := fun u hu v hv e => h.inj hu hv (sub_left_injective e)
  diff := h.diff.sub_const _
  lift := by
    refine ⟨h.lift.1, fun z hz => ?_⟩
    have : deriv (base d x).Θ z = deriv d.Θ z := deriv_sub_const _
    rw [this]; exact h.lift.2 z hz
  wall := fun t ht => mem_wall.1 (h.wall t ht)
  room := fun ζ hζ h0 => by
    obtain ⟨h1, h2, h3⟩ := h.room ζ hζ h0
    refine ⟨fun h4 => h1 (mem_wall.2 h4), ?_, ?_⟩
    · show 0 < (d.Θ ζ - x).im
      simpa using h2
    · show ‖d.Θ ζ - x - ((o - x : ℝ) : ℂ)‖ < ρ
      rwa [show d.Θ ζ - x - ((o - x : ℝ) : ℂ) = d.Θ ζ - o by push_cast; ring]

/-- A contact of the moved curve is one of the curve. -/
theorem at_base {d : Door} {L : Curve} (hL : L.Simple) {x τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : d.At id (L.map (translate (x : ℂ))) τ) :
    ∃ σ ∈ Ioo (0:ℝ) 1, (base d x).At id L σ ∧ (L.map (translate (x : ℂ))).run τ = translate (x : ℂ) (L.run σ) := by
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hL (tr_cont x).continuousOn
  obtain ⟨σ, hσ, rfl⟩ := hφ.surj (Ioo_subset_Icc_self hτ)
  have h0 : σ ≠ 0 := fun e => by rw [e, hφ.zero] at hτ; exact lt_irrefl _ hτ.1
  have h1 : σ ≠ 1 := fun e => by rw [e, hφ.one] at hτ; exact lt_irrefl _ hτ.2
  have hσ' : σ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hσ.1 h0.symm, lt_of_le_of_ne hσ.2 h1⟩
  have hI : Icc (0:ℝ) 1 ∈ 𝓝 σ := Icc_mem_nhds hσ'.1 hσ'.2
  have hb : ∀ {ζ : ℂ} {s : Sph}, translate (x : ℂ) s = pt (d.Θ ζ) → s = pt ((base d x).Θ ζ) := fun {ζ s} e => by
    refine tr_inj x (e.trans ?_)
    rw [tr_pt]; show _ = pt (d.Θ ζ - x + x); rw [sub_add_cancel]
  obtain ⟨⟨x₁, k1, k2⟩, k3⟩ := h
  refine ⟨σ, hσ', ⟨⟨x₁, k1, hb ((hr σ hσ).symm.trans k2)⟩, ?_⟩, hr σ hσ⟩
  filter_upwards [(hφ.cont.continuousAt hI).eventually k3, hI] with u ⟨ζ, k4, k5⟩ k6
  exact ⟨ζ, k4, (hb ((hr u k6).symm.trans k5.symm)).symm⟩

/-- The field in the door. -/
theorem read_base {d : Door} {K : Set ℂ} {o ρ : ℝ} (hd : d.On K o ρ) (x q : ℝ) (h : HField) :
    (base d x).read (chi q) (N79Transfer.shift q x 0 h) = d.read (chi q) h := by
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hs : points (halfDisc d.c d.ε) ⊆ points (halfDisc d.c (2 * (d.ε : ℝ))) := fun ζ hζ => by
    rw [mem_disc] at hζ ⊢; exact ⟨hζ.1, by linarith [hζ.2]⟩
  show pullAdd _ _ _ (pullAdd _ _ _ h) = pullAdd _ _ _ h
  have h1 := fun {ζ : ℂ} (hζ : ζ ∈ points (halfDisc d.c d.ε)) => mem_disc.1 (hs hζ)
  refine (N4_6FieldCompose.pullAdd_comp (f := fun z => z + (x : ℂ)) (g := (base d x).Θ) (differentiable_id.add_const _).differentiableOn
    (add_left_injective _).injOn (N79Transfer.mapsTo_shift x) continuousOn_const ((hd.diff.mono hs).sub_const _)
    (fun u hu v hv e => hd.inj ⟨(h1 hu).1.le, (h1 hu).2⟩ ⟨(h1 hv).1.le, (h1 hv).2⟩ (sub_left_injective e)) (fun ζ hζ => ?_)
    (continuousOn_const.mul (hd.lift.1.mono hs)) h).trans ?_
  · show 0 < (d.Θ ζ - x).im
    simpa using (hd.room ζ ⟨(h1 hζ).1.le, (h1 hζ).2⟩ (h1 hζ).1).2.1
  · congr 1
    · funext ζ; show d.Θ ζ - x + x = d.Θ ζ; rw [sub_add_cancel]
    · funext ζ; show 0 * chi q + -chi q * d.α ζ = _; rw [zero_mul, zero_add]

/-- **The good contacts go over.** -/
theorem fit_move {q v x : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {d : Door} {K : Set ℂ} {o ρ : ℝ} (hd : d.On K o ρ) {L : Curve} {h : HField} {τ σ : ℝ}
    (hr : (L.map (translate (x : ℂ))).run τ = translate (x : ℂ) (L.run σ)) (H : Fit q V v (base d x) L (N79Transfer.shift q x 0 h) σ) :
    Fit q V v d (L.map (translate (x : ℂ))) h τ := by
  obtain ⟨n, h1, y, hy, O, hO, h2⟩ := H
  have e : (turn n (base d x)).read (chi q) (N79Transfer.shift q x 0 h) = (turn n d).read (chi q) h := read_base (on_turn hd n) x q h
  rw [e] at h1 h2
  refine ⟨n, h1, y, hy, translate (-(x : ℂ)) ⁻¹' O, ?_, fun w hw => ?_⟩
  · refine (N30_2Trace.continuous_translate _).continuousAt.preimage_mem_nhds ?_
    rw [hr]
    have : translate (-(x : ℂ)) (translate (x : ℂ) (L.run σ)) = L.run σ := by
      induction L.run σ using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + x + -x) = pt z; rw [add_neg_cancel_right]
    rwa [this]
  · have e1 : translate (x : ℂ) (translate (-(x : ℂ)) w) = w := by
      induction w using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + -x + x) = pt z; rw [neg_add_cancel_right]
    rw [N6_3Fin.map_trace_of (tr_cont x)]
    have e2 : w ∈ translate (x : ℂ) '' L.trace ↔ translate (-(x : ℂ)) w ∈ L.trace := by
      conv_lhs => rw [← e1]
      exact (tr_inj x).mem_set_image
    rw [e2, h2 _ hw]
    refine exists_congr fun ζ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← (tr_inj x).eq_iff, e1]
    refine Eq.congr_right ?_
    show pt (d.Θ ζ - x + x) = _; rw [sub_add_cancel]; rfl

end IGBlueprint.Lib.N79_1FedRwf
