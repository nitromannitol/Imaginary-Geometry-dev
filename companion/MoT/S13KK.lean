import MoT.S13KB
import MoT.S13KF
import MoT.S13KH
import MoT.S13KJ
import MoT.S13KI

/-!
# 13.K, part K: the proof

One thick wedge of weight `T` and one fan of the same weight. The rays at the positions `pos γ n = k/2 + 1/(n+1)` come down to the ray at `k/2`.
In the chart with left length one the fields of the left sectors converge on every test (B, C), and their laws are the unit wedges of weight `pos γ n`;
so the field at `k/2` is the unit wedge of weight `k/2` (13.W).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.Anc MoT.S05M4 MoT.S13F MoT.Sk13

variable {γ T x : ℝ}

/-- The left sector at the ray `x` is the surface of `g`; its unit chart is a chart of the left side. -/
def Rep (γ T x : ℝ) (ω : HField × HField) (g : HField) : Prop :=
  Gd γ g ∧ sector γ 0 (withRay γ T x ω) = plainBeads γ (RawChain.single g) ∧
    ∃ ψ, RayChart (side (ray γ T x ω.2) .left) ψ ∧ ψ (-1) = ((-(place γ ω.1) : ℝ) : ℂ) ∧ gauged γ g = chg γ hWin ψ ω.1

/-- The field of the left sector at the ray `x` in the chart with left length one. -/
def unitField (γ T x : ℝ) (ω : HField × HField) : HField := if h : ∃ g, Rep γ T x ω g then gauged γ h.choose else ω.1

theorem unitField_spec {ω : HField × HField} (h : ∃ g, Rep γ T x ω g) : ∃ g, Rep γ T x ω g ∧ unitField γ T x ω = gauged γ g := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold unitField
  exact dite_eq_left h

theorem ae_rep (hγ : γ ∈ Ioo 0 2) (hT : γ ^ 2 / 2 < T) (hx : x ∈ Ioo 0 T) (h : Cut γ x (T - x))
    (hn : ∀ᵐ h ∂(fanData γ T).law, Nice (ray γ T x h)) : ∀ᵐ ω ∂pair γ T, ∃ g, Rep γ T x ω g := by
  have := prob_fan hγ T
  have h1 : ∀ᵐ ω ∂pair γ T, Gd γ ω.1 := (Measure.quasiMeasurePreserving_fst (μ := thickField γ T) (ν := (fanData γ T).law)).ae (ae_gd hγ hT.le)
  have h2 : ∀ᵐ ω ∂pair γ T, Nice (ray γ T x ω.2) := (Measure.quasiMeasurePreserving_snd (μ := thickField γ T) (ν := (fanData γ T).law)).ae hn
  filter_upwards [h1, h2, (ray_cut hγ hT hx h).2] with ω h3 h4 h5
  exact good_piece h4 h3.root h5

/-- **The fields converge** where the left sides decrease to the left side of the limit. -/
theorem fields_converge {ω : HField × HField} {x : ℕ → ℝ} {x₀ : ℝ} (h : ∀ n, ∃ g, Rep γ T (x n) ω g) (h₀ : ∃ g, Rep γ T x₀ ω g)
    (anti : Antitone fun n => side (ray γ T (x n) ω.2) .left) (sub : ∀ n, side (ray γ T x₀ ω.2) .left ⊆ side (ray γ T (x n) ω.2) .left)
    (int : interior (⋂ n, side (ray γ T (x n) ω.2) .left) ⊆ side (ray γ T x₀ ω.2) .left) (φ : HTest) :
    Tendsto (fun n => unitField γ T (x n) ω φ) atTop (𝓝 (unitField γ T x₀ ω φ)) := by
  choose g hg eg using fun n => unitField_spec (h n)
  obtain ⟨g₀, hg₀, eg₀⟩ := unitField_spec h₀
  choose ψ c1 c2 c3 using fun n => (hg n).2.2
  obtain ⟨ψ₀, d1, d2, d3⟩ := hg₀.2.2
  obtain ⟨h1, h2⟩ := charts_converge c1 d1 anti sub int c2 d2
  have h3 := chg_converge γ (fun n => (c1 n).conf) d1.conf h1
    (fun n => by rw [show ψ₀ '' points hWin = _ from d1.bij.image_eq, show ψ n '' points hWin = _ from (c1 n).bij.image_eq]; exact sub n)
    (fun K hK hK' => h2 K hK (by rwa [show ψ₀ '' points hWin = _ from d1.bij.image_eq] at hK')) ω.1 φ
  simp only [eg, eg₀, c3, d3]
  exact h3

/-- **Piece 13.K**: at the critical weight the auxiliary law is the wedge. -/
theorem critical {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : ∀ x > 0, ∀ y > 0, Cut γ x y) : auxLaw γ (γ ^ 2 / 2) = wedge γ (γ ^ 2 / 2) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨T, hT, hf⟩ := exists_weight hγ
  have hT' : γ ^ 2 / 2 < T := by linarith
  have := prob_fan hγ T
  have : IsProbabilityMeasure (pair γ T) := by unfold pair; infer_instance
  have hx₀ : γ ^ 2 / 2 ∈ Ioo 0 T := ⟨by linarith, hT'⟩
  have hx : ∀ n, pos γ n ∈ Ioo 0 T := fun n => ⟨by linarith [pos_gt γ n], by linarith [pos_le γ n]⟩
  have cut₀ := hC _ hx₀.1 _ (sub_pos.2 hx₀.2)
  have cut := fun n => hC _ (hx n).1 _ (sub_pos.2 (hx n).2)
  have r₀ := ae_rep hγ hT' hx₀ cut₀ (hf.mono fun h hh => hh.2.1)
  have r := fun n => ae_rep hγ hT' (hx n) (cut n) (hf.mono fun h hh => hh.1 n)
  have s₀ := r₀.mono fun ω h => (unitField_spec h).imp fun g h => And.intro h.1.1 (And.intro h.1.2.1 h.2)
  have s := fun n => (r n).mono fun ω h => (unitField_spec h).imp fun g h => And.intro h.1.1 (And.intro h.1.2.1 h.2)
  have l₀ := (ray_cut hγ hT' hx₀ cut₀).1
  have l := fun n => (ray_cut hγ hT' (hx n) (cut n)).1
  have m₀ := (unit_law l₀ s₀).1
  have m := fun n => (unit_law (l n) (s n)).1
  have hlaw : ∀ n, (pair γ T).map (unitField γ T (pos γ n)) = unitWedge γ (pos γ n) (.len .left) := fun n => by
    have h1 := l n
    rw [aux_thick hγ (pos_gt γ n)] at h1
    exact unit_law_wedge hγ (pos_gt γ n).le h1 (s n)
  have hconv : ∀ φ : HTest, ∀ᵐ ω ∂pair γ T, Tendsto (fun n => unitField γ T (pos γ n) ω φ) atTop (𝓝 (unitField γ T (γ ^ 2 / 2) ω φ)) := by
    intro φ
    have hf' := (Measure.quasiMeasurePreserving_snd (μ := thickField γ T) (ν := (fanData γ T).law)).ae hf
    filter_upwards [hf', r₀, ae_all_iff.2 r] with ω h1 h2 h3
    exact fields_converge h3 h2 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 φ
  have hlim := limit_law hγ (fun n => (pos_gt γ n).le) (tendsto_pos γ) m m₀ hlaw hconv
  have hm : Measurable fun h : HField => plainBeads γ (RawChain.single h) := (measurable_plainBeads γ).comp RawChain.measurable_single
  rw [← l₀.2, ← wedge_of_unit hγ le_rfl, ← hlim, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable m₀]
  refine Measure.map_congr ?_
  filter_upwards [s₀] with ω ⟨g, _, e1, e2⟩
  show _ = plainBeads γ (RawChain.single (unitField γ T (γ ^ 2 / 2) ω))
  rw [e1, e2]
  exact (plainBeads_dil γ (place'_pos γ g) g).symm

end MoT.S13K
