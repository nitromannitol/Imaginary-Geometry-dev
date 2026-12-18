import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Oscillation control on a time cell. The time derivative of the
chart is evaluated at both the right spatial observation and the
current observation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def CellBounds (X M B D H : ℝ≥0 → ℝ) (R : ℝ≥0 × ℝ≥0 → ℝ)
    (e : ℝ) (u v : ℝ≥0) : Prop :=
  |X v-X u| ≤ e ∧ |M v-M u| ≤ e ∧ |B v-B u| ≤ e ∧
  ∀ t ∈ Icc u v, |R (t,v)-R (t,t)| ≤ e ∧ |D u-D t| ≤ e ∧ |H u-H t| ≤ e

theorem cell_bounds_of_bounded {X M B D H : ℝ≥0 → ℝ} {R : ℝ≥0 × ℝ≥0 → ℝ}
    {K : ℝ} (hx : ∀ t, |X t| ≤ K) (hm : ∀ t, |M t| ≤ K) (hb : ∀ t, |B t| ≤ K)
    (hd : ∀ t, |D t| ≤ K) (hh : ∀ t, |H t| ≤ K) (hr : ∀ t, |R t| ≤ K) (u v : ℝ≥0) :
    CellBounds X M B D H R (K+K) u v := by
  have h {a b : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) : |a-b| ≤ K+K :=
    (abs_sub _ _).trans (add_le_add ha hb)
  exact ⟨h (hx _) (hx _),h (hm _) (hm _),h (hb _) (hb _),
    fun _ _ => ⟨h (hr _) (hr _),h (hd _) (hd _),h (hh _) (hh _)⟩⟩

theorem cell_bounds_of_uniform {X M B D H : ℝ≥0 → ℝ} {R : ℝ≥0 × ℝ≥0 → ℝ}
    (hx : UniformContinuous X) (hm : UniformContinuous M) (hb : UniformContinuous B)
    (hd : UniformContinuous D) (hh : UniformContinuous H) (hr : UniformContinuous R)
    (e : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      CellBounds X M B D H R e u v := by
  have osc {A : Type} [PseudoMetricSpace A] {g : A → ℝ} (hg : UniformContinuous g) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p q, dist p q ≤ δ → |g p - g q| ≤ e := by
    obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.1 hg e he
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ p q hpq
    rw [← Real.dist_eq]
    exact (h (hpq.trans_lt hδ)).le
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ax,am,ab,ad,ah,ar⟩ := (hp.and ((osc hx).and ((osc hm).and
    ((osc hb).and ((osc hd).and ((osc hh).and (osc hr))))))).exists
  refine ⟨δ,hδ,?_⟩
  intro u v huv h
  have h' : dist v u ≤ δ := by
    rwa [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 huv))]
  refine ⟨ax _ _ h',am _ _ h',ab _ _ h',?_⟩
  intro t ht
  have hu : (u : ℝ) ≤ t := ht.1
  have hv : (t : ℝ) ≤ v := ht.2
  have h1 : dist u t ≤ δ := by
    rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (sub_le_sub hv le_rfl).trans h
  have h2 : dist v t ≤ δ := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv)]
    exact (sub_le_sub le_rfl hu).trans h
  refine ⟨ar _ _ ?_,ad _ _ h1,ah _ _ h1⟩
  rw [Prod.dist_eq]
  exact max_le (by simpa using hδ.le) h2

end IGBlueprint.Lib.N4_1
