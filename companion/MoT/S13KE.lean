import MoT.S13KD
import MoT.S12G
import MoT.S13F

/-!
# 13.K, part E: the rays of a fan which touch neither ray of the real line, and events of their parts

* `nice_ray`: at a position with at least `k/2` on each side the ray is `Nice`.
* `Holds z r s`: a Borel set of curves; a `Nice` curve is in it exactly when the closed disk about `z` of radius `r` is in its part on the side `s`.
* `rays_mono`: the parts on the left grow with the position.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.S13F

theorem nice_of_geom {k : ℝ} {w : Side → ℝ} {c : Curve} (h : S12G.ChordGeom k w c) (hw : ∀ s, avoid k ≤ w s) : Nice c where
  good := ⟨h.simple, h.chord⟩
  disj s := (h.one s (hw s)).1
  one s := by
    obtain ⟨-, ⟨A, ⟨p, hp, hs, -⟩, -⟩, h1⟩ := h.one s (hw s)
    exact ⟨p, hp, hs, h1 p hp hs⟩
  uniq p q hp hq hs := by
    obtain ⟨-, hA, -⟩ := h.one p.side (hw _)
    exact TopologicalSpace.Opens.ext (hA.unique ⟨p, hp, rfl, rfl⟩ ⟨q, hq, hs.symm, rfl⟩)

theorem nice_ray {γ T x : ℝ} (hγ : γ ∈ Ioo 0 2) (h1 : γ ^ 2 / 2 ≤ x) (h2 : γ ^ 2 / 2 ≤ T - x) :
    ∀ᵐ h ∂(fanData γ T).law, Nice (ray γ T x h) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hx : x ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hl := ray_law hγ hx
  refine ae_of_ae_map hl.1 ?_
  rw [hl.2]
  filter_upwards [(S12G.chord_geometry (flowing_sq hγ) (l := x - 2) (r := T - x - 2) (by linarith) (by linarith)).1] with c hc
  refine nice_of_geom hc fun s => ?_
  cases s <;> simp only [Side.select, avoid] <;> norm_num <;> linarith

/-- The points `s + i/(n+1)`, which come down to the point `s = ±1` of the ray `s`. -/
def probe (s : Side) (n : ℕ) : ℂ := (s.sign : ℝ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I

theorem probe_mem (s : Side) (n : ℕ) : probe s n ∈ H := by
  show 0 < (probe s n).im
  simp only [probe, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem tendsto_probe (s : Side) : Tendsto (probe s) atTop (𝓝 ((s.sign : ℝ) : ℂ)) := by
  have h : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (h.mul_const Complex.I).const_add (((s.sign : ℝ) : ℂ))
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
  exact h2

/-- The curves for which the closed disk is in the component of all late probes. -/
def Holds (z : ℂ) (r : ℝ) (s : Side) : Set Curve :=
  {c | ∀ᶠ n in atTop, Metric.closedBall z r ⊆ connectedComponentIn (N4_5K.offTr c : Set ℂ) (probe s n)}

theorem measurableSet_holds (z : ℂ) (r : ℝ) (s : Side) : MeasurableSet (Holds z r s) := by
  have e : Holds z r s = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
      {c : Curve | Metric.closedBall z r ⊆ connectedComponentIn (N4_5K.offTr c : Set ℂ) (probe s n)} := by
    ext c
    simp only [Holds, mem_ofPred_eq, mem_iUnion, mem_iInter, eventually_atTop, ge_iff_le]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    N4_5ZV.measurableSet_closedBall_subset_component (probe s n) z r

/-- What lies on the side `s`, in the plane. -/
def side (c : Curve) (s : Side) : Set ℂ := pt ⁻¹' part c s

variable {c : Curve}

theorem side_sub (c : Curve) (s : Side) : side c s ⊆ H \ c.finiteTrace := by
  intro z hz
  obtain ⟨⟨w, hw, e⟩, h2⟩ := part_sub c s hz
  exact ⟨OnePoint.coe_injective e ▸ hw, h2⟩

theorem Nice.isOpen_side (h : Nice c) (s : Side) : IsOpen (side c s) := (h.region s).1.preimage OnePoint.continuous_coe

theorem Nice.side_eq (h : Nice c) (s : Side) : ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ side c s = points p.dom := by
  obtain ⟨p, hp, rfl, -⟩ := h.one s
  refine ⟨p, hp, rfl, ?_⟩
  rw [side, h.part_eq hp]
  exact preimage_image_eq _ OnePoint.coe_injective

theorem Nice.component (h : Nice c) {s : Side} {w : ℂ} (hw : w ∈ side c s) : connectedComponentIn (H \ c.finiteTrace) w = side c s := by
  obtain ⟨p, hp, -, e⟩ := h.side_eq s
  obtain ⟨z, hz, ez⟩ := hp.2.2.2.1
  rw [e] at hw ⊢
  rw [ez] at hw ⊢
  exact (connectedComponentIn_eq hw).symm

theorem Nice.probe_side (h : Nice c) (s : Side) : ∀ᶠ n in atTop, probe s n ∈ side c s := by
  have hxs : realPt (s.sign : ℝ) ∈ s.physicalRay := ⟨_, by cases s <;> simp [Side.ray, Side.sign], rfl⟩
  obtain ⟨U, hU, hxU, hUs⟩ := N6_6Region.half_near (h.region s).1 (h.closure_part s) (fun h' => disjoint_left.1 (h.disj s) h' hxs) (h.ray_closure s hxs)
    ((part_sub c s).trans sdiff_subset)
  have h1 : ∀ᶠ n in atTop, pt (probe s n) ∈ U := (tendsto_probe s).eventually ((hU.preimage OnePoint.continuous_coe).mem_nhds hxU)
  filter_upwards [h1] with n hn
  exact hUs ⟨hn, ⟨_, probe_mem s n, rfl⟩⟩

theorem Nice.holds_iff (h : Nice c) (z : ℂ) {r : ℝ} (s : Side) : c ∈ Holds z r s ↔ Metric.closedBall z r ⊆ side c s := by
  have h1 := h.probe_side s
  constructor
  · intro h2
    obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
    rwa [show (N4_5K.offTr c : Set ℂ) = H \ c.finiteTrace from rfl, h.component hn] at hn'
  · intro h2
    filter_upwards [h1] with n hn
    rwa [show (N4_5K.offTr c : Set ℂ) = H \ c.finiteTrace from rfl, h.component hn]

/-- The parts on the left grow with the position of the ray, those on the right decrease. -/
theorem rays_mono {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) {ι : Type} [Countable ι] (x : ι → ℝ) (h1 : ∀ i, γ ^ 2 / 2 ≤ x i) (h2 : ∀ i, γ ^ 2 / 2 ≤ T - x i) :
    ∀ᵐ h ∂(fanData γ T).law, (∀ i, Nice (ray γ T (x i) h)) ∧ ∀ i j, x i < x j →
      side (ray γ T (x i) h) .left ⊆ side (ray γ T (x j) h) .left ∧ side (ray γ T (x j) h) .right ⊆ side (ray γ T (x i) h) .right := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  filter_upwards [ae_all_iff.2 fun i => nice_ray hγ (h1 i) (h2 i), (fan_laws hγ x fun i => ⟨by linarith [h1 i], by linarith [h2 i]⟩).2] with h hn hp
  exact ⟨hn, fun i j hij => ⟨preimage_mono (part_mono (hn i) (hn j) (hp i j hij).1), preimage_mono (part_mono (hn j) (hn i) (hp i j hij).2)⟩⟩

end MoT.S13K
