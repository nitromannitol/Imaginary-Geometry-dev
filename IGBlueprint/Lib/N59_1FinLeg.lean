import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N59_1FinRay
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N1_1Curve

/-!
# Node 59.1: a walk from a restart to a later time

The walk `A` goes from the time `u` to the time `q` along the image of a curve `c` in the chart `f`, and is close to `y` from `u`
to `t`. `leg`: the part of `c` before the time `τ` which corresponds to `t` is in the finite closed half-plane, and `f` sends it to
the walk from `u` to `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open QuantumZipper (Hbar)

theorem simple_of_map {X : Curve} {F : SphereMap} (hc : ContinuousOn F X.trace) (hi : InjOn F X.trace) (h : (X.map F).Simple)
    (hn : ¬ X.trace.Subsingleton) : X.Simple := by
  obtain ⟨h1, -, -, -, -, h2, -⟩ := N5_4.mapped_prefix_clock (N4_1.isCompact_trace X) subset_rfl hc hi hn
  intro s hs s' hs' he
  have h3 := h2 ⟨s, hs⟩
  have h4 := h2 ⟨s', hs'⟩
  have h5 := h (Subtype.prop _) (Subtype.prop _) (h3.trans ((congrArg F he).trans h4.symm))
  exact congrArg Subtype.val (h1.injective (Subtype.ext h5))

theorem mem_shut {z : ℂ} (hz : z ∈ Hbar) : pt z ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ (mem_closure_uh hz))

/-- The chart fixes the point at infinity. -/
theorem fix_pole {f : ℂ → ℂ} {θ : ℂ → ℝ} (hf : Plate f θ) {F : SphereMap} (hF : ∀ z ∈ Hbar, F (pt z) = pt (f z))
    (hc : ContinuousOn F (closure half)) : F pole = pole := by
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop
  have h2 : ∀ n : ℕ, (n : ℂ) * Complex.I ∈ Hbar := fun n => by show (0 : ℝ) ≤ ((n : ℂ) * Complex.I).im; simp
  have h3 := N27_4Fin.pole_of_far.comp h1
  have hp : pole ∈ closure half := by
    refine mem_of_mem_of_subset (mem_closure_of_tendsto h3 (Eventually.of_forall fun n => mem_shut (h2 n))) ?_
    rw [closure_closure]
  have h4 := (hc _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun n => mem_shut (h2 n)⟩)
  have h5 : Tendsto (fun n : ℕ => ‖f ((n : ℂ) * Complex.I)‖) atTop atTop :=
    hf.far.comp (tendsto_inf.2 ⟨h1, tendsto_principal.2 (Eventually.of_forall h2)⟩)
  have h6 := N27_4Fin.pole_of_far.comp (tendsto_norm_atTop_iff_cobounded.1 h5)
  exact tendsto_nhds_unique h4 (h6.congr fun n => (hF _ (h2 n)).symm)

variable {A S c : Curve} {a₀ u t q r x y ρ : ℝ} {σ : Side} {f : ℂ → ℂ} {θ : ℂ → ℝ} {F : SphereMap}

theorem seen_iff {A S : Curve} {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 1) {z : ℂ} : z ∈ seen S A u ↔ pt z ∈ S.trace ∨ pt z ∈ A.run '' Icc 0 u := by
  show pt z ∈ S.trace ∪ (A.part 0 u).trace ↔ _
  rw [N47_3Fin.trace_part A le_rfl h0 hu]; rfl

/-- A later point of the walk is not seen. -/
theorem not_seen (hA : A.Simple) (h0 : 0 ≤ u) {w : ℝ} (hw : u ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : pt z = A.run w) (hS : pt z ∉ S.trace)
    (h : z ∈ seen S A u) : w = u := by
  rcases (seen_iff h0 (hw.trans hw1)).1 h with h1 | ⟨s, hs, h1⟩
  · exact absurd h1 hS
  · have : s = w := hA ⟨hs.1, hs.2.trans (hw.trans hw1)⟩ ⟨h0.trans hw, hw1⟩ (h1.trans hz)
    exact le_antisymm (this ▸ hs.2) hw

/-- **The path in the chart.** -/
theorem leg (hA : A.Simple) (h0 : 0 ≤ u) (hut : u ≤ t) (htq : t < q) (hq : q ≤ 1)
    (hin : ∀ s ∈ Icc u t, ∃ z ∈ ball (y : ℂ) ρ, A.run s = pt z) (hf : Tip r σ (seen S A u) x f θ) (hc0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) (hF : ∀ z ∈ Hbar, F (pt z) = pt (f z)) (hFc : ContinuousOn F (closure half))
    (hFi : InjOn F c.trace) (hm : c.map F = A.part u q) :
    ∃ φ τ, c.Simple ∧ ¬ c.trace.Subsingleton ∧ Param A (fun s => F (c.run s)) φ u q ∧ τ ∈ Ico (0 : ℝ) 1 ∧ φ τ = t ∧ A.run u = pt x ∧
      ∀ s ∈ Icc 0 τ, φ s ∈ Icc u t ∧ ∃ z ∈ Hbar, c.run s = pt z ∧ f z ∈ ball (y : ℂ) ρ ∧ pt (f z) = A.run (φ s) := by
  have huq : u < q := hut.trans_lt htq
  have hn : ¬ c.trace.Subsingleton := by
    intro h
    have h1 : (c.map F).trace = F '' c.trace := N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl (hFc.mono hc)
    have h2 := arc_nontrivial hA h0 huq hq
    unfold Curve.Nontrivial at h2
    rw [← hm, h1] at h2
    exact h2.not_subsingleton (h.image F)
  have hcs := simple_of_map (hFc.mono hc) hFi (hm ▸ arc_simple hA h0 huq hq) hn
  obtain ⟨φ, hφ⟩ := map_param hA h0 huq hq (hFc.mono hc) hFi hcs hm
  obtain ⟨τ, hτ, hτt⟩ := hφ.surj ⟨hut, htq.le⟩
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => by rw [e, hφ.one] at hτt; exact htq.ne' hτt
  have hx0 : A.run u = pt x := by
    have h1 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    have h2 : c.run 0 = pt 0 := hc0
    have h3 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
    rw [hφ.zero, h2, hF 0 h3, hf.tip] at h1
    exact h1
  have hpole := fix_pole hf.plate hF hFc
  refine ⟨φ, τ, hcs, hn, hφ, ⟨hτ.1, hτ1⟩, hτt, hx0, fun s hs => ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
  have hφs : φ s ∈ Icc u t := by
    constructor
    · rw [← hφ.zero]; exact hφ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs' hs.1
    · rw [← hτt]; exact hφ.mono.monotoneOn hs' hτ hs.2
  refine ⟨hφs, ?_⟩
  obtain ⟨z', hz', he⟩ := hin _ hφs
  have h1 := hφ.run s hs'
  have h2 : c.run s ∈ closure half := hc (mem_image_of_mem _ hs')
  have h3 : c.run s ≠ pole := fun h => by
    have h4 : A.run (φ s) = F (c.run s) := h1
    rw [h, hpole, he] at h4
    exact OnePoint.coe_ne_infty _ h4
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h3
  have hz' : c.run s = pt z := hz.symm
  have hzH : z ∈ Hbar := N1_1.mem_closure_half (hz' ▸ h2)
  have h4 : pt (f z) = A.run (φ s) := by
    have h4 : A.run (φ s) = F (c.run s) := h1
    rw [h4, hz', hF z hzH]
  refine ⟨z, hzH, hz', ?_, h4⟩
  have : f z = z' := OnePoint.coe_injective (h4.trans he)
  rwa [this]

end IGBlueprint.Lib.N59_1Fin
