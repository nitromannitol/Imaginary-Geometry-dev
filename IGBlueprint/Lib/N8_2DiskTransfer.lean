import IGBlueprint.Lib.N42_1ChartRead
import IGBlueprint.Lib.CurveBorel

/-! # 8.2 row 15 (C3): from uniform convergence on the disk to convergence of chart codes

`N8_2Kernel.kernel_uniform` (Pommerenke 1.8 and 2.4) gives uniform convergence on the open unit
disk of normalized conformal maps. The chart codes read in 8.2 live in `C(K, Sph)` with
`K = closure half`. This module is the transfer, the piece missing from the Lib by the 14:04Z
row-15 note:

* `tendstoUniformlyOn_closure`: uniform convergence on `s` upgrades to `closure s` for maps
  continuous on `closure s`.
* `tendstoUniformlyOn_pt_comp`: composing with `pt : ℂ → Sph` keeps uniform convergence when the
  limit has compact image.
* `tendstoUniformlyOn_comp_unif`: composing with uniformly convergent continuous renormalizations
  of the sphere keeps it.
* `tendsto_code_of_disk`: if `F n z = M n (pt (φ n (c z)))` and `F z = M₀ (pt (ψ (c z)))` on `K`,
  with `c : K → closedBall 0 1` (a Cayley-type coordinate), `φ n → ψ` uniformly on `ball 0 1`,
  all continuous on `closedBall 0 1`, and `M n → M₀` uniformly, then `F n → F` in `C(K, Sph)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N8_2DiskTransfer

open IGBlueprint IGBlueprint.Lib

/-- **Uniform convergence passes to the closure** for maps continuous on the closure. -/
theorem tendstoUniformlyOn_closure {ι X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {p : Filter ι} {F : ι → X → Y} {f : X → Y} {s : Set X}
    (hF : ∀ i, ContinuousOn (F i) (closure s)) (hf : ContinuousOn f (closure s))
    (h : TendstoUniformlyOn F f p s) : TendstoUniformlyOn F f p (closure s) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  have hcl : IsClosed (closure s ∩ (fun x => dist (f x) (F i x)) ⁻¹' Iic (ε / 2)) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (continuous_dist.comp_continuousOn (hf.prodMk (hF i))) isClosed_closure isClosed_Iic
  have hsub : closure s ⊆ closure s ∩ (fun x => dist (f x) (F i x)) ⁻¹' Iic (ε / 2) :=
    closure_minimal (fun x hx => ⟨subset_closure hx, (hi x hx).le⟩) hcl
  intro x hx
  have h2 : dist (f x) (F i x) ≤ ε / 2 := (hsub hx).2
  linarith

section Sphere

attribute [local instance] CurveBorel.sphMetric

/-- Composing with `pt` keeps uniform convergence when the limit has compact image. -/
theorem tendstoUniformlyOn_pt_comp {ι X : Type*} {p : Filter ι} {F : ι → X → ℂ} {f : X → ℂ}
    {s : Set X} (hA : IsCompact (f '' s)) (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x => pt (F i x)) (fun x => pt (f x)) p s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hB : IsCompact (cthickening 1 (f '' s)) := hA.cthickening
  have hu : UniformContinuousOn pt (cthickening 1 (f '' s)) :=
    hB.uniformContinuousOn_of_continuous (OnePoint.continuous_coe : Continuous pt).continuousOn
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [h (min δ 1) (lt_min hδ one_pos)] with i hi x hx
  have hd : dist (f x) (F i x) < min δ 1 := hi x hx
  have hfx : f x ∈ cthickening 1 (f '' s) := self_subset_cthickening _ (mem_image_of_mem f hx)
  have hd1 : dist (F i x) (f x) ≤ 1 := by
    rw [dist_comm]
    exact (hd.trans_le (min_le_right _ _)).le
  have hFx : F i x ∈ cthickening 1 (f '' s) :=
    mem_cthickening_of_dist_le (F i x) (f x) 1 (f '' s) (mem_image_of_mem f hx) hd1
  exact hδε (f x) hfx (F i x) hFx (hd.trans_le (min_le_left _ _))

/-- Composing with uniformly convergent renormalizations of the sphere, with continuous limit. -/
theorem tendstoUniformlyOn_comp_unif {ι X : Type*} {p : Filter ι} {G : ι → X → Sph}
    {g : X → Sph} {s : Set X} {M : ι → Sph → Sph} {M₀ : Sph → Sph}
    (hM : TendstoUniformly M M₀ p) (hM₀ : Continuous M₀) (h : TendstoUniformlyOn G g p s) :
    TendstoUniformlyOn (fun i x => M i (G i x)) (fun x => M₀ (g x)) p s := by
  have hu : UniformContinuous M₀ := CompactSpace.uniformContinuous_of_continuous hM₀
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  rw [Metric.tendstoUniformly_iff] at hM
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [h δ hδ, hM (ε / 2) (half_pos hε)] with i hi hMi x hx
  calc dist (M₀ (g x)) (M i (G i x))
      ≤ dist (M₀ (g x)) (M₀ (G i x)) + dist (M₀ (G i x)) (M i (G i x)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hδε (hi x hx)) (hMi (G i x))
    _ = ε := add_halves ε

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- **Chart codes converge** when their disk coordinates converge uniformly on the open disk. -/
theorem tendsto_code_of_disk {c : N42_1ChartRead.K → ℂ} (hc : ∀ z, c z ∈ closedBall (0 : ℂ) 1)
    {φ : ℕ → ℂ → ℂ} {ψ : ℂ → ℂ} (hφ : ∀ n, ContinuousOn (φ n) (closedBall 0 1))
    (hψ : ContinuousOn ψ (closedBall 0 1)) (hU : TendstoUniformlyOn φ ψ atTop (ball 0 1))
    {M : ℕ → Sph → Sph} {M₀ : Sph → Sph} (hM : TendstoUniformly M M₀ atTop)
    (hM₀ : Continuous M₀) {Fn : ℕ → C(N42_1ChartRead.K, Sph)} {F : C(N42_1ChartRead.K, Sph)}
    (hFn : ∀ n z, Fn n z = M n (pt (φ n (c z)))) (hF : ∀ z, F z = M₀ (pt (ψ (c z)))) :
    Tendsto Fn atTop (𝓝 F) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h1 : TendstoUniformlyOn φ ψ atTop (closedBall 0 1) := by
    have h := tendstoUniformlyOn_closure (s := ball (0 : ℂ) 1)
      (fun n => by rw [hcl]; exact hφ n) (by rw [hcl]; exact hψ) hU
    rwa [hcl] at h
  have hA : IsCompact (ψ '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hψ
  have h3 := tendstoUniformlyOn_comp_unif hM hM₀ (tendstoUniformlyOn_pt_comp hA h1)
  rw [Metric.tendstoUniformlyOn_iff] at h3
  refine ContinuousMap.tendsto_iff_tendstoUniformly.2 ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h3 ε hε] with n hn z
  show dist (F z) (Fn n z) < ε
  rw [hFn, hF]
  exact hn (c z) (hc z)

end Sphere

end IGBlueprint.Lib.N8_2DiskTransfer
