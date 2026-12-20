import IGBlueprint.Lib.N3_2Enclosure

/-! Small time gaps have small closed disks. This argument uses compactness
of the closed shore and a maximum on the boundary of each disk. -/
set_option autoImplicit false
noncomputable section
open Metric Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N4_5D N6_6Region

theorem compact_coordinate {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {K : Set X} {f : X → Y} (hk : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    {x : X} (hx : x ∈ K) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, dist (f y) (f x) < ε → y ∈ U := by
  obtain ⟨V,hv,ho,hxv⟩ := mem_nhds_iff.mp hu
  have hclosed := ((hk.inter_right ho.isClosed_compl).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed
  have hnot : f x ∉ f '' (K ∩ Vᶜ) := by
    rintro ⟨y,⟨hy,hyv⟩,he⟩
    exact hyv ((hi hx hy he.symm) ▸ hxv)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hnot)
  exact ⟨ε,hε,fun y hy h => hv (by
    by_contra hn
    exact hball (mem_ball.2 h) ⟨y,⟨hy,hn⟩,rfl⟩)⟩

variable {c : Curve} {t : ℝ}

theorem small_disk (hc : Free c) (ht : t ∈ contacts c)
    {U : Set Sph} (hu : U ∈ 𝓝 (c.run t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Pocket, p.ofChord c → p.side = .left →
      t-δ < p.first → p.last < t+δ → closure (onSphere p.dom) ⊆ U := by
  have ht' := negative_subset ht.2
  have htc : ContinuousOn Tsph (closure half) := fun _ h => (continuousAt_Tsph h).continuousWithinAt
  obtain ⟨r,hr,hball⟩ := compact_coordinate isClosed_closure.isCompact htc Tsph_inj ht' hu
  have hr' : Tsph ⁻¹' ball (Tsph (c.run t)) r ∈ 𝓝 (c.run t) :=
    (continuousAt_Tsph ht').preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hout⟩ := compact_coordinate isClosed_closure.isCompact
    (height_cont.mono negative_subset) height_inj ht.2 hr'
  have hc' : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  have hh : ContinuousAt (heightOf ∘ c.run) t :=
    (continuousAt_const.add (Complex.continuous_im.continuousAt.comp (continuousAt_Tsph ht'))).comp hc'
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (hc'.preimage_mem_nhds hr') (hh.preimage_mem_nhds (ball_mem_nhds _ hs)))
  refine ⟨δ,hδ,fun p hp hp' ha hb z hz => ?_⟩
  have hcl := closure_mono ((dom_in hp).trans sdiff_subset)
  apply hball z (hcl hz)
  have hmem {u : ℝ} (h : u ∈ Icc p.first p.last) : u ∈ ball t δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2]
  refine disk_estimate hp ?_ (fun u h => (hnear (hmem h)).1) z hz
  intro w hw
  apply hout w (left_base hp hp' hw)
  have h := mem_image_of_mem heightOf hw
  rw [height_base hc hp hp'] at h
  have he {u : ℝ} (h : u ∈ Icc p.first p.last) :
      -s < heightOf (c.run u) - heightOf (c.run t) ∧
      heightOf (c.run u) - heightOf (c.run t) < s := by
    rw [← abs_lt,← Real.dist_eq]
    exact (hnear (hmem h)).2
  have hf := he (left_mem_Icc.mpr hp.2.1.le)
  have hl := he (right_mem_Icc.mpr hp.2.1.le)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hf.1,hl.2,h.1,h.2]

end IGBlueprint.Lib.N3_2
