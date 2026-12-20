import IGBlueprint.Lib.N28_3MobiusRescaled
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint.Lib.N28_3
namespace IGBlueprint.Lib.N59_2

/-- A compact family of interior profiles is carried into one fixed
compact interior region by all sufficiently small rescaled Möbius maps. -/
theorem rescaled_mobius_compact_image {a b c d : ℝ} {K O : Set ℂ}
    (hK : IsCompact K) (hO : IsOpen O)
    (hden : ∀ z∈K,c*z.re+d≠0)
    (hzero : ∀ z∈K,rescaledMobius a b c d (0,z)∈O) :
    ∃ δ>0,∃ L : Set ℂ,IsCompact L ∧ L⊆O ∧
      ∀ t∈Icc 0 δ,MapsTo (fun z => rescaledMobius a b c d (t,z)) K L := by
  let D : Set (ℝ × ℂ) := {p | (c:ℂ)*restoreHeight p+d≠0}
  let R := rescaledMobius a b c d
  have hD : IsOpen D := isOpen_ne_fun ((continuous_const.mul contDiff_restoreHeight.continuous).add continuous_const) continuous_const
  have hR : ContinuousOn R D := (contDiffOn_rescaledMobius a b c d).continuousOn
  obtain ⟨N,hN,hNe⟩ := continuousOn_iff'.1 hR O hO
  let W := D∩N
  have hW : IsOpen W := hD.inter hN
  have hsub : ({0}:Set ℝ)×ˢK⊆W := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have ht' : t=0 := ht
    subst t
    have hd : (0,z)∈D := by
      intro h
      have he := congrArg Complex.re h
      exact hden z hz (by simpa using he)
    exact ⟨hd,by have he : (0,z)∈R ⁻¹' O∩D := ⟨hzero z hz,hd⟩; rw [hNe] at he; exact he.1⟩
  obtain ⟨U,V,hU,hV,hU0,hVK,hUV⟩ := generalized_tube_lemma isCompact_singleton hK hW hsub
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hU0 (mem_singleton 0)))
  let L := R '' (Icc 0 (δ/2)×ˢK)
  have hLsub : Icc 0 (δ/2)×ˢK⊆W := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact hUV ⟨hδU (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [ht.2]),hVK hz⟩
  refine ⟨δ/2,by positivity,L,(isCompact_Icc.prod hK).image_of_continuousOn (hR.mono (hLsub.trans inter_subset_left)),?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hw := hLsub hp
    have he : p∈N∩D := ⟨hw.2,hw.1⟩
    rw [←hNe] at he
    exact he.1
  · intro t ht z hz
    exact ⟨(t,z),⟨ht,hz⟩,rfl⟩

end IGBlueprint.Lib.N59_2
