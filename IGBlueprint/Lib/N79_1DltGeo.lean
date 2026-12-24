import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1Dkr28
import IGBlueprint.Lib.N79_1DltMap

/-!
# `StepMeas` of 79.1: the reading map of a grown cut is unique

`IsRd I J f`: `f` reads the closed strip of `J` in the closed strip of `I` and carries the modulus to the modulus. The closed form `Closes` of a
reading map satisfies it (`isRd_of_closes`), and two such maps agree on the closed strip (`isRd_unique`), so for a grown cut `IsRd` characterizes
the reading map (`exists_closes_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
  IGBlueprint.Lib.N79_1RingEdge

structure IsRd (I J : AnnularCut) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (cs J.modulus)
  opn : MapsTo f (os J.modulus) (os I.modulus)
  cls : MapsTo f (cs J.modulus) (cs I.modulus)
  base : f (J.modulus : ℂ) = I.modulus
  comm : ∀ w ∈ os J.modulus, value (I.logPoint (f w)) = value (J.logPoint w)

theorem mod_mem {m : ℝ} (hm : 0 < m) : (m : ℂ) ∈ cs m := by
  show (m : ℂ).re ∈ Icc 0 m
  rw [Complex.ofReal_re]; exact ⟨hm.le, le_rfl⟩

theorem mod_neBot {m : ℝ} (hm : 0 < m) : (𝓝[os m] (m : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (cs_sub hm (mod_mem hm))

theorem isRd_congr {I J : AnnularCut} (hm : 0 < J.modulus) {f g : ℂ → ℂ} (h : EqOn f g (cs J.modulus)) (hf : IsRd I J f) : IsRd I J g where
  cont := hf.cont.congr fun _ hw => (h hw).symm
  opn := fun _ hw => h (os_sub _ hw) ▸ hf.opn hw
  cls := fun _ hw => h hw ▸ hf.cls hw
  base := (h (mod_mem hm)) ▸ hf.base
  comm := fun w hw => h (os_sub _ hw) ▸ hf.comm w hw

theorem isRd_of_closes {I J : AnnularCut} {A : Curve} {Φ Φc : ℂ → ℂ} (hm : 0 < J.modulus) (hr : Reads I A J Φ) (hc : Closes I J Φ Φc) :
    IsRd I J Φc where
  cont := hc.cont
  opn := fun w hw => (hc.eq hw).symm ▸ (hr.2.1 w hw).1
  cls := hc.maps
  base := by
    have := mod_neBot hm
    have h1 : Tendsto Φc (𝓝[os J.modulus] (J.modulus : ℂ)) (𝓝 (Φc J.modulus)) := (hc.cont _ (mod_mem hm)).mono_left (nhdsWithin_mono _ (os_sub _))
    have h2 : Tendsto Φc (𝓝[os J.modulus] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) :=
      hr.2.2.1.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hc.eq hw).symm)
    exact tendsto_nhds_unique h1 h2
  comm := fun w hw => congrArg value (hc.comm w (os_sub _ hw))

/-- **The reading map is unique.** -/
theorem isRd_unique {I J : AnnularCut} (hI : I.marked) (hm : 0 < J.modulus) {f g : ℂ → ℂ} (hf : IsRd I J f) (hg : IsRd I J g) :
    EqOn f g (cs J.modulus) := by
  have sI := strip_facts I hI
  have fo := hf.cont.mono (os_sub _)
  have go := hg.cont.mono (os_sub _)
  have pre : IsPreconnected (os J.modulus) := (IGBlueprint.Lib.N79_2.convex_strip J.modulus).isPreconnected
  have he : ∀ z ∈ os J.modulus, Complex.exp (g z - f z) = 1 := by
    intro z hz
    obtain ⟨n, hn⟩ := (sI.inj (f z) (hf.opn hz) (g z) (hg.opn hz)).1 ((hf.comm z hz).trans (hg.comm z hz).symm)
    rw [hn, add_sub_cancel_left]
    exact Complex.exp_eq_one_iff.2 ⟨n, rfl⟩
  have := mod_neBot hm
  have t : Tendsto (fun z => g z - f z) (𝓝[os J.modulus] (J.modulus : ℂ)) (𝓝 (g J.modulus - f J.modulus)) :=
    ((hg.cont _ (mod_mem hm)).mono_left (nhdsWithin_mono _ (os_sub _))).sub ((hf.cont _ (mod_mem hm)).mono_left (nhdsWithin_mono _ (os_sub _)))
  rw [hf.base, hg.base, sub_self] at t
  have eo : EqOn f g (os J.modulus) := by
    intro a ha
    have t2 : Tendsto (fun z => g z - f z) (𝓝[os J.modulus] (J.modulus : ℂ)) (𝓝 (g a - f a)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => Root79Tail.const_log pre (go.sub fo) one_ne_zero he ha hz)
    exact (sub_eq_zero.1 (tendsto_nhds_unique t2 t)).symm
  exact eo.of_subset_closure hf.cont hg.cont (os_sub _) (cs_sub hm)

theorem closes_congr {I J : AnnularCut} {Φ f g : ℂ → ℂ} (h : EqOn f g (cs J.modulus)) (hf : Closes I J Φ f) : Closes I J Φ g where
  cont := hf.cont.congr fun w hw => (h hw).symm
  eq := fun w hw => (h (os_sub _ hw)).symm.trans (hf.eq hw)
  maps := fun w hw => h hw ▸ hf.maps w hw
  comm := fun w hw => h hw ▸ hf.comm w hw
  edge := fun w hw => h hw ▸ hf.edge w hw
  near := by
    obtain ⟨M, hM⟩ := hf.near
    exact ⟨M, fun w hw => h hw ▸ hM w hw⟩

/-- For a grown cut the closed reading maps are exactly the maps `IsRd`. -/
theorem exists_closes_iff {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ : ℂ → ℂ} (g : Grown I J A T Φ) {f : ℂ → ℂ} : Closes I J Φ f ↔ IsRd I J f := by
  have hm : 0 < J.modulus := g.markJ.2.2.2.1
  refine ⟨isRd_of_closes hm g.reads, fun hf => ?_⟩
  obtain ⟨k, hk⟩ := phiBar I J A T Φ g
  exact closes_congr (isRd_unique g.markI hm (isRd_of_closes hm g.reads hk) hf) hk

/-- The rational points of the open strip. -/
def dns (m : ℝ) : Set ℂ := TopologicalSpace.denseSeq ℂ '' univ ∩ os m

theorem dns_countable (m : ℝ) : (dns m).Countable := ((countable_univ).image _).mono inter_subset_left

/-- The commutation is tested on a countable set. -/
theorem comm_dense {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {f : ℂ → ℂ} (hf : ContinuousOn f (cs J.modulus))
    (ho : MapsTo f (os J.modulus) (os I.modulus)) :
    (∀ w ∈ os J.modulus, value (I.logPoint (f w)) = value (J.logPoint w)) ↔ ∀ w ∈ dns J.modulus, value (I.logPoint (f w)) = value (J.logPoint w) := by
  refine ⟨fun h w hw => h w hw.2, fun h => ?_⟩
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  have c1 : ContinuousOn (fun w => value (I.logPoint (f w))) (os J.modulus) :=
    sI.diff.continuousOn.comp (hf.mono (os_sub _)) ho
  have c2 : ContinuousOn (fun w => value (J.logPoint w)) (os J.modulus) := sJ.diff.continuousOn
  have d : os J.modulus ⊆ closure (dns J.modulus) := by
    have h1 : Dense (TopologicalSpace.denseSeq ℂ '' univ) := by rw [image_univ]; exact TopologicalSpace.denseRange_denseSeq ℂ
    rw [dns, inter_comm]
    exact h1.open_subset_closure_inter (isOpen_os _)
  exact fun w hw => (show EqOn (fun w => value (I.logPoint (f w))) (fun w => value (J.logPoint w)) (dns J.modulus) from h).of_subset_closure
    c1 c2 inter_subset_right d hw

end IGBlueprint.Lib.N79_1Dlt
