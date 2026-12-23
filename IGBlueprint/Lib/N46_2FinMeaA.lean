import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N34_5FinFra

/-!
# Node 46.2: the slit chart is unique

`Tame r f`: the normalized chart of the complement of an arc `r` which starts at `∞` and misses zero. An end of the arc
has one access (`ends`), so two such charts agree on the closed half-plane (`Tame.unique`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half extended_comp isRegion_half')
open IGBlueprint.Lib.N17_2Chart (aff aff_pt)

structure Tame (r : RawCurve) (f : SphereMap) : Prop where
  chart : ChordChart f (range r)ᶜ (r 0) (r 1)
  norm : ∃ z ∈ H, ‖z‖ = 1 ∧ f (pt z) = pt 0

theorem ofRaw_simple {r : RawCurve} (hr : Function.Injective r) : (Curve.ofRaw r).Simple := N4_5B.simple_ofRaw hr

theorem comp_range {r : RawCurve} (hr : Function.Injective r) : IsComp (range r)ᶜ (range r)ᶜ := by
  have h := N74_1Full.isConnected_compl_trace (ofRaw_simple hr)
  rw [N15_3G1Cut.trace_ofRaw] at h
  obtain ⟨z, hz⟩ := h.nonempty
  exact ⟨z, hz, (h.isPreconnected.connectedComponentIn hz).symm⟩

theorem T_symm_pt {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    T.symm (pt w) = pt (QuantumZipper.CA.cayleyInv w) ∧ QuantumZipper.CA.cayleyInv w ∈ H := by
  have h1 : QuantumZipper.CA.cayleyInv w ∈ H := InteractingSLE.isConformalBijection_cayleyInv.2.mapsTo hw
  refine ⟨?_, h1⟩
  have hne : w ≠ 1 := fun h => by subst h; simp at hw
  rw [Homeomorph.symm_apply_eq, T_pt (HydroBdry.mem_H_ne h1), QuantumZipper.CA.cayley_cayleyInv hne]

/-- The chart read on the disc. -/
theorem disc_ext {f : SphereMap} {U : Region} (hf : Extended f half U) : Extended (f ∘ T.symm) disc U := by
  refine extended_comp hf ?_ N34_5Fin.isRegion_disc' ?_
  · rw [← T_image_half, image_image]; simp
  · rintro z ⟨w, hw, he⟩
    obtain rfl : w = z := OnePoint.coe_injective he
    refine ⟨_, (T_symm_pt hw).1, ?_⟩
    have hd := (InteractingSLE.isConformalBijection_cayleyInv.1 w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact congrArg value (T_symm_pt hv).1

/-- **An end of the arc has one access.** -/
theorem ends {r : RawCurve} (hr : Function.Injective r) {f : SphereMap} (hf : Extended f half (range r)ᶜ)
    {e : unitInterval} (he : IsConnected (range r \ {r e})) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half)
    (h1 : f p = r e) (h2 : f q = r e) : p = q := by
  have hF : IsClosed (range r) := (isCompact_range r.continuous).isClosed
  have hle := SectorSeparation.accesses_le hF (comp_range hr) (disc_ext hf) (r e)
    (by rw [N20_2.componentsOf_eq_singleton he]; exact finite_singleton _)
  rw [N20_2.componentsOf_eq_singleton he, encard_singleton] at hle
  have hsub := Set.encard_le_one_iff_subsingleton.1 hle
  have key : ∀ {p : Sph}, p ∈ closure half → f p = r e → T p ∈ accesses (f ∘ T.symm) (r e) := fun {p} hp h => by
    refine ⟨?_, by rw [Function.comp_apply, T.symm_apply_apply]; exact h⟩
    have h3 : T p ∈ closure disc := by
      rw [← T_image_half, ← T.image_closure]; exact mem_image_of_mem T hp
    obtain ⟨z, hz, h4⟩ := SphereRiemann.closure_disc_subset h3
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h5 => ?_)), h4⟩
    have h6 : T p ∈ T '' half := by rw [T_image_half, ← h4]; exact ⟨z, mem_ball_zero_iff.2 h5, rfl⟩
    obtain ⟨p', hp', h7⟩ := h6
    rw [T.injective h7] at hp'
    have := hf.1.2.2.1.mapsTo hp'
    rw [h] at this
    exact this ⟨e, rfl⟩
  exact T.injective (hsub (key hp h1) (key hq h2))

theorem connected_first {r : RawCurve} (hr : Function.Injective r) : IsConnected (range r \ {r 0}) := by
  have : range r \ {r 0} = r '' Ioi 0 := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      exact ⟨t, lt_of_le_of_ne t.2.1 fun h0 => h (congrArg r (Subtype.ext h0).symm), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, fun h => (ne_of_gt ht) (hr h)⟩
  rw [this]
  refine ⟨⟨r 1, 1, (zero_lt_one : (0 : unitInterval) < 1), rfl⟩, (Set.ordConnected_Ioi.isPreconnected).image _ r.continuous.continuousOn⟩

theorem connected_last {r : RawCurve} (hr : Function.Injective r) : IsConnected (range r \ {r 1}) := by
  have : range r \ {r 1} = r '' Iio 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      exact ⟨t, lt_of_le_of_ne t.2.2 fun h0 => h (congrArg r (Subtype.ext h0)), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, fun h => (ne_of_lt ht) (hr h)⟩
  rw [this]
  refine ⟨⟨r 0, 0, (zero_lt_one : (0 : unitInterval) < 1), rfl⟩, (Set.ordConnected_Iio.isPreconnected).image _ r.continuous.continuousOn⟩

/-- **The normalized chart is unique.** -/
theorem Tame.unique {r : RawCurve} (hr : Function.Injective r) (h0 : r 0 = pole) {f g : SphereMap} (hf : Tame r f)
    (hg : Tame r g) : EqOn f g (closure half) := by
  have hp0 : pt 0 ∈ closure half := pt_mem_closure (by simp)
  have hpi : pole ∈ closure half := N17_2Chart.pole_mem
  have hU : pole ∉ (range r)ᶜ := fun h => h ⟨0, h0⟩
  obtain ⟨a, ha, h1⟩ := N13_1Fin.chord_unique hU hf.chart hg.chart
    (fun p hp h => ends hr hg.chart.1 (connected_first hr) hp hp0 h hg.chart.2.1)
    (fun p hp h => ends hr hg.chart.1 (connected_last hr) hp hpi h hg.chart.2.2)
  obtain ⟨z, hz, hz1, hz2⟩ := hf.norm
  obtain ⟨w, hw, hw1, hw2⟩ := hg.norm
  have hzi : 0 < z.im := hz
  have h2 : f (pt z) = g (pt ((a : ℂ) * z)) := by
    have := h1 (pt_mem_closure hzi.le)
    rw [Function.comp_apply, aff_pt] at this
    simpa using this
  have haz : (a : ℂ) * z ∈ H := by
    show 0 < ((a : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos ha hzi
  have h3 : pt ((a : ℂ) * z) = pt w := hg.chart.1.1.2.2.1.injOn ⟨_, haz, rfl⟩ ⟨_, hw, rfl⟩
    (h2.symm.trans (hz2.trans hw2.symm))
  have h4 : a = 1 := by
    have h6 : (a : ℂ) * z = w := OnePoint.coe_injective h3
    have h5 : ‖(a : ℂ) * z‖ = ‖w‖ := by rw [h6]
    rw [norm_mul, hz1, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le] at h5
    exact h5
  subst h4
  intro p hp
  rw [h1 hp, Function.comp_apply]
  congr 1
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact (aff_pt 1 0 z).trans (by simp [pt])

end IGBlueprint.Lib.N46_2Fin
