import IGBlueprint.Lib.N27_1ForcePersist
import IGBlueprint.Lib.N21_3CoherentContinuity
import IGBlueprint.Lib.N24_5J

/-! Node 27.1 (board draft, igc-c2): **angle nondegeneracy from one base time and the barrier.**

`ForcePersist` moves `ForceAtBase` forward along steps on which the separator angle `X` stays in
`(0, 2π)`. `AngleBase` turns `ForceAtBase` plus `η ≠ 0` into `X ∈ (0, 2π)`. What remains is the
barrier `BarrierOn e T`: if the force point is at the base on `[s, τ)`, it is still at the base
at `τ`. This is the Loewner fact that a boundary point is swallowed only when the tip reaches it.

`BarrierOn` is stated only up to a time `T`. In the self-touching range it fails after a touch:
the swallowed force point is then the tip, not the base. So it is meant on stretches where the
ray is injective, which the route already carries (RouteFresh, SimpleChain).

`interior_of_barrier` is a first-exit argument. If `X` is interior and the force point is at the
base at one time `s`, then on `[s, T]` the separator stays interior and the force point stays at
the base. Its inputs are the barrier, `η ≠ 0` (23.1 `ordinaryTo`) and admissibility of the ray. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceBarrier

/-- **The barrier up to `T`**: the force point stays at the base through any left limit. -/
def BarrierOn (e : PlaneRay) (T : ℝ) : Prop :=
  ∀ s τ : ℝ, s < τ → τ ≤ T → (∀ u ∈ Ico s τ, AngleBase.ForceAtBase e u) →
    AngleBase.ForceAtBase e τ

theorem continuous_U_of_admissible {e : PlaneRay} (he : e.admissible) : Continuous e.U :=
  continuous_iff_continuousAt.2 fun u =>
    ((he.2 (u + 1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem continuous_X_of_admissible {e : PlaneRay} (he : e.admissible) : Continuous e.X := by
  have hcut : Continuous e.cut := N21_3.continuous_cut_of_coherent
    (continuous_U_of_admissible he) (fun u => ((he.2 u).1.2.2.2 u le_rfl).1) (fun T => (he.2 T).2)
  have hX : e.X = fun t => fullTurn - e.cut t := by
    funext t
    show e.X t = fullTurn - (fullTurn - e.X t)
    ring
  rw [hX]
  exact continuous_const.sub hcut

/-- `ForceAtBase` at `u ≥ s` from `ForceAtBase` at `s` and an interior separator on `[s, u]`. -/
theorem forceAtBase_of_interior {e : PlaneRay} (he : e.admissible) (hg : e.generated) {s u : ℝ}
    (hsu : s ≤ u) (hX : ∀ v ∈ Icc s u, e.X v ∈ Ioo 0 fullTurn)
    (hb : AngleBase.ForceAtBase e s) : AngleBase.ForceAtBase e u := by
  have hT : ((u - s).toNNReal : ℝ) = u - s := Real.coe_toNNReal _ (sub_nonneg.2 hsu)
  have hsu' : s + (u - s) = u := by ring
  have hX' : ∀ v ∈ Icc s (s + ((u - s).toNNReal : ℝ)), e.X v ∈ Ioo 0 fullTurn := by
    rw [hT, hsu']
    exact hX
  have h := ForcePersist.forceAtBase_persist he (continuous_U_of_admissible he)
    (N24_5.step_of_generated hg s (u - s).toNNReal) hX' hb
  rwa [hT, hsu'] at h

/-- **Angle nondegeneracy on `[s, T]` from one base time and the barrier.** -/
theorem interior_of_barrier {e : PlaneRay} (he : e.admissible) (hg : e.generated) {s T : ℝ}
    (hXs : e.X s ∈ Ioo 0 fullTurn) (hb : AngleBase.ForceAtBase e s) (hbar : BarrierOn e T)
    (hη : ∀ u ∈ Icc s T, e.η u ≠ 0) :
    ∀ u ∈ Icc s T, e.X u ∈ Ioo 0 fullTurn ∧ AngleBase.ForceAtBase e u := by
  have hall : ∀ u ∈ Icc s T, e.X u ∈ Ioo 0 fullTurn := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨u₀, hu₀, hX₀⟩ := hcon
    set B : Set ℝ := Icc s T ∩ (e.X ⁻¹' Ioo 0 fullTurn)ᶜ with hBdef
    have hBc : IsClosed B :=
      isClosed_Icc.inter (isOpen_Ioo.preimage (continuous_X_of_admissible he)).isClosed_compl
    have hne : B.Nonempty := ⟨u₀, hu₀, hX₀⟩
    have hbdd : BddBelow B := ⟨s, fun x hx => hx.1.1⟩
    set τ := sInf B with hτdef
    have hτB : τ ∈ B := hBc.csInf_mem hne hbdd
    have hsτ : s < τ := lt_of_le_of_ne hτB.1.1 (fun h => hτB.2 (by rw [← h]; exact hXs))
    have hint : ∀ u ∈ Ico s τ, e.X u ∈ Ioo 0 fullTurn := by
      intro u hu
      by_contra hXu
      have huB : u ∈ B := ⟨⟨hu.1, hu.2.le.trans hτB.1.2⟩, hXu⟩
      exact absurd (csInf_le hbdd huB) (not_le.2 hu.2)
    have hfb : ∀ u ∈ Ico s τ, AngleBase.ForceAtBase e u := fun u hu =>
      forceAtBase_of_interior he hg hu.1 (fun v hv => hint v ⟨hv.1, lt_of_le_of_lt hv.2 hu.2⟩) hb
    have hFτ := hbar s τ hsτ hτB.1.2 hfb
    have hgeo := (hg τ).2.2.2 τ le_rfl
    have hXτ := AngleBase.angle_interior_of_base hgeo.2.1 hgeo.1 hFτ (hη τ hτB.1)
    exact hτB.2 hXτ
  intro u hu
  exact ⟨hall u hu, forceAtBase_of_interior he hg hu.1
    (fun v hv => hall v ⟨hv.1, hv.2.trans hu.2⟩) hb⟩

/-- **AngleInterior at the pre-exit stops from the barrier.** If every stop is at or after a base
time `s` where the separator is interior and the force point is at the base, then the barrier up
to the exit time and `η ≠ 0` there give angle nondegeneracy at all pre-exit stops: the
hypothesis `hX` of `CoverStop.stops_mem_event`. -/
theorem angleInterior_of_barrier {a : PlaneRay} (he : a.admissible) (hg : a.generated)
    {V : Window} {σ : ℕ → PlaneRay → ℝ} {s : ℝ} (hXs : a.X s ∈ Ioo 0 fullTurn)
    (hb : AngleBase.ForceAtBase a s) (hbar : BarrierOn a (a.exitTime V))
    (hη : ∀ u ∈ Icc s (a.exitTime V), a.η u ≠ 0) (hσ : ∀ n, s ≤ σ n a) :
    CoverStop.AngleInterior V σ a := by
  intro n hn
  exact (interior_of_barrier he hg hXs hb hbar hη (σ n a) ⟨hσ n, hn.le⟩).1

/-- The same with the `η ≠ 0` input from the 23.1 premise, `ordinaryTo` at the exit time. -/
theorem angleInterior_of_barrier_ordinary {a : PlaneRay} (he : a.admissible) (hg : a.generated)
    {V : Window} {σ : ℕ → PlaneRay → ℝ} {s : ℝ} (hXs : a.X s ∈ Ioo 0 fullTurn)
    (hb : AngleBase.ForceAtBase a s) (hbar : BarrierOn a (a.exitTime V))
    (hord : a.ordinaryTo (a.exitTime V)) (hσ : ∀ n, s ≤ σ n a) :
    CoverStop.AngleInterior V σ a :=
  angleInterior_of_barrier he hg hXs hb hbar
    (fun u hu => ForcePersist.eta_ne_zero_of_ordinary hord hu.2) hσ

/-- **Every pre-exit stop is in the cover event**, from the barrier, one base time and 23.1.
This is `CoverStop.stops_mem_event` with its hypothesis `AngleInterior` discharged. -/
theorem stops_mem_event_of_barrier {V U : Window} {cv : CapSelect.Cover}
    (hcv : CoverStop.Catches cv V U) {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc)
    (ρ : ℝ) (hVU : exitWindow V U) {σ : ℕ → PlaneRay → ℝ} {a : PlaneRay} (he : a.admissible)
    (hg : a.generated) (hc : a ∈ N20_0.planeCont) {s : ℝ} (hXs : a.X s ∈ Ioo 0 fullTurn)
    (hb : AngleBase.ForceAtBase a s) (hbar : BarrierOn a (a.exitTime V))
    (hord : a.ordinaryTo (a.exitTime V)) (hσ : ∀ n, s ≤ σ n a) (n : ℕ)
    (hs : σ n a < a.exitTime V) : RadStop.frz (σ n) a ∈ cv.event Gc ρ :=
  CoverStop.stops_mem_event hcv hGc ρ hVU hg hc
    (angleInterior_of_barrier_ordinary he hg hXs hb hbar hord hσ) n hs

/-- **Almost every pre-exit stop is in the cover event, under the exit law.** The `ordinaryTo`
input is clause 2 of the original 23.1 for `exitJoint p m V U` (passed here as `h23`). The barrier
and the base time are the named deterministic interfaces, required almost surely. -/
theorem ae_stops_mem_event {p : Seed} {m : ℂ → ℝ} {V U : Window} {cv : CapSelect.Cover}
    (hcv : CoverStop.Catches cv V U) {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc)
    (ρ : ℝ) (hVU : exitWindow V U) {σ : ℕ → PlaneRay → ℝ}
    (h23 : ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V))
    (hadm : ∀ᵐ x ∂exitJoint p m V U, x.1.admissible)
    (hgen : ∀ᵐ x ∂exitJoint p m V U, x.1.generated)
    (hpc : ∀ᵐ x ∂exitJoint p m V U, x.1 ∈ N20_0.planeCont)
    (hbase : ∀ᵐ x ∂exitJoint p m V U, ∃ s, x.1.X s ∈ Ioo 0 fullTurn ∧
      AngleBase.ForceAtBase x.1 s ∧ ∀ n, s ≤ σ n x.1)
    (hbar : ∀ᵐ x ∂exitJoint p m V U, BarrierOn x.1 (x.1.exitTime V)) :
    ∀ᵐ x ∂exitJoint p m V U, ∀ n, σ n x.1 < x.1.exitTime V →
      RadStop.frz (σ n) x.1 ∈ cv.event Gc ρ := by
  filter_upwards [h23, hadm, hgen, hpc, hbase, hbar] with x ho ha hg hc hb hB
  obtain ⟨s, hXs, hfb, hσ⟩ := hb
  exact fun n hn => stops_mem_event_of_barrier hcv hGc ρ hVU ha hg hc hXs hfb hB ho hσ n hn

end ForceBarrier

end IGBlueprint.Lib.N27_1
