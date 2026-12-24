import IGBlueprint.Lib.N78_MzlDns
import IGBlueprint.Lib.N78_MzlCrv

/-!
# Node 78.1, `cx_mass`, `HeldPart`: the clocks of the held line

`Hln`: the observed held line `M` is the seed line `A` read by the map `f` of the lens, and then a curve `T` on the held path `Hd`. `Hln.clock`: one strict clock `g` of the seed line, with its inverse `ρ`.
`tail_time`: the tail runs forwards along the held path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mzl (mono_cont part_time)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk)

attribute [-instance] IGBlueprint.curveTopology

/-- The held line `M`: the seed line `A` in the lens and the tail `T` on the held path. -/
structure Hln (f : SphereMap) (A T M : Curve) (Hd : Set Sph) : Prop where
  cont : ContinuousOn f (closure half)
  shut : A.trace ⊆ closure half
  inner : ∀ v ∈ Ico (0 : ℝ) 1, A.run v ∈ half
  eq : M = (A.map f).join T
  link : (A.map f).finish = T.start
  into : ∀ z ∈ half, f z ∉ Hd
  inj : InjOn f half
  tail : T.trace ⊆ Hd
  ends : M.start ≠ M.finish
  last : f (A.run 1) ≠ M.finish

variable {f : SphereMap} {A T M : Curve} {Hd : Set Sph}

/-- **The clock of the held line.** -/
theorem Hln.clock (h : Hln f A T M Hd) : ∃ (θ : ℝ) (g : ℝ → ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧ StrictMonoOn g (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 θ) ∧
    (∀ v ∈ Icc 0 θ, ∃ u ∈ Icc (0 : ℝ) 1, g u = v) ∧ (∀ u ∈ Icc (0 : ℝ) 1, f (A.run u) = M.run (g u)) ∧ (∀ v ∈ Icc θ 1, M.run v ∈ Hd) ∧ M.part θ 1 = T ∧ g 1 = θ := by
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split h.link
  rw [← h.eq] at e1 e2
  have hT : ∀ v ∈ Icc θ 1, M.run v ∈ Hd := fun v hv => by
    refine h.tail ?_
    rw [← e2, N47_3Fin.trace_part M hθ.1 hθ.2 le_rfl]; exact mem_image_of_mem _ hv
  have h0 : 0 < θ := by
    refine lt_of_le_of_ne hθ.1 fun h0 => ?_
    obtain ⟨φ, f1, f2, f3, f4, f5, -⟩ := N78_MxpB.ThroughMap.map_clock (h.cont.mono h.shut)
    have hv1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : f (A.run 0) ∈ (M.part 0 θ).trace := by
      rw [e1, ← f5 0 hv1]; exact ⟨_, f2 hv1, rfl⟩
    rw [N47_3Fin.trace_part M le_rfl hθ.1 hθ.2, ← h0, Icc_self, image_singleton] at h1
    have h2 : f (A.run 0) ∈ Hd := by rw [h1]; exact hT 0 ⟨h0.ge, zero_le_one⟩
    exact h.into _ (h.inner 0 ⟨le_rfl, zero_lt_one⟩) h2
  obtain ⟨g, g1, g2, g3, g4⟩ := N78_Mza.exists_time h.ends (h.cont.mono h.shut) le_rfl h0 hθ.2 e1.symm
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have g5 : g 1 = θ := by
    obtain ⟨u, hu, e⟩ := g3 θ ⟨h0.le, le_rfl⟩
    exact le_antisymm (g2 h11).2 (e ▸ g1 hu h11 hu.2)
  have hlt : θ < 1 := by
    refine lt_of_le_of_ne hθ.2 fun he => h.last ?_
    rw [g4 1 h11, g5, he]; rfl
  have hA : A.start ≠ A.finish := fun he => by
    have h1 : A.run 1 ∈ half := by
      have : A.run 0 = A.run 1 := he
      rw [← this]; exact h.inner 0 ⟨le_rfl, zero_lt_one⟩
    refine h.into _ h1 ?_
    rw [g4 1 h11, g5]; exact hT θ ⟨le_rfl, hlt.le⟩
  have gs : StrictMonoOn g (Icc 0 1) := fun a ha b hb hab => by
    refine lt_of_le_of_ne (g1 ha hb hab.le) fun he => ?_
    set b' := (a + b) / 2 with hb'
    have b1 : a < b' := by rw [hb']; linarith
    have b2 : b' < b := by rw [hb']; linarith
    have hs : Icc a b' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 (b2.le.trans hb.2)
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hA ha.1 b1 (b2.le.trans hb.2)
    have r1 : r < 1 := (hr.2.trans_lt b2).trans_le hb.2
    refine hr' (h.inj (h.inner r ⟨(hs hr).1, r1⟩) (h.inner a ⟨ha.1, hab.trans_le hb.2⟩) ?_)
    rw [g4 r (hs hr), g4 a ha]
    exact congrArg M.run (le_antisymm ((g1 (hs hr) hb (hr.2.trans b2.le)).trans he.ge) (g1 ha (hs hr) hr.1))
  exact ⟨θ, g, ⟨h0, hlt⟩, gs, mono_cont gs g2 g3, g2, g3, g4, hT, e2, g5⟩

/-- A monotone clock onto an interval is continuous. -/
theorem mono_cont' {f : ℝ → ℝ} {a b c d : ℝ} (hm : MonotoneOn f (Icc a b)) (hf : MapsTo f (Icc a b) (Icc c d)) (hs : ∀ v ∈ Icc c d, ∃ u ∈ Icc a b, f u = v) :
    ContinuousOn f (Icc a b) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h1 : Monotone (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun x y hxy => hm x.2 y.2 hxy
  have h2 : Function.Surjective (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun y => by
    obtain ⟨x, hx, e⟩ := hs y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- The inverse of a strict clock. -/
theorem inv_clock {g : ℝ → ℝ} {a b c d : ℝ} (hm : StrictMonoOn g (Icc a b)) (hf : MapsTo g (Icc a b) (Icc c d)) (hs : ∀ v ∈ Icc c d, ∃ u ∈ Icc a b, g u = v) :
    ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Icc c d) ∧ ContinuousOn ρ (Icc c d) ∧ (∀ v ∈ Icc c d, ρ v ∈ Icc a b ∧ g (ρ v) = v) ∧ ∀ u ∈ Icc a b, ρ (g u) = u := by
  choose! ρ hρ hρ' using hs
  have h1 : StrictMonoOn ρ (Icc c d) := fun v hv w hw hvw => by
    rw [← hm.lt_iff_lt (hρ v hv) (hρ w hw), hρ' v hv, hρ' w hw]; exact hvw
  have h2 : ∀ u ∈ Icc a b, ρ (g u) = u := fun u hu => hm.injOn (hρ _ (hf hu)) hu (hρ' _ (hf hu))
  exact ⟨ρ, h1, mono_cont h1 (fun v hv => hρ v hv) (fun u hu => ⟨g u, hf hu, h2 u hu⟩), fun v hv => ⟨hρ v hv, hρ' v hv⟩, h2⟩

/-- **The tail runs forwards along the held path.** -/
theorem tail_time {X : Curve} {a : Passage} {φ ψ : ℝ → ℝ} (hc : Clk X a φ ψ) (hX : X.start ≠ X.finish) (hM : M.start ≠ M.finish) {θ r : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (h : M.part θ 1 = X.part r 1) : ∃ ζ : ℝ → ℝ, MonotoneOn ζ (Icc θ 1) ∧ ContinuousOn ζ (Icc θ 1) ∧ ∀ v ∈ Icc θ 1, ζ v ∈ Icc (0 : ℝ) 1 ∧ ex a (ζ v) = M.run v := by
  obtain ⟨g, g1, g2, g3, g4⟩ := part_time hX hr.1 hr.2 le_rfl
  obtain ⟨k, k1, k2, k3, k4⟩ := part_time hM hθ.1 hθ.2 le_rfl
  have hMv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, u < w → k u < k w := fun u hu w hw huw => by
    refine lt_of_le_of_ne (k1 hu hw huw.le) fun he => ?_
    have hn : (M.part θ 1).Nontrivial := by
      obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hM hθ.1 hθ.2 le_rfl
      show ((M.part θ 1).trace).Nontrivial
      rw [N47_3Fin.trace_part M hθ.1 hθ.2.le le_rfl]
      exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨θ, ⟨le_rfl, hθ.2.le⟩, rfl⟩, hr'⟩
    obtain ⟨x, hx, hne⟩ := N27_5.rep_no_constant hn ⟨u, hu⟩ ⟨w, hw⟩ huw
    have hxI := x.2
    refine hne ?_
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, k4 x hxI, k4 u hu]
    exact congrArg M.run (le_antisymm ((k1 hxI hw hx.2).trans he.ge) (k1 hu hxI hx.1))
  obtain ⟨ρ, r1, r2, r3, -⟩ := inv_clock (g := k) (fun u hu w hw huw => hMv u hu w hw huw) k2 k3
  have hgI : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hr.1.trans (g2 hu).1, (g2 hu).2⟩
  have hψ : MonotoneOn ψ (Icc 0 1) := fun s hs t ht hst => by
    by_contra hn
    have := hc.mono (hc.mψ ht) (hc.mψ hs) (not_le.1 hn)
    rw [hc.φψ t ht, hc.φψ s hs] at this
    exact absurd hst (not_le.2 this)
  refine ⟨fun v => ψ (g (ρ v)), fun v hv w hw hvw => hψ (hgI _ (r3 v hv).1) (hgI _ (r3 w hw).1) (g1 (r3 v hv).1 (r3 w hw).1 (r1.monotoneOn hv hw hvw)),
    (hc.cψ.comp (mono_cont' g1 g2 g3) hgI).comp r2 fun v hv => (r3 v hv).1, fun v hv => ⟨hc.mψ (hgI _ (r3 v hv).1), ?_⟩⟩
  rw [← hc.run _ (hc.mψ (hgI _ (r3 v hv).1)), hc.φψ _ (hgI _ (r3 v hv).1), ← g4 _ (r3 v hv).1, ← h, k4 _ (r3 v hv).1, (r3 v hv).2]

end IGBlueprint.Lib.N78_Mzc
