import IGBlueprint.Lib.N78_PlaneAccess
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N24_5K

/-! The first path after its cut satisfies the two local hypotheses of `lift_closed`: its free times
are dense, and its free part is locally connected at every time (lem:singlestub). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FirstAccess

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_CutMap (stubFill)
open IGBlueprint.Lib.N78_RingLift (freeTimes)

/-- The capacity parametrisation of a lifted path is the exponential of its line. -/
theorem coord_eta {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A) :
    ∃ c : ℝ ≃o ℝ, ∀ t, (coordinateRay A).η t = exp (a.pos (c t)) := by
  obtain ⟨e, c, hB, -, h2, h3⟩ := stub_of_lift hc hA
  obtain ⟨g, t, p, -⟩ := hB.chosen h3
  have he : (coordinateRay A).η = e.η :=
    IGBlueprint.Lib.N24_5.eta_eq_of_path (e := coordinateRay A) g hB.gen t hB.top (p.trans h3.symm)
  exact ⟨c, fun t => by rw [he, h2]⟩

theorem first_access {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A)
    (hg : stubGeometry A) (s : ℝ) {M : OuterObservation} (hR : IsOpen M.region) {t₁ t₂ : ℝ}
    (h1 : (coordinateRay A).capTime A s = t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1) {γ : ℝ → Sph}
    (hγ : ∀ t, γ t = A.run (t₁ + (t₂ - t₁) * t)) (hin : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ M.region) :
    Icc (0:ℝ) 1 ⊆ closure (freeTimes M (orderedPrefix A s) γ) ∧
      ∀ u ∈ Ico (0:ℝ) 1, ∀ N ∈ 𝓝 (γ u),
        ∃ C ⊆ N ∩ (M.region \ stubFill (orderedPrefix A s)), IsPreconnected C ∧
          ∀ᶠ t in 𝓝[freeTimes M (orderedPrefix A s) γ] u, γ t ∈ C := by
  have hd : Ico (0:ℝ) 1 ⊆ closure (freeTimes M (orderedPrefix A s) γ) := by
    intro u hu
    have h := IGBlueprint.Lib.N78_FreeTimes.dense_free hg s h1 h12 h2 (Ico_subset_Icc_self hu)
    have h' := isOpen_Iio.inter_closure ⟨(hu.2 : u ∈ Iio (1:ℝ)), h⟩
    refine closure_mono ?_ h'
    rintro t ⟨ht1, ht0, hcomp⟩
    rw [← hγ] at hcomp
    exact ⟨ht0, hin t ⟨ht0.1, ht1⟩, fun hfill => hfill hcomp⟩
  have hd' : Icc (0:ℝ) 1 ⊆ closure (freeTimes M (orderedPrefix A s) γ) := by
    rw [← closure_Ico (zero_ne_one' ℝ)]
    exact closure_minimal hd isClosed_closure
  refine ⟨hd', fun u hu N hN => ?_⟩
  obtain ⟨c, hη⟩ := coord_eta hc hA
  have hgen : (coordinateRay A).generated := hg.2.1
  have hmono : StrictMono ((coordinateRay A).capTime A) := hg.2.2.2.1
  set κ := (coordinateRay A).capTime A with hκ
  set v : ℝ → ℝ := fun t => t₁ + (t₂ - t₁) * t with hv
  have ht₁ : 0 < t₁ := h1 ▸ IGBlueprint.Lib.N78_FreeTimes.capTime_pos hg s
  have hv01 : ∀ t, 0 ≤ t → t < 1 → v t ∈ Ioo (0:ℝ) 1 := by
    intro t ht0 ht1
    have hd0 : 0 < t₂ - t₁ := sub_pos.2 h12
    have h3 : (t₂ - t₁) * t < t₂ - t₁ := by nlinarith
    exact ⟨add_pos_of_pos_of_nonneg ht₁ (mul_nonneg hd0.le ht0), by simp only [hv]; linarith⟩
  set inv : ℝ → ℝ := Function.invFun κ with hinv
  have hκinv : ∀ w ∈ Ioo (0:ℝ) 1, κ (inv w) = w := fun w hw =>
    Function.invFun_eq (IGBlueprint.Lib.N78_FreeTimes.capTime_surj hg hw)
  have hrun : ∀ t, 0 ≤ t → t < 1 → γ t = pt (exp (a.pos (c (inv (v t))))) := by
    intro t ht0 ht1
    rw [hγ, ← hη, ← IGBlueprint.Lib.N78_TipFacts.run_capTime hg, ← hκ, hκinv _ (hv01 t ht0 ht1)]
  have hu0 := hv01 u hu.1 hu.2
  have hτ : c s ≤ c (inv (v u)) := by
    refine c.monotone (hmono.le_iff_le.1 ?_)
    rw [hκinv _ hu0, h1]
    exact le_add_of_nonneg_right (mul_nonneg (sub_pos.2 h12).le hu.1)
  have htr : (orderedPrefix A s).trace = pt '' insert 0 (exp '' (a.pos '' Iic (c s))) := by
    have h3 : (coordinateRay A).η '' Iic s = exp '' (a.pos '' Iic (c s)) := by
      rw [← c.image_Iic, image_image, image_image]
      exact image_congr fun t _ => hη t
    rw [show orderedPrefix A s = (coordinateRay A).prefixTo s from rfl,
      IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hgen s, PlaneRay.trace, h3]
  have hinvc : Tendsto (fun t => inv (v t)) (𝓝 u) (𝓝 (inv (v u))) := by
    have hvc : Tendsto v (𝓝 u) (𝓝 (v u)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto u
    have h01 : ∀ᶠ t in 𝓝 u, v t ∈ Ioo (0:ℝ) 1 := hvc.eventually (isOpen_Ioo.mem_nhds hu0)
    rw [tendsto_order]
    constructor
    · intro b hb
      have h4 : κ b < v u := by rw [← hκinv _ hu0]; exact hmono hb
      filter_upwards [hvc.eventually (lt_mem_nhds h4), h01] with t ht ht'
      rw [← hκinv _ ht'] at ht
      exact hmono.lt_iff_lt.1 ht
    · intro b hb
      have h4 : v u < κ b := by rw [← hκinv _ hu0]; exact hmono hb
      filter_upwards [hvc.eventually (gt_mem_nhds h4), h01] with t ht ht'
      rw [← hκinv _ ht'] at ht
      exact hmono.lt_iff_lt.1 ht
  refine IGBlueprint.Lib.N78_PlaneAccess.stub_loc hc hτ hR (hin u hu) htr (hrun u hu.1 hu.2)
    (fun t => c (inv (v t))) ?_ ?_ (hd hu) hN
  · exact (c.toHomeomorph.continuous.tendsto _).comp (hinvc.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)] with t ht ht1
    exact hrun t ht.1.1 ht1

#print axioms first_access
end IGBlueprint.Lib.N78_FirstAccess
