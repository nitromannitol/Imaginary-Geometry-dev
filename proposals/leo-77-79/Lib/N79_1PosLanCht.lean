import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N77_3FinLight
import IGBlueprint.Lib.N77_3FinFirstAcc
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N4_1BVCluster

/-!
# Step 1a of 79.1, `LandStep`: charts of convex sets

`inj_sem`: a map of the closed half-plane onto the closure of a bounded convex set, conformal inside, is injective on the closed
half-plane. `inj_ext`: the same for a chart of a convex set in the right half-plane (turn it by a quarter).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem)
open IGBlueprint.Lib.N79_1Cross (continuous_pt pt_injective)

variable {f : SphereMap} {W : Set ℂ}

theorem isClosed_ball_image (z : ℂ) (r : ℝ) : IsClosed (pt '' closedBall z r) :=
  ((isCompact_closedBall z r).image continuous_pt).isClosed

/-- **Injectivity up to the boundary.** -/
theorem inj_sem (hf : Sem f) (himg : f '' half = pt '' W) (hW : Convex ℝ W) (hb : Bornology.IsBounded W)
    (hp : f pole ∉ f '' half) : InjOn f (closure half) := by
  intro x hx y hy hxy
  have h1 : f x ∈ pt '' closure W := by
    have h2 : f x ∈ closure (f '' half) := hf.cont.image_closure ⟨x, hx, rfl⟩
    rw [himg] at h2
    exact closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image continuous_pt).isClosed h2
  obtain ⟨z, hz, hzx⟩ := h1
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  set D : ℕ → Set Sph := fun n => pt '' (W ∩ ball z (r n)) with hD
  have hDs : ∀ n, D n ⊆ f '' half := fun n => by rw [himg]; exact image_mono inter_subset_left
  have hDc : ∀ n, IsPreconnected (D n) := fun n =>
    (hW.inter (convex_ball z _)).isPreconnected.image _ continuous_pt.continuousOn
  set S : ℕ → Set Sph := fun n => closure (half ∩ f ⁻¹' D n) with hS
  have hSc : ∀ n, IsConnected (S n) := fun n => by
    refine ⟨?_, (N77_3Fin.Sup.preimage_conn hf (hDc n) (hDs n)).closure⟩
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hz (r n) (hr0 n)
    obtain ⟨u, hu, e⟩ := hDs n ⟨w, ⟨hw, by rw [mem_ball, dist_comm]; exact hwd⟩, rfl⟩
    exact ⟨u, subset_closure ⟨hu, by rw [mem_preimage, e]; exact ⟨w, ⟨hw, by rw [mem_ball, dist_comm]; exact hwd⟩, rfl⟩⟩⟩
  have hSm : Antitone S := fun a b hab => closure_mono (inter_subset_inter_right _ (preimage_mono (image_mono
    (inter_subset_inter_right _ (ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)))))))
  have hC := IGBlueprint.Lib.N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure) hSm hSc
  have hmem : ∀ v ∈ closure half, f v = pt z → v ∈ ⋂ n, S n := fun v hv e => mem_iInter.2 fun n => by
    have : (𝓝[half] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
    have h3 : Tendsto f (𝓝[half] v) (𝓝 (pt z)) := by
      rw [← e]; exact ((hf.cont v hv).mono_left (nhdsWithin_mono v subset_closure))
    have h4 : ∀ᶠ u in 𝓝[half] v, f u ∈ pt '' ball z (r n) :=
      h3.eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self (hr0 n), rfl⟩)
    refine mem_closure_of_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds (s := half))) ?_
    filter_upwards [h4, self_mem_nhdsWithin] with u h5 h6
    refine ⟨h6, ?_⟩
    obtain ⟨w, hw, e1⟩ := h5
    obtain ⟨w', hw', e2⟩ := (himg ▸ (⟨u, h6, rfl⟩ : f u ∈ f '' half) : f u ∈ pt '' W)
    exact ⟨w, ⟨by rw [pt_injective (e1.trans e2.symm)]; exact hw', hw⟩, e1⟩
  refine N77_3Fin.Sup.light hf hp (p := pt z) hC.isPreconnected (fun v hv => ?_) (hmem x hx hzx.symm) (hmem y hy (hxy ▸ hzx.symm))
  have hvn := mem_iInter.1 hv
  have hvc : v ∈ closure half := closure_mono inter_subset_left (hvn 0)
  refine ⟨hvc, ?_⟩
  have h7 : ∀ n, f v ∈ pt '' closedBall z (r n) := fun n => by
    have h8 : f v ∈ closure (f '' (half ∩ f ⁻¹' D n)) :=
      ((hf.cont v hvc).mono (inter_subset_left.trans subset_closure)).mem_closure_image (hvn n)
    refine closure_minimal ?_ (isClosed_ball_image z (r n)) h8
    rintro _ ⟨u, ⟨-, w, hw, e⟩, rfl⟩
    exact ⟨w, ball_subset_closedBall hw.2, e⟩
  obtain ⟨w, -, e⟩ := h7 0
  have h9 : dist w z ≤ 0 := by
    refine ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (.of_forall fun n => ?_)
    obtain ⟨w', hw', e'⟩ := h7 n
    rw [← pt_injective (e'.trans e.symm)]; exact hw'
  rw [← e, dist_le_zero.1 h9]

/-- A quarter turn. -/
def quarter : SphereMap := atInfinity fun z => Complex.I * z

theorem quarter_pt (z : ℂ) : quarter (pt z) = pt (Complex.I * z) := rfl

theorem quarter_eq : quarter = (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).onePointCongr := by
  funext x
  induction x using OnePoint.rec <;> rfl

theorem inj_ext {x y : Sph} (hf : ChordChart f (pt '' W) x y) (hy : y ∉ pt '' W) (hW : Convex ℝ W) (hb : Bornology.IsBounded W)
    (hr : ∀ w ∈ W, 0 < w.re) : InjOn f (closure half) := by
  obtain ⟨⟨⟨-, -, hbij, -, hd⟩, hc⟩, -, h1⟩ := hf
  have hqc : Continuous quarter := by rw [quarter_eq]; exact Homeomorph.continuous _
  have hqi : Function.Injective quarter := by rw [quarter_eq]; exact Homeomorph.injective _
  have fin : ∀ z ∈ H, ∃ w ∈ W, f (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (mem_half.2 hz)
    exact ⟨w, hw, e.symm⟩
  have hs : Sem (quarter ∘ f) := by
    refine ⟨hqc.comp_continuousOn hc, fun a ha b hb h => hbij.injOn ha hb (hqi h), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, e⟩ := fin z hz
      show quarter (f (pt z)) ∈ half
      rw [e, quarter_pt]
      exact mem_half.2 (by simpa using hr w hw)
    · have h2 : DifferentiableOn ℂ (fun z => Complex.I * localCoord f z) H := fun z hz => by
        obtain ⟨w, hw, e⟩ := fin z hz
        exact ((hd z (mem_half.2 hz) (by rw [e]; exact OnePoint.coe_ne_infty _)).const_mul _).differentiableWithinAt
      refine h2.congr fun z hz => ?_
      obtain ⟨w, hw, e⟩ := fin z hz
      show value (quarter (f (pt z))) = Complex.I * value (f (pt z))
      rw [e]; rfl
  have himg : (quarter ∘ f) '' half = pt '' ((fun z => Complex.I * z) '' W) := by
    rw [image_comp, hbij.image_eq, image_image, image_image]; rfl
  have hW' : Convex ℝ ((fun z => Complex.I * z) '' W) := hW.linear_image ((LinearMap.mulLeft ℂ Complex.I).restrictScalars ℝ)
  have hb' : Bornology.IsBounded ((fun z => Complex.I * z) '' W) := by
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa using hR z hz
  have hp : (quarter ∘ f) pole ∉ (quarter ∘ f) '' half := by
    rintro ⟨u, hu, e⟩
    exact hy (by rw [← h1, ← hqi e]; exact hbij.mapsTo hu)
  intro a ha b hb h
  exact inj_sem hs himg hW' hb' hp ha hb (congrArg quarter h)

end IGBlueprint.Lib.N79_1PosLan
