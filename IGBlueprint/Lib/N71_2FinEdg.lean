import IGBlueprint.Lib.N71_2FinLaw
import IGBlueprint.Lib.N49_3FinStr
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N44_2FinCrv

/-!
# Node 71.2: the capacity clock to a real target

`par_map`: a Möbius map of the half-plane which fixes zero carries the clock of a path. `ae_edge`: the path of the field to the real target `e ≠ 0` has
the clock which is the capacity seen from `e` (the map `targetMap (-e)` sends `e` to infinity). Node 35.3 is not used here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv)
open IGBlueprint.Lib.N16_1Fin (Mob)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

variable {S R : SphereMap} {B X : Curve}

theorem mob_cl (hS : Mob S) : MapsTo S (closure half) (closure half) := fun _ hx =>
  closure_mono hS.half.image_eq.subset (image_closure_subset_closure_image hS.cont (mem_image_of_mem S hx))

theorem sv_map (hS : Mob S) {C : Set Sph} (hC : C ⊆ closure half) {u : Sph} (hu : u ∈ closure half) : Sv (S '' C) (S u) = S '' Sv C u := by
  have h := N36_2Fin.Phy.active_map hS.cont.continuousOn hS.bij.injective.injOn hC hu
  rwa [hS.half.image_eq] at h

theorem map_clock (hS : Continuous S) (X : Curve) : ∃ φ, Clocked (X.map S) (S ∘ X.run) φ :=
  clocked_fun (hS.comp (N17_2Window.continuous_run X)).continuousOn

theorem past_map {φ : ℝ → ℝ} (h : Clocked (X.map S) (S ∘ X.run) φ) {s : ℝ} (hs : s ∈ I) : Past (X.map S) (φ s) = S '' Past X s := by
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 := h.image z0 hs hs.1
  have h2 := h.image' z0 hs
  rw [N36_2Fin.Phy.clock_zero h] at h1 h2
  exact (subset_antisymm h1 h2).trans (image_comp _ _ _)

/-- The image of an initial part. -/
theorem Nc.map (h : Nc B) (hR : Mob R) (h0 : R (pt 0) = pt 0) : Nc (B.map R) := by
  have ht : (B.map R).trace = R '' B.trace := N7_1C.trace_map B hR.cont
  obtain ⟨φ, hφ⟩ := map_clock hR.cont B
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_, h.dns.imp (fun e => ?_) fun hd r hr => ?_⟩
  · have h1 := hφ.run 0 z0
    rw [N36_2Fin.Phy.clock_zero hφ] at h1
    exact h1.trans ((congrArg R h.start).trans h0)
  · rw [ht]; rintro _ ⟨x, hx, rfl⟩; exact mob_cl hR (h.sub hx)
  · rw [ht, e, image_singleton, h0]
  · obtain ⟨s, hs, rfl⟩ := hφ.surj hr
    have h1 : ContinuousWithinAt φ {t | t ∈ I ∧ B.run t ∈ half} s := (clock_cont hφ s hs).mono fun t ht => ht.1
    refine closure_mono ?_ (h1.mem_closure_image (hd hs))
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hφ.maps ht.1, ?_⟩
    rw [hφ.run t ht.1]; exact hR.half.mapsTo ht.2

/-- **A Möbius map carries the clock.** -/
theorem par_map {V : Curve → ℝ} {u : Sph} {τ : ℝ → ℝ} {m : ℝ} (h : Par V u X τ m) (hu : u ∈ closure half) (hX : X.trace ⊆ closure half)
    (hS : Mob S) (hR : Mob R) (hS0 : S (pt 0) = pt 0) (hR0 : R (pt 0) = pt 0) (hRS : ∀ x, R (S x) = x) :
    ∃ τ', Par (fun A => V (A.map R)) (S u) (X.map S) τ' m := by
  obtain ⟨φ, hφ⟩ := map_clock hS.cont X
  have hτ : ∀ s, 0 ≤ s → τ s ∈ Ico (0 : ℝ) 1 := fun s hs => h.img ▸ mem_image_of_mem τ hs
  have hτI : ∀ s, 0 ≤ s → τ s ∈ I := fun s hs => Ico_subset_Icc_self (hτ s hs)
  have hPs : ∀ s ∈ I, Past X s ⊆ closure half := fun s hs => by
    rintro _ ⟨r, hr, rfl⟩; exact hX ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, rfl⟩
  have hinj : ∀ s t, 0 ≤ s → 0 ≤ t → Past X (τ s) = Past X (τ t) → s = t := fun s t hs ht e => by
    obtain ⟨B, h1, h2, h3⟩ := h.cut s hs
    have h4 := h.val s hs B h1 h2 h3
    have h5 := h.val t ht B h1 h2 (h3.trans (by rw [e]))
    linarith
  have hφ1 : ∀ s, 0 ≤ s → φ (τ s) < 1 := fun s hs => by
    refine lt_of_le_of_ne (hφ.maps (hτI s hs)).2 fun e => ?_
    have hs' : (0 : ℝ) ≤ s + 1 := by linarith
    have h1 : φ (τ (s + 1)) = φ (τ s) := le_antisymm (e ▸ (hφ.maps (hτI _ hs')).2)
      (hφ.mono (hτI s hs) (hτI _ hs') (h.mono hs hs' (by linarith)))
    have h2 := past_map hφ (hτI s hs)
    have h3 := past_map hφ (hτI _ hs')
    rw [h1, h2] at h3
    have := hinj s (s + 1) hs hs' (hS.bij.injective.image_injective h3)
    linarith
  refine ⟨fun s => φ (τ s), ⟨fun s hs t ht hst => hφ.mono (hτI s hs) (hτI t ht) (h.mono hs ht hst), ?_, ?_, ?_, ?_⟩⟩
  · refine subset_antisymm ?_ fun r hr => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨(hφ.maps (hτI s hs)).1, hφ1 s hs⟩
    · obtain ⟨q, hq, rfl⟩ := hφ.surj ⟨hr.1, hr.2.le⟩
      have hq1 : q < 1 := lt_of_le_of_ne hq.2 fun e => by
        rw [e, N33_1FinHo.clock_one hφ] at hr; exact lt_irrefl _ hr.2
      obtain ⟨s, hs, e⟩ := h.img.ge ⟨hq.1, hq1⟩
      exact ⟨s, hs, by simp only [e]⟩
  · obtain ⟨N, Z, hN, hZH, hZ, ht⟩ := h.tips
    have hloc : ∀ z ∈ H, S (pt z) = pt (localCoord S z) := fun z hz =>
      (N16_1Fin.pt_value_half (hS.half.mapsTo ⟨z, hz, rfl⟩)).symm
    refine ⟨N, localCoord S '' Z, hN, ?_, null_image' (fun z hz => (hS.hol z hz).differentiableWithinAt) hZH hZ, fun s hs hsN => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, e⟩ := hS.half.mapsTo ⟨z, hZH hz, rfl⟩
      rw [hloc z (hZH hz)] at e
      exact OnePoint.coe_injective e ▸ hw
    · obtain ⟨z, hz, e⟩ := ht s hs hsN
      refine ⟨_, mem_image_of_mem _ hz, ?_⟩
      rw [← hloc z (hZH hz), e]
      exact (hφ.run _ (hτI s hs)).symm
  · intro s hs B hB huB hsv
    have ht : (B.map R).trace = R '' B.trace := N7_1C.trace_map B hR.cont
    refine h.val s hs _ (hB.map hR hR0) ?_ ?_
    · rw [ht]; rintro ⟨x, hx, e⟩
      refine huB ?_
      have : x = S u := hR.bij.injective (e.trans (hRS u).symm)
      exact this ▸ hx
    · have h1 := sv_map hR hB.sub (mob_cl hS hu)
      rw [hRS] at h1
      rw [ht, h1, hsv, past_map hφ (hτI s hs), sv_map hS (hPs _ (hτI s hs)) hu, ← image_comp]
      rw [show R ∘ S = id from funext hRS, image_id]
  · intro s hs
    obtain ⟨B, h1, h2, h3⟩ := h.cut s hs
    have ht : (B.map S).trace = S '' B.trace := N7_1C.trace_map B hS.cont
    refine ⟨B.map S, h1.map hS hS0, ?_, ?_⟩
    · rw [ht]; rintro ⟨x, hx, e⟩; exact h2 (hS.bij.injective e ▸ hx)
    · rw [ht, past_map hφ (hτI s hs), sv_map hS h1.sub hu, sv_map hS (hPs _ (hτI s hs)) hu, h3]

/-- **The path to a real target has the capacity clock.** -/
theorem ae_edge (hTip : TipStep.{0}) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.branching K) {e : ℝ} (he : e ≠ 0) :
    ∀ᵐ h ∂w.field K, ∃ τ, Par (fun A => capV (A.map (targetMap (-e)))) (realPt e) (boundaryTarget K w e h) τ 0 := by
  have hK0 : 0 < K := by linarith
  have hleg : (w.retarget K e).legal := N35_3.sums35 K w hK hw e he
  have h1 := (ae_pole hTip hK hleg).and (N57_1Fin.of_graph (p := fun c => c.trace ⊆ closure half) hK0 hleg.1
    (N15_6.fieldGraph_graphPath hK0 hleg.1) (N3_2.ae_trace hK0 hleg.1))
  rw [← N49_3Fin.target_law hK0 hw.1.1 he] at h1
  have h2 := ae_of_ae_map (N33_1FinBd.measurable_targetField (K := K) he).aemeasurable h1
  have he' : -e ≠ 0 := neg_ne_zero.2 he
  filter_upwards [h2] with h ⟨⟨τ, h3⟩, h4⟩
  exact par_map h3 N1_1.pole_mem_closure_half h4 (N33_1FinBd.mob_target he) (N33_1FinBd.mob_target he') (N51_3Fin.target_zero he)
    (N51_3Fin.target_zero he') (N44_2Fin.targ_inv he)

end IGBlueprint.Lib.N71_2Fin
