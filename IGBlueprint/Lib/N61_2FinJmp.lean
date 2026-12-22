import IGBlueprint.Lib.N61_2FinCha
import IGBlueprint.Lib.N47_2FinAsm
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N60_1FinPlc
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N7_4FinLMA
import IGBlueprint.Lib.N57_1Fin

/-!
# Node 61.2: `JumpStep`

A jump of the radial path is a jump of the chord which shares its beginning; the chord has no jump to a given null set (61.1).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole dom0 exists_seen Seen roundIn_pt roundIn_pole roundIn_zero)

variable {r : Radial}

theorem isOpen_disc : IsOpen disc := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem arcW_eq (r : Radial) (T : ℝ≥0) : arcW r.W T = r.arc T := rfl

/-- The available component is the component of the target. -/
theorem free_of_tog (hR : Whole r) {T : ℝ≥0} {y : ℂ} (hy : y ∈ circle) (h : availableTogether disc (pt 0) (pt y) (r.arc T) 1) :
    y ∈ circle \ r.trace T ∧ y ∈ closure (dom0 r T) := by
  obtain ⟨h0, h1, C, hC, h0C, h1C⟩ := h
  rw [N1_1.part_zero_one, hR.arc_trace] at h0 h1 hC
  have hy' : y ∉ r.trace T := fun h => h1 (mem_image_of_mem _ h)
  refine ⟨⟨hy, hy'⟩, ?_⟩
  have hset : disc \ pt '' r.trace T = pt '' (D \ r.trace T) := (image_sdiff OnePoint.coe_injective _ _).symm
  have hcl : IsClosed (pt '' r.trace T) := by rw [← hR.arc_trace]; exact N9_8.isClosed_trace _
  have h2 : pt 0 ∈ disc \ pt '' r.trace T := ⟨⟨0, Metric.mem_ball_self one_pos, rfl⟩, h0⟩
  have h3 : pt 0 ∈ C := N60_1Fin.comp_rel (isOpen_disc.sdiff hcl) hC ⟨h0C, h2⟩
  have hCe : C = pt '' dom0 r T := by
    obtain ⟨z, hz, rfl⟩ := hC
    rw [connectedComponentIn_eq h3, hset]
    exact (HydroTrack.pt_image_connectedComponentIn _ _).symm
  rw [hCe] at h1C
  exact (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (dom0 r T)).symm ▸ h1C

/-- **A jump of a prefix of the image is a jump of the curve.** -/
theorem skip_back {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) {τ : ℝ} (hτ : τ ∈ unitInterval) {w₀ g : ℝ} {φ : ℝ → ℝ}
    (hf : Par f w₀ g φ) {M : Set Sph} (hO : Over ((c.map f).part 0 τ) w₀ g M) :
    ∃ s t x, c.skips s t x ∧ f (realPt x) = ((c.map f).part 0 τ).finish ∧ ∀ z ∈ M, z ≠ f (realPt x) := by
  obtain ⟨σ, hσ⟩ := exists_seen (hf.cts.mono hc) (hf.inj.mono hc)
  set A := (c.map f).part 0 τ with hA
  have hrun : ∀ s ∈ unitInterval, A.run s = (c.map f).run (τ * s) := fun s hs => N1_1.part_run _ hτ hs
  have hcm : ∀ s ∈ unitInterval, c.run s ∈ closure half := fun s hs => hc (N47_2Fin.run_mem c hs)
  have htr : (c.map f).trace ⊆ closure disc := by
    rw [hσ.trace, ← hf.img]; exact image_mono hc
  have hAt : A.trace ⊆ closure disc := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hrun s hs]
    exact htr (N47_2Fin.run_mem _ ⟨mul_nonneg hτ.1 hs.1, (mul_le_of_le_one_left hs.1 hτ.2).trans hs.2⟩)
  obtain ⟨σ', hσ'⟩ := hf.seen hAt
  obtain ⟨s, x, ⟨-, h2, h3, y, hy, hv⟩, hM⟩ := (hf.over_iff hAt).2 hO
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, rfl⟩ := hσ.surj hτ
  have hAf : A.finish = f (c.run t) := by
    show A.run 1 = _
    rw [hrun 1 h1, mul_one, hσ.run t ht]
  have hx : c.run t = realPt x := by
    rw [← h2]
    show _ = (A.map _).finish
    rw [hσ'.finish, hAf, hf.left (hcm t ht)]
  have hsub : ∀ z ∈ c.run '' Ico 0 t, z ∈ (A.map (InverseOn f (closure half))).run '' Ico 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have hvm : v ∈ unitInterval := ⟨hv.1, hv.2.le.trans ht.2⟩
    have hlt := hσ.mono hvm ht hv.2
    have h0 := (hσ.mem hvm).1
    have hpos : 0 < σ t := h0.trans_lt hlt
    rw [image_Ico hσ']
    refine ⟨A.run (σ v / σ t), ⟨_, ⟨div_nonneg h0 hpos.le, (div_lt_one hpos).2 hlt⟩, rfl⟩, ?_⟩
    rw [hrun _ ⟨div_nonneg h0 hpos.le, ((div_lt_one hpos).2 hlt).le⟩, mul_div_cancel₀ _ hpos.ne', hσ.run v hvm, hf.left (hcm v hvm)]
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    subst h
    have h4 : (A.map (InverseOn f (closure half))).run 0 = realPt x := by
      rw [← hσ'.zero, hσ'.run 0 ⟨le_rfl, zero_le_one⟩, hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero, ← hσ.zero, hσ.run 0 ht, hx,
        hf.left (N9_8.realPt_mem_closure_half x)]
    exact absurd hy (not_lt.2 (hv x ⟨0, ⟨le_rfl, one_pos⟩, h4⟩))
  refine ⟨s, t, x, ⟨⟨ht0, ht.2⟩, hx, h3, y, hy, fun z hz => hv z (hsub _ hz)⟩, by rw [hAf, hx], fun z hz e => ?_⟩
  obtain ⟨v, hv1, -, hv3⟩ := hM z hz
  rw [e] at hv1
  have := hf.inj (N9_8.realPt_mem_closure_half v) (N9_8.realPt_mem_closure_half x) hv1
  have h5 : v = x := Complex.ofReal_injective (OnePoint.coe_injective this)
  rw [h5] at hv3
  exact lt_irrefl _ hv3

/-- **`JumpStep`.** -/
theorem jumpStep : JumpStep := by
  intro h35 K w u hK hw hu N hN
  have hK0 : 0 < K := by linarith [hK.1]
  have hS := N47_2Fin.strip_roundIn hu
  have hG := h35 K w hK.1 hw disc _ _ _ hS
  have hu' : pt u ∈ half := ⟨u, hu, rfl⟩
  have hp : pole ∈ closure half := N4_5.pole_mem_closure_half
  have h1 := hG.2.2.2 pole hp (pt u) (subset_closure hu') (OnePoint.coe_ne_infty u)
  have h2 := N57_1Fin.of_graph hK0 hw.1.1 hG.1 (N61_1.ae_jump_null hK0 hw.1 _ (null_line hu hN))
  have h3 := N57_1Fin.of_graph hK0 hw.1.1 hG.1 (N7_4Fin.ae_start hK0 hw.1.1)
  filter_upwards [h1, h2, h3, N49_5Fin.whole_ae h35 hK hw hu] with g a1 a2 a3 a4 T M A hL hM
  have h0 : pt u ≠ pt 0 := fun h => by
    have hp : (0 : ℝ) < u.im := hu
    rw [OnePoint.coe_injective h] at hp; simp at hp
  have e1 : N36_2Fin.targetBranch K w (pt u) g = (N33_1Rep.radialTarget K w u g).path.map (diskToHalf u) := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right h0, ite_eq_right (show pt u ≠ pole from OnePoint.coe_ne_infty u), ite_eq_left hu']; rfl
  have e2 : N36_2Fin.targetBranch K w pole g = graphPath K w g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty 0).symm), ite_eq_left rfl]
  rw [e1, e2, N47_2Fin.path_round a4.1 hu, roundIn_pole hu, N47_2Fin.roundIn_self hu] at a1
  set r := N33_1Rep.radialTarget K w u g with hr
  intro hfin
  have hpi := Real.pi_pos
  have e3 : cpt (2 * u.arg + (fullTurn - 2 * u.arg)) = pt 1 := by
    rw [add_sub_cancel, show fullTurn = 0 + fullTurn by ring, cpt_two_pi]; simp [cpt, cis]
  have hL' := hL
  obtain ⟨-, hgap, htog, hjump⟩ := hL'
  rw [e3] at htog
  obtain ⟨b1, b2⟩ := free_of_tog a4.1 (mem_sphere_zero_iff_norm.2 norm_one) htog
  obtain ⟨τ, hτ, he⟩ := a4.1.prefix_split T b1 b2 a1
  rw [roundIn_zero hu, roundIn_pole hu, ← e3] at hS
  obtain ⟨φ, hφ⟩ := exists_par hgap hS
  have hAe : A = ((graphPath K w g).map (roundIn u)).part 0 τ := he
  rw [hAe] at hjump hfin
  obtain ⟨s, t, x, c1, c2, c3⟩ := skip_back a3.1 hτ hφ hjump
  rw [← c2] at hfin
  refine a2 s t x c1 (fun hx => ?_) hfin
  exact c3 _ (hM x hx (fun h => by have := c1.2.2.1; rw [h] at this; cases s <;> simp [Side.ray, Side.sign] at this)) rfl

end IGBlueprint.Lib.N61_2Fin
