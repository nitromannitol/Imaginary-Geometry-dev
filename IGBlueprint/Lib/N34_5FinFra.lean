import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.N34_5FinDskMob
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N20_0Sphere

/-!
# Node 34.5: `FrameStep`

`frameStep`: a chart of a domain from the half-plane, continuous up to the boundary, and a chart from the unit disk differ by a Moebius
map `rmob a l`, which is a homeomorphism of the sphere (`trans_mob`). So the chart from the unit disk has boundary values.
The infinity of the sphere is not in the domain. It can be a boundary value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.HydroBdry
open IGBlueprint.Lib.N34_5FinDsk (mob bom den_ne conj_ne bij_bom hasDeriv_mob mob_bom bom_mob norm_mob)
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### The Moebius map on the sphere -/

variable {a l : ℂ}

/-- The map `l * mob a` on the sphere. -/
def rmob (a l : ℂ) (ha : a ∈ H) (hl : l ≠ 0) : Sph ≃ₜ Sph :=
  (toPole ((starRingEnd ℂ) a)).trans ((mulH (-(a - (starRingEnd ℂ) a)) (neg_ne_zero.2 (conj_ne ha))).trans ((shiftH 1).trans (mulH l hl)))

theorem rmob_pt (ha : a ∈ H) (hl : l ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) : rmob a l ha hl (pt z) = pt (l * mob a z) := by
  have h := den_ne ha hz
  show mulH l hl (shiftH 1 (mulH _ _ (toPole ((starRingEnd ℂ) a) (pt z)))) = _
  rw [toPole_pt h, mulH_pt, shiftH_pt, mulH_pt]
  congr 2
  unfold mob
  field_simp
  ring

theorem rmob_pole (ha : a ∈ H) (hl : l ≠ 0) : rmob a l ha hl pole = pt l := by
  show mulH l hl (shiftH 1 (mulH _ _ (toPole ((starRingEnd ℂ) a) pole))) = _
  rw [toPole_pole, mulH_pt, mul_zero, shiftH_pt, zero_add, mulH_pt, mul_one]

theorem rmob_half (ha : a ∈ H) (hl : ‖l‖ = 1) (hl0 : l ≠ 0) : rmob a l ha hl0 '' half = disc := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [rmob_pt ha hl0 (le_of_lt hz)]
    exact mem_image_of_mem pt (mem_ball_zero_iff.2 (by rw [norm_mul, hl, one_mul]; exact norm_mob ha hz))
  · rintro ⟨w, hw, rfl⟩
    have h1 : ‖l⁻¹ * w‖ < 1 := by rw [norm_mul, norm_inv, hl, inv_one, one_mul]; exact mem_ball_zero_iff.1 hw
    have h2 : bom a (l⁻¹ * w) ∈ H := (bij_bom ha).2.mapsTo (mem_ball_zero_iff.2 h1)
    refine ⟨_, mem_image_of_mem pt h2, ?_⟩
    rw [rmob_pt ha hl0 (le_of_lt h2), mob_bom ha h1, mul_inv_cancel_left₀ hl0]

theorem isRegion_disc' : IsRegion disc :=
  ⟨OnePoint.isOpenMap_coe _ isOpen_ball, (isConnected_ball one_pos).image _ OnePoint.continuous_coe.continuousOn⟩

theorem extended_id : Extended id disc disc := by
  refine ⟨⟨isRegion_disc', isRegion_disc', bijOn_id _, continuousOn_id, fun z _ _ => ?_⟩, continuousOn_id⟩
  exact differentiableAt_id

theorem rmob_ext (ha : a ∈ H) (hl : ‖l‖ = 1) (hl0 : l ≠ 0) : Extended (rmob a l ha hl0) half disc := by
  refine extended_comp (g := id) extended_id (rmob_half ha hl hl0) isRegion_half' ?_
  rintro z ⟨z', hz', he⟩
  obtain rfl : z' = z := OnePoint.coe_injective he
  refine ⟨_, rmob_pt ha hl0 (le_of_lt hz'), ?_⟩
  refine ((hasDeriv_mob ha (le_of_lt hz')).differentiableAt.const_mul l).congr_of_eventuallyEq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
  show value (rmob a l ha hl0 (pt w)) = _
  rw [rmob_pt ha hl0 (le_of_lt hw)]
  rfl

/-- Two lifts of two different points of the circle, at a distance less than a full turn. -/
theorem exists_lifts {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    ∃ w v : ℝ, cis w = p ∧ cis v = q ∧ v ∈ Ioo (w - 2 * π) w := by
  have harg : ∀ {p : ℂ}, ‖p‖ = 1 → cis p.arg = p := fun {p} h => by
    have := Complex.norm_mul_exp_arg_mul_I p
    rwa [h, Complex.ofReal_one, one_mul] at this
  have hper : ∀ x : ℝ, cis (x + 2 * π) = cis x := fun x => by
    unfold cis
    rw [← Complex.exp_periodic (x * Complex.I)]
    congr 1
    push_cast
    ring
  have h1 := Complex.arg_le_pi p
  have h2 := Complex.neg_pi_lt_arg p
  have h3 := Complex.arg_le_pi q
  have h4 := Complex.neg_pi_lt_arg q
  rcases lt_trichotomy q.arg p.arg with h | h | h
  · exact ⟨p.arg, q.arg, harg hp, harg hq, by linarith, h⟩
  · exact (hpq (by rw [← harg hp, ← harg hq, h])).elim
  · exact ⟨p.arg + 2 * π, q.arg, (hper _).trans (harg hp), harg hq, by linarith, by linarith⟩

/-! ### The change of the coordinates -/

/-- **Two charts of one domain** differ by a Moebius map. -/
theorem trans_mob {g F : SphereMap} {U V : Window} {u : ℂ} (hg : IsUniformization g half (onSphere V))
    (hF : IsUniformization F disc (onSphere U)) (hUV : ∀ z, z ∈ points U ↔ z + u ∈ points V) :
    ∃ a ∈ H, ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ z ∈ H, translate u (F (pt (l * mob a z))) = g (pt z) := by
  have hgv : ∀ z ∈ H, localCoord g z ∈ points V ∧ g (pt z) = pt (localCoord g z) := fun z hz => by
    obtain ⟨y, hy, h1⟩ := hg.2.2.1.mapsTo (mem_image_of_mem pt hz)
    have h2 : localCoord g z = y := congrArg value h1.symm
    rw [h2]
    exact ⟨hy, h1.symm⟩
  have hgd : DifferentiableOn ℂ (localCoord g) H := fun z hz =>
    (hg.2.2.2.2 z (mem_image_of_mem pt hz) (by rw [(hgv z hz).2]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hgi : InjOn (localCoord g) H := fun z hz z' hz' e =>
    OnePoint.coe_injective (hg.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz')
      ((hgv z hz).2.trans ((congrArg pt e).trans (hgv z' hz').2.symm)))
  obtain ⟨χ, hd, hi, hχ⟩ := N30_1FinKoebe.bdry_chart hF (hgd.sub_const u) (fun z hz z' hz' e => hgi hz hz' (sub_left_inj.1 e))
    (fun z hz => mem_image_of_mem pt ((hUV _).2 (by
      show localCoord g z - u + u ∈ points V
      rw [sub_add_cancel]; exact (hgv z hz).1)))
  have hm : MapsTo χ H (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (hχ z hz).1
  have hs : SurjOn χ H (ball 0 1) := fun w hw => by
    obtain ⟨y, hy, h1⟩ := hF.2.2.1.mapsTo (mem_image_of_mem pt (show w ∈ D from hw))
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, h2⟩ := hg.2.2.1.surjOn (mem_image_of_mem pt ((hUV y).1 hy))
    refine ⟨ζ, hζ, OnePoint.coe_injective (hF.2.2.1.injOn (mem_image_of_mem pt (hm hζ)) (mem_image_of_mem pt hw) ?_)⟩
    have h3 : localCoord g ζ = y + u := congrArg value h2
    refine Eq.trans ?_ h1
    rw [(hχ ζ hζ).2, h3, add_sub_cancel_right]
  obtain ⟨a, ha, ha0⟩ := hs (mem_ball_self one_pos)
  have hb := bij_bom ha
  obtain ⟨l, hl, hr⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball (f := χ ∘ bom a) (hd.comp hb.1 hb.2.mapsTo)
    ((show BijOn χ H (ball 0 1) from ⟨hm, hi, hs⟩).comp hb.2) (by
      show χ (bom a 0) = 0
      rw [show bom a 0 = a by simp [bom], ha0])
  refine ⟨a, ha, l, hl, fun z hz => ?_⟩
  have h1 := hr (mem_ball_zero_iff.2 (norm_mob ha hz))
  rw [Function.comp_apply, bom_mob ha hz] at h1
  have h2 : l * mob a z = χ z := h1.symm
  rw [h2, (hχ z hz).2, (hgv z hz).2]
  show pt (localCoord g z - u + u) = _
  rw [sub_add_cancel]

theorem continuous_translate' (c : ℂ) : Continuous (translate c) := by
  have h : translate c = shiftH c := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  rw [h]
  exact (shiftH c).continuous

theorem translate_back (u : ℂ) (x : Sph) : translate (-u) (translate u x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + u + -u) = pt z
    rw [add_neg_cancel_right]

/-- **The boundary values of the chart of the disk.** -/
theorem frameStep : FrameStep := by
  intro g F U V u s hg hF hUV
  obtain ⟨a, ha, l, hl, hT⟩ := trans_mob hg.1 hF.1 hUV
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨T, hTd⟩ : ∃ T, T = rmob a l ha hl0 := ⟨_, rfl⟩
  have hTz : ∀ z : ℂ, 0 ≤ z.im → T (pt z) = pt (l * mob a z) := fun z hz => by rw [hTd]; exact rmob_pt ha hl0 hz
  have hTp : T pole = pt l := by rw [hTd]; exact rmob_pole ha hl0
  have hTh : T '' half = disc := by rw [hTd]; exact rmob_half ha hl hl0
  have hTe : Extended T half disc := by rw [hTd]; exact rmob_ext ha hl hl0
  have hTc : T '' closure half = pt '' closure D := by rw [T.image_closure, hTh, N20_0.closure_disc_eq_image]
  have hE : EqOn (translate u ∘ F ∘ T) g half := by
    rintro _ ⟨z, hz, rfl⟩
    show translate u (F (T (pt z))) = _
    rw [hTz z (le_of_lt hz)]
    exact hT z hz
  -- the marks
  have hn0 : ‖l * mob a 0‖ = 1 := by
    have h1 : (starRingEnd ℂ) a ≠ 0 := fun h => den_ne ha (z := 0) le_rfl (by rw [h, sub_zero])
    rw [norm_mul, hl, one_mul]
    unfold mob
    rw [zero_sub, zero_sub, norm_div, norm_neg, norm_neg, Complex.norm_conj]
    exact div_self (by rw [← Complex.norm_conj]; exact norm_ne_zero_iff.2 h1)
  have hne : l * mob a 0 ≠ l := fun h => by
    have h1 : T (pt 0) = T pole := by rw [hTz 0 le_rfl, hTp, h]
    exact OnePoint.coe_ne_infty _ (T.injective h1)
  obtain ⟨w, v, hw, hv, hgap⟩ := exists_lifts hn0 hl hne
  refine ⟨translate (-u) ∘ g ∘ T.symm ∘ pt, w, v, T, ⟨⟨⟨hTe, ?_, ?_⟩, T.injective.injOn⟩, hgap, ?_, fun z hz => ?_, fun ζ hζ => ?_⟩, hE⟩
  · rw [hTz 0 le_rfl, ← hw]; rfl
  · rw [hTp, ← hv]; rfl
  · refine (continuous_translate' (-u)).comp_continuousOn (hg.2.comp (T.symm.continuous.comp OnePoint.continuous_coe).continuousOn fun z hz => ?_)
    obtain ⟨ζ, hζ, h1⟩ : pt z ∈ T '' closure half := hTc ▸ mem_image_of_mem pt hz
    show T.symm (pt z) ∈ _
    rwa [← h1, T.symm_apply_apply]
  · obtain ⟨ζ, hζ, h1⟩ : pt z ∈ T '' half := hTh ▸ mem_image_of_mem pt hz
    show translate (-u) (g (T.symm (pt z))) = _
    rw [← h1, T.symm_apply_apply, ← hE hζ]
    show translate (-u) (translate u (F (T ζ))) = _
    rw [translate_back, h1]
    exact (chart_val hF hz).2
  · obtain ⟨ω, hω, h1⟩ : T ζ ∈ pt '' closure D := hTc ▸ mem_image_of_mem T hζ
    refine ⟨ω, hω, h1.symm, ?_⟩
    show translate (-u) (g (T.symm (pt ω))) = _
    rw [h1, T.symm_apply_apply]

end IGBlueprint.Lib.N34_5Fin
