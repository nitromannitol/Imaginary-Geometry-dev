import IGBlueprint.Lib.N72_7FinAbkPic
import IGBlueprint.Lib.N72_7FinAbtShe
import IGBlueprint.Lib.N72_7FinCwaTip
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.7, `AbsBankN`: the angle of the collision point

`mark_null`: above the critical weight the rest of the path from a near time does not land at a mark. `ang`: so at some rational times as late as one likes there is the angle
`Ang` of the collision point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Near)
open IGBlueprint.Lib.N72_5Fin (Evt evt_meas Usd ae_usd markov_null land_real near_land cut_total cut_past)
open IGBlueprint.Lib.N72_3Fin (Fit T Good rad hK0 all_offset)
open IGBlueprint.Lib.N72_3Fin.Lap (dn)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (coverStep coverInv_step)
open IGBlueprint.Lib.RadSew (shiftW)

variable {p : ConeProfile} {r : Radial}

theorem null_pts {ι : Type} [Fintype ι] (a : ι → ℝ) : circleNull (⋃ i, {cpt (a i)}) := by
  refine (Set.Countable.mono (s₂ := ⋃ (i : ι) (n : ℤ), {a i + 2 * π * n}) (fun t ht => ?_) (countable_iUnion fun i => countable_iUnion fun n => countable_singleton _)).measure_zero _
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  have h1 : cis t = cis (a i) := OnePoint.coe_injective hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine mem_iUnion₂.2 ⟨i, n, ?_⟩
  have h2 : (t : ℂ) = ((a i + 2 * π * n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
    push_cast; ring
  exact Complex.ofReal_injective h2

/-- The rest of the path from `t` ends at a mark. -/
def Hit (p : ConeProfile) (t : ℝ≥0) : Set Radial := ⋃ i : (markedWord p).Idx, {r | radialTip (shiftW r.W t) (T p r - t) = cis (r.V i t)}

theorem hit_meas (hp : Fit p) (t : ℝ≥0) : NullMeasurableSet (Hit p t) (rad p) := by
  have hP := N72_3Fin.prob_rad hp
  have hcs : ∀ᵐ r ∂rad p, r ∈ N21_3.Cset := RepDisk.ae_cont (hK0 hp) (N72_3Fin.marked_ordered hp.1)
  have h1 : AEMeasurable (fun r : Radial => r.rest t) (rad p) := by
    refine (N24_2Fin.measurable_rest' t).aemeasurable.congr ?_
    filter_upwards [hcs] with r hr
    rw [N21_2Fin.radC_of_mem hr]
  have h2 : AEMeasurable (fun r : Radial => (r.rest t).tip (T p r - t)) (rad p) := by
    refine N28_2P3.aemeas_tip h1 ((N72_3Fin.aem_T hp).sub aemeasurable_const) ?_
    filter_upwards [N72_3Fin.ae_pth hp] with r hr
    have hA : N23_1Fin.AllGen (r.rest t).W := N28_1Fin.allGen_shift hr.gen t
    exact ⟨hA.cont, hA.tip0.continuousOn, fun v _ => hA.gen0 v⟩
  have h3 : ∀ i : ℕ, AEMeasurable (fun r : Radial => cis (r.V i t)) (rad p) := fun i =>
    ((show Continuous cis by unfold cis; fun_prop).measurable.comp ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp N20_1Z.measurable_V))).aemeasurable
  exact NullMeasurableSet.iUnion fun i => nullMeasurableSet_eq_fun h2 (h3 i)

/-- **No landing at a mark above the critical weight.** (As `off_null`.) -/
theorem mark_null (hp : Fit p) (hc : crit p.K < p.c) (t : ℝ≥0) : ∀ᵐ r ∂rad p, r ∉ Evt p t univ ∩ Hit p t := by
  have hK : 4 < p.K := hp.1.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (a := markedWord p) (N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp))
  refine markov_null (hK0 hp) hε hcl t ((evt_meas hp t MeasurableSet.univ).inter (hit_meas hp t)) (ae_usd hp t) fun J r₀ hJ hleg hpast hm hl hA => ?_
  have hN : circleNull (⋃ i : (r₀.atCut (markedWord p) t).Idx, {cpt ((r₀.atCut (markedWord p) t).v i)}) := null_pts _
  have h1 := land_real hK hleg hN hm hl (by
    filter_upwards [hA] with c hc
    exact hc.pth.gen.cont.comp (continuous_const.add continuous_id))
  filter_upwards [h1, hA, hpast] with c h2 h3 h4 ⟨⟨hf, hNe, _⟩, hO⟩
  set r := N21_1Pair.decodeRadial c with hr
  obtain ⟨e1, -, -⟩ := cut_past h4 (markedWord p)
  have hG := h3.good hf
  have htT : t < T p r := by rw [← hG.first]; exact hNe.2.1
  rw [← e1] at h2
  have hl' : (markedWord p).data ≠ [] := by unfold markedWord; simp
  obtain ⟨s, g, m, ψ, hg, hfree, hfar, hland, k1, k2⟩ := near_land hl' all_offset hG.mono hG.run hNe
  rw [hG.first] at hfree hland
  have h5 := h2 (T p r - t) s g m ψ (tsub_pos_of_lt htT) hg hfree hfar hland
  have hne : m ≠ ψ := fun e => by
    have h6 := h5.1 e
    rw [cut_total, show (markedWord p).total = p.c from N72_2Fin.marked_total p] at h6
    exact absurd h6 (not_le.2 hc)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hO
  refine (h5.2 hne).2 (mem_iUnion.2 ⟨N21_1Pair.cutLabel r (markedWord p) t i, ?_⟩)
  rw [mem_singleton_iff, N21_1Pair.cutLabel_v]
  exact congrArg pt (hland.tip.symm.trans hi)

/-- **The angle of the collision point** at some rational times as late as one likes. -/
theorem ang (hp : Fit p) (hc : crit p.K < p.c) (S : WalkTests) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Cur p S x d →
    ∀ v₀ < T p x.1, ∃ (v : ℚ≥0) (α : ℝ), v₀ < v ∧ Ang p x d.lap.start v α := by
  have h0 : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Good p r ∧ pt (r.tip (T p r)) ∈ disc ∧ (∀ v < T p r, r.tip (T p r) = r.inv v (radialTip (shiftW r.W v) (T p r - v))) ∧ ∀ v₀ < T p r, ∃ v : ℚ≥0, v₀ < v ∧ (v : ℝ≥0) < T p r ∧
      (∀ i : (markedWord p).Idx, r.gap (markedWord p) i v ∈ Ioo 0 fullTurn) ∧ ∀ i : (markedWord p).Idx, radialTip (shiftW r.W v) (T p r - v) ≠ cis (r.V i v) := by
    filter_upwards [(ae_all_iff (ι := ℚ≥0)).2 fun q => mark_null hp hc (q : ℝ≥0), ae_usd hp 0, N72_5Fin.tipStep p hp] with r h1 h2 h3 hf
    have hG := h2.good hf
    refine ⟨hG, (h3 hf).1 hc, fun v hv => N72_5Fin.tip_from h2.pth hv, fun v₀ hv₀ => ?_⟩
    obtain ⟨s, hs, hs1, hs2⟩ := N61_2Fin.tendStep _ _ hG.run
    obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs (by rw [hG.first]; exact hv₀))
    have hN := hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3
    rw [hG.first] at hq2
    have hq0 : (0 : ℝ) < q := Real.toNNReal_pos.1 (bot_le.trans_lt hq1)
    have hq0' : 0 ≤ q := by exact_mod_cast hq0.le
    obtain ⟨u, hu⟩ : ∃ u : ℚ≥0, (u : ℚ) = q := ⟨⟨q, hq0'⟩, rfl⟩
    have hqe : (u : ℝ≥0) = (q : ℝ).toNNReal := NNReal.eq (by rw [Real.coe_toNNReal _ hq0.le, ← hu]; rfl)
    refine ⟨u, ?_, ?_, ?_, fun i e => ?_⟩
    · rw [hqe]; exact (le_max_right _ _).trans_lt hq1
    · rw [hqe]; exact hq2
    · rw [hqe]; exact hq3
    · refine h1 u ⟨⟨hf, ?_, mem_univ _⟩, mem_iUnion.2 ⟨i, e⟩⟩
      rw [hqe]; exact hN
  filter_upwards [N72_3Fin.pairStep p hp _ h0] with x hx hf d hd v₀ hv₀
  obtain ⟨hG, htip, hfr, h1⟩ := hx hf
  obtain ⟨v₂, hv₂, h2⟩ := Abt.sheet_near hG
  obtain ⟨v, k1, k2, k3, k4⟩ := h1 (max v₀ v₂) (max_lt hv₀ hv₂)
  obtain ⟨α, a1, a2, a3⟩ := h2 v ((le_max_right _ _).trans_lt k1) k2
  have hA := hG.sound.gen
  have hv' : (v : ℝ≥0) ≤ T p x.1 := k2.le
  set θ := x.1.W with hθ
  have b1 : coverStep θ v (T p x.1) (θ (T p x.1)) = α := by rw [← N23_1Fin.tip_step (W := θ) (v : ℝ≥0) (T p x.1) hv']; exact a1
  have b2 : radialTip (shiftW θ v) (T p x.1 - v) = cis α := by
    have h3 := N23_1.radialCoverTip_exp (RadSew.continuous_shiftW hA.cont (v : ℝ≥0)) (hA.gen (v : ℝ≥0) (T p x.1 - v))
    rw [a1] at h3
    rw [← h3]; unfold cis; rw [mul_comm]
  have hm : ∀ i : (markedWord p).Idx, θ v < x.1.V i v ∧ x.1.V i v < α := fun i => by
    have h3 := k3 i
    unfold Radial.gap at h3
    rw [all_offset, add_zero] at h3
    exact ⟨by linarith [h3.1], lt_of_le_of_ne (a2 i) fun e => k4 i (by rw [b2, e])⟩
  have b3 : dn (radialCoverInv θ v α) = d.lap.start := by
    rw [(lap_start hd.rcd).1]
    show _ = d.embed (pt ((0:ℝ) : ℂ))
    rw [Fnr.emb_pt hG hd.rcd (by rw [Complex.ofReal_im]), ← b1, ← coverInv_step hA hv' (by rw [Complex.ofReal_im])]
    unfold N72_3Fin.Lap.em; rw [Complex.ofReal_zero, mul_zero, add_zero]
  refine ⟨v, α, (le_max_left _ _).trans_lt k1, k2, ⟨(hm (N72_3Fin.i0 p)).1.trans (hm _).2, a3⟩, hm, b2, b3, ?_⟩
  -- the collision point is not on the circle
  obtain ⟨-, -, -, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  have h3 := s6 α (by rw [Complex.ofReal_im])
  have h4 : x.1.tip (T p x.1) = Complex.exp (Complex.I * radialCoverInv θ v α) := by
    rw [hfr v k2, b2, h3]; unfold cis; rw [mul_comm (α : ℂ)]; rfl
  obtain ⟨w, hw, e⟩ := htip
  rw [h4] at e
  rw [OnePoint.coe_injective e] at hw
  have h5 := mem_ball_zero_iff.1 hw
  rw [Complex.norm_exp, Real.exp_lt_one_iff] at h5
  simpa using h5

end IGBlueprint.Lib.N72_7Fin.Abk
