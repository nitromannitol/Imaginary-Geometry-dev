import IGBlueprint.Lib.N72_3FinRooLiv
import IGBlueprint.Lib.N64_7FinDwn

/-!
# Node 72.3, `RootStep`: after the first visit of a circle point some circle point is alive

`near_one`, `arc_alive`: on an untouched arc all points are on the boundary of the domain or none. `first_out`: before the first visit of a real point of the cover
no real point beyond it is visited. `live_first`: shortly before the first visit the rest of the path is small, and it does not touch the arc beyond the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (Live alive_of_closure)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N64_7Fin (Bx near_end mark_dom value_zero)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp coverStep coverInv_step coverStep_im coverStep_self continuousOn_backre coverTip_step)

variable {W : Angle}

theorem cis_turn (x : ℝ) (n : ℤ) : cis (x + 2 * π * n) = cis x := by
  rw [cis_eq_exp, cis_eq_exp]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩

/-- Near an untouched point. -/
theorem near_one (hA : AllGen W) {T : ℝ≥0} {y : ℝ} (hno : ∀ u ≤ T, radialTip W u ≠ cis y) :
    ∃ ρ > 0, ∀ x, |x - y| < ρ → (∀ u ≤ T, radialTip W u ≠ cis x) ∧ (cis y ∈ closure (radialDomain W T) → cis x ∈ closure (radialDomain W T)) := by
  have hK : IsCompact (radialTip W '' Icc 0 T) := isCompact_Icc.image hA.tip0
  have ha : cis y ∈ (radialTip W '' Icc 0 T)ᶜ := by rintro ⟨v, hv, he⟩; exact hno v hv.2 he
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ ha
  have hc : Continuous cis := by unfold cis; fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc y ρ hρ
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hxb : cis x ∈ Metric.ball (cis y) ρ := hδ' x (by rwa [Real.dist_eq])
  refine ⟨fun s hs he => hball hxb ⟨s, ⟨bot_le, hs⟩, he⟩, fun hy => ?_⟩
  set N := Metric.ball (cis y) ρ ∩ D with hN
  have hU : radialDomain W T = connectedComponentIn (D \ radialTip W '' Icc 0 T) 0 := (hA.gen0 T).2.2.2.2.2
  have hNsub : N ⊆ D \ radialTip W '' Icc 0 T := fun z hz => ⟨hz.2, fun h1 => hball hz.1 h1⟩
  have hNc : IsPreconnected N := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  obtain ⟨z, hzb, hz⟩ := mem_closure_iff.1 hy _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  rw [hU] at hz
  have hzN : z ∈ N := ⟨hzb, (connectedComponentIn_subset _ _ hz).1⟩
  have hsub : N ⊆ radialDomain W T := by
    rw [hU, connectedComponentIn_eq hz]
    exact hNc.subset_connectedComponentIn hzN hNsub
  refine closure_mono hsub ?_
  exact Metric.isOpen_ball.inter_closure ⟨hxb, RadSew.mem_closure_D_cis x⟩

/-- **An untouched arc.** -/
theorem arc_alive (hA : AllGen W) {T : ℝ≥0} {J : Set ℝ} (hJ : IsPreconnected J) (hno : ∀ y ∈ J, ∀ u ≤ T, radialTip W u ≠ cis y) {y₁ : ℝ} (h1 : y₁ ∈ J)
    (hc : cis y₁ ∈ closure (radialDomain W T)) : ∀ y ∈ J, cis y ∈ closure (radialDomain W T) := by
  by_contra! h
  obtain ⟨y, hy, hyn⟩ := h
  set S : Set ℝ := cis ⁻¹' closure (radialDomain W T) with hS
  have hSc : IsClosed S := isClosed_closure.preimage (by unfold cis; fun_prop)
  have hin : ∀ x ∈ J, x ∈ S → x ∈ interior S := fun x hx hxS => by
    obtain ⟨ρ, hρ, h2⟩ := near_one hA (hno x hx)
    exact mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ρ, hρ, fun z hz => (h2 z (by rwa [Metric.mem_ball, Real.dist_eq] at hz)).2 hxS⟩)
  obtain ⟨x, -, h2, h3⟩ := hJ (interior S) Sᶜ isOpen_interior hSc.isOpen_compl
    (fun x hx => by by_cases h : x ∈ S; exacts [Or.inl (hin x hx h), Or.inr h]) ⟨y₁, h1, hin y₁ h1 hc⟩ ⟨y, hy, hyn⟩
  exact h3 (interior_subset h2)

/-- **Before the first visit of a point nothing beyond it is visited.** -/
theorem first_out (hA : AllGen W) {T : ℝ≥0} {p : ℝ} (hp : radialCoverTip W T = p) (hf : ∀ u < T, radialTip W u ≠ radialTip W T) {u : ℝ≥0} (hu : u ≤ T) {x : ℝ}
    (hx : radialCoverTip W u = x) : (p < W 0 → p ≤ x) ∧ (W 0 < p → x ≤ p) := by
  rcases hu.eq_or_lt with rfl | hu
  · have : p = x := by rw [hp] at hx; exact_mod_cast hx
    exact ⟨fun _ => this.le, fun _ => this.ge⟩
  let g : ℝ → ℝ := fun v => (coverStep W v.toNNReal T (W T)).re - W v.toNNReal
  have hgc : ContinuousOn g (Icc 0 (T : ℝ)) := (continuousOn_backre hA T (W T) le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hne : ∀ v ∈ Ico (0 : ℝ) T, g v ≠ 0 := fun v hv h0 => by
    have hvT : v.toNNReal < T := (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2
    have h3 := (back_real hA hp hvT.le).2
    rw [show (coverStep W v.toNNReal T (W T)).re = W v.toNNReal from sub_eq_zero.1 h0] at h3
    change radialCoverTip W v.toNNReal = _ at h3
    refine hf _ hvT ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), h3, ← radialCoverTip_exp hA.cont (hA.gen0 T), hp]
  have g0 : g 0 = p - W 0 := by
    have h3 := (back_real hA hp (u := 0) bot_le).2
    rw [value_zero hA] at h3
    show (coverStep W (0 : ℝ).toNNReal T (W T)).re - W (0 : ℝ).toNNReal = _
    rw [Real.toNNReal_zero, show (coverStep W 0 T (W T)).re = p by exact_mod_cast h3]
  have hub := (back_real hA hp hu.le).2
  have gu : g u = (coverStep W u T (W T)).re - W u := by show (coverStep W (u : ℝ).toNNReal T (W T)).re - W (u : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.2 hu.le)
  have hlt : ∀ v ∈ Icc (0 : ℝ) u, v ∈ Ico (0 : ℝ) T := fun v hv => ⟨hv.1, hv.2.trans_lt (NNReal.coe_lt_coe.2 hu)⟩
  constructor <;> intro h <;> by_contra! hn
  · have h4 := back_order hA hx hub hn
    obtain ⟨v, hv, h5⟩ := intermediate_value_Icc u.2 (hgc.mono hsub) (show (0 : ℝ) ∈ Icc (g 0) (g u) from ⟨by rw [g0]; linarith, by rw [gu]; linarith⟩)
    exact hne v (hlt v hv) h5
  · have h4 := back_order hA hub hx hn
    obtain ⟨v, hv, h5⟩ := intermediate_value_Icc' u.2 (hgc.mono hsub) (show (0 : ℝ) ∈ Icc (g u) (g 0) from ⟨by rw [gu]; linarith, by rw [g0]; linarith⟩)
    exact hne v (hlt v hv) h5

/-- **The points of the boundary near an untouched one.** -/
theorem acc_near (hA : AllGen W) {s : ℝ≥0} {Z p : ℝ} (hno : ∀ u ≤ s, radialTip W u ≠ cis Z) (hp : radialCoverInv W s p = Z)
    (hcl : cis Z ∈ closure (radialDomain W s)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ b, |b - Z| < δ → (∀ u ≤ s, radialTip W u ≠ cis b) ∧ ∃ y : ℝ, radialCoverInv W s y = b ∧ |y - p| < η := by
  obtain ⟨ρ, hρ, h1⟩ := near_one hA hno
  by_contra! hcon
  have h2 : ∀ n : ℕ, ∃ b y : ℝ, |b - Z| < min (min ρ 1) (1 / ((n : ℝ) + 1)) ∧ radialCoverInv W s y = b ∧ η ≤ |y - p| := fun n => by
    obtain ⟨b, h3, h4⟩ := hcon (min (min ρ 1) (1 / ((n : ℝ) + 1))) (lt_min (lt_min hρ one_pos) (by positivity))
    have h5 := h1 b (h3.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨y, hy⟩ := N28_2P10.exists_access hA (h5.2 hcl)
    exact ⟨b, y, h3, hy, h4 h5.1 y hy⟩
  choose b y h3 h4 h5 using h2
  have hsp := radialCoverInv_spec hA.cont (hA.gen0 s)
  have hpk : ∀ k : ℤ, radialCoverInv W s ((p + 2 * π * k : ℝ) : ℂ) = ((Z + 2 * π * k : ℝ) : ℂ) := fun k => by
    have := hsp.2.2.2.2.2.2 (p : ℂ) k
    push_cast; rw [this, hp]
  have hpi := Real.pi_gt_three
  have hmem : ∀ n, y n ∈ Icc (p - 2 * π) (p + 2 * π) := fun n => by
    have h6 := abs_lt.1 ((h3 n).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have h7 := hpk (-1)
    have h8 := hpk 1
    have h9 := back_order hA h7 (h4 n) (by push_cast; linarith [h6.1])
    have h10 := back_order hA (h4 n) h8 (by push_cast; linarith [h6.2])
    push_cast at h9 h10
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hF : ContinuousOn (fun x : ℝ => radialCoverInv W s x) univ :=
    hsp.1.comp Complex.continuous_ofReal.continuousOn fun x _ => by simp
  have h6 : Tendsto (fun n => radialCoverInv W s (y (φ n))) atTop (𝓝 (radialCoverInv W s y₀)) := ((continuousOn_univ.1 hF).tendsto y₀).comp hlim
  have h7 : Tendsto b atTop (𝓝 Z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]; exact ((h3 n).trans_le (min_le_right _ _)).le
  have h8 : Tendsto (fun n => radialCoverInv W s (y (φ n))) atTop (𝓝 (Z : ℂ)) := by
    simp only [h4]
    exact (Complex.continuous_ofReal.tendsto Z).comp (h7.comp hφ.tendsto_atTop)
  have h9 : y₀ = p := acc_inj hA hno (tendsto_nhds_unique h6 h8) hp
  have h10 : Tendsto (fun n => |y (φ n) - p|) atTop (𝓝 |y₀ - p|) := ((hlim.sub_const p).abs)
  have h11 := ge_of_tendsto h10 (Eventually.of_forall fun n => h5 (φ n))
  rw [h9, sub_self, abs_zero] at h11
  linarith

end IGBlueprint.Lib.N72_3Fin.Roo
