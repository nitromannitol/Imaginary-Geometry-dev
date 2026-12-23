import IGBlueprint.Lib.N65_3FinWcu
import IGBlueprint.Lib.N60_4FinAsm

/-!
# Node 65.3, `WallStep`: the access of the cell in the chart of the cut, and the colour

* `near_access`: a chart `E` of a smaller domain near a boundary point `ξ`, seen in the chart `F` of the larger domain: if some points near `ξ` are seen near the real point `y`, and
  `F` is injective on the reals near `y`, then all points near `ξ` are seen near `y`.
* `no_return`: the path is not at the point of the fusion shortly before the fusion.
* `same_colour`: an old bank has no common arc with the arm of the other colour of a late comparison.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_3Fin (Late arm near_half)
open IGBlueprint.Lib.N60_4Fin (Lifted exists_lg exists_mod stop_ne zero_out)
open IGBlueprint.Lib.N60_2Fin (gam)

/-- The chart is open on the half-plane. -/
theorem chart_open {F : SphereMap} {U : Region} (hF : Extended F half U) (hU : U ⊆ half) {O : Set Sph} (hO : IsOpen O) : IsOpen (F '' (half ∩ O)) := by
  have hpole : pole ∉ U := fun h' => by obtain ⟨w, -, hw⟩ := hU h'; exact OnePoint.coe_ne_infty w hw
  have e2 : half ∩ O = pt '' (pt ⁻¹' (half ∩ O)) := by
    refine (image_preimage_eq_of_subset ?_).symm
    rintro _ ⟨⟨w, -, rfl⟩, -⟩; exact ⟨w, rfl⟩
  rw [e2]
  refine N36_2Fin.open_img hF.1 hpole ((N36_2Fin.open_half.inter hO).preimage OnePoint.continuous_coe) ?_
  rintro w ⟨h', -⟩; exact N36_2Fin.half_mem.1 h'

/-- **The access of a smaller domain.** -/
theorem near_access {F E : SphereMap} {U V : Region} (hF : Extended F half U) (hU : U ⊆ half) (hE : Extended E half V) (hV : V ⊆ U) {ξ : Sph}
    (hξ : ξ ∈ closure half) {y ε : ℝ} (hε : 0 < ε) (hinj : InjOn (fun x : ℝ => F (realPt x)) (Ioo (y - ε) (y + ε)))
    (hseq : ∀ O, IsOpen O → ξ ∈ O → ∀ O', IsOpen O' → realPt y ∈ O' → ∃ z ∈ half ∩ O, ∃ w ∈ half ∩ O', F w = E z) (hP : F (realPt y) = E ξ) :
    ∃ O, IsOpen O ∧ ξ ∈ O ∧ ∀ x ∈ closure half ∩ O, ∃ η ∈ closure H ∩ closedBall (y : ℂ) (ε / 2), F (pt η) = E x := by
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N47_2Fin.mem_closure_pt.2 hz
  have hFp : ContinuousOn (fun z : ℂ => F (pt z)) (closure H) := hF.2.comp OnePoint.continuous_coe.continuousOn hcl
  have him : ∀ {K : Set ℂ}, IsCompact K → IsClosed ((fun z : ℂ => F (pt z)) '' (closure H ∩ K)) := fun hK =>
    ((hK.inter_left isClosed_closure).image_of_continuousOn (hFp.mono inter_subset_left)).isClosed
  -- the half-circle is off the point
  have hS : E ξ ∉ (fun z : ℂ => F (pt z)) '' (closure H ∩ sphere (y : ℂ) (ε / 2)) := by
    rintro ⟨η, ⟨h1, h2⟩, e⟩
    have e' : F (pt η) = F (realPt y) := e.trans hP.symm
    by_cases h3 : η ∈ H
    · have h4 : F (realPt y) ∈ U := e' ▸ hF.1.2.2.1.mapsTo ⟨η, h3, rfl⟩
      exact (N4_5B.realPt_mem_frontier y).2 (N49_2Fin.half_of_img hF hU (N9_8.realPt_mem_closure_half y) h4)
    · have h4 : 0 ≤ η.im := N9_4Fin.mem_shut.1 (hcl η h1)
      have h5 : η.im = 0 := le_antisymm (not_lt.1 h3) h4
      have h6 : ((η.re : ℝ) : ℂ) = η := Complex.ext (by simp) (by simpa using h5.symm)
      rw [← h6, mem_sphere, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
      have h7 : |η.re - y| < ε := by rw [h2]; linarith
      rw [abs_lt] at h7
      have h8 : η.re = y := hinj ⟨by linarith [h7.1], by linarith [h7.2]⟩ ⟨by linarith, by linarith⟩ (by
        show F (pt ((η.re : ℝ) : ℂ)) = _; rw [h6]; exact e')
      rw [h8, sub_self, abs_zero] at h2; linarith
  obtain ⟨O₁, hO₁, hξ₁, hO₁s⟩ := mem_nhdsWithin.1 ((hE.2 ξ hξ) ((him (isCompact_sphere _ _)).isOpen_compl.mem_nhds hS))
  obtain ⟨W, hW, hξW, hWs, hWc⟩ := near_half hξ hO₁ hξ₁
  -- the two sides of the half-circle
  set Q₁ := F '' (half ∩ pt '' ball (y : ℂ) (ε / 2)) with hQ₁
  set Q₂ := F '' (half ∩ (pt '' closedBall (y : ℂ) (ε / 2))ᶜ) with hQ₂
  have o1 : IsOpen Q₁ := chart_open hF hU (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
  have o2 : IsOpen Q₂ := chart_open hF hU (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl)
  have hd : Disjoint Q₁ Q₂ := disjoint_left.2 (by
    rintro _ ⟨a, ⟨h1, z, hz, rfl⟩, rfl⟩ ⟨b, ⟨h2, h3⟩, e⟩
    rw [hF.1.2.2.1.injOn h2 h1 e] at h3
    exact h3 ⟨z, ball_subset_closedBall hz, rfl⟩)
  have hEc : ContinuousOn E (W ∩ half) := hE.2.mono (inter_subset_right.trans subset_closure)
  have hcon : IsPreconnected (E '' (W ∩ half)) := hWc.image _ hEc
  have hsub : E '' (W ∩ half) ⊆ Q₁ := by
    refine hcon.subset_left_of_subset_union o1 o2 hd ?_ ?_
    · rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := hF.1.2.2.1.surjOn (hV (hE.1.2.2.1.mapsTo h2))
      have h3 := hO₁s ⟨hWs h1, subset_closure h2⟩
      rcases lt_trichotomy (dist a (y : ℂ)) (ε / 2) with h4 | h4 | h4
      · exact Or.inl ⟨_, ⟨⟨a, ha, rfl⟩, a, h4, rfl⟩, e⟩
      · exact absurd ⟨a, ⟨subset_closure ha, h4⟩, e⟩ h3
      · refine Or.inr ⟨_, ⟨⟨a, ha, rfl⟩, ?_⟩, e⟩
        rintro ⟨b, hb, e'⟩
        rw [OnePoint.coe_injective e'] at hb
        exact absurd (mem_closedBall.1 hb) (not_le.2 h4)
    · obtain ⟨z, hz, w, hw, e⟩ := hseq W hW hξW (pt '' ball (y : ℂ) (ε / 2)) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
        ⟨_, mem_ball_self (by linarith), rfl⟩
      exact ⟨E z, ⟨z, ⟨hz.2, hz.1⟩, rfl⟩, w, hw, e⟩
  refine ⟨W, hW, hξW, fun x hx => ?_⟩
  have hK := him (isCompact_closedBall (y : ℂ) (ε / 2))
  have h1 : E x ∈ closure (E '' (W ∩ half)) := by
    have h2 : x ∈ closure (W ∩ half) := hW.inter_closure ⟨hx.2, hx.1⟩
    exact ((hE.2 x hx.1).mono (inter_subset_right.trans subset_closure)).mem_closure_image h2
  obtain ⟨η, hη, e⟩ := closure_minimal (hsub.trans (by
    rintro _ ⟨_, ⟨⟨a, ha, rfl⟩, b, hb, e'⟩, rfl⟩
    rw [OnePoint.coe_injective e'] at hb
    exact ⟨a, ⟨subset_closure ha, ball_subset_closedBall hb⟩, rfl⟩)) hK h1
  exact ⟨η, hη, e⟩

/-- **No return to the point of the fusion shortly before the fusion.** -/
theorem no_return {d : Fusion} (hF : N60_4Fin.Fused d) : ∃ t₀ < Fusion.time d, ∀ s, t₀ < s → s < Fusion.time d → (Fusion.r d).tip s ≠ (Fusion.r d).tip (Fusion.time d) := by
  obtain ⟨E, φ, L⟩ := exists_lg hF
  obtain ⟨p, hp, h1, h2⟩ := L.ends
  have hT : (0 : ℝ) < Fusion.time d := by exact_mod_cast hF.time
  have h3 : ∀ᶠ x in 𝓝[Icc 0 1] (1 : ℝ), E x ≠ E p := (L.cont 1 ⟨zero_le_one, le_rfl⟩).eventually_ne h2.symm
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h3
  have hq : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith)
  refine ⟨(Fusion.time d * max 0 (1 - ε) : ℝ).toNNReal, ?_, fun s h4 h5 e => ?_⟩
  · rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]; nlinarith
  have h5' : (s : ℝ) < Fusion.time d := by exact_mod_cast h5
  have h4' : (Fusion.time d * max 0 (1 - ε) : ℝ) < s := (Real.toNNReal_lt_iff_lt_coe (by positivity)).1 h4
  set x : ℝ := s / Fusion.time d with hx
  have hx1 : x < 1 := (div_lt_one hT).2 h5'
  have hx0 : max 0 (1 - ε) < x := (lt_div_iff₀ hT).2 (by linarith)
  have hg : gam d x = gam d 1 := by
    have e1 : ((Fusion.time d : ℝ) * x).toNNReal = s := by rw [hx, mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]
    have e2 : ((Fusion.time d : ℝ) * 1).toNNReal = Fusion.time d := by rw [mul_one, Real.toNNReal_coe]
    show (Fusion.r d).tip _ = (Fusion.r d).tip _
    rw [e1, e2, e]
  have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hx0.le, hx1⟩
  refine hb ⟨?_, Ico_subset_Icc_self hxI⟩ (L.same x hxI p hp (hg.trans h1.symm))
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_right 0 (1 - ε)]

/-- **The colour of an arc of an old bank.** -/
theorem same_colour {d : Fusion} {c : Candidate} {t : ℝ≥0} {W : BankPair} (hG : N60_4Fin.Good d) (ht : t < Fusion.time d) (hW : Lifted d c t W) {s σ : Side} {Z : Curve} (hZ : Z.Simple)
    {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hr : r₁ < r₂) (h1 : r₂ ≤ 1) (hsub : ∀ r ∈ Icc r₁ r₂, Z.run r ∈ (W σ).trace)
    (harc : ∀ r ∈ Icc r₁ r₂, coverIn d.u (Z.run r) ∈ (arm d c s).trace) : s = σ := by
  by_contra hne
  have hP := N47_2Fin.pre_of_ordered hW.enc.1
  refine hP.thin (Z.part r₁ r₂) (N4_5B.simple_part hZ h0 hr h1) ?_
  rw [N47_3Fin.trace_part Z h0 hr.le h1]
  rintro _ ⟨r, hr', rfl⟩
  have hc : ∀ e, (W e).trace ⊆ W.closed := N47_2Fin.walk_closed
  have h2 := harc r hr'
  have hdc : ContinuousOn (coverIn d.u) (W s).trace := by
    obtain ⟨χ, τ, M⟩ := exists_mod hG
    have h4 : pt 0 ∉ W.closed := by
      rw [hW.enc.2.1]; exact zero_out (M.stops.lift t ht.le).2.2.1 (stop_ne hG M ht.le)
    exact fun x hx => (N60_4Fin.coverIn_cont hG.fused.pos fun e => h4 (e ▸ hc s hx)).continuousWithinAt
  rw [show arm d c s = _ from hW.arm s, (N7_4Fin.map_facts' hdc).2.2] at h2
  obtain ⟨q, hq, e⟩ := h2
  have h3 : coverDisk d.u q = coverDisk d.u (Z.run r) := N36_2Fin.inj_toHalf hG.fused.pos e
  exact N47_2Fin.contact_of (hW.inj (hc s hq) (hc σ (hsub r hr')) h3 ▸ hq) (hsub r hr') hne

end IGBlueprint.Lib.N65_3Fin
