import IGBlueprint.Lib.N37_4FinHtsBnk
import IGBlueprint.Lib.N37_4FinHtsArc

/-!
# Node 37.4, heights at a tip: the boundary values in a view at the tip

`tip_limits`: for one choice of the logarithm and of the angle the field of a view at the tip has the boundary value `-λ` on the left bank and
`λ` on the right bank.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N29_5Fin (lt)
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Psi_diff Lam Lam_spec Tp Psi_period)

variable {e : PlaneRay} {p : Seed} {T s₀ t₀ : ℝ} {v : SlitView} {C B : Window}

/-- The point of the tip in the chart. -/
theorem tip_place (h : Ln e) {y : ℝ} (hy : e.inv T (cpt y) = pt (e.η T)) : ∃ k : ℤ, y = -e.U T + 2 * π * k := by
  have h1 := N28_1Fin.access_unique h.fine.good T (IGBlueprint.Lib.N28_1Fin.cis_mem_circle y) hy
  refine cpt_inj ?_
  show pt (cis y) = pt (cis (-e.U T))
  rw [h1, N29_6Fin.cis_w]

/-- **The transition map to the chart of the tip time**, normalized at the tip. -/
theorem exists_tip_trans (V : TipBk e T v) (hv : v.valid B) (hB : points B ⊆ e.exterior T) :
    ∃ (ψ : ℂ → ℂ) (g : ℝ → ℝ), Edge ψ v.I ∧ (∀ z ∈ H, localCoord v.f z = cexp (Psi e T (ψ z))) ∧ StrictMonoOn g v.I ∧ ContinuousOn g v.I ∧
      g 0 = -e.U T ∧ (∀ x ∈ v.I, e.inv T (cpt (g x)) = v.f (realPt x)) ∧ ∀ x ∈ v.I, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (g x : ℂ)) ∧
        ∀ ρ > 0, ∃ δ > 0, ball (g x : ℂ) δ ∩ H ⊆ ψ '' (ball (x : ℂ) ρ ∩ H) := by
  have h := V.ln
  have hg := h.fine.gen
  obtain ⟨ψ, E, hψ⟩ := exists_edge hg hv hB V.op V.oc subset_rfl (fun x hx => by
    by_cases h0 : x = 0
    · exact ⟨_, mem_trace_of le_rfl, by rw [h0]; exact V.tip⟩
    · rcases V.bank x hx h0 with h1 | ⟨ρ, hρ, h1, -⟩
      · exact ⟨0, N29_7Fin.zero_mem_trace e T, h1⟩
      · exact ⟨_, mem_trace_of hρ, h1⟩)
  obtain ⟨g, gm, gc, gv⟩ := E.exists_val
  have hval : ∀ x ∈ v.I, e.inv T (cpt (g x)) = v.f (realPt x) := fun x hx => edge_val hg hv hψ E.maps hx (gv x hx).1
  obtain ⟨k, hk⟩ := tip_place h ((hval 0 V.z0).trans V.tip)
  -- the shift by a multiple of the period
  have hsh : ∀ z : ℂ, z ∈ H → z + 2 * π * ((-k : ℤ) : ℂ) ∈ H := fun z hz => by
    show 0 < (z + 2 * π * ((-k : ℤ) : ℂ)).im
    have : (z + 2 * π * ((-k : ℤ) : ℂ)).im = z.im := by simp
    rw [this]; exact hz
  set ψ' : ℂ → ℂ := fun z => ψ z + 2 * π * ((-k : ℤ) : ℂ) with hψ'
  have hdist : ∀ z w : ℂ, dist (z + 2 * π * ((-k : ℤ) : ℂ)) (w + 2 * π * ((-k : ℤ) : ℂ)) = dist z w := fun z w => dist_add_right _ _ _
  have hcast : ∀ x : ℝ, ((g x + 2 * π * (-k : ℤ) : ℝ) : ℂ) = (g x : ℂ) + 2 * π * ((-k : ℤ) : ℂ) := fun x => by push_cast; ring
  refine ⟨ψ', fun x => g x + 2 * π * (-k : ℤ), ⟨V.op, V.oc, E.diff.add_const _, fun z hz w hw h1 => E.inj hz hw (add_right_cancel h1),
    fun z hz => hsh _ (E.maps hz), fun x hx => ?_⟩, fun z hz => ?_, fun a ha b hb hab => by simp only; linarith [gm ha hb hab],
    gc.add continuousOn_const, by simp only; rw [hk]; push_cast; ring, fun x hx => by simp only; rw [cpt_period]; exact hval x hx, fun x hx => ⟨?_, fun ρ hρ => ?_⟩⟩
  · refine (E.lim x hx).congr fun z => ?_
    simp [hψ']
  · rw [hψ z hz, hψ', Psi_period, Complex.exp_sub]
    have : cexp (2 * π * ((-k : ℤ) : ℂ) * I) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-k)
      rw [← this]; ring_nf
    rw [this, div_one]
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsh _ (E.maps hz)⟩
    simp only [hcast]
    exact ((gv x hx).1.mono_right nhdsWithin_le_nhds).add_const _
  · obtain ⟨δ, hδ, h1⟩ := (gv x hx).2.2 ρ hρ
    refine ⟨δ, hδ, fun y hy => ?_⟩
    simp only [hcast] at hy
    have e1 : y - 2 * π * ((-k : ℤ) : ℂ) + 2 * π * ((-k : ℤ) : ℂ) = y := sub_add_cancel _ _
    obtain ⟨z, hz, h2⟩ := h1 (show y - 2 * π * ((-k : ℤ) : ℂ) ∈ ball (g x : ℂ) δ ∩ H from ⟨by
      rw [mem_ball, ← hdist, e1]; exact hy.1, by
      have : (y - 2 * π * ((-k : ℤ) : ℂ)).im = y.im := by simp
      show 0 < (y - 2 * π * ((-k : ℤ) : ℂ)).im
      rw [this]; exact hy.2⟩)
    exact ⟨z, hz, by simp only [hψ']; rw [h2, e1]⟩

/-- **The boundary values in a view at the tip.** -/
theorem tip_limits (hp : p.good) (V : TipBk e T v) (La : Lst e T s₀ t₀) (hv : v.valid B) (hB : points B ⊆ e.exterior T) {M : Fld C} (φ : ℝ)
    (hM : ∀ s : ℚ, (s : ℝ) < T → Aft s₀ t₀ s → StgVal p e s (points B) fun z => hvalue M z + φ * p.σ) :
    ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), v.lifts L α ∧
      (∀ x ∈ v.I, 0 < x → Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ)) (𝓝 (lam p.q))) ∧
      (∀ x ∈ v.I, x < 0 → Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ)) (𝓝 (-lam p.q))) ∧
      ∃ K, ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), ‖L z‖ ≤ K := by
  have h := V.ln
  have hg := h.fine.gen
  obtain ⟨ψ, g, E, hψ, gm, gc, g0, gv, gt⟩ := exists_tip_trans V hv hB
  obtain ⟨w, R, L₁, Bk⟩ := exists_banks h V.fresh La
  obtain ⟨ω, hω, hωa, hω0⟩ := E.exists_turn ⟨0, V.z0⟩
  have hΛ := Lam_spec hg T
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set L : ℂ → ℂ := fun z => Psi e T (ψ z) with hL
  set α : ℂ → ℝ := fun z => (L z).im + Lam e T (ψ z, ψ z) + ω z with hα
  have hPd := Psi_diff hg T
  have hLd : DifferentiableOn ℂ L H := hPd.comp E.diff E.maps
  have hdiag : MapsTo (fun z => (ψ z, ψ z)) H (Tp e T) := fun z hz => Or.inl ⟨E.maps hz, E.maps hz⟩
  have hlift : v.lifts L α := by
    refine ⟨hLd, fun z hz => (hψ z hz).symm, ?_, fun z hz => ?_⟩
    · exact ((Complex.continuous_im.comp_continuousOn hLd.continuousOn).add
        (hΛ.cont.comp (E.diff.continuousOn.prodMk E.diff.continuousOn) hdiag)).add hω
    · have h1 : HasDerivAt ψ (deriv ψ z) z := (E.diff.differentiableAt (hHo.mem_nhds hz)).hasDerivAt
      have h2 : HasDerivAt (Psi e T) (deriv (Psi e T) (ψ z)) (ψ z) := (hPd.differentiableAt (hHo.mem_nhds (E.maps hz))).hasDerivAt
      have h3 : HasDerivAt (localCoord v.f) (cexp (L z) * (deriv (Psi e T) (ψ z) * deriv ψ z)) z := by
        refine (h2.comp z h1).cexp.congr_of_eventuallyEq ?_
        filter_upwards [hHo.mem_nhds hz] with w hw using hψ w hw
      have h4 := hΛ.arg _ (hdiag hz)
      rw [dslope_same] at h4
      rw [h3.deriv]
      have := arg_mul (arg_exp (L z)) (arg_mul h4 (hωa z hz))
      rwa [← add_assoc] at this
  set u : ℂ → ℝ := fun z => hvalue M z + φ * p.σ with hu
  have hsplit : ∀ z ∈ H, hvalue M (localCoord v.f z) + viewShift p φ L α z = urd p e T u (ψ z) - p.σ * ω z := fun z hz => by
    unfold viewShift urd
    rw [hψ z hz]
    simp only [hu, hα, hL]
    ring
  have hmaps : ∀ x ∈ v.I, ∃ δ > 0, MapsTo (fun y => cexp (Psi e T y)) (H ∩ ball (g x : ℂ) δ) (points B) := fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := (gt x hx).2 1 one_pos
    refine ⟨δ, hδ, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := h1 ⟨hy.2, hy.1⟩
    show cexp (Psi e T (ψ z)) ∈ _
    rw [← hψ z hz.2]
    exact hv.1 ((view_conf hv).2.mapsTo hz.2)
  have hall : ∀ x ∈ v.I, ∀ c : ℝ, Tendsto (urd p e T u) (𝓝[H] (g x : ℂ)) (𝓝 c) →
      Tendsto (fun z => hvalue M (localCoord v.f z) + viewShift p φ L α z) (𝓝[H] (x : ℂ)) (𝓝 c) := fun x hx c hc => by
    have h1 := (hc.comp (gt x hx).1).sub ((hω0 x hx).const_mul p.σ)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hsplit z hz).symm
  -- a rational time after a given one
  have late : ∀ r < T, ∃ s : ℚ, r < s ∧ (s : ℝ) < T ∧ Aft s₀ t₀ s := fun r hr => by
    have k1 : 0 < s₀ → lt s₀ < T := fun h0 => (La.st h0).lt_of_ne fun h1 => by
      obtain ⟨ht, h2, h3⟩ := Bks.contact h La h0
      exact V.fresh _ ((La.tt ht).lt_of_ne fun h4 => h3 (h1.trans h4.symm)) (by rw [← h2, h1])
    have k2 : 0 < t₀ → lt t₀ < T := fun h0 => (La.tt h0).lt_of_ne fun h1 => by
      have hs : 0 < s₀ := La.s0.1.lt_of_ne' fun h2 => h0.ne' ((La.zero_iff h).1 h2)
      obtain ⟨-, h2, h3⟩ := Bks.contact h La hs
      exact V.fresh _ ((La.st hs).lt_of_ne fun h4 => h3 (h4.trans h1.symm)) (by rw [h2, h1])
    have k3 : (if 0 < s₀ then lt s₀ else r) < T := by split_ifs with h0; exacts [k1 h0, hr]
    have k4 : (if 0 < t₀ then lt t₀ else r) < T := by split_ifs with h0; exacts [k2 h0, hr]
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (max_lt hr (max_lt k3 k4))
    refine ⟨s, (le_max_left _ _).trans_lt h1, h2, fun h0 => ?_, fun h0 => ?_⟩
    · have := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1
      rwa [ite_eq_left h0] at this
    · have := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1
      rwa [ite_eq_left h0] at this
  refine ⟨L, α, hlift, fun x hx hx0 => hall x hx _ ?_, fun x hx hx0 => hall x hx _ ?_, ?_⟩
  · have hin := V.right La Bk gm gc g0 gv x hx hx0
    have hRi : R (g x) ∈ R '' Ioo (-e.U T) w := mem_image_of_mem _ hin
    rw [Bk.Ri] at hRi
    obtain ⟨s, h1, h2, h3⟩ := late _ hRi.2
    obtain ⟨δ, hδ, h4⟩ := hmaps x hx
    have h5 := hM s h2 h3
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, T = s + c := ⟨⟨T - s, by linarith⟩, by change T = s + (T - s); ring⟩
    clear_value u
    clear hall hsplit hlift hdiag hΛ hPd hLd hL hα gt hψ gv
    subst hc
    exact arc_right hp h La Bk h3 h5 hin h1 hδ h4
  · have hin := V.left La Bk gm gc g0 gv x hx hx0
    have hw : g x + 2 * π ∈ Ioo w (-e.U T + 2 * π) := ⟨by linarith [hin.1], by linarith [hin.2]⟩
    have hLi : L₁ (g x + 2 * π) ∈ L₁ '' Ioo w (-e.U T + 2 * π) := mem_image_of_mem _ hw
    rw [Bk.Li] at hLi
    obtain ⟨s, h1, h2, h3⟩ := late _ hLi.2
    obtain ⟨δ, hδ, h4⟩ := hmaps x hx
    have h5 := hM s h2 h3
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, T = s + c := ⟨⟨T - s, by linarith⟩, by change T = s + (T - s); ring⟩
    clear_value u
    clear hall hsplit hlift hdiag hΛ hPd hLd hL hα gt hψ gv
    subst hc
    exact arc_left hp h La Bk h3 h5 hin h1 hδ h4
  · have h1 := (N29_7Fin.Psi_cont hg (N29_7Fin.vis_tip hg h.fine.ne T)).tendsto.mono_left (nhdsWithin_mono _ H_im)
    have h2 := (gt 0 V.z0).1
    rw [g0] at h2
    have h3 := (h1.comp h2).norm.eventually (gt_mem_nhds (lt_add_one _))
    exact ⟨_, h3.mono fun z hz => hz.le⟩

end IGBlueprint.Lib.N37_4Fin
