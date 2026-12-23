import IGBlueprint.Lib.N46_3FinRep
import IGBlueprint.Lib.N46_3FinDefs
import IGBlueprint.Lib.N34_5FinTip
import IGBlueprint.Lib.N34_5FinDriA
import IGBlueprint.Lib.N29_1B

/-!
# Node 46.3: the radial chain of a traversal and its whole-plane ray

`chain_of`: a valid traversal with its driver and its separator is a radial chain in the sense of 34.2.
`ray_eq`: a whole-plane ray whose inversion has these charts and marks is the traversal in its own clock, with the logarithm on one sheet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint InwardLift
open IGBlueprint.Lib.N45_1Fin (lg bd chart drives_pre points_region past_closed zero_D open_D Pre mem_cl_D)
open IGBlueprint.Lib.N34_5Fin (chart_val chart_diff chart_inj exists_tr tipStep)

variable {d : InwardLift} {s t : ℝ} {w v : ℝ → ℝ} {U : Window} {F G : SphereMap}

/-- **The normalized chart is unique on the disk.** -/
theorem chart_same (h : normalizedDisk U s F) (h' : normalizedDisk U s G) {z : ℂ} (hz : z ∈ D) : G (pt z) = F (pt z) := by
  obtain ⟨u, T, he⟩ := exists_tr h h' subset_rfl
  have h6 : deriv u 0 = 1 := by rw [T.der]; simp
  have hm : MapsTo u (ball 0 1) (closedBall (u 0) 1) := by rw [T.zero]; exact fun z hz => ball_subset_closedBall (T.maps hz)
  have h7 := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := u) (c := 0) (z₀ := 0) (R₁ := 1) (R₂ := 1) T.diff hm
    (mem_ball_self one_pos) (by rw [dslope_same, h6]; simp)
  have h9 : u z = z := by
    have := h7 hz
    simpa [T.zero, h6] using this
  rw [(chart_val h' hz).2, (chart_val h hz).2, he z hz, h9]

/-- The chart of the chain is the chart of the traversal. -/
theorem chain_f (hc : d.clock) (s : ℝ) : normalizedDisk (win (d.regionAt s)) s ((chain d w v).f s) ∧
    ∀ z ∈ D, (chain d w v).f s (pt z) = d.f s (pt z) := by
  have h1 := (hc.2.2.2 s).1
  have h2 : normalizedDisk (win (d.regionAt s)) s ((chain d w v).f s) := Classical.epsilon_spec (p := normalizedDisk (win (d.regionAt s)) s) ⟨_, h1⟩
  exact ⟨h2, fun z hz => chart_same h1 h2 hz⟩

/-- **The chain of a traversal.** -/
theorem chain_of (hd : d.valid) (hw : d.drives w) (hv : d.separator w v) : (chain d w v).chain := by
  have hc := hw.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  refine ⟨⟨isOpen_univ, fun _ _ => subset_univ _, (h1.comp (phys_cont hc)).continuousOn, h2.comp (phys_bot hc), continuousOn_id,
    monotoneOn_id, image_id _, fun t _ => ⟨(h5 _).2, ?_⟩⟩, hv.1, hv.2.1, fun s => (chain_f hc s).1, fun s t hst z hz => ?_⟩
  · show points (win (d.regionAt t)) = connectedComponentIn ((d.X ∘ d.phys) '' Iic t)ᶜ 0
    rw [points_region ⟨h1, h2, h3, h4, h5, h6, h7⟩, image_comp, phys_image hc]; rfl
  · have hp := drives_pre hw
    have e : ((chain d w v).future s 0).inv (t - s).toNNReal z = radialInv (N45_1Fin.drv w s) (t - s).toNNReal z := by
      have e1 : ((chain d w v).future s 0).W = N45_1Fin.drv w s := funext fun r => by
        show w (s + r) + ((0:ℤ):ℝ) * fullTurn = w (s + r)
        simp
      show radialInv _ _ z = _
      rw [e1]
    have hm : radialInv (N45_1Fin.drv w s) (t - s).toNNReal z ∈ D := RadSew.radialInv_mem_D (hp.allGen s).cont hz
    have h8 := hp.read s (t - s).toNNReal z (subset_closure hz)
    rw [Real.coe_toNNReal _ (sub_pos.2 hst).le, add_sub_cancel] at h8
    show value ((chain d w v).f t (pt z)) = value ((chain d w v).f s (pt _))
    rw [e, (chain_f hc t).2 z hz, (chain_f hc s).2 _ hm, h8]

/-! ### The whole-plane ray -/

/-- **The logarithm of the ray at the tip.** -/
theorem tip_log (hw : d.drives w) {x : PlaneRay} (hx : (chain d w v).inverts x) (hg : x.generated) {i : ℤ}
    (hU : x.U s = -w s + i * fullTurn) : deck i (-x.tipLog s) = d.liftAt s := by
  have hc := hw.1
  have hC := chart hc s
  obtain ⟨h1, h2, -, -⟩ := hw.2.2 s
  have hA : x.atTip s := ((hg s).2.2.2 s le_rfl).2.1
  have hK : (0 : ℂ) ∈ x.trace s := mem_insert _ _
  obtain ⟨g1, g2, g3⟩ := N29_1.logAt_diskB hA.1 hK
  obtain ⟨l1, l2, l3⟩ := hC.lg_spec
  set g := logAt D (N29_1.diskB s (x.inv s)) 0 0 with hgd
  have hF : ∀ z ∈ D, z ≠ 0 → localCoord (x.inv s) z = (localCoord (d.f s) z)⁻¹ := fun z hz h0 => by
    have a1 := hx.2.2 s z hz
    rw [(chain_f hc s).2 z hz, (chart_val hC.norm hz).2] at a1
    obtain ⟨y, hy, a2⟩ := N29_1.rd_exists hA.1 hK hz h0
    rw [a2, N21_3.invert_pt, ite_eq_right hy] at a1
    have a3 : localCoord (x.inv s) z = y := congrArg value a2
    rw [a3, ← OnePoint.coe_injective a1, inv_inv]
  have hs : ∀ z ∈ D, Complex.exp (g z + lg (d.f s) s z) = Complex.exp ((-s : ℝ) : ℂ) := fun z hz => by
    rw [Complex.exp_add, g3 z hz, l3 z hz]
    by_cases h0 : z = 0
    · subst h0
      rw [ite_eq_left rfl, hC.norm.2.2]
      simp [N29_1.diskB]
    · have h4 := hC.ne_zero hz h0
      rw [ite_eq_right h0, N29_1.diskB_of_ne h0, hF z hz h0]
      field_simp
      rw [Complex.ofReal_exp]
  have hs' : ∀ z ∈ D, g z = ((-s : ℝ) : ℂ) - lg (d.f s) s z := fun z hz => by
    have := N29_1.eqOn_of_exp_const (convex_ball (0:ℂ) 1).isPreconnected (g1.continuousOn.add l1.continuousOn) hs zero_D z hz
    change g z + lg (d.f s) s z = g 0 + lg (d.f s) s 0 at this
    rw [g2, l2, zero_add] at this
    exact eq_sub_of_add_eq this
  have hcis : cis (-x.U s) = cis (w s) := by
    rw [hU, ← N45_1Fin.cis_turn (w s) (-i)]
    congr 1; push_cast; ring
  have hv' : cis (w s) ∈ closure D := RadSew.mem_closure_D_cis _
  have hp : d.f s (pt (cis (w s))) ≠ pole := by
    rw [show d.f s (pt (cis (w s))) = _ from h1]; exact OnePoint.coe_ne_infty _
  have hb := (hC.bd_spec hv' hp).1
  have hl : Tendsto g (𝓝[D] cis (w s)) (𝓝 (((-s : ℝ) : ℂ) - bd (d.f s) s (cis (w s)))) :=
    (hb.const_sub _).congr' (eventually_mem_nhdsWithin.mono fun z hz => (hs' z hz).symm)
  have hn : (𝓝[D] cis (w s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv'
  have h3 : (w s : ℂ) * Complex.I + bd (d.f s) s (cis (w s)) = d.liftAt s := h2
  rw [N29_1.tipLog_eq, hcis, hl.limUnder_eq, ← h3, hU]
  unfold deck
  push_cast
  ring

/-- **The ray is the traversal in its own clock.** -/
theorem ray_eq (hd : d.valid) (hw : d.drives w) (hv : d.separator w v) {x : PlaneRay} (hx : (chain d w v).inverts x) (hg : x.generated) :
    ∃ j : ℤ, x.logInward j = rpt d ∧ (fun s => -x.U s + j * fullTurn) = w ∧ (fun s => -x.V s + j * fullTurn) = v := by
  obtain ⟨i, hi⟩ := hx.2.1
  have hX : Continuous x.X := by
    have e : x.X = fun s => w s - v s := funext fun s => (hi s).2
    rw [e]
    exact hw.2.1.sub (continuousOn_univ.1 hv.1.2.1)
  have hp := tipStep _ x (chain_of hd hw hv) hg hX hx
  refine ⟨i, ?_, funext fun s => ?_, funext fun s => ?_⟩
  · unfold PlaneRay.logInward rpt
    congr 1
    · funext s
      have h1 := hp.2 s ⟨mem_univ _, fun ⟨u, _, r, _, h2, h3, h4⟩ => (h2.trans h3).ne h4⟩
      have h0 : d.X (d.phys s) ≠ 0 := (hd.2.2.2.2.1 _).2
      rw [show (chain d w v).η s = d.X (d.phys s) from rfl, N21_3.invert_pt, ite_eq_right h0] at h1
      have h2 : (d.X (d.phys s))⁻¹ = x.η s := OnePoint.coe_injective h1
      show (x.η s)⁻¹ = _
      rw [← h2, inv_inv]; rfl
    · exact funext fun s => tip_log hw hx hg (hi s).1
  · show -x.U s + i * fullTurn = w s
    rw [(hi s).1]; show -(-w s + _) + _ = _; ring
  · show -(x.U s + x.X s) + i * fullTurn = v s
    rw [(hi s).1, (hi s).2]; show -(-w s + _ + (w s - v s)) + _ = _; ring

end IGBlueprint.Lib.N46_3Fin
