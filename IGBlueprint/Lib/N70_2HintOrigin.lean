import IGBlueprint.S66ProperData
import IGBlueprint.S47TipsData
import IGBlueprint.S69CopiesData
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N27_4_ArcClock
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N11_2FinStaTube
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.CurveMapCongr
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N59_2FinCovA

/-! Under node 66.3 the two banks start along the two extreme half paths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N70_2Hint

open IGBlueprint

private theorem closureHalf_cases {x : Sph} (hx : x ∈ closure half) :
    x = pole ∨ ∃ z : ℂ, x = pt z ∧ 0 ≤ z.im := by
  induction x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    refine Or.inr ⟨z, rfl, le_of_not_gt fun hz => ?_⟩
    have hO : IsOpen (((↑) : ℂ → Sph) '' {w : ℂ | w.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨y, ⟨w, hw, rfl⟩, v, hv, he⟩ := mem_closure_iff.1 hx _ hO ⟨z, hz, rfl⟩
    have : v = w := OnePoint.coe_injective he
    subst this
    exact absurd (show (0:ℝ) < v.im from hv) (not_lt.2 (le_of_lt hw))

private theorem exp_turn {v : ℂ} (hv : 0 ≤ v.im) (u : ℂ) :
    pt (cis (2*u.arg) * Complex.exp (coverTurn v)) ∈ closure disc := by
  have hn : ‖cis (2*u.arg) * Complex.exp (coverTurn v)‖ ≤ 1 := by
    have hc : ‖cis (2*u.arg)‖ = 1 := by
      unfold cis; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hc, one_mul, Complex.norm_exp, N59_2Fin.coverTurn_re, Real.exp_le_one_iff]
    exact neg_nonpos.2 (div_nonneg hv (Complex.normSq_nonneg _))
  have h1 : cis (2*u.arg) * Complex.exp (coverTurn v) ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    simpa using hn
  exact map_mem_closure OnePoint.continuous_coe h1 (fun w hw => ⟨w, hw, rfl⟩)

theorem trace_map_on {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) :
    (c.map f).trace = f '' c.trace := by
  have hF : ContinuousOn (f ∘ c.run) unitInterval :=
    hf.comp (N17_2Window.continuous_run c).continuousOn (mapsTo_image _ _)
  rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl, N5_2.trace_ofFun hF, image_comp]
  rfl

/-- The disk cover sends the closed half plane into the closed disk. -/
theorem coverDisk_mem (u : ℂ) {x : Sph} (hx : x ∈ closure half) :
    coverDisk u x ∈ closure disc := by
  unfold coverDisk
  split_ifs with h0
  · refine map_mem_closure OnePoint.continuous_coe
      (s := Metric.ball (0:ℂ) 1) (subset_closure (Metric.mem_ball_self one_pos)) ?_
    exact fun w hw => ⟨w, hw, rfl⟩
  obtain rfl | ⟨z, rfl, hz⟩ := closureHalf_cases hx
  · exact exp_turn (le_refl (0:ℂ).im) u
  · exact exp_turn hz u

/-- The two banks of node 66.3 start along the half paths of the two extreme programs. -/
theorem extreme_agrees (K : ℝ) (w : Word) (u : ℂ) (hu : u ∈ H) (h663 : lowerProper K w u) :
    ∀ᵐ g ∂w.field K, ∀ s, ((geometricBanks K w u g s).map (coverDisk u)).initialAgreement
      ((HitProgram.extreme s).origin K w u g) := by
  filter_upwards [h663.1.2.2, h663.2.2] with g hsh hm s
  obtain ⟨hprop, -⟩ := hsh
  obtain ⟨⟨hact, hmatch⟩, -⟩ := hm
  set Z := geometricBanks K w u g with hZ
  set F := coverDisk u with hF
  have hocc := hprop.2.2.2.2
  have hclosed : Z.closed ⊆ closure half := hocc.1.2.2.1
  have hcF : ContinuousOn F Z.closed := hocc.2.1
  have htr : (Z s).trace ⊆ Z.closed := by
    intro z hz
    refine Or.inr ?_
    cases s
    · exact Or.inl hz
    · exact Or.inr hz
  have hcompact : IsCompact (Z s).trace :=
    isCompact_Icc.image (N17_2Window.continuous_run _)
  have hFs : ContinuousOn F (Z s).trace := hcF.mono htr
  set Y := (Z s).map F with hY
  have hYt : Y.trace = F '' (Z s).trace := trace_map_on hFs
  have hYd : Y.trace ⊆ closure disc := by
    rw [hYt]
    rintro _ ⟨x, hx, rfl⟩
    exact coverDisk_mem u (hclosed (htr hx))
  set h : Sph → Sph := exchange ∘ diskToHalf u with hh
  have hhc : Continuous h :=
    N17_2Rev.continuous_exchange.comp (N59_2.diskToHalf_continuous hu)
  set X := (fusedAt K w g u).parentArm s with hX
  have hXY : X = Y.map h := by
    have h1 : (Z s).map (coverOut u) = X := hmatch s
    rw [← h1]
    have h2 : ((Z s).map F).map h = (Z s).map (h ∘ F) :=
      N17_2Chart.map_map hcompact isCompact_univ Subset.rfl hFs (mapsTo_univ _ _)
        hhc.continuousOn
    rw [hY, h2]
    rfl
  have hXt : X.trace = h '' Y.trace := by
    rw [hXY]; exact trace_map_on hhc.continuousOn
  have hinv : ∀ y ∈ closure disc, roundOut u (h y) = y := by
    intro y hy
    have : exchange (exchange (diskToHalf u y)) = diskToHalf u y :=
      N3_2.exchange_exchange _
    change roundIn u (exchange (exchange (diskToHalf u y))) = y
    rw [this]
    exact N47_2Fin.roundIn_dth hu hy
  have hdc : IsCompact (closure disc) := isClosed_closure.isCompact
  have hro : ContinuousOn (roundOut u) (h '' closure disc) := by
    have hinj : InjOn h (closure disc) := by
      intro a ha b hb e
      rw [← hinv a ha, ← hinv b hb, e]
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    refine ⟨h '' (C ∩ closure disc),
      ((hdc.inter_left hC).image hhc).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      rw [mem_preimage, hinv y hy] at hz
      exact ⟨⟨y, ⟨hz, hy⟩, rfl⟩, y, hy, rfl⟩
    · rintro ⟨⟨y, ⟨hyC, hyd⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hinv y hyd]; exact hyC, y, hyd, rfl⟩
  have hXd : X.trace ⊆ h '' closure disc := hXt ▸ image_mono hYd
  have hroX : ContinuousOn (roundOut u) X.trace := hro.mono hXd
  have hXc : IsCompact X.trace := isCompact_Icc.image (N17_2Window.continuous_run _)
  have hback : X.map (roundOut u) = Y := by
    have h1 : (Y.map h).map (roundOut u) = Y.map (roundOut u ∘ h) :=
      N17_2Chart.map_map (isCompact_Icc.image (N17_2Window.continuous_run _)) hXc
        Subset.rfl hhc.continuousOn (hXt ▸ mapsTo_image _ _) hroX
    rw [hXY] at hroX ⊢
    rw [h1]
    have h3 : Y.map (roundOut u ∘ h) = Y.map id :=
      CurveMapCongr.map_congr fun y hy => hinv y (hYd hy)
    rw [h3]
    exact N1_1.map_id Y
  obtain ⟨hstart, hfinish, hstem⟩ := hact.1 s
  set S := (outwardArrival K w u (s.θ + π) g).stem with hS
  have hstem' : X.through (frontier half) = S := hstem
  have horigin : (HitProgram.extreme s).origin K w u g = S.map (roundOut u) := by
    rfl
  have hpre : S.Prefix X := by
    refine ⟨X.firstTime (frontier half), N15_3G1Cut.firstTime_mem _ _, ?_⟩
    exact hstem'
  have hSX : S.trace ⊆ X.trace := by
    rw [← hstem']
    exact (N15_3G1Cut.trace_through_subset _ _).trans
      (image_mono (Icc_subset_Icc le_rfl (N15_3G1Cut.firstTime_mem _ _).2))
  refine ⟨S.map (roundOut u), ?_, ?_, ?_⟩
  · have hSne : S.start ≠ S.finish := by
      have hstart' : X.start = pt (-u⁻¹) := hstart
      have hfin' : X.finish = pole := hfinish
      have hfr : pole ∈ frontier half :=
        ⟨N4_5.pole_mem_closure_half, fun h => by
          obtain ⟨z, -, hz⟩ := interior_subset h
          exact OnePoint.coe_ne_infty z hz⟩
      have h1 : S.start = X.start := by
        rw [← hstem']
        change (X.part 0 (X.firstTime (frontier half))).run 0 = X.run 0
        rw [N11_2FinSta.run_part (N15_3G1Cut.firstTime_mem _ _) ⟨le_rfl, zero_le_one⟩, mul_zero]
      have h2 : S.finish = X.run (X.firstTime (frontier half)) := by
        rw [← hstem']
        change (X.part 0 (X.firstTime (frontier half))).run 1 = _
        rw [N11_2FinSta.run_part (N15_3G1Cut.firstTime_mem _ _) ⟨zero_le_one, le_rfl⟩, mul_one]
      have h3 : X.run (X.firstTime (frontier half)) ∈ frontier half := by
        rcases (N15_3G1Cut.firstTime_mem X (frontier half)).2.lt_or_eq with h | h
        · exact N27_4.run_firstTime_mem isClosed_frontier h
        · rw [h]
          change X.finish ∈ frontier half
          rw [hfin']; exact hfr
      intro e
      rw [h1, h2, hstart'] at e
      rw [← e, N1_1.isOpen_half.frontier_eq] at h3
      refine h3.2 (N1_1.pt_mem_half_iff.2 ?_)
      have hu' : 0 < u.im := hu
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hu' (Complex.normSq_pos.2 fun h => by simp [h] at hu')
    have hSt : (S.map (roundOut u)).trace = roundOut u '' S.trace :=
      trace_map_on (hroX.mono hSX)
    have hmem1 : S.start ∈ S.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hmem2 : S.finish ∈ S.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine ⟨roundOut u S.start, hSt ▸ ⟨_, hmem1, rfl⟩, roundOut u S.finish,
      hSt ▸ ⟨_, hmem2, rfl⟩, fun e => hSne ?_⟩
    obtain ⟨a, ha, ea⟩ := hXd (hSX hmem1)
    obtain ⟨b, hb, eb⟩ := hXd (hSX hmem2)
    rw [← ea, ← eb, hinv a ha, hinv b hb] at e
    rw [← ea, ← eb, e]
  · rw [← hback]
    exact N11_1Rep.prefix_map hpre hroX
  · rw [horigin]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    exact N1_1.part_zero_one _

end IGBlueprint.Lib.N70_2Hint
