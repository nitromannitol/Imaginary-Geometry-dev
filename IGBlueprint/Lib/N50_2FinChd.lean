import IGBlueprint.Lib.N50_2FinLft
import IGBlueprint.Lib.N50_2FinKap
import IGBlueprint.Lib.N50_2FinMrk
import IGBlueprint.Lib.N50_2FinCov

/-!
# Node 50.2: the first chord of the path to the target

`chd_det`: the lifted path to the target of a clean host begins with the chord of the common disk. `pathStep`: the step `PathStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis usr Two Fit)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N62_7Fin (map_ofFun)
open IGBlueprint.Lib.N57_2Fin (liftC trace_eq)

local notation "I" => unitInterval

variable {d : Host} {F : SphereMap} {C : Chamber}

/-- The lift of the common disk does not contain the image of the target. -/
theorem lift_ne (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) {x : Sph} (hx : x ∈ closure half) : F x ≠ pt 0 := fun e => by
  have h1 := hF.eq hx
  have h2 : x = N5_3Fin.ofRound (N5_3Fin.toRound x) := (N5_3Fin.ofRound_toRound hx).symm
  have h3 := Gh_eq S R (z := N5_3Fin.toRound x) (mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hx))
  rw [← h2, ← h1] at h3
  have h4 : d.inC (coverIn d.q (F x)) = pt (Complex.exp (Gh d (N5_3Fin.toRound x)) + d.u) := h3
  rw [e, show coverIn d.q (pt 0) = pt d.q by
    show diskToHalf d.q (coverDisk d.q (pt 0)) = _
    rw [show coverDisk d.q (pt 0) = pt 0 from ite_eq_left rfl]; exact N36_2Fin.toHalf_zero, S.q_eq] at h4
  have h5 := OnePoint.coe_injective h4
  exact Complex.exp_ne_zero (Gh d (N5_3Fin.toRound x)) (by linear_combination -h5)

/-- The lift of the common disk goes to the closed half-plane. -/
theorem lift_cl (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) {x : Sph} (hx : x ∈ closure half) : coverIn d.q (F x) ∈ closure half := by
  have cF : ContinuousOn F (closure half) := hF.strip.1.1.2
  have hU : MapsTo F half half := fun y hy => by
    have h1 : F y ∈ C.U := hF.strip.1.1.1.2.2.1.mapsTo hy
    obtain ⟨v, -, e⟩ := hF.comp
    rw [e] at h1
    exact (connectedComponentIn_subset _ _ h1).1
  have e : ∀ y ∈ closure half, coverIn d.q (F y) = diskToHalf d.q (pt (trn d * Complex.exp (Complex.I * N59_2Fin.wc (F y)))) := fun y hy => by
    rw [← coverIn_up, N60_2Fin.up_wc (lift_ne hc S R hF hy)]
  have c : ContinuousOn (fun y => diskToHalf d.q (pt (trn d * Complex.exp (Complex.I * N59_2Fin.wc (F y))))) (closure half) := by
    refine ((N59_2Fin.continuous_diskToHalf _ S.q_mem).comp OnePoint.continuous_coe).comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul fun y hy => ?_)))
    exact (N59_2Fin.continuousAt_wc (lift_ne hc S R hF hy)).comp_continuousWithinAt (cF y hy)
  have m : MapsTo (fun y => diskToHalf d.q (pt (trn d * Complex.exp (Complex.I * N59_2Fin.wc (F y))))) half (closure half) := fun y hy => by
    refine toHalf_cl S.q_mem (mem_closedBall_zero_iff.2 ?_)
    have h1 := hU hy
    rw [← N60_2Fin.up_wc (lift_ne hc S R hF (subset_closure hy))] at h1
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.2 (half_up h1).le
  rw [e x hx]
  have := m.closure_of_continuousOn c hx
  rwa [isClosed_closure.closure_eq] at this

/-- **The first chord**, for one host. -/
theorem chd_det (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) {Q : ℝ → ℝ} {T₀ : ℝ≥0} (W : Swi d Q T₀)
    {m' : ℝ} {κ : ℝ → ℝ} (Kp : Kap d ((RT d.K d.q d.g).path.map (diskToHalf d.q)) (Q ((pairedFill d.K d.v).firstTime {pt d.qV})) m' κ)
    (hβ : ∀ t ∈ I, ((RT d.K d.q d.g).path.map (diskToHalf d.q)).run t ∈ closure half) : Chd d F C := by
  obtain ⟨f, ψ, f1, f2, f3, f4, f5, f6, P1, P2⟩ := fut_run W.good W.pos
  obtain ⟨φ, X, eX⟩ := W.clk
  obtain ⟨⟨hE, e1, e2⟩, hi⟩ := hF.strip
  have m0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  have cF : ContinuousOn F (closure half) := hE.2
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0I : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  -- the clock of the chord after the restart
  have X0 : Mon φ 0 1 0 1 := ⟨X.mono, X.maps, fun y hy => X.surj hy⟩
  have hu0 : usr T₀ ∈ Icc (0:ℝ) 1 := by have := P1.maps 0 h0I; have h := P1.left zero_le_one; rw [← h]; exact ⟨by rw [h]; unfold usr; positivity, this.2⟩
  have X1 : Mon φ (usr T₀) 1 (Q ((pairedFill d.K d.v).firstTime {pt d.qV})) 1 := by
    have := Mon.of_cont (X0.mono.mono (Icc_subset_Icc_left hu0.1)) (X0.cont.mono (Icc_subset_Icc_left hu0.1)) hu0.2
    rwa [eX, X0.right zero_le_one] at this
  have M1 := P1.comp X1
  have M := M1.comp Kp.clk
  have hGe : ∀ u ∈ I, d.inC (coverIn d.q (F (f u))) = d.inV (toV d (f u)) := fun u hu => hF.eq (f6 u hu)
  have hcm : ∀ u ∈ I, coverIn d.q (F (f u)) ∈ closure half := fun u hu => lift_cl hc S R hF (f6 u hu)
  have key : ∀ u ∈ I, ((RT d.K d.q d.g).path.map (diskToHalf d.q)).run ((κ ∘ (φ ∘ ψ)) u) = diskToHalf d.q (coverDisk d.q (F (f u))) := fun u hu => by
    have h1 := Kp.run (φ (ψ u)) (M1.maps u hu)
    have hψ : ψ u ∈ Icc (0:ℝ) 1 := ⟨hu0.1.trans (P1.maps u hu).1, (P1.maps u hu).2⟩
    rw [X.run (ψ u) hψ, P2 u hu, ← W.chart (f6 u hu), ← hGe u hu] at h1
    have h2 := Kp.clk.maps _ (M1.maps u hu)
    exact hc.2.2.2.1 (hβ _ ⟨h2.1, h2.2.trans Kp.lt.le⟩) (hcm u hu) h1
  have cG : ContinuousOn (fun u => F (f u)) I := cF.comp f1 f6
  obtain ⟨a1, a2, a3, a4⟩ := lift_det Rr S.q_mem (G := fun u => F (f u)) cG (fun u hu => lift_ne hc S R hF (f6 u hu))
    (by show F (f 0) = pole; rw [f3, e1, hF.enter])
    (fun u hu h e => f5 u hu h (hi (f6 u hu) N1_1.pole_mem_closure_half (by show F (f u) = F pole; rw [← f4]; exact e)))
    (by show F (f 1) ≠ pole
        rw [f4]; intro e
        have := hi N1_1.pole_mem_closure_half m0 (e.trans (e1.trans hF.enter).symm)
        exact OnePoint.coe_ne_infty _ this.symm) M Kp.lt key
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  have el : C.leave = F (f 1) := by rw [f4]; exact e2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (pth d).firstTime {C.enter} = 0
    rw [ep, hF.enter]; exact a1
  · show 0 < (pth d).firstTime {C.leave}
    rw [ep, el]; exact a2
  · show (pth d).firstTime {C.leave} < 1
    rw [ep, el]; exact a3
  · show (pth d).part ((pth d).firstTime {C.enter}) ((pth d).firstTime {C.leave}) = _
    rw [ep, el, hF.enter, a1, a4, W.fut, f2, map_ofFun f1 cG]

/-- The branch to the target stays in the closed half-plane. -/
theorem branch_cl {r : Radial} {q : ℂ} (hq : q ∈ H) (R : Rgd q r) : ∀ t ∈ I, (r.path.map (diskToHalf q)).run t ∈ closure half := by
  obtain ⟨φ, P1, -, P3⟩ := half_clock R.whole hq
  intro t ht
  obtain ⟨s, hs, rfl⟩ := P1.surj t ht
  rw [P3 s hs]
  have h1 : MapsTo (fun z : ℂ => diskToHalf q (pt z)) D half := fun z hz => N49_1Fin.toHalf_D hq ▸ mem_image_of_mem _ hz
  have h2 : ∀ z : ℂ, ‖z‖ ≤ 1 → diskToHalf q (pt z) ∈ closure half := fun z hz =>
    h1.closure ((N59_2Fin.continuous_diskToHalf _ hq).comp OnePoint.continuous_coe) (show z ∈ closure (ball (0:ℂ) 1) by
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz)
  unfold N47_2Fin.pathF
  split_ifs
  · refine h2 _ ?_
    show ‖radialTip r.W _‖ ≤ 1
    rw [← N23_1.radialCoverTip_exp R.gen.cont (R.gen.gen0 _), N23_1Fin.norm_exp_I_mul]
    have := N23_1Fin.radialCoverTip_im_nonneg' R.gen 0 (s / (1 - s)).toNNReal
    rw [N23_1Fin.shiftW_zero] at this
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 this)
  · exact h2 0 (by simp)

/-- **The first chord**, for one host with its marks. -/
theorem pth_det {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (R₀ : resolved d) (hF : Fra d F C)
    {Q : ℝ → ℝ} {θ : I → ℝ} (B : Blo d Q θ) (G : Stg d.K d.v) (Rr : Rgd d.q (RT d.K d.q d.g)) {T₀ : ℝ≥0} (W : Swi d Q T₀)
    (hm : (upF d).projectsTo half (pt d.q) ((RT d.K d.q d.g).path.map (diskToHalf d.q))) : Chd d F C := by
  obtain ⟨s, Cg⟩ := cfg_of M hc S B
  obtain ⟨r₁, T⟩ := tip_of B Cg
  obtain ⟨g, N⟩ : ∃ g, Lnk (upF d) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  have hqh : pt d.q ∈ half := ⟨_, S.q_mem, rfl⟩
  have hβ := branch_cl S.q_mem Rr
  obtain ⟨Q', P'⟩ := (N36_2Fin.projects_iff (by rw [N.trace]; exact subset_closure hqh) (by
    rw [N.start]; intro e
    have := S.q_mem
    rw [OnePoint.coe_injective e] at this
    exact lt_irrefl (0:ℝ) this)).1 hm
  obtain ⟨m₁, m, Lv⟩ := lev_det M hc S B Cg T N P'
  have cV : ContinuousOn d.inV (closure half) := by
    have e : d.inV = translate d.u ∘ (d.V.chartAt 0 ∘ exchange) := funext fun x => inV_eq d x
    rw [e]; exact (N5_2.continuous_translate _).comp_continuousOn B.blk.cf
  obtain ⟨m', κ, Kp⟩ := exists_kap r₁.2.1 N.cf cV S.q_mem B.cho.prj P' Lv hβ (fun t ht => by
    rw [← G.path]
    exact (N8_2Fin.cont_path G.good.1).1 ⟨t, ht, rfl⟩)
  have e1 : Q r₁ = Q ((pairedFill d.K d.v).firstTime {pt d.qV}) := by rw [T.same, Cg.eq]
  rw [e1] at Kp
  exact chd_det hc S R₀ hF Rr W Kp hβ

/-- **The step `PathStep`.** -/
theorem pathStep : PathStep := by
  intro A K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 A.h362
  have hv := (A.h483 K hK).1
  have h2K := N48_1Fin.dual_wide hK
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (N36_2Fin.trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit A.h343 A.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae A K z L R hK hR, siteStep A K z L R hK hR, blo_ae A K z L R hK hR,
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (rv_ae A hK),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) hv, ae_all_iff.2 hu, rad_ae A K z L R hK hR, mrk_ae A K z L R hK hR]
    with h hM hS hB hV hG hf h0 hr hm i j hc F C hFra
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  have Rr := hr i j hc
  obtain ⟨R, T₀, W⟩ := res_det hK M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 h2K
    (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)
  exact pth_det M hc S R hFra B (hG j _ S.walls S.scaled) Rr W (hm i j hc)

end IGBlueprint.Lib.N50_2Fin
