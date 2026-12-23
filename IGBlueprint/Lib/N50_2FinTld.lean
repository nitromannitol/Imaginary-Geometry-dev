import IGBlueprint.Lib.N50_2FinTcl
import IGBlueprint.Lib.N50_2FinTpi
import IGBlueprint.Lib.N50_2FinLnu

/-!
# Node 50.2: the end time of the common disk on the strip path

`lift_end`: a curve `G` which has the projection of the lifted path in the clock `lam` is the lifted path; its end is first visited at `lam 1`.
`tail_exp`: after the level of the label `z` the strip path has the projection of the chart of the lifted tip. `end_det`: hence the leaving
point of the common disk is the point of the strip path at the end of the lens of the lower disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N57_2Fin IGBlueprint.Lib.N60_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N29_5Fin (lt pk)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)
open IGBlueprint.Lib.N36_2Fin (usr)

local notation "I" => unitInterval

/-- **The path determines the lift**, with the time of its end. -/
theorem lift_end {r : Radial} {q : ℂ} (R : Rgd q r) {G : ℝ → Sph} (hG : ContinuousOn G I) (hne : ∀ u ∈ I, G u ≠ pt 0)
    (h0 : G 0 = pole) (h1 : ∀ u ∈ I, u < 1 → G u ≠ G 1) {lam : ℝ → ℝ} {v : ℝ} (L1 : Mon lam 0 1 0 v) (hv1 : v < 1)
    (hkey : ∀ u ∈ I, coverDisk q (G u) = pathF r (lam u)) {χ : ℝ → ℝ} (X : Clocked (liftF r) χ) :
    liftF r v = G 1 ∧ (liftC r).firstTime {G 1} = χ v := by
  have hA := R.gen
  have hs0 := R.start
  have hlam1 : ∀ u ∈ I, lam u < 1 := fun u hu => (L1.maps u hu).2.trans_lt hv1
  have hlamI : ∀ u ∈ I, lam u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨(L1.maps u hu).1, (hlam1 u hu).le⟩
  have hFc := liftF_cont R.whole hA
  have hrun : ∀ u ∈ I, liftF r (lam u) = G u := by
    have hE : ContinuousOn (fun t => wc (liftF r (lam t))) (Icc 0 1) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := wc) (f := liftF r ∘ lam) (continuousAt_wc (liftF_ne (hlam1 t ht))) ((hFc.comp L1.cont hlamI) t ht)
    have hW : ContinuousOn (fun t => wc (G t)) (Icc 0 1) := fun t ht => (continuousAt_wc (hne t ht)).comp_continuousWithinAt (hG t ht)
    intro u hu
    have h2 := N49_3Fin.lift_const (θ := fun t => Complex.I * wc (G t)) (θ' := fun t => Complex.I * wc (liftF r (lam t))) (t := u) hu.1
      (continuousOn_const.mul (hW.mono (Icc_subset_Icc_right hu.2))) (continuousOn_const.mul (hE.mono (Icc_subset_Icc_right hu.2)))
      (fun t ht => by
        have ht' : t ∈ I := ⟨ht.1, ht.2.trans hu.2⟩
        have h3 := (hkey t ht').trans (liftF_cover hA q hs0 _).symm
        rw [← wp_wc (hne t ht'), ← wp_wc (liftF_ne (hlam1 t ht')), cover_wp, cover_wp] at h3
        exact mul_left_cancel₀ (cis_ne _) (OnePoint.coe_injective h3)) ⟨hu.1, le_rfl⟩
    have e0 : lam 0 = 0 := L1.left zero_le_one
    rw [e0, h0, liftF_zero hA, sub_self] at h2
    have h3 : wc (liftF r (lam u)) = wc (G u) := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
    rw [← wp_wc (hne u hu), ← wp_wc (liftF_ne (hlam1 u hu)), h3]
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨(L1.maps 0 ⟨le_rfl, zero_le_one⟩).1.trans (L1.maps 0 ⟨le_rfl, zero_le_one⟩).2, hv1.le⟩
  have hlast : lam 1 = v := L1.right zero_le_one
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hvG : liftF r v = G 1 := by rw [← hlast]; exact hrun 1 h1I
  have hbef : ∀ s ∈ Icc (0:ℝ) 1, s < v → liftF r s ≠ G 1 := fun s hs hsv => by
    obtain ⟨u, hu, rfl⟩ := L1.surj s ⟨hs.1, hsv.le⟩
    rw [hrun u hu]
    exact h1 u hu (lt_of_le_of_ne hu.2 fun h => by rw [h, hlast] at hsv; exact lt_irrefl _ hsv)
  have a1 : (liftC r).run (χ v) = G 1 := (X.run v hvI).trans hvG
  refine ⟨hvG, le_antisymm (N16_1Fin.firstTime_le (X.maps hvI) a1) ?_⟩
  obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec (c := liftC r) (z := G 1) ⟨χ v, X.maps hvI, a1⟩
  obtain ⟨s, hs, b3⟩ := X.surj b1
  rw [← b3]
  refine X.mono hvI hs (not_lt.1 fun h => hbef s hs h ?_)
  rw [← X.run s hs, b3]; exact b2

variable {d : Host} {i : Inward} {x : PlaneRay} {n : ℤ}

/-- The strip path of the inverted ray. -/
def Sx (x : PlaneRay) (n : ℤ) (s : ℝ) : ℂ := deck n (-x.tipLog s)

theorem Sx_exp {k : ℝ} {E E' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {u : ℂ} {A P : Passage} (H : Rlu k E E' D c u A P i x) (s : ℝ) :
    Complex.exp (Sx x n s) = (x.η s)⁻¹ := by
  have h1 : Complex.exp (Sx x n s) = Complex.exp (-x.tipLog s) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by unfold Sx deck fullTurn; push_cast; ring⟩
  rw [h1, Complex.exp_neg, H.exp_tip]

/-- **After the level of `z`** the strip path has the projection of the chart of the lifted tip. -/
theorem tail_exp (hc : d.clean) (S : Site d) (R : Rz d i x) (Rr : Rgd d.q (RT d.K d.q d.g)) (t : ℝ≥0) :
    Complex.exp (Sx x n (i.A (d.c.through d.z) + t)) = Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) t)) := by
  obtain ⟨E, E', D, H⟩ := R.rlu
  have hl : ContinuousOn (d.C.chartAt d.z) (closure half) := by
    refine ContinuousOn.congr (f := fun y => pt (Complex.exp (unpack (d.C.chart y)) + d.z)) ?_ fun y hy => chart_cl hc.2.1.1.1 S.cptC d.z hy
    exact OnePoint.continuous_coe.comp_continuousOn
      ((Complex.continuous_exp.comp_continuousOn (N48_4Fin.lens_cont hc.2.1.1.1 S.cptC)).add continuousOn_const)
  have hg : ∀ t, diskGenerated (RT d.K d.q d.g).W t := fun t => by
    have := Rr.gen.gen 0 t
    rwa [N23_1Fin.shiftW_zero] at this
  have h1 := tip_match R.chain R.projects H.gen R.mat Rr.gen.cont hg hl S.q_mem t
  have h2 := lc_exp Rr.gen d.q Rr.start t
  have h3 : Complex.exp (Complex.I * lc (RT d.K d.q d.g) t) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_one_iff.2 (by have := lc_im Rr.gen t; simpa using this)
  have h4 := Mh_eq hc S h3
  have h5 : trn d * Complex.exp (Complex.I * lc (RT d.K d.q d.g) t) = radialTip (RT d.K d.q d.g).W t := h2
  rw [h5] at h4
  have h6 := h4.symm.trans h1
  rw [Sx_exp H]
  have h7 : invert (pt (x.η (i.A (d.c.through d.z) + t))) = pt (x.η (i.A (d.c.through d.z) + t))⁻¹ := by
    show (if x.η (i.A (d.c.through d.z) + t) = 0 then pole else _) = _
    rw [ite_eq_right (H.ne _)]
  rw [h7] at h6
  have h8 : Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) t)) + d.u = (x.η (i.A (d.c.through d.z) + t))⁻¹ + d.u := OnePoint.coe_injective h6
  exact (add_right_cancel h8).symm

/-- The time change of a level. -/
def frc (y : ℝ) : ℝ := y / (1 + y)

theorem frc_mon {s₀ t₁ : ℝ} (h : s₀ ≤ t₁) : Mon (fun y => frc (y - s₀)) s₀ t₁ 0 (frc (t₁ - s₀)) := by
  have hm : MonotoneOn (fun y => frc (y - s₀)) (Icc s₀ t₁) := fun x hx y hy hxy => by
    rcases hxy.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact (frac_lt (sub_nonneg.2 hx.1) (sub_lt_sub_right h1 _)).le
  have := Mon.of_cont hm (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => by have := hy.1; linarith) h
  rwa [show frc (s₀ - s₀) = 0 by unfold frc; rw [sub_self, zero_div]] at this

variable {F : SphereMap} {C : Chamber}

/-- **The end of the common disk on the strip path.** -/
theorem end_det (hc : d.clean) (S : Site d) (R₀ : resolved d) (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) (R : Rz d i x) {Q₀ : ℝ → ℝ}
    {θ₀ : I → ℝ} {s : I} (B : Blo d Q₀ θ₀) (Cg : Cfg d Q₀ θ₀ s) {T₀ : ℝ≥0} (W : Swi d Q₀ T₀) {φV : ℝ → ℝ} (m1 : StrictMonoOn φV (Icc 0 1))
    (m2 : ContinuousOn φV (Icc 0 1)) (hb : (chdL d d.V).trace ⊆ closure half)
    (m3 : ∀ v ∈ Icc (0:ℝ) 1, Complex.exp (Sx x n (φV v)) = Complex.exp (N48_4Fin.lp (chdL d) d.V v))
    (m4 : ∀ r (hr : r ∈ Icc (0:ℝ) 1), φV (Q₀ r) = i.A (θ₀ ⟨r, hr⟩)) {χ : ℝ → ℝ} (X : Clocked (liftF (RT d.K d.q d.g)) χ) :
    i.A (d.c.through d.z) < φV 1 ∧ liftF (RT d.K d.q d.g) (frc (φV 1 - i.A (d.c.through d.z))) = C.leave ∧
      C.last (pth d) = χ (frc (φV 1 - i.A (d.c.through d.z))) := by
  obtain ⟨f, ψ, f1, f2, f3, f4, f5, f6, P1, P2⟩ := fut_run W.good W.pos
  obtain ⟨φ, Y, eY⟩ := W.clk
  obtain ⟨⟨hE, e1, e2⟩, hi⟩ := hF.strip
  have m0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  have cF : ContinuousOn F (closure half) := hE.2
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0I : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  set s₀ := i.A (d.c.through d.z) with hs₀
  set q₀ := Q₀ ((pairedFill d.K d.v).firstTime {pt d.qV}) with hq₀
  have X0 : Mon φ 0 1 0 1 := ⟨Y.mono, Y.maps, fun y hy => Y.surj hy⟩
  have hu0 : usr T₀ ∈ Icc (0:ℝ) 1 := by have := P1.maps 0 h0I; have h := P1.left zero_le_one; rw [← h]; exact ⟨by rw [h]; unfold usr; positivity, this.2⟩
  have X1 : Mon φ (usr T₀) 1 q₀ 1 := by
    have := Mon.of_cont (X0.mono.mono (Icc_subset_Icc_left hu0.1)) (X0.cont.mono (Icc_subset_Icc_left hu0.1)) hu0.2
    rwa [eY, X0.right zero_le_one] at this
  have M1 := P1.comp X1
  have hq0 : q₀ ∈ Icc (0:ℝ) 1 := by rw [← eY]; exact X0.maps _ hu0
  have e0 : φV q₀ = s₀ := by
    rw [hq₀, ← Cg.eq, m4 s s.2]
    exact congrArg i.A Cg.th
  have V1 : Mon φV q₀ 1 s₀ (φV 1) := by
    have := Mon.of_cont (m1.monotoneOn.mono (Icc_subset_Icc_left hq0.1)) (m2.mono (Icc_subset_Icc_left hq0.1)) hq0.2
    rwa [e0] at this
  have hle : s₀ ≤ φV 1 := (V1.maps 1 ⟨hq0.2, le_rfl⟩).1
  have L := (M1.comp V1).comp (frc_mon hle)
  have hv1 : frc (φV 1 - s₀) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have cG : ContinuousOn (fun u => F (f u)) I := cF.comp f1 f6
  have el : C.leave = F (f 1) := by rw [f4]; exact e2.symm
  have key : ∀ u ∈ I, coverDisk d.q (F (f u)) = pathF (RT d.K d.q d.g) (((fun y => frc (y - s₀)) ∘ φV ∘ φ ∘ ψ) u) := fun u hu => by
    have hp := M1.maps u hu
    set p := φ (ψ u) with hpd
    have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hq0.1.trans hp.1, hp.2⟩
    have hψ : ψ u ∈ Icc (0:ℝ) 1 := ⟨hu0.1.trans (P1.maps u hu).1, (P1.maps u hu).2⟩
    have ht : 0 ≤ φV p - s₀ := sub_nonneg.2 (V1.maps p hp).1
    -- the point in the plane
    have h1 : d.inC (coverIn d.q (F (f u))) = d.inV (toV d (f u)) := hF.eq (f6 u hu)
    rw [W.chart (f6 u hu), ← P2 u hu, ← Y.run (ψ u) hψ] at h1
    have h2 : d.inV ((chdL d d.V).run p) = pt (Complex.exp (N48_4Fin.lp (chdL d) d.V p) + d.u) :=
      chart_cl S.walls.1.1 S.cpt d.u (N48_4Fin.exch_closure (hb ⟨p, hpI, rfl⟩))
    have h3 := tail_exp (n := n) hc S R Rr ⟨_, ht⟩
    have e3 : s₀ + ((⟨φV p - s₀, ht⟩ : ℝ≥0) : ℝ) = φV p := by show s₀ + (φV p - s₀) = _; ring
    have h3 := (congrArg (fun y => Complex.exp (Sx x n y)) e3).symm.trans h3
    set w := Complex.exp (Complex.I * lc (RT d.K d.q d.g) ⟨φV p - s₀, ht⟩) with hw
    have h4 : w ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hw, Complex.norm_exp]
      exact Real.exp_le_one_iff.2 (by have := lc_im Rr.gen ⟨φV p - s₀, ht⟩; simpa using this)
    have h5 : d.inC (coverIn d.q (F (f u))) = d.inC (diskToHalf d.q (pt (trn d * w))) := by
      rw [Mh_eq hc S h4, ← h3]
      show _ = pt (Complex.exp (Sx x n (φV p)) + d.u)
      rw [m3 p hpI, ← h2]; exact h1
    have h6 := N36_2Fin.inj_toHalf S.q_mem (hc.2.2.2.1 (lift_cl hc S R₀ hF (f6 u hu)) (toHalf_cl S.q_mem h4) h5)
    refine h6.trans ?_
    have h7 : trn d * w = (RT d.K d.q d.g).tip ⟨φV p - s₀, ht⟩ := lc_exp Rr.gen d.q Rr.start _
    rw [h7]
    show _ = pathF _ ((φV p - s₀) / (1 + (φV p - s₀)))
    have h8 : 0 < 1 + (φV p - s₀) := by linarith
    unfold pathF
    rw [ite_eq_left ((div_lt_one h8).2 (by linarith))]
    congr 2
    refine NNReal.eq ?_
    have e4 : (φV p - s₀) / (1 + (φV p - s₀)) / (1 - (φV p - s₀) / (1 + (φV p - s₀))) = φV p - s₀ := by field_simp; ring
    rw [e4, Real.coe_toNNReal _ ht]; rfl
  obtain ⟨a1, a2⟩ := lift_end Rr cG (fun u hu => lift_ne hc S R₀ hF (f6 u hu)) (by show F (f 0) = pole; rw [f3, e1, hF.enter])
    (fun u hu h e => f5 u hu h (hi (f6 u hu) N1_1.pole_mem_closure_half (by show F (f u) = F pole; rw [← f4]; exact e))) L hv1 key X
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  refine ⟨hle.lt_of_ne fun h => ?_, a1.trans el.symm, ?_⟩
  · rw [← h, sub_self, show frc 0 = 0 from zero_div _, liftF_zero Rr.gen, f4] at a1
    exact OnePoint.coe_ne_infty _ (hi N1_1.pole_mem_closure_half m0 (a1.symm.trans (e1.trans hF.enter).symm)).symm
  · show (pth d).firstTime {C.leave} = _
    rw [ep, el]; exact a2

end IGBlueprint.Lib.N50_2Fin
