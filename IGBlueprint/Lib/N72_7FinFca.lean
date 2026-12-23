import IGBlueprint.Lib.N72_7FinFcaCal
import IGBlueprint.Lib.N72_7FinFcaClk
import IGBlueprint.Lib.N72_7FinFcaEdg
import IGBlueprint.Lib.N72_7FinFcaRep
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.7, `CarryStepH`

`carryStepH`: from the walk of the bare path and the picture at the foot to the passage of the right bank through the foot. `footStep_of_three`: `FootStep` from the other parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_H target_pt)
open QuantumZipper (H)

/-- The points which go to the line beyond the target. -/
theorem line_pt {m u : ℝ} (hm : 0 < m) (hu : m < u) {w : Sph} (hw : w ∈ closure half) (e : targetMap m w = realPt u) :
    ∃ y : ℝ, y < -m ∧ w = realPt y ∧ u = m * y / (m + y) := by
  have hn : w ≠ pole := fun h => by
    rw [h] at e; exact hu.ne (realPt_inj (show realPt m = realPt u from e))
  have hw' : w = pt (value w) := (N17_2Chart.pt_value hn).symm
  have hv : value w ≠ -m := fun h => by
    rw [hw', h] at e
    have : targetMap m (pt (-(m : ℂ))) = pole := by show (if -(m : ℂ) = -m then pole else _) = pole; exact ite_eq_left rfl
    rw [this] at e; exact OnePoint.infty_ne_coe _ e
  have e1 : psi m (value w) = u := by
    rw [psi_val hv]
    rw [hw', target_pt hv] at e; exact OnePoint.coe_injective e
  have him : 0 ≤ (value w).im := N27_4Fin.closure_half_im' (by rw [← hw']; exact hw)
  have h0 : (value w).im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) him
    have h2 : 0 < (psi m (value w)).im := psi_H hm.ne' h
    rw [e1, Complex.ofReal_im] at h2; exact lt_irrefl _ h2
  have ev : value w = (((value w).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
  set y := (value w).re with hy
  have hy' : y ≠ -m := fun h => hv (by rw [ev, h]; push_cast; rfl)
  have e2 : m * y / (m + y) = u := by
    rw [ev, N44_2Fin.psi_real hy'] at e1; exact_mod_cast e1
  have hs : m + y ≠ 0 := fun h => hy' (by linarith)
  refine ⟨y, ?_, by rw [hw']; exact congrArg pt ev, e2.symm⟩
  by_contra hge
  have h3 : 0 < m + y := lt_of_le_of_ne (by linarith) (Ne.symm hs)
  rw [← e2, lt_div_iff₀ h3] at hu
  nlinarith

/-- A curve whose tail has a simple image is not constant there. -/
theorem tail_moves {P A : Curve} {T : SphereMap} (hT : Continuous T) (hA : A.Simple) {r r' : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hr' : r' ∈ Ico (0 : ℝ) 1)
    (e : (P.part r' 1).map T = A.part r 1) : ∃ y ∈ Icc r' 1, P.run y ≠ P.run 1 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ s ∈ Icc r 1, A.run s = T (P.run 1) := fun s hs => by
    have h2 : A.run s ∈ (A.part r 1).trace := by rw [N15_1.trace_part A hr.1 hr.2.le le_rfl]; exact ⟨s, hs, rfl⟩
    rw [← e, map_tr hT.continuousOn, N15_1.trace_part P hr'.1 hr'.2.le le_rfl] at h2
    obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h2
    rw [← e1, hc y hy]
  exact hr.2.ne (hA ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ ((h1 r ⟨le_rfl, hr.2.le⟩).trans (h1 1 ⟨hr.2.le, le_rfl⟩).symm))

/-- **`CarryStepH`.** -/
theorem carryStepH : CarryStepH := by
  intro p S x d hp hg hs hd g φ a V O q v₀ v₁ σ₀ σ₁ hX h hW t ht e
  obtain ⟨A, hO, hAw⟩ := near_outer hd.root hX h
  obtain ⟨x₀, m, q', b', u', P, hm, hmx, hmq, eq', hb, hu, hperm, hG, hTu, r, hr, r', hr', eP⟩ := hW A hO
  set θ := (Side.right).θ with hθ
  set G := targetField (dual p.K) m (moveField hWin x₀ 0 (centeredOut (dual p.K) g)) with hGd
  obtain ⟨Rh, Rs, κ₀, κ₁, κ, k0, k01, k1, k2, eC, ⟨c, hc, eT⟩, eL⟩ := hTu
  set R := Fot.cu (dual p.K) b' (Fot.up u' θ .right) G with hR
  have hm0 := hm.ne'
  have tT : N47_2Fin.Turn (targetMap m) := N47_2Fin.turn_target hm0
  have tF : N47_2Fin.Turn (fr x₀) := turn_fr x₀
  have tM := mv_turn (x₀ := x₀) hm0
  have cR := N17_2Window.continuous_run R
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := ⟨(k0.trans k01).trans_lt k1, k2⟩
  have hq0 : q < 0 := h.extr.neg
  -- the chart
  set Φ := Fot.oc d φ with hΦ
  have cΦ := oc_cht hg hd.rcd h
  have cf := cht_mv (x₀ := x₀) hm0 cΦ
  set f := Φ ∘ mv m x₀ with hf
  have fe : ∀ y, f y = d.embed (φ (fr x₀ (targetMap m y))) := fun _ => rfl
  have Rcl : R.trace ⊆ closure half := Rh.2.2
  have fR : ContinuousOn f R.trace := cf.cont.mono Rcl
  have mR : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → R.run t ∈ closure half := fun ht => Rcl ⟨_, ht, rfl⟩
  -- the bank
  obtain ⟨b1, b2⟩ := bank_ends hs .right
  set B := banks p x .right with hB
  have Bs : B.Simple := (hs.2.2.1.1.1 .right).1
  obtain ⟨t₀, ht₀, t₁, ht₁, B1, B2, B3⟩ := Fnr.bank_split hg hs hd
  have ett : t = t₀ := Bs (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht₀) (e.trans B1.symm)
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have wallB : ∀ y ∈ (d.walls .right).trace, d.embed y ∈ B.run '' Icc 0 t₀ := fun y hy => by
    rw [← N15_1.trace_part B le_rfl ht₀.1.le ht₀.2.le, B2, map_tr (hE.mono fun z hz => by obtain ⟨s, hs, rfl⟩ := hz; exact wall_cl hd.root hs)]
    exact ⟨y, hy, rfl⟩
  have lapB : ∀ y ∈ Icc (-1 : ℝ) d.foot, d.embed (realPt y) ∈ B.run '' Icc t₀ 1 := fun y hy => by
    have hft := hd.root.foot.1
    have c1 : ContinuousOn (fun u : ℝ => d.embed (realPt (d.foot + u * (-1 - d.foot)))) (Icc 0 1) :=
      hE.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn fun u _ => real_cl _
    obtain ⟨ω, hω⟩ := N62_7Fin.exists_clocked c1
    have h1 : d.embed (realPt y) ∈ (B.part t₀ t₁).trace := by
      rw [B3, hω.trace]
      have pos : 0 < d.foot + 1 := by linarith
      refine ⟨(d.foot - y) / (d.foot + 1), ⟨div_nonneg (by linarith [hy.2]) pos.le, (div_le_one pos).2 (by linarith [hy.1])⟩, ?_⟩
      show d.embed (realPt _) = _
      congr 2; field_simp; ring
    rw [N15_1.trace_part B ht₀.1.le ht₁.1 ht₁.2] at h1
    exact image_mono (Icc_subset_Icc le_rfl ht₁.2) h1
  -- the time of the foot
  have Tκ : targetMap m (R.run κ) = realPt q' := by
    have h1 : ((R.part κ 1).map (targetMap m)).start = (linePiece q' m).start := by rw [eL]
    rw [N53_2Fin.start_map_on tT.cont.continuousOn, N60_4Fin.part_start, (N59_1Fin.line_simple hmq.ne').2] at h1
    exact h1
  have fκ : f (R.run κ) = B.run t₀ := by rw [fe, Tκ, eq', h.foot, B1]
  have hqx : q' + x₀ = -q⁻¹ := by
    have h1 : fr x₀ (realPt q') = pt (-((q' : ℂ) + x₀)⁻¹) := by
      show exchange (pt ((q' : ℂ) + x₀)) = _
      refine N33_1Fin.exchange_pt ?_
      have : (0 : ℝ) < q' + x₀ := by linarith
      exact_mod_cast this.ne'
    have h2 : ((-(q' + x₀)⁻¹ : ℝ) : ℂ) = (q : ℂ) := by push_cast; exact OnePoint.coe_injective (h1.symm.trans eq')
    have h3 : -(q' + x₀)⁻¹ = q := by exact_mod_cast h2
    rw [← h3, inv_neg, neg_neg, inv_inv]
  have Mκ : mv m x₀ (R.run κ) = realPt (-q⁻¹) := by
    show translate (x₀ : ℂ) (targetMap m (R.run κ)) = _
    rw [Tκ, ← hqx]; show pt ((q' : ℂ) + x₀) = pt _; push_cast; rfl
  -- before the foot
  obtain ⟨η₁, hη₁, bef⟩ := tail_in tT.cont tT.inj Rs (k0.trans k01) k1 k2.le hc hr' eT (tail_moves tF.cont hO.1 hr hr' eP)
  have befA : ∀ s ∈ Ioo (κ - η₁) κ, fr x₀ (targetMap m (R.run s)) ∈ A.trace := fun s hs => by
    have h1 : fr x₀ (targetMap m (R.run s)) ∈ (A.part r 1).trace := by
      rw [← eP, map_tr tF.cont.continuousOn, N15_1.trace_part P hr'.1 hr'.2.le le_rfl]; exact ⟨_, bef s hs, rfl⟩
    rw [N15_1.trace_part A hr.1 hr.2.le le_rfl] at h1
    exact image_mono (Icc_subset_Icc hr.1 le_rfl) h1
  have ne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ κ → targetMap m (R.run s) ≠ realPt q' := fun s hs hne e1 => hne (Rs hs (Ioo_subset_Icc_self hκ) (tT.inj (e1.trans Tκ.symm)))
  have befH : ∀ s ∈ Ioo (κ - η₁) κ, 0 ≤ s → R.run s ∈ half := fun s hs h0 => by
    have h1 : fr x₀ (targetMap m (R.run s)) ∈ half := hO.2.2.1 ⟨befA s hs, fun e1 => ne s ⟨h0, (hs.2.trans hκ.2).le⟩ hs.2.ne (tF.inj ((show _ = realPt q from e1).trans eq'.symm))⟩
    have tt := tF.comp tT
    rw [← tt.image] at h1
    obtain ⟨y, hy, e1⟩ := h1
    rw [← tt.inj e1]; exact hy
  -- after the foot
  have aft : ∀ s ∈ Ico κ 1, ∃ u y : ℝ, m < u ∧ u ≤ q' ∧ targetMap m (R.run s) = realPt u ∧ y < -m ∧ R.run s = realPt y ∧ u = m * y / (m + y) := fun s hs => by
    have h1 : targetMap m (R.run s) ∈ (linePiece q' m).trace := by
      rw [← eL, map_tr tT.cont.continuousOn, N15_1.trace_part R hκ.1.le hκ.2.le le_rfl]; exact ⟨_, ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, rfl⟩
    rw [N62_7Fin.Slit.line_trace, uIcc_of_ge hmq.le] at h1
    obtain ⟨u, hu', e1⟩ := h1
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hκ.1.le.trans hs.1, hs.2.le⟩
    have h2 : m < u := hu'.1.lt_of_ne fun e2 => by
      have h3 : targetMap m (R.run s) = targetMap m (R.run 1) := by
        rw [show R.run 1 = pole from Rh.2.1, ← e1, ← e2]; rfl
      exact hs.2.ne (Rs hsI ⟨zero_le_one, le_rfl⟩ (tT.inj h3))
    obtain ⟨y, y1, y2, y3⟩ := line_pt hm h2 (mR hsI) e1.symm
    exact ⟨u, y, h2, hu'.2, e1.symm, y1, y2, y3⟩
  -- the windows
  obtain ⟨ε, hε, Q, -, l2, l3, l4⟩ := near_line h
  obtain ⟨α, hα, ρ, hρ, W, hWd, ⟨hWc, hWa⟩, hlap⟩ := h.wind
  have cF : Continuous fun s => fr x₀ (targetMap m (R.run s)) := tF.cont.comp (tT.cont.comp cR)
  have cM : Continuous fun s => mv m x₀ (R.run s) := tM.cont.comp cR
  have opB : ∀ (y : ℂ) (δ : ℝ), IsOpen (pt '' ball y δ) := fun y δ => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have n1 : ∀ᶠ s in 𝓝 κ, fr x₀ (targetMap m (R.run s)) ∈ pt '' ball (q : ℂ) ε :=
    cF.continuousAt.eventually_mem ((opB _ _).mem_nhds (by show fr x₀ (targetMap m (R.run κ)) ∈ _; rw [Tκ, eq']; exact ⟨_, mem_ball_self hε, rfl⟩))
  have n2 : ∀ᶠ s in 𝓝 κ, mv m x₀ (R.run s) ∈ pt '' ball ((-q⁻¹ : ℝ) : ℂ) ρ :=
    cM.continuousAt.eventually_mem ((opB _ _).mem_nhds (by show mv m x₀ (R.run κ) ∈ _; rw [Mκ]; exact ⟨_, mem_ball_self hρ, rfl⟩))
  have n3 : ∀ᶠ s in 𝓝 κ, mv m x₀ (R.run s) ∈ O := cM.continuousAt.eventually_mem (h.opn.mem_nhds (by show mv m x₀ (R.run κ) ∈ _; rw [Mκ]; exact h.here))
  obtain ⟨η₂, hη₂, nn⟩ := Metric.eventually_nhds_iff.1 (n1.and (n2.and n3))
  set η := min (min η₁ η₂) (min (κ - κ₁) (min κ (1 - κ))) with hη
  have e1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ κ - κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : η ≤ κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : η ≤ 1 - κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηp : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (by linarith) (lt_min hκ.1 (by linarith)))
  have nw : ∀ s ∈ Ioo (κ - η) (κ + η), _ := fun s hs => nn (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  -- the clock
  have through : ∀ s ∈ Ioo κ (κ + η), f (R.run s) ∈ B.run '' Icc t₀ 1 := fun s hs => by
    have hs1 : s < 1 := by linarith [hs.2]
    obtain ⟨u, y, u1, u2, u3, -, -, -⟩ := aft s ⟨hs.1.le, hs1⟩
    have u4 : u < q' := u2.lt_of_ne fun h1 => ne s ⟨(hκ.1.trans hs.1).le, hs1.le⟩ hs.1.ne' (by rw [u3, h1])
    have pos : 0 < u + x₀ := by linarith
    have h1 : fr x₀ (realPt u) = realPt (-(u + x₀)⁻¹) := by
      show exchange (pt ((u : ℂ) + x₀)) = pt _
      rw [N33_1Fin.exchange_pt (by exact_mod_cast pos.ne')]; push_cast; rfl
    have h2 : -(u + x₀)⁻¹ < q := by
      have h3 : q = -(q' + x₀)⁻¹ := by rw [hqx, inv_neg, neg_neg, inv_inv]
      rw [h3]; exact neg_lt_neg (inv_strictAnti₀ pos (by linarith))
    obtain ⟨z, hz, h3⟩ := (nw s ⟨by linarith [hs.1], hs.2⟩).1
    rw [u3, h1] at h3
    have h4 : z = ((-(u + x₀)⁻¹ : ℝ) : ℂ) := OnePoint.coe_injective h3
    rw [h4, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    have h5 : -(u + x₀)⁻¹ ∈ Ioo (q - ε) (q + ε) := ⟨by linarith [hz.1], by linarith⟩
    obtain ⟨h6, h7⟩ := l4 _ h5
    rw [fe, u3, h1, h6]
    exact lapB _ ⟨h7.1.le, by rw [← l3]; exact (l2 h5 ⟨by linarith, by linarith⟩ h2).le⟩
  obtain ⟨δ, hδ, hδη, hI, σ, s1, s2, s3, s4⟩ := clock_through Bs fR hκ ht₀ hηp
    (fun s hs s' hs' e6 => Rs hs hs' (cf.inj (mR hs) (mR hs') e6)) fκ
    (fun s hs => by rw [fe]; exact wallB _ (hAw _ (befA s ⟨by linarith [hs.1], hs.2⟩))) through
  have sub : ∀ s ∈ Icc (κ - δ) (κ + δ), s ∈ Ioo (κ - η) (κ + η) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mκ : κ ∈ Icc (κ - δ) (κ + δ) := ⟨by linarith, by linarith⟩
  have piece : (R.part (κ - δ) (κ + δ)).map f = B.part (σ (κ - δ)) (σ (κ + δ)) :=
    clock_part fR (hI ⟨le_rfl, by linarith⟩).1.le (by linarith) (hI ⟨by linarith, le_rfl⟩).2.le s1 s2.monotoneOn fun s hs => (s4 s hs).2
  -- the points on the line
  have low : ∀ s ∈ Icc κ (κ + δ), ∃ y : ℝ, y < -m ∧ value (R.run s) = y := fun s hs => by
    obtain ⟨u, y, -, -, -, y1, y2, -⟩ := aft s ⟨hs.1, by linarith [hs.2]⟩
    exact ⟨y, y1, by rw [y2]; rfl⟩
  have lowI : ∀ s ∈ Icc κ (κ + δ), s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hκ.1.le.trans hs.1, by linarith [hs.2]⟩
  have fin : ∀ s ∈ Icc κ (κ + δ), R.run s = realPt (value (R.run s)).re := fun s hs => by
    obtain ⟨u, y, -, -, -, y1, y2, -⟩ := aft s ⟨hs.1, by linarith [hs.2]⟩
    rw [y2]; rfl
  have dec : StrictAntiOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := by
    have c1 : ContinuousOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := fun s hs =>
      (Complex.continuous_re.continuousAt.comp ((WindSwap.continuousAt_value (by rw [fin s hs]; exact OnePoint.coe_ne_infty _)).comp cR.continuousAt)).continuousWithinAt
    have i1 : InjOn (fun s => (value (R.run s)).re) (Icc κ (κ + δ)) := fun s hs s' hs' h1 =>
      Rs (lowI s hs) (lowI s' hs') (by rw [fin s hs, fin s' hs']; exact congrArg realPt h1)
    rcases c1.strictMonoOn_of_injOn_Icc' (by linarith) i1 with h1 | h1
    · exfalso
      have m1 : κ ∈ Icc κ (κ + δ) := ⟨le_rfl, by linarith⟩
      have m2 : κ + δ ∈ Icc κ (κ + δ) := ⟨by linarith, le_rfl⟩
      have h2 : (value (R.run κ)).re < (value (R.run (κ + δ))).re := h1 m1 m2 (by linarith)
      obtain ⟨u, y, -, u2, u3, y1, y2, y3⟩ := aft κ ⟨le_rfl, hκ.2⟩
      obtain ⟨u', y', -, u2', u3', y1', y2', y3'⟩ := aft (κ + δ) ⟨by linarith, by linarith⟩
      have h3 : u = q' := realPt_inj (u3.symm.trans Tκ)
      rw [y2, y2'] at h2
      have h2' : y < y' := h2
      have n1 : m + y < 0 := by linarith
      have n2 : m + y' < 0 := by linarith
      have h4 : u' - u = m * m * (y' - y) / ((m + y) * (m + y')) := by
        rw [y3, y3']; have := n1.ne; have := n2.ne; field_simp; ring
      have h5 : 0 < u' - u := by rw [h4]; exact div_pos (mul_pos (mul_pos hm hm) (by linarith)) (mul_pos_of_neg_of_neg n1 n2)
      linarith
    · exact h1
  have upH : ∀ s ∈ Ico (κ - δ) κ, value (R.run s) ∈ H := fun s hs => by
    obtain ⟨z, hz, h1⟩ := befH s ⟨by linarith [hs.1], hs.2⟩ (by linarith [hs.1])
    rw [← h1]; exact hz
  have valne : ∀ s ∈ Icc (κ - δ) (κ + δ), value (R.run s) ≠ -m ∧ R.run s = pt (value (R.run s)) := fun s hs => by
    rcases lt_or_ge s κ with h1 | h1
    · obtain ⟨z, hz, h2⟩ := befH s ⟨by linarith [hs.1], h1⟩ (by linarith [hs.1])
      exact ⟨N44_2Fin.H_ne' (upH s ⟨hs.1, h1⟩), by rw [← h2]; rfl⟩
    · obtain ⟨y, y1, y2⟩ := low s ⟨h1, hs.2⟩
      refine ⟨fun h2 => ?_, by rw [fin s ⟨h1, hs.2⟩]; rfl⟩
      rw [y2] at h2
      exact y1.ne (by exact_mod_cast h2)
  have hmv : ∀ s ∈ Icc (κ - δ) (κ + δ), mv m x₀ (R.run s) = pt (mc m x₀ (value (R.run s))) := fun s hs => by
    conv_lhs => rw [(valne s hs).2, mv_pt (valne s hs).1]
  have cal := foot_cal (x₀ := x₀) (Φ := Φ) (a := a) Rs Rh Bs hm hδ hI s1 s2 s4 hα hWd hWc hWa hlap upH low (fun o ho o' ho' hlt => dec ho ho' hlt)
    (OnePoint.coe_injective ((hmv κ mκ).symm.trans Mκ)) (fun s hs => by
      obtain ⟨z, hz, h1⟩ := (nw s (sub s hs)).2.1
      rw [hmv s hs] at h1
      rw [← OnePoint.coe_injective h1, ← dist_eq_norm]; exact hz)
  -- the passage
  have lt1 : σ (κ - δ) < t := by rw [ett, ← s3]; exact s2 ⟨le_rfl, by linarith⟩ mκ (by linarith)
  have lt2 : t < σ (κ + δ) := by rw [ett, ← s3]; exact s2 mκ ⟨by linarith, le_rfl⟩ (by linarith)
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := h.win ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  have free : ∀ y t' : ℝ, f (realPt y) ≠ realPt t' := fun y t' h1 => h.free _ (tF.maps' (tT.maps' (real_cl y))) ⟨t', h1.symm⟩
  refine ⟨σ (κ - δ), ⟨(s4 _ ⟨le_rfl, by linarith⟩).1.1, lt1⟩, σ (κ + δ), ⟨lt2, (s4 _ ⟨by linarith, le_rfl⟩).1.2⟩, f '' half, f, fun z => a (mc m x₀ z) + targetArgument m z, b',
    Fot.up u' θ .right, mv m x₀ ⁻¹' O, mw m x₀ V, G, ⟨N14_1FinTrcFwd.cht_ext cf, rfl, rfl⟩, cf.up.image_subset, ?_, lift_mv hm0 cΦ h.arg, hb, hu, hperm,
    fun y _ t' h1 => absurd h1 (free y t'), fun y t' h1 => absurd h1 (free y t'), h.opn.preimage tM.cont, ?_, hG, ?_, u'.length, ?_, ?_, κ₀, ⟨k0, by linarith⟩, κ - δ,
    ⟨by linarith, by linarith⟩, κ + δ, ⟨by linarith, by linarith⟩, ?_, ?_, piece, cal⟩
  · rw [hf, image_mv hm0]; exact oc_cone hd.rcd h
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : pt (mc m x₀ z) ∈ O ∩ half := h.win ▸ ⟨_, hz.2, rfl⟩
      exact ⟨by show mv m x₀ (pt z) ∈ O; rw [mv_pt (N44_2Fin.H_ne' hz.1)]; exact h1.1, ⟨z, hz.1, rfl⟩⟩
    · rintro ⟨h1, ⟨z, hz, rfl⟩⟩
      have h1' : mv m x₀ (pt z) ∈ O := h1
      rw [mv_pt (N44_2Fin.H_ne' hz)] at h1'
      have h2 : pt (mc m x₀ z) ∈ onSphere V := by rw [h.win]; exact ⟨h1', ⟨_, mc_H hm0 hz, rfl⟩⟩
      obtain ⟨z', hz', h3⟩ := h2
      exact ⟨z, ⟨hz, by rw [mem_preimage, ← OnePoint.coe_injective h3]; exact hz'⟩, rfl⟩
  · exact field_mv hm0 cΦ (oc_cone hd.rcd h) h.arg.1 hV h.field
  · simp [Fot.up]
  · intro i hi
    have h1 : i = foreverTurn θ .right := by simpa [Fot.up] using hi
    rw [h1, add_sub_cancel_right]; rfl
  · have h1 : (Fot.up u' θ .right).take u'.length = u' := by simp [Fot.up]
    rw [h1]; exact eC
  · rw [N15_1.trace_part _ (by linarith) (by linarith) (by linarith)]
    rintro _ ⟨s, hs, rfl⟩
    exact (nw s (sub s hs)).2.2

/-- **`FootStep` from the three other parts.** -/
theorem footStep_of_three (h1 : Fot.TurnStep) (h2 : Fot.SideStep) (h3 : Fot.NearStep) : FootStep := footStep_of_partsH h1 h2 h3 carryStepH

end IGBlueprint.Lib.N72_7Fin.Fca
