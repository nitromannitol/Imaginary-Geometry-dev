import IGBlueprint.Lib.N63_3FinMir
import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N6_1Seed
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N14_3C
import IGBlueprint.Lib.N62_8FinSt
import InteractingSLE.Spec.Sec2.T2426Cert

/-!
# Node 63.3: the integrated equation of one stage of a legal word

`Seeds a`: the images of the two sides of the origin have no singular part. This is a Borel condition on the stage (`seedSet`), and it holds
almost surely (`ae_seeds`). For a legal word it gives the integrated equation of `Cnt` (`evol_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Certify2426
open IGBlueprint.Lib.N6_1 (limg isForcePath_limg img_defect_zero)

/-- The driver of a stage has no singular part at the origin. -/
def Seeds (W : ℝ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, forceDefect W (fun t : ℝ≥0 => rightImg (fun s : ℝ => W s.toNNReal) 0 t) t = 0) ∧
    ∀ t : ℝ≥0, forceDefect (fun t => -W t) (fun t : ℝ≥0 => rightImg (fun s : ℝ => -W s.toNNReal) 0 t) t = 0

theorem defect_neg (w v : ℝ≥0 → ℝ) (t : ℝ≥0) : forceDefect w v t = -forceDefect (fun t => -w t) (fun t => -v t) t := by
  unfold forceDefect
  have e : ∀ s : ℝ, 2/(-v s.toNNReal - -w s.toNNReal) = -(2/(v s.toNNReal - w s.toNNReal)) := fun s => by
    rw [show -v s.toNNReal - -w s.toNNReal = -(v s.toNNReal - w s.toNNReal) by ring, div_neg]
  simp only [e, intervalIntegral.integral_neg]
  ring

variable {a : Stage} {w : Word}

theorem right_img (htr : a.toDrive.transports w) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (i : Fin w.right.length) : 0 ≤ w.xR i ∧ a.toDrive.right w i t = rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR i) t := by
  obtain ⟨v, hv, -⟩ := (htr t ht).2 i
  refine ⟨hv.2.2.1, ?_⟩
  have h1 := N4_5ZK.right_sub htr ht i
  rw [← add_sInf_rightSet_eq_rightImg hW h0 hv.2.2.1 t, ← h1]
  ring

theorem left_img (htr : a.toDrive.transports w) (hW : Continuous a.W) (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (i : Fin w.left.length) : w.xL i ≤ 0 ∧ a.toDrive.left w i t = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) t := by
  obtain ⟨v, hv, -⟩ := (htr t ht).1 i
  refine ⟨hv.2.2.1, ?_⟩
  have h1 := N4_5ZK.left_sub htr ht i
  rw [← add_sSup_leftSet_eq_neg_rightImg hW h0 hv.2.2.1 t, ← h1]
  ring

/-- **The integrated equation for a legal word.** -/
theorem evol_det {k : ℝ} (hk : 0 < k) (hw : w.legal) (htr : a.toDrive.transports w) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : a.life = ⊤) (hs : Seeds a.W) :
    ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  set g : ℝ → ℝ := fun s => a.W s.toNNReal with hg
  have hgc : Continuous g := hW.comp continuous_real_toNNReal
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgW : (fun t : ℝ≥0 => g t) = a.W := funext fun t => by simp [hg]
  have hR : ∀ i t, a.toDrive.right w i t = rightImg g (w.xR i) t := fun i t => (right_img htr hW h0 (hlt t) i).2
  have hL : ∀ i t, a.toDrive.left w i t = limg g (w.xL i) t := fun i t => (left_img htr hW h0 (hlt t) i).2
  have hR0 : ∀ i, 0 ≤ w.xR i := fun i => hw.1.2.2.2 i
  have hL0 : ∀ i, w.xL i ≤ 0 := fun i => hw.1.2.1 i
  have eR : ∀ i, a.toDrive.right w i = fun t : ℝ≥0 => rightImg g (w.xR i) t := fun i => funext (hR i)
  have eL : ∀ i, a.toDrive.left w i = fun t : ℝ≥0 => limg g (w.xL i) t := fun i => funext (hL i)
  have mR : ∀ i j (s t : ℝ≥0), s ≤ t → a.toDrive.right w i s = a.toDrive.right w j s → a.toDrive.right w i t = a.toDrive.right w j t := by
    intro i j s t hst h
    rw [hR, hR] at h ⊢
    rcases lt_trichotomy (w.xR i) (w.xR j) with h1 | h1 | h1
    · exact rightImg_eq_of_eq hgc s.2 (NNReal.coe_le_coe.2 hst) h1 h
    · rw [h1]
    · exact (rightImg_eq_of_eq hgc s.2 (NNReal.coe_le_coe.2 hst) h1 h.symm).symm
  have mL : ∀ i j (s t : ℝ≥0), s ≤ t → a.toDrive.left w i s = a.toDrive.left w j s → a.toDrive.left w i t = a.toDrive.left w j t := by
    intro i j s t hst h
    rw [hL, hL] at h ⊢
    have h := neg_injective h
    have hgn : Continuous fun s => -g s := hgc.neg
    show -_ = -_
    rcases lt_trichotomy (w.xL i) (w.xL j) with h1 | h1 | h1
    · rw [rightImg_eq_of_eq hgn s.2 (NNReal.coe_le_coe.2 hst) (neg_lt_neg h1) h.symm]
    · rw [h1]
    · rw [rightImg_eq_of_eq hgn s.2 (NNReal.coe_le_coe.2 hst) (neg_lt_neg h1) h]
  have iR : ∀ t : ℝ≥0, Monotone fun j => a.toDrive.right w j t := fun t i j hij => by
    show a.toDrive.right w i t ≤ a.toDrive.right w j t
    rw [hR, hR]; exact rightImg_mono_index hgc t.2 (hw.1.2.2.1 hij)
  have iL : ∀ t : ℝ≥0, Antitone fun i => a.toDrive.left w i t := fun t i j hij => by
    show a.toDrive.left w j t ≤ a.toDrive.left w i t
    rw [hL, hL]; exact neg_le_neg (rightImg_mono_index hgc.neg t.2 (neg_le_neg (hw.1.1 hij)))
  have oR : ∀ (t : ℝ≥0) j, a.W t ≤ a.toDrive.right w j t := fun t j => by
    rw [hR, ← hgW]; exact le_rightImg hgc _ t.2
  have oL : ∀ (t : ℝ≥0) i, a.toDrive.left w i t ≤ a.W t := fun t i => by
    rw [hL, ← hgW]
    have : -g t ≤ rightImg (fun s => -g s) (-w.xL i) t := le_rightImg hgc.neg (-w.xL i) t.2
    show -_ ≤ g t
    linarith
  have hthr : thresholdSet w.ρL w.ρR a.W (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    refine N61_1.not_threshold_of_legal hw (a.W t) _ _ (iL t) (oL t) (iR t) (oR t) (fun i j h => ?_) (fun i j h => ?_) ht
    · rw [hL, hL, h]
    · rw [hR, hR, h]
  have htop : thresholdTime w.ρL w.ρR a.W (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) = a.life := by
    unfold thresholdTime
    rw [hthr, ite_eq_right (by simp), hl]
  have hsk : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  let B : ℝ≥0 → ℝ := fun t => (a.W t + (1/2)*((∑ i, w.ρL i*(a.toDrive.left w i t - w.xL i)) + ∑ j, w.ρR j*(a.toDrive.right w j t - w.xR j)))/√k
  refine ⟨B, ?_⟩
  have key := isIntegratedSLEPath_of_forceDefect_eq_zero (κ := k) (w := a.W) (vL := fun i => a.toDrive.left w i) (vR := fun j => a.toDrive.right w j)
    (xL := w.xL) (xR := w.xR) (ρL := w.ρL) (ρR := w.ρR) (b := B) h0 (fun i => ?_) (fun j => ?_) hW (fun i => ?_) (fun j => ?_) oL oR iL iR mL mR
    (fun t => ?_) (fun t _ i => ?_) (fun t _ j => ?_)
  · rwa [htop] at key
  · show a.toDrive.left w i 0 = _
    rw [hL, NNReal.coe_zero]
    show -rightImg (fun s => -g s) (-w.xL i) 0 = _
    rw [rightImg_zero (w := fun s => -g s) hgc.neg (by simp [hg0]) (neg_nonneg.2 (hL0 i)), neg_neg]
  · show a.toDrive.right w j 0 = _
    rw [hR, NNReal.coe_zero, rightImg_zero hgc hg0 (hR0 j)]
  · show IsForcePath a.W (a.toDrive.left w i)
    rw [eL, ← hgW]; exact isForcePath_limg hgc _
  · show IsForcePath a.W (a.toDrive.right w j)
    rw [eR, ← hgW]; exact isForcePath_rightImg hgc _
  · show a.W t = √k * B t - _
    simp only [B]
    rw [mul_div_cancel₀ _ hsk]; ring
  · show forceDefect a.W (a.toDrive.left w i) t = 0
    rw [defect_neg]
    have h1 := img_defect_zero (g := fun s => -g s) hgc.neg (neg_nonneg.2 (hL0 i)) (T := t) fun u _ => by
      have h2 := hs.2 u
      have e : (fun t : ℝ≥0 => -g t) = fun t => -a.W t := funext fun t => by simp [hg]
      rw [e]; exact h2
    have e : (fun t : ℝ≥0 => -g t) = fun t => -a.W t := funext fun t => by simp [hg]
    rw [e] at h1
    have e2 : (fun t => -a.toDrive.left w i t) = fun t : ℝ≥0 => rightImg (fun s => -g s) (-w.xL i) t := funext fun t => by
      rw [hL]; exact neg_neg _
    rw [e2, h1, neg_zero]
  · show forceDefect a.W (a.toDrive.right w j) t = 0
    have h1 := img_defect_zero hgc (hR0 j) (T := t) fun u _ => by rw [hgW]; exact hs.1 u
    rw [hgW] at h1
    rw [eR, h1]

/-! ### The seeds are measurable -/

/-- One defect of a driver, after the continuous regularization. -/
def dfr (t : ℝ≥0) (p : ℝ≥0 → ℝ) : ℝ :=
  N14_3.rimg (StageLaw.reg p) 0 t - N14_3.rimg (StageLaw.reg p) 0 0 -
    ∫ s in (0 : ℝ)..t, 2/(N14_3.rimg (StageLaw.reg p) 0 s - StageLaw.reg p s.toNNReal)

theorem measurable_dfr (t : ℝ≥0) : Measurable (dfr t) := by
  refine ((N14_3.measurable_rimg 0 t).sub (N14_3.measurable_rimg 0 0)).sub ?_
  have hc : ∀ p : ℝ≥0 → ℝ, Continuous fun s : ℝ => N14_3.rimg (StageLaw.reg p) 0 s - StageLaw.reg p s.toNNReal := fun p =>
    (N14_3.continuous_rimg (StageLaw.continuous_reg p) 0).sub ((StageLaw.continuous_reg p).comp continuous_real_toNNReal)
  have hm : ∀ s : ℝ, Measurable fun p : ℝ≥0 → ℝ => N14_3.rimg (StageLaw.reg p) 0 s - StageLaw.reg p s.toNNReal := fun s =>
    (N14_3.measurable_rimg 0 s).sub (N14_3.measurable_reg_at _)
  have hj : Measurable (Function.uncurry fun (s : ℝ) (p : ℝ≥0 → ℝ) => 2/(N14_3.rimg (StageLaw.reg p) 0 s - StageLaw.reg p s.toNNReal)) :=
    (measurable_const.div measurable_id).comp (measurable_uncurry_of_continuous_of_measurable hc hm)
  simp only [intervalIntegral.integral_of_le t.coe_nonneg]
  exact (hj.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) t))).measurable

theorem dfr_eq {p : ℝ≥0 → ℝ} (hp : Continuous p) (t : ℝ≥0) :
    dfr t p = forceDefect p (fun t : ℝ≥0 => rightImg (fun s : ℝ => p s.toNNReal) 0 t) t := by
  unfold dfr forceDefect N14_3.rimg N14_3.rp
  rw [StageLaw.reg_eq hp]
  simp only [Real.toNNReal_coe, Real.toNNReal_zero]

/-- The stages with no singular part at the origin. -/
def seedSet : Set Stage := {a | ∀ q : ℚ≥0, dfr q a.W = 0 ∧ dfr q (fun t => -a.W t) = 0}

theorem meas_seedSet : MeasurableSet seedSet := by
  have h1 : Measurable fun a : Stage => a.W := measurable_pi_iff.2 fun t => N1_1.measurable_stage_W t
  have h2 : Measurable fun a : Stage => fun t => -a.W t := measurable_pi_iff.2 fun t => (N1_1.measurable_stage_W t).neg
  have e : seedSet = ⋂ q : ℚ≥0, {a : Stage | dfr q a.W = 0} ∩ {a : Stage | dfr q (fun t => -a.W t) = 0} := by
    ext a; simp only [seedSet, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [e]
  exact MeasurableSet.iInter fun q => (measurableSet_eq_fun ((measurable_dfr _).comp h1) measurable_const).inter
    (measurableSet_eq_fun ((measurable_dfr _).comp h2) measurable_const)

theorem dense_nn : Dense (range fun p : ℚ≥0 => (p : ℝ≥0)) := dense_of_exists_between fun a b hab => by
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  let p : ℚ≥0 := ⟨q, hq⟩
  have e : (p : ℝ≥0) = Real.toNNReal q := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq)]
    rfl
  exact ⟨_, ⟨p, rfl⟩, h1.trans_eq e.symm, e.trans_lt h2⟩

theorem defect_all {p : ℝ≥0 → ℝ} (hp : Continuous p) (h : ∀ q : ℚ≥0, dfr q p = 0) (t : ℝ≥0) :
    forceDefect p (fun t : ℝ≥0 => rightImg (fun s : ℝ => p s.toNNReal) 0 t) t = 0 := by
  have hg : Continuous fun s : ℝ => p s.toNNReal := hp.comp continuous_real_toNNReal
  have h1 := isForcePath_rightImg hg 0
  have e : (fun t : ℝ≥0 => (fun s : ℝ => p s.toNNReal) t) = p := funext fun t => by simp
  rw [e] at h1
  have h2 := h1.continuous_forceDefect
  have h3 : (fun t => forceDefect p (fun t : ℝ≥0 => rightImg (fun s : ℝ => p s.toNNReal) 0 t) t) = fun _ => 0 :=
    h2.ext_on dense_nn continuous_const (by rintro _ ⟨q, rfl⟩; show forceDefect _ _ _ = 0; rw [← dfr_eq hp]; exact h q)
  exact congrFun h3 t

theorem seeds_of (hW : Continuous a.W) (h : a ∈ seedSet) : Seeds a.W :=
  ⟨defect_all hW fun q => (h q).1, defect_all hW.neg fun q => (h q).2⟩

theorem ae_seeds {k : ℝ} (hk : 0 < k) (hw : w.legal) : ∀ᵐ p ∂coupled k w, p.1 ∈ seedSet ∧ p.1.life = ⊤ := by
  have h0 : ∀ᵐ p ∂coupled k w, p.1.life = ⊤ := by
    have := N61_1.ae_life_top hk hw
    rw [← N15_6.coupled_fst hk hw.1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hμ : IsCoupledLaw k w (coupled k w) := N37_3.coupled_spec hk hw.1
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hr, hμe⟩ := N2_3.isCoupledLaw_data hμ
  rw [hμe] at h0 ⊢
  have hm : MeasurableSet {x : Stage × HField | x.1 ∈ seedSet ∧ x.1.life = ⊤} :=
    (measurable_fst meas_seedSet).inter (measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_fst) measurable_const)
  have hae := (hXm.prodMk hC.2.1).aemeasurable (μ := e.law)
  refine (ae_map_iff hae hm).2 ?_
  filter_upwards [hr, ae_of_ae_map hae h0, N6_1.ae_seedR hk hw.1 hC.1, N6_1.ae_seedL hk hw.1 hC.1] with ω h1 h2 h3 h4
  have hW : Continuous (X ω).W := h1.1.1
  have hg : Continuous fun s : ℝ => (X ω).W s.toNNReal := hW.comp continuous_real_toNNReal
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life := fun t => by
    have : (X ω).life = ⊤ := h2
    rw [this]; exact ENNReal.coe_lt_top
  have e1 : (fun t : ℝ≥0 => (X ω).W (t : ℝ).toNNReal) = (X ω).W := funext fun t => by simp
  refine ⟨fun q => ⟨?_, ?_⟩, h2⟩
  · rw [dfr_eq hW]
    have := h3 _ hg (fun t _ => by simp) q (hlt q)
    rwa [e1] at this
  · rw [dfr_eq (p := fun t => -(X ω).W t) hW.neg]
    have := h4 _ hg (fun t _ => by simp) q (hlt q)
    have e2 : (fun t : ℝ≥0 => -(X ω).W (t : ℝ).toNNReal) = fun t => -(X ω).W t := funext fun t => by simp
    rwa [e2] at this

end IGBlueprint.Lib.N63_3Fin
