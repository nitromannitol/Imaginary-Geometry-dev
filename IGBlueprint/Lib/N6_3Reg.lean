import IGBlueprint.Lib.N6_3Germ
import IGBlueprint.Lib.N6_3Lim
import InteractingSLE.Spec.Supplement.GW2LaterMeas

/-!
# Node 6.3: a reading of the restarted path measurable with the past (`hΘ`)

The explicit reading `uzRead` reads the whole driver, which need not be continuous. So it is
replaced by a reading built from the past alone:

* `pastR t a`: the driver killed at the lifetime, frozen at `t`, regularized by `StageLaw.reg`,
  and recentred. It is continuous, vanishes at `0`, and is measurable for the past σ-algebra
  at `t` (`measurable_pastR`). On a regular stage it is the driver on `[0, t]`.
* `regC t a n`: the sphere map `z ↦ fwdMapInv (pastD t a) t (foldI z + i/(n+1))`. It is
  continuous for every stage: the inverse map is continuous on `ℍ`, and it is proper by Lawler's
  bound (`QuantumZipper.B5.norm_fwdMapInv_sub_le`). At each point it is measurable for the past
  (Leo's `measurable_fwdMapInv_of_continuous`).
* `tendsto_regC`: on a regular stage `regC t a n` converges uniformly to the explicit chart
  `uzChart`, by uniform continuity of that chart on the sphere.
* `regRead t a := N6_3Lim.readOf (regC t) a`: jointly measurable with the past
  (`measurable_regRead`), and equal to `uzRead t a` along runs (`regRead_run`).
* `n6_3_of_reg`: the node from `hid` and `hgerm` alone.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov
open QuantumZipper (Hbar fwdMapInv)

local notation "HH" => QuantumZipper.H

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The regularized past driver -/

/-- The killed driver frozen at `t`. -/
def pastF (t : ℝ≥0) (a : Stage) : ℝ≥0 → ℝ := fun s => kpath a (min s t)

/-- The regularized past driver, recentred at `0`. -/
def pastR (t : ℝ≥0) (a : Stage) (s : ℝ≥0) : ℝ :=
  StageLaw.reg (pastF t a) s - StageLaw.reg (pastF t a) 0

/-- The regularized past driver on the real line. -/
def pastD (t : ℝ≥0) (a : Stage) : ℝ → ℝ := fun x => pastR t a x.toNNReal

theorem continuous_pastR (t : ℝ≥0) (a : Stage) : Continuous (pastR t a) :=
  (StageLaw.continuous_reg _).sub continuous_const

theorem pastR_zero (t : ℝ≥0) (a : Stage) : pastR t a 0 = 0 := sub_self _

theorem continuous_pastD (t : ℝ≥0) (a : Stage) : Continuous (pastD t a) :=
  (continuous_pastR t a).comp continuous_real_toNNReal

theorem pastD_zero (t : ℝ≥0) (a : Stage) : pastD t a 0 = 0 := by
  show pastR t a (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, pastR_zero]

theorem measurable_pastR (w : Word) (t s : ℝ≥0) : Measurable[pastσ w t] fun a => pastR t a s := by
  have hF : ∀ u, Measurable[pastσ w t] fun a => pastF t a u := fun u => by
    have he : Measurable[InteractingSLE.LP.ZeroOne.pathPast t, inferInstance]
        fun x : ℝ≥0 → ℝ => x (min u t) := by
      refine measurable_iff_comap_le.2 ?_
      unfold InteractingSLE.LP.ZeroOne.pathPast
      exact le_iSup (fun s : {s : ℝ≥0 // s ≤ t} =>
        MeasurableSpace.comap (fun x : ℝ≥0 → ℝ => x s.1) inferInstance) ⟨min u t, min_le_right _ _⟩
    exact he.comp (measurable_kpath_past w t)
  have hr := @StageLaw.measurable_reg Stage (pastσ w t) (fun u a => pastF t a u) hF
  have h1 : Measurable[pastσ w t] fun a => StageLaw.reg (pastF t a) s :=
    (measurable_pi_apply s).comp hr
  have h2 : Measurable[pastσ w t] fun a => StageLaw.reg (pastF t a) (0 : ℝ≥0) :=
    (measurable_pi_apply (0 : ℝ≥0)).comp hr
  exact h1.sub h2

theorem pastR_eq {t : ℝ≥0} {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hl : a.life = ⊤) (s : ℝ≥0) : pastR t a s = a.W (min s t) := by
  have hk : pastF t a = fun s => a.W (min s t) := funext fun s => by simp [pastF, kpath, hl]
  have hc : Continuous (pastF t a) := by
    rw [hk]
    exact hW.comp (continuous_id.min continuous_const)
  unfold pastR
  rw [StageLaw.reg_eq hc, hk]
  simp [hw0]

theorem pastD_eqOn {t : ℝ≥0} {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hl : a.life = ⊤) : EqOn (pastD t a) a.toDrive.realDriver (Icc 0 t) := fun x hx => by
  show pastR t a x.toNNReal = a.W x.toNNReal
  rw [pastR_eq hW hw0 hl, min_eq_left (Real.toNNReal_le_iff_le_coe.2 hx.2)]

/-! ### The approximating charts -/

def epsN (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsN_pos (n : ℕ) : 0 < epsN n := by unfold epsN; positivity

def shiftC (n : ℕ) (z : ℂ) : ℂ := N6_3Inv.foldI z + (epsN n : ℂ) * Complex.I

theorem shiftC_im (n : ℕ) (z : ℂ) : (shiftC n z).im = |z.im| + epsN n := by
  simp [shiftC, N6_3Inv.foldI]

theorem shiftC_mem (n : ℕ) (z : ℂ) : shiftC n z ∈ HH := by
  show 0 < (shiftC n z).im
  rw [shiftC_im]
  exact add_pos_of_nonneg_of_pos (abs_nonneg _) (epsN_pos n)

theorem norm_eps_I (n : ℕ) : ‖(epsN n : ℂ) * Complex.I‖ = epsN n := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (epsN_pos n)]

theorem continuous_shiftC (n : ℕ) : Continuous (shiftC n) :=
  N6_3Inv.continuous_foldI.add continuous_const

/-- The approximating chart at level `n`. -/
def regC (t : ℝ≥0) (a : Stage) (n : ℕ) : Sph → Sph :=
  OnePoint.map fun z => fwdMapInv (pastD t a) t (shiftC n z)

theorem continuous_regC {t : ℝ≥0} (ht : 0 < t) (a : Stage) (n : ℕ) : Continuous (regC t a n) := by
  have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hc := continuous_pastD t a
  have h0 := pastD_zero t a
  have hf : Continuous fun z => fwdMapInv (pastD t a) t (shiftC n z) :=
    (QuantumZipper.E6.continuousOn_fwdMapInv_H hc h0 htr.le).comp_continuous
      (continuous_shiftC n) (shiftC_mem n)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) t))
  have hM' : ∀ r ∈ Icc (0 : ℝ) t, |pastD t a r| ≤ M := fun r hr => by
    rw [← Real.norm_eq_abs]
    exact hM r hr
  refine OnePoint.continuous_map hf ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - (6 * M + 6 * Real.sqrt t + epsN n))
      (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - (6 * M + 6 * Real.sqrt t + epsN n) ≤ ‖fwdMapInv (pastD t a) t (shiftC n z)‖
  have h1 := QuantumZipper.B5.norm_fwdMapInv_sub_le hc h0 htr hM' (shiftC_mem n z)
  have h2 := norm_sub_norm_le (shiftC n z) (fwdMapInv (pastD t a) t (shiftC n z))
  rw [norm_sub_rev] at h2
  have h3 : ‖N6_3Inv.foldI z‖ ≤ ‖shiftC n z‖ + epsN n := by
    have := norm_sub_le (shiftC n z) ((epsN n : ℂ) * Complex.I)
    rw [norm_eps_I] at this
    have e : shiftC n z - (epsN n : ℂ) * Complex.I = N6_3Inv.foldI z := by
      simp [shiftC]
    rwa [e] at this
  rw [N6_3Inv.norm_foldI] at h3
  linarith

theorem measurable_regC (w : Word) (t : ℝ≥0) (n : ℕ) (p : Sph) :
    Measurable[pastσ w t] fun a => regC t a n p := by
  induction p using OnePoint.rec with
  | infty => exact measurable_const
  | coe z =>
    have h := @InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_of_continuous Stage
      (pastσ w t) (fun s a => pastR t a s) (fun s => measurable_pastR w t s)
      (fun a => continuous_pastR t a) (fun a => pastR_zero t a) (t : ℝ) t.2
      (fun _ => shiftC n z) measurable_const (fun _ => shiftC_mem n z)
    exact PathMeasurable.measurable_pt.comp h

/-! ### Uniform convergence on regular stages -/

theorem dist_pt_le (u v : ℂ) : dist (pt u) (pt v) ≤ 2 * ‖u - v‖ := by
  rw [CurveBorel.sph_dist]
  show 2 * (‖u - v‖ / (Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2))) ≤ 2 * ‖u - v‖
  have h1 : 1 ≤ Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖u‖]))
      (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖v‖]))
  have h2 := div_le_self (norm_nonneg (u - v)) h1
  linarith

/-- On a regular stage the explicit chart is continuous. -/
theorem continuous_uz_of {t : ℝ≥0} (ht : 0 < t) {a : Stage} (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) :
    Continuous (N6_3Inv.uzChart a.toDrive.realDriver t) := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  exact N6_3Inv.continuous_uzChart (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ) hcW
    hW0 (NNReal.coe_pos.2 ht)

/-- **On a regular stage the approximating charts converge uniformly to the explicit chart.** -/
theorem tendsto_regC {t : ℝ≥0} (ht : 0 < t) {a : Stage} (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) :
    TendstoUniformly (regC t a) (N6_3Inv.uzChart a.toDrive.realDriver t) atTop := by
  set Wr := a.toDrive.realDriver with hWr
  set U := N6_3Inv.uzChart Wr t with hUdef
  have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hUc : UniformContinuous U :=
    CompactSpace.uniformContinuous_of_continuous (continuous_uz_of ht hW hw0 hg hl)
  -- the chart at level `n` is the explicit chart after a vertical shift
  set shiftS : ℕ → Sph → Sph := fun n => OnePoint.map (shiftC n) with hshift
  have hkey : ∀ n p, regC t a n p = U (shiftS n p) := by
    intro n p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (fwdMapInv (pastD t a) t (shiftC n z)) = U (pt (shiftC n z))
      rw [hUdef, N6_3Inv.uzChart_pt hcW hW0 htr.le (shiftC_mem n z),
        InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc (continuous_pastD t a) hcW (pastD_zero t a)
          hW0 htr.le (pastD_eqOn hW hw0 hl) (shiftC_mem n z)]
  have hfold : ∀ p, U p = U (N6_3Inv.foldS p) := fun p => (N6_3Inv.uzChart_foldS Wr t p).symm
  have hdist : ∀ n p, dist (N6_3Inv.foldS p) (shiftS n p) ≤ 2 * epsN n := by
    intro n p
    induction p using OnePoint.rec with
    | infty =>
      show dist (OnePoint.infty : Sph) OnePoint.infty ≤ _
      rw [dist_self]
      exact mul_nonneg zero_le_two (epsN_pos n).le
    | coe z =>
      show dist (pt (N6_3Inv.foldI z)) (pt (shiftC n z)) ≤ _
      refine (dist_pt_le _ _).trans ?_
      have e : N6_3Inv.foldI z - shiftC n z = -((epsN n : ℂ) * Complex.I) := by
        simp [shiftC]
      rw [e, norm_neg, norm_eps_I]
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.1 hUc ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine eventually_atTop.2 ⟨N, fun n hn p => ?_⟩
  have hεn : epsN n ≤ 1 / ((N : ℝ) + 1) := by
    unfold epsN
    gcongr
  rw [hkey, hfold p]
  refine hU (lt_of_le_of_lt (hdist n p) ?_)
  linarith

/-! ### The reading -/

/-- The reading of the restarted path in the limit of the approximating charts. -/
def regRead (t : ℝ≥0) (a : Stage) (x : Curve) : Curve := N6_3Lim.readOf (regC t) a x

/-- **`hΘ` for the regularized reading.** -/
theorem measurable_regRead (w : Word) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => regRead t p.1 p.2 :=
  N6_3Lim.measurable_readOf (mα := pastσ w t) (continuous_regC ht) (measurable_regC w t)

/-- Along runs the regularized reading is the explicit reading. -/
theorem regRead_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => regRead t a = uzRead t a := by
  intro e X hR hlaw
  have hl := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_life_legal hk hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hl] with ω hp hfg hl
  funext x
  exact N6_3Lim.readOf_eq (continuous_regC ht) (continuous_uz_of ht hfg.1.1 hp.1 hfg.2 hl)
    (tendsto_regC ht hfg.1.1 hp.1 hfg.2 hl) x

/-- **Node 6.3 from the target identification and the germ invariance of the explicit chart.** -/
theorem n6_3_of_reg (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hgerm : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      Germ stubSeq ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) ∧
      (termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_read_run k w hk hw hid regRead (fun _ ht => measurable_regRead w ht)
    (fun _ ht => ((hpath_run hk.1 hw ht).and (regRead_run hk.1 hw ht)).mono fun _ h G hG => by
      rw [h.2]
      exact h.1 G hG)
    (fun t ht => (((uzChart_cont_run hk.1 hw ht).and (hgerm t ht)).and
      (regRead_run hk.1 hw ht)).mono fun _ h => ⟨_, ⟨h.1.1, h.1.2⟩, fun x => by rw [h.2]; rfl⟩)

end IGBlueprint.Lib.N6_3
