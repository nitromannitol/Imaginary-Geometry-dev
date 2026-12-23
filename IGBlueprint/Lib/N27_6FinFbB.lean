import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N29_8FinBkc
import IGBlueprint.Lib.N37_2FinRnd

/-!
# Node 27.6: the residuals at the banks of the past

`cc`: the exterior chart of a hull in the coordinate of the cover. `stage_nice`: at every rational time the field minus its
conditional mean given the past vanishes at the banks of the past, in all rational charts at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N24_3Fin (F mem_punc hull_trace Hull)
open IGBlueprint.Lib.N27_3Fin (recT capT stdAe_rec)
open IGBlueprint.Lib.N27_3K2 (GoodR hullR)
open IGBlueprint.Lib.N37_2Fin (Nice randNice)
open IGBlueprint.Lib.N30_4Fin (Charts)

/-- The exterior chart of a hull near the angle `a`. -/
def cc (K : Set ℂ) (a : ℝ) (w : ℂ) : ℂ := F K (Complex.exp (Complex.I * (a + w)))

theorem cc_punc {a : ℝ} {w : ℂ} (hw : 0 < w.im) : Complex.exp (Complex.I * (a + w)) ∈ (N21_3.puncDisc : Set ℂ) :=
  mem_punc.2 ⟨by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hw, Complex.exp_ne_zero _⟩

theorem cc_conf {K : Set ℂ} (h : Hull K) (a : ℝ) {r : ℝ} (hr : r ≤ 1) :
    DifferentiableOn ℂ (cc K a) (halfDisk r) ∧ InjOn (cc K a) (halfDisk r) := by
  constructor
  · exact h.F_diff.comp (by fun_prop) fun w hw => cc_punc hw.1
  · intro w hw v hv he
    have h1 := h.F_inj (cc_punc hw.1) (cc_punc hv.1) he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : w - v = n * (2 * π) := by
      have := Complex.I_ne_zero
      have h3 : Complex.I * (w - v) = Complex.I * (n * (2 * π)) := by linear_combination hn
      exact mul_left_cancel₀ this h3
    have h3 : ‖w - v‖ < 2 := by
      have a1 := mem_ball_zero_iff.1 hw.2
      have a2 := mem_ball_zero_iff.1 hv.2
      linarith [norm_sub_le w v]
    have h4 : n = 0 := by
      by_contra h0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [h2, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h3
      norm_num at h3
      nlinarith [Real.pi_gt_three]
    rw [h4] at h2
    simpa [sub_eq_zero] using h2

/-- The charts are read from the past. -/
theorem cc_read (a : ℝ) : ∃ f : ℝ × PlaneRay → ℂ → ℂ, (∀ w, Measurable fun r => f r w) ∧
    ∀ r ∈ GoodR, r.2.geometricTo r.1 → EqOn (f r) (cc (r.2.trace r.1) a) H := by
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := N27_3K2.exists_chart_read
  refine ⟨fun r w => (ψ (hullR r, Complex.exp (Complex.I * (a + w))))⁻¹,
    fun w => (hψ.comp (N27_3K2.meas_hullR.prodMk measurable_const)).inv, fun r hr hg w hw => ?_⟩
  have hK := N27_3K2.coe_hullR hr hg
  have hH := hull_trace hg (le_refl r.1)
  have hw' := cc_punc (a := a) hw
  have h1 := hψe (hullR r, Complex.exp (Complex.I * (a + w))) ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, hw'.1⟩
  beta_reduce
  rw [h1, hK, N21_3.recipChart_eq hH.spec hw', inv_inv]
  rfl

/-- The centred residual. The mean is known from the observation. -/
theorem green_res' {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    {F : Ω → X} {h M : Ω → Fld U} {A : Ω → Set ℂ} (hh : AEMeasurable h P)
    (hG : GreenGiven P (readSigma P F) h M A) : GreenGiven P (readSigma P F) (fun x => h x - M x) (fun _ => 0) A := by
  obtain ⟨hM, hK, hG⟩ := hG
  have hle : readSigma P F ≤ (inferInstance : MeasurableSpace Ω) := fun B hB => (N22_1Fin.mem_readSigma.1 hB).1
  have hc : Continuous cis := by unfold cis; fun_prop
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ _ (readSigma P F), ae_of_all _ fun x => iff_of_true h0 trivial⟩
    · exact ⟨∅, @MeasurableSet.empty _ (readSigma P F), ae_of_all _ fun x => iff_of_false h0 (notMem_empty x)⟩
  have ha : Measurable fun k : Fld U => cis (-(k φ)) := hc.measurable.comp (measurable_distOn_apply φ).neg
  have h1 : StronglyMeasurable[readSigma P F] fun x => cis (-(hM.mk M x φ)) := by
    refine Measurable.stronglyMeasurable fun B hB => N22_1Fin.mem_readSigma.2 ?_
    have h2 : MeasurableSet ((fun k : Fld U => cis (-(k φ))) ⁻¹' B) := ha hB
    refine ⟨hM.measurable_mk h2, ?_⟩
    obtain ⟨C, hC, h3⟩ := hK _ h2
    obtain ⟨-, D, hD, h4⟩ := N22_1Fin.mem_readSigma.1 hC
    refine ⟨D, hD, ?_⟩
    filter_upwards [hM.ae_eq_mk, h3, h4] with x a1 a2 a3
    rw [← a3, ← a2]
    show cis (-(hM.mk M x φ)) ∈ B ↔ cis (-(M x φ)) ∈ B
    rw [a1]
  have h3 : ∀ᵐ x ∂P, cis (-(hM.mk M x φ)) = cis (-(M x φ)) := hM.ae_eq_mk.mono fun x h4 => by rw [h4]
  have hn : ∀ r : ℝ, ‖cis r‖ = 1 := fun r => by
    unfold cis; exact Complex.norm_exp_ofReal_mul_I r
  have hm : AEStronglyMeasurable (fun x => cis (h x φ)) P :=
    ((hc.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable hh).aestronglyMeasurable
  have hi : Integrable (fun x => cis (h x φ)) P := Integrable.of_bound hm 1 (ae_of_all _ fun x => (hn _).le)
  have hprod : Integrable ((fun x => cis (-(hM.mk M x φ))) * fun x => cis (h x φ)) P :=
    Integrable.of_bound ((h1.mono hle).aestronglyMeasurable.mul hm) 1 (ae_of_all _ fun x => by
      show ‖cis _ * cis _‖ ≤ 1
      rw [norm_mul, hn, hn, one_mul])
  have h6 := condExp_bilin_of_stronglyMeasurable_left (μ := P) (.mul ℝ ℂ) h1 hprod hi
  have h7 : (fun x => cis ((h x - M x) φ)) =ᵐ[P] (fun x => cis (-(hM.mk M x φ))) * fun x => cis (h x φ) := by
    filter_upwards [h3] with x hx
    show cis (h x φ - M x φ) = cis _ * cis _
    rw [hx]
    unfold cis
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  refine (condExp_congr_ae h7).trans (h6.trans ?_)
  filter_upwards [hG φ, h3] with x h8 h9
  show cis _ * _ = charGaussian ((0 : Fld U) φ) _
  rw [h9, h8]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  simp
  ring

variable {p : Seed} {U : Window} {m : ℂ → ℝ}

/-- **The residual at the banks of the past, in the exit law of one window.** -/
theorem exit_nice (hp : p.good) (hU : properData U m) {V : Window} (hV : exitWindow V U) (s : ℝ) :
    ∀ᵐ x ∂exitJoint p m V U, ∃ M : Fld U, x.1.grounded p m (capT V s x.1) M ∧
      ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ x.1.trace (capT V s x.1)) r (cc (x.1.trace (capT V s x.1)) a) →
        Nice r (pullAdd (hCap r) (cc (x.1.trace (capT V s x.1)) a) (fun _ => 0) (x.2 - M)) := by
  obtain ⟨hprob, hJ, hstop, hadm, hF, -⟩ := N27_5Fin.own_law' hp hU hV s
  set J := exitJoint p m V U with hJd
  obtain ⟨M, hM, hG⟩ := hJ.2.2 _ hstop
  have hgood := N22_1Fin.ae_good hJ
  have hG' := green_res' (F := recT (U := U) V s) measurable_snd.aemeasurable hG
  have hD : AEMeasurable (fun x : ExitPair U => x.2 - M x) J :=
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (measurable_snd.aemeasurable.prodMk hG.1)
  have hrec : ∀ᵐ x ∂J, recT V s x ∈ GoodR ∧ (recT V s x).2.geometricTo (recT V s x).1 := by
    filter_upwards [hadm, hgood] with x h1 h2
    have hle : capT V s x.1 ≤ x.1.exitTime V := min_le_right _ _
    exact ⟨N22_1Fin.good_absolute h2 _, (N22_1Fin.SamePast.absolute _ _).geometricTo (h1.1.geometricTo_le hle)⟩
  let A : ExitPair U → Window := fun x => win (points U \ x.1.trace (capT V s x.1))
  have hA : ∀ᵐ x ∂J, points (A x) = points U \ x.1.trace (capT V s x.1) := by
    filter_upwards [hadm] with x h1
    exact (U.isOpen.sdiff (hull_trace h1.1.2.1.1 (min_le_right _ _)).comp.isClosed).interior_eq
  have hAU : ∀ᵐ x ∂J, A x ≤ U := hA.mono fun x hx => by
    show points (A x) ⊆ points U
    rw [hx]; exact sdiff_subset
  have hG'' : GreenGiven J (readSigma J (recT (U := U) V s)) (fun x => x.2 - M x) (fun _ => 0) (points ∘ A) := by
    refine ⟨hG'.1, hG'.2.1, fun φ => (hG'.2.2 φ).trans (hA.mono fun x hx => ?_)⟩
    show charGaussian _ (greenCov _ φ φ) = charGaussian _ (greenCov (points (A x)) φ φ)
    rw [hx]
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  have hmk := hF.ae_eq_mk
  have hmap : J.map (recT (U := U) V s) = J.map (hF.mk _) := Measure.map_congr hmk
  have hstdr : StdAe (J.map (hF.mk (recT (U := U) V s))) := by
    rw [← hmap]
    exact stdAe_rec ((ae_map_iff hF (measurable_snd N22_1Fin.measurableSet_good)).2 (hrec.mono fun x hx => hx.1))
  have hrec' : ∀ᵐ y ∂J.map (recT (U := U) V s), y ∈ GoodR ∧ y.2.geometricTo y.1 := by
    rw [hmap]
    refine N22_1Fin.ae_map_of_ae' (p := fun y : ℝ × PlaneRay => y ∈ GoodR ∧ y.2.geometricTo y.1) hF.measurable_mk hstd hstdr ?_
    filter_upwards [hrec, hmk] with x h1 h2
    rwa [← h2]
  have key : ∀ᵐ x ∂J, ∀ a r : ℚ, (r : ℝ) ≤ 1 →
      bankChart (points U \ x.1.trace (capT V s x.1)) r (cc (x.1.trace (capT V s x.1)) a) →
        Nice r (pullAdd (hCap r) (cc (x.1.trace (capT V s x.1)) a) (fun _ => 0) (x.2 - M x)) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun r => ?_
    by_cases hr : (r : ℝ) ≤ 1
    swap
    · exact ae_of_all _ fun x h => absurd h hr
    obtain ⟨f, hf, hfe⟩ := cc_read a
    have hV' : points (hCap (r : ℝ)) = halfDisk r := N25_5Fin.coe_hCap r
    have hch : Charts (J.map (recT (U := U) V s)) (hCap (r : ℝ)) f := by
      refine ⟨fun w _ => hf w, hrec'.mono fun y hy => ?_⟩
      have h1 := cc_conf (hull_trace hy.2 (le_refl y.1)) a hr
      have h2 : EqOn (f y) (cc (y.2.trace y.1) a) (halfDisk r) := fun w hw => hfe y hy.1 hy.2 hw.1
      rw [hV']
      exact ⟨h1.1.congr h2, h1.2.congr h2.symm⟩
    filter_upwards [randNice J hU.1.2 hU.2.1.nonempty hF hD hAU hG'' hch, hrec, hA] with x h1 h2 h3 _ hb
    have h4 : EqOn (f (recT V s x)) (cc (x.1.trace (capT V s x.1)) a) (halfDisk r) := fun w hw => by
      have := hfe _ h2.1 h2.2 hw.1
      rw [this]
      show cc ((x.1.absolute (capT V s x.1)).trace (capT V s x.1)) a w = _
      rw [N27_1Fin.trace_absolute]
    have h5 := h1 (by
      rw [h3]
      refine ⟨hb.1, hb.2.1.congr h4, hb.2.2.1.congr h4.symm, hb.2.2.2.1.congr h4.symm, fun t ht L hL hLc => ?_⟩
      filter_upwards [hb.2.2.2.2 t ht L hL hLc, self_mem_nhdsWithin] with w a1 a2
      rw [h4 a2]; exact a1)
    rwa [N21_2Fin.pullAdd_congr_window (x.2 - M x) (V := hCap (r : ℝ)) (by rw [hV']; exact h4) fun _ _ => rfl] at h5
  filter_upwards [hM, key] with x h1 h2
  exact ⟨M x, h1, h2⟩

/-- **The residuals at the banks of the past, at all rational times.** -/
theorem stage_nice (hp : p.good) (hq : p.q < 4) (hU : properData U m) : ∀ᵐ x ∂maximal p U m, ∀ (s : ℚ) (n : ℕ),
    (s : ℝ) < Ray.endTime U x.1 n → ∃ M : Fld U, (x.1 n).grounded p m s M ∧
      ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (x.1 n).trace s) r (cc ((x.1 n).trace s) a) →
        Nice r (pullAdd (hCap r) (cc ((x.1 n).trace s) a) (fun _ => 0) (x.2 - M)) := by
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  have h1 := exit_nice hp hU (hE.ex.1 n).1 s
  rw [← (hE.max.2.2 n).2] at h1
  have h2 := ae_of_ae_map (N25_6Land.measurable_pr n).aemeasurable h1
  filter_upwards [h2] with x hx hlt
  have hc : capT (exhauster U n) s (x.1 n) = s := min_eq_left hlt.le
  obtain ⟨M, h3, h4⟩ := hx
  change (x.1 n).grounded p m (capT (exhauster U n) s (x.1 n)) M at h3
  refine ⟨M, by rwa [hc] at h3, ?_⟩
  change ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (x.1 n).trace (capT (exhauster U n) s (x.1 n))) r
    (cc ((x.1 n).trace (capT (exhauster U n) s (x.1 n))) a) → Nice r (pullAdd (hCap r)
      (cc ((x.1 n).trace (capT (exhauster U n) s (x.1 n))) a) (fun _ => 0) (x.2 - M)) at h4
  rwa [hc] at h4

end IGBlueprint.Lib.N27_6Fin
