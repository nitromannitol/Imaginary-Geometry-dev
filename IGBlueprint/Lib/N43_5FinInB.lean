import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_5FinInA

/-!
# Node 43.5: the second stage of an arm is a family of fibers

`exists_fam`: for every time `t`, the record of the stage in the slit, stopped at `t` or at the first hit of the matching shore, has
the structure `Fam` over the code of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn recT core normS)

variable {K : ℝ} {w : Word} {z : ℂ}

/-- **The mean given the ray**, with its boundary values. -/
structure First (K : ℝ) (w : Word) (z : ℂ) (M : HField → HField) : Prop where
  green : GreenGiven (w.unsigned K).law (readSigma (w.unsigned K).law (cod K w z)) id M fun h => off (inp K w z h).first
  harm : ∀ᵐ h ∂(w.unsigned K).law, HarmonicDist (M h) (off (inp K w z h).first)
  post : ∀ᵐ h ∂(w.unsigned K).law, Rst.Post (dual K) (w.unsigned K) z (Rst.ray K w z h) (inp K w z h).first (hvalue (M h))
  slit : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z →
    ∀ v ∈ H, Rst.pulled (inp K w z h).slit (dual K) (hvalue (M h)) v = ((inp K w z h).slit.steps (inp K w z h)).mean v

theorem sig_cod (hf : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) :
    readSigma (w.unsigned K).law (Rst.ray K w z) = readSigma (w.unsigned K).law (cod K w z) :=
  le_antisymm (N42_1Fin.readSigma_mono_of measurable_decR (hf.mono fun _ h => h.dec.symm))
    (N42_1Fin.readSigma_mono_of measurable_encR (ae_of_all _ fun _ => rfl))

theorem exists_first (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ M, First K w z M := by
  have hF := ae_facts h25 h27 hK hw hz
  obtain ⟨M, h1, h2, h3⟩ := Rst.meanStep K w z hK hw hz
  rw [sig_cod hF] at h1
  refine ⟨M, h1, h2, h3, ?_⟩
  filter_upwards [hF, h3, gapStep h27 K w z hK hw hz .left] with h f h6 h7 hE
  have hA := f.arc hE
  have hg := (h7 _ (by exact_mod_cast hA.off) hA.finish).1
  rw [show Side.left.opp.sign = 1 from rfl, one_mul] at hg
  exact Rst.valueStep _ _ _ hK hw hA (f.wrong.1 hE).2 (f.sec hE).valid (f.sec hE).steps hg f.run h6

/-- An event which is almost sure in almost every fiber is almost sure. -/
theorem ae_of_fib {P : Measure HField} [IsProbabilityMeasure P] {C : Type} [MeasurableSpace C] {d : HField → C} {p : HField → Prop}
    (hp : NullMeasurableSet {h | p h} P) (h : ∀ᵐ h₀ ∂P, ∀ᵐ h ∂fib P d h₀, p h) : ∀ᵐ h ∂P, p h := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  show P {h | p h}ᶜ = 0
  rw [← N42_1Fin.lintegral_fib (d := d) hp.compl]
  exact (lintegral_eq_zero_of_ae_eq_zero h)

section Family

variable [IsProbabilityMeasure (w.unsigned K).law] {Y : HField → Stage} {V : HField → Word} {τ : HField → ℝ≥0∞} {G : HField → HField} {M : HField → HField}

theorem ae_const (hK : 8 ≤ K) (hz : z ∈ H) : ∀ᵐ h₀ ∂(w.unsigned K).law, ∀ᵐ h ∂fib (w.unsigned K).law (cod K w z) h₀, cod K w z h = cod K w z h₀ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := (w.unsigned K).law) (mea_cod hK hz)

theorem int_unsigned (φ : HTest) : Integrable (fun h : HField => h φ) (w.unsigned K).law := by
  have h0 : IsProbabilityMeasure (w.field K) := by
    rw [← unsigned_field]
    have : IsProbabilityMeasure (w.unsigned K).law := inferInstance
    exact (Measure.isProbabilityMeasure_map_iff N7_1F.measurable_neg_fld.aemeasurable).2 inferInstance
  have h1 : Integrable (fun h : HField => h φ) (w.field K) :=
    ((N42_1Fin.gaussOn_of_map (P := w.field K) (Y := id) measurable_id Measure.map_id).memLp measurable_id QuantumZipper.isOpen_H subset_rfl φ).integrable one_le_two
  rw [← field_unsigned, integrable_map_measure (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable N7_1F.measurable_neg_fld.aemeasurable]
  exact h1.neg

/-- **The fibers of the ray**: the free field off the first arc, and the outgoing word in the slit. -/
theorem fibers (hK : 8 ≤ K) (hz : z ∈ H) (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) (hM : First K w z M) :
    ∀ᵐ h₀ ∂(w.unsigned K).law, GaussOn (fib (w.unsigned K).law (cod K w z) h₀) (BS z (cod K w z h₀)) id ∧ (cod K w z h₀ ∈ ES w z →
      (fib (w.unsigned K).law (cod K w z) h₀).map (fun h => pullAdd hWin (US z (cod K w z h₀)) (mS K z (cod K w z h₀)) h) =
        (vS K w z (cod K w z h₀)).field (dual K) ∧
      ∀ᵐ h ∂fib (w.unsigned K).law (cod K w z) h₀, N42_1Fin.Reg (vS K w z (cod K w z h₀)) (stg (dual K) (vS K w z (cod K w z h₀)) (US z (cod K w z h₀)) (mS K z (cod K w z h₀)) h) ∧
        0 < (stg (dual K) (vS K w z (cod K w z h₀)) (US z (cod K w z h₀)) (mS K z (cod K w z h₀)) h).life) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  have hd := mea_cod (w := w) hK hz
  have hchar : ∀ φ : HTest, (w.unsigned K).law[fun h : HField => cis (h φ) | observed (cod K w z)] =ᵐ[(w.unsigned K).law]
      fun h => charGaussian (M h φ) (greenCov (off (inp K w z h).first) φ φ) := fun φ =>
    (N42_1Fin.condExp_readSigma hd (N42_1Fin.integrable_cis (P := (w.unsigned K).law)
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans (hM.green.2.2 φ)
  have hA : ∀ᵐ h ∂(w.unsigned K).law, IsOpen (off (inp K w z h).first) ∧ off (inp K w z h).first ⊆ H :=
    ae_of_all _ fun h => ⟨Rst.isOpen_off _, sdiff_subset⟩
  filter_upwards [Rst.all_tests hd hA hchar, all_means hd hA hchar, hF, hM.harm, hM.slit] with h₀ a1 a2 f a3 a4
  have hκ : IsProbabilityMeasure (fib (w.unsigned K).law (cod K w z) h₀) := inferInstance
  refine ⟨fun φ => ?_, fun hE => ?_⟩
  · rw [f.dom]
    refine (a1 φ).trans ?_
    rw [← a2 φ]; rfl
  · have h1 := Rst.fiber_law (κ := fib (w.unsigned K).law (cod K w z) h₀) (a := inp K w z h₀) hk.1.1 (f.arc hE) (f.sec hE).valid
      (f.sec hE).steps a1 a3 (a4 hE)
    have h2 : (fib (w.unsigned K).law (cod K w z) h₀).map (fun h => pullAdd hWin (US z (cod K w z h₀)) (mS K z (cod K w z h₀)) h) =
        (vS K w z (cod K w z h₀)).field (dual K) := by
      unfold US mS; rw [f.slit, f.word]; exact h1
    refine ⟨h2, ?_⟩
    have h3 := N40_1Fin.ae_sample hk.1 (f.ready hE) (N40_1Fin.ae_reg hk.1 (f.ready hE))
    rw [← h2] at h3
    exact ae_of_ae_map ((f.conf hE).1.meas_pull (f.cont hE)).aemeasurable h3

/-- **The stage in the slit is regular.** -/
theorem ae_regS (hK : 8 ≤ K) (hz : z ∈ H) (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) (hM : First K w z M) (R : Rep K w z Y V τ G) :
    ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → N42_1Fin.Reg (vS K w z (cod K w z h)) (stS K w z h) ∧ 0 < (stS K w z h).life := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := N7_4FinMK.nullMeas_reg (w.unsigned K).law R.mV R.mY
  have h2 : NullMeasurableSet {h | cod K w z h ∈ ES w z → (V h).ordered ∧ N42_1Fin.Reg (V h) (Y h) ∧ 0 < (Y h).life} (w.unsigned K).law := by
    refine ((null_ES hK hz hF).compl.union h1).congr (ae_of_all _ fun h => propext ?_)
    show (¬ _ ∨ _) ↔ (_ → _)
    exact imp_iff_not_or.symm
  have h3 : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → (V h).ordered ∧ N42_1Fin.Reg (V h) (Y h) ∧ 0 < (Y h).life := by
    refine ae_of_fib (d := cod K w z) h2 ?_
    filter_upwards [fibers hK hz hF hM, ae_const hK hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod K w z)) R.eq,
      CondKernelAe.ae_ae_condExpKernel (m := observed (cod K w z)) hF] with h₀ a1 a2 a3 a4
    by_cases hE : cod K w z h₀ ∈ ES w z
    · filter_upwards [(a1.2 hE).2, a2, a3, a4] with h b1 b2 b3 b4 hE'
      obtain ⟨c1, c2, -⟩ := b3 hE'
      rw [c1, c2]
      refine ⟨(b4.ready hE').1, ?_⟩
      show N42_1Fin.Reg _ (stg _ (vS K w z (cod K w z h)) (US z (cod K w z h)) (mS K z (cod K w z h)) h) ∧ 0 < (stg _ (vS K w z (cod K w z h)) (US z (cod K w z h)) (mS K z (cod K w z h)) h).life
      rw [b2]; exact b1
    · filter_upwards [a2] with h b2 hE'
      exact absurd (b2 ▸ hE') hE
  filter_upwards [h3, R.eq] with h a1 a2 hE
  obtain ⟨c1, c2, -⟩ := a2 hE
  have := (a1 hE).2
  rwa [c1, c2] at this

/-- **The family** of the records at the time `t`. -/
theorem exists_fam (hK : 8 ≤ K) (hz : z ∈ H) (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) (hM : First K w z M) (R : Rep K w z Y V τ G) (t : ℝ≥0∞) :
    ∃ r : HField → N42_1Fin.RC, Fam (w.unsigned K).law (dual K) (cod K w z) (ES w z) (US z) (mS K z) (vS K w z) (TS z t) r (BS z) ∧
      (∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → r h = N42_1Fin.encR (recT (TS z t (cod K w z h)) (stS K w z h))) ∧
      ∃ ρ₀, ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∉ ES w z → r h = ρ₀ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  obtain ⟨E', -, hE', hee⟩ := (null_ES hK hz hF).exists_measurable_superset_ae_eq
  classical
  let r₀ : N42_1Fin.RC := N42_1Fin.encR (normS default, false)
  let r : HField → N42_1Fin.RC := fun h => if h ∈ E' then N42_1Fin.encR (core (normS (Y h)) (min (min t (τ h)) (Y h).life)) else r₀
  have hr : Measurable r := Measurable.ite hE' (N42_1Fin.measurable_encR.comp
    (N42_1Fin.measurable_core_norm R.mY (measurable_const.min R.mτ))) measurable_const
  have hread : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → r h = N42_1Fin.encR (recT (TS z t (cod K w z h)) (stS K w z h)) := by
    filter_upwards [R.eq, hee.mem_iff] with h a1 a2 hE
    obtain ⟨c1, -, c3, -⟩ := a1 hE
    show ite _ _ _ = _
    rw [ite_eq_left (a2.2 hE), c1, c3]
    rfl
  have hdead : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∉ ES w z → r h = r₀ := by
    filter_upwards [hee.mem_iff] with h a2 hE
    exact ite_eq_right fun h' => hE (a2.1 h')
  refine ⟨r, ⟨mea_cod hK hz, hr, null_ES hK hz hF, int_unsigned, ?_, ?_⟩, hread, r₀, hdead⟩
  · filter_upwards [fibers hK hz hF hM, ae_const hK hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod K w z)) hread, hF] with h₀ a1 a2 a3 f hE
    obtain ⟨b1, b2, b3⟩ := And.intro a1.1 (a1.2 hE)
    refine ⟨(f.conf hE).1, f.cont hE, f.ready hE, b2, ?_, ownT_TS z t _, b3, ?_⟩
    · rw [(f.conf hE).2, ← f.dom]; exact b1
    · filter_upwards [a2, a3] with h c1 c2
      rw [c2 (by rw [c1]; exact hE)]
      unfold stS stgF
      rw [c1]
  · filter_upwards [fibers hK hz hF hM, ae_const hK hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod K w z)) hdead] with h₀ a1 a2 a3 hE
    refine ⟨a1.1, r₀, ?_⟩
    filter_upwards [a2, a3] with h c1 c2
    exact c2 (by rw [c1]; exact hE)

end Family

end IGBlueprint.Lib.N43_5Fin
