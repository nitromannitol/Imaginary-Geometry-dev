import IGBlueprint.Lib.N43_5FinArP

/-!
# Node 43.5: the mean of the field in the chart of the record

`Fam.word_id`: the mean `M` of the field given `(c, r)`, read in the chart of the live domain, is the mean of the carried word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

/-- **All tests at once**, for the mean. -/
theorem all_means {P : Measure HField} [IsProbabilityMeasure P] {D : Type} [MeasurableSpace D] {d : HField → D} (hd : Measurable d)
    {M : HField → HField} {A : HField → Set ℂ} (hA : ∀ᵐ h ∂P, IsOpen (A h) ∧ A h ⊆ H)
    (hG : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed d] =ᵐ[P] fun h => charGaussian (M h φ) (greenCov (A h) φ φ)) :
    ∀ᵐ h₀ ∂P, ∀ φ : HTest, ∫ h : HField, h φ ∂fib P d h₀ = M h₀ φ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  filter_upwards [N43_3Fin.Rst.all_tests hd hA hG, hA] with h₀ a1 a2 φ
  have : IsProbabilityMeasure (fib P d h₀) := inferInstance
  refine mean_of_char' (LQGMetric.measurable_distOn_apply φ).aemeasurable (cov_nonneg a2.1 a2.2 φ) fun t => ?_
  have h1 := a1 (t • φ)
  rw [map_smul, smul_eq_mul, show greenCov (A h₀) (⇑(t • φ)) (⇑(t • φ)) = t ^ 2 * gc (A h₀) φ φ from GaussOn.gc_smul a2.1 a2.2 t φ] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun h => ?_)) h1
  show cis (t * h φ) = cis (h (t • φ))
  rw [map_smul, smul_eq_mul]

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
  {c : HField → C} {E : Set C} {U : C → ℂ → ℂ} {m : C → ℂ → ℝ} {v : C → Word}
  {T : C → Stage → ℝ≥0∞} {r : HField → RC} {B : C → Set ℂ}

theorem mean_of_map {κ : Measure HField} [IsProbabilityMeasure κ] {Y : HField → HField} {w : Word} (hY : Measurable Y)
    (h4 : κ.map Y = w.field k) (ρ : HTest) : ∫ ω, Y ω ρ ∂κ = ∫ z, w.mean k z * ρ z := by
  have h6 : ∀ t : ℝ, ∫ ω, cis (t * Y ω ρ) ∂κ =
      charGaussian (t * ∫ z, w.mean k z * ρ z) (t ^ 2 * gc IGBlueprint.H ρ ρ) := fun t => by
    have h7 := char_of_map hY h4 (t • ρ)
    simp only [map_smul, smul_eq_mul] at h7
    rw [h7, GaussOn.gc_smul (V := IGBlueprint.H) QuantumZipper.isOpen_H subset_rfl]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (t * ρ z) = _
    ring
  exact mean_of_char' ((LQGMetric.measurable_distOn_apply ρ).comp hY).aemeasurable
    (cov_nonneg QuantumZipper.isOpen_H subset_rfl ρ) h6

/-- The chart of the live domain, from the record. -/
def chR (U : C → ℂ → ℂ) (p : C × RC) : ℂ → ℂ := fun z => U p.1 ((decR p.2).1.unzip (decR p.2).1.life.toNNReal z)

/-- The summand, from the record. -/
def suR (k : ℝ) (m : C → ℂ → ℝ) (p : C × RC) : ℂ → ℝ := fun z => m p.1 ((decR p.2).1.unzip (decR p.2).1.life.toNNReal z) +
  chi k * N37_3.logTerm (decR p.2).1.toDrive.realDriver (decR p.2).1.life.toNNReal z

/-- **The active field is one pull-back**, read from the record. -/
theorem act_eq {U : ℂ → ℂ} {m : ℂ → ℝ} {v : Word} {T : Stage → ℝ≥0∞} {r : HField → RC}
    (hU : Conf U) (hm : ContinuousOn m H) {h : HField} (hg : Reg v (stg k v U m h) ∧ 0 < (stg k v U m h).life)
    (hr : r h = encR (recT T (stg k v U m h))) (hl : (decR (r h)).1.life < ⊤) :
    let b := (decR (r h)).1
    let t := b.life.toNNReal
    Live.act k v U m T h = pullAdd hWin (fun z => U (b.unzip t z)) (fun z => m (b.unzip t z) + chi k * N37_3.logTerm b.toDrive.realDriver t z) h ∧
      Conf (fun z => U (b.unzip t z)) ∧ ContinuousOn (fun z => m (b.unzip t z) + chi k * N37_3.logTerm b.toDrive.realDriver t z) H ∧
      t = (min (T (stg k v U m h)) (stg k v U m h).life).toNNReal ∧ EqOn (b.unzip t) ((stg k v U m h).unzip t) H := by
  intro b t
  set a := stg k v U m h with ha
  have hreg := N42_1Fin.regular_of hg.1 hg.2
  have hb : b = cutStage a (min (T a) a.life) := by
    show (decR (r h)).1 = _
    rw [hr, Live.dec hg, recT_eq T hreg]
    rfl
  have hlife : b.life = min (T a) a.life := by rw [hb]; exact cutStage_life (min_le_right _ _)
  have hfin : min (T a) a.life ≠ ⊤ := by rw [← hlife]; exact hl.ne
  have ht : t = (min (T a) a.life).toNNReal := by show b.life.toNNReal = _; rw [hlife]
  have htl : (t : ℝ≥0∞) ≤ a.life := by rw [ht, ENNReal.coe_toNNReal hfin]; exact min_le_right _ _
  have hb' : b = RootData.stopped a t := by rw [hb, ht]; unfold cutStage; rw [ite_eq_right hfin]
  have hW : Continuous a.toDrive.realDriver := hg.1.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hg.1.zero
  have e1 : EqOn (b.unzip t) (a.unzip t) H := by rw [hb']; exact unzip_stopped hg.1 t
  have e2 : EqOn (N37_3.logTerm b.toDrive.realDriver t) (N37_3.logTerm a.toDrive.realDriver t) H := by
    intro z hz
    unfold N37_3.logTerm
    have e3 : QuantumZipper.fwdMapInv b.toDrive.realDriver t z = a.unzip t z := e1 hz
    rw [e3]
    refine congrArg Complex.im ?_
    refine congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn t.coe_nonneg fun s hs => ?_) _
    rw [hb']
    show a.W (min t s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  obtain ⟨-, h2, h3, h4⟩ := hg.1.unzip htl
  have hu : Conf (a.unzip t) := ⟨h2, h4, h3⟩
  have hc : ContinuousOn (fun z => chi k * N37_3.logTerm a.toDrive.realDriver t z) H :=
    continuousOn_const.mul (N37_3.continuousOn_logTerm hW hW0 t.coe_nonneg)
  have e5 : EqOn (fun z => U (b.unzip t z)) (U ∘ a.unzip t) H := fun z hz => congrArg U (e1 hz)
  have e6 : EqOn (fun z => m (b.unzip t z) + chi k * N37_3.logTerm b.toDrive.realDriver t z)
      (fun z => m (a.unzip t z) + chi k * N37_3.logTerm a.toDrive.realDriver t z) H := fun z hz => by
    show m (b.unzip t z) + _ = _
    rw [e1 hz, e2 hz]
  have hfix : fixS a = a := by
    have h1 : normS a = a := normS_eq (N2_3.good_of_regular hreg)
    unfold fixS
    rw [h1]
    exact ite_eq_left hg.1.zero
  refine ⟨?_, ⟨(hU.hol.comp h2 h3).congr e5, (hU.inj.comp h4 h3).congr e5.symm, fun z hz => ?_⟩,
    ((hm.comp h2.continuousOn h3).add hc).congr e6, ht, e1⟩
  · have h5 := hU.pullAdd_comp hu hm hc h
    refine Eq.trans ?_ (h5.trans (pullAdd_congr e5.symm e6.symm h))
    show (fixS a).active k (pullAdd hWin U m h) (min (T a) a.life).toNNReal = _
    rw [hfix, ← ht]
    rfl
  · show U (b.unzip t z) ∈ H
    rw [e1 hz]
    exact hU.maps (h3 hz)

/-- **The mean in the chart of the live domain** is the mean of the carried word. -/
theorem Fam.word_id (f : Fam P k c E U m v T r B) (hk : flowing k) {G : HField → HField} (hG : Measurable G)
    (hGe : ∀ᵐ h ∂P, c h ∈ E → actF k c U m v T h = G h) {V : HField → Word} (hV : Measurable V)
    (hVe : ∀ᵐ h ∂P, c h ∈ E → wordF k c U m v T h = V h) {M : HField → HField} {A : HField → Set ℂ}
    (hA : ∀ᵐ h ∂P, IsOpen (A h) ∧ A h ⊆ H)
    (hM : ∀ φ : HTest, P[fun h : HField => cis (h φ) | observed fun h => (c h, r h)] =ᵐ[P]
      fun h => charGaussian (M h φ) (greenCov (A h) φ φ))
    (hread : ∀ᵐ h ∂P, c h ∈ E → (Reg (v (c h)) (stgF k c U m v h) ∧ 0 < (stgF k c U m v h).life) ∧
      r h = encR (recT (T (c h)) (stgF k c U m v h))) :
    ∀ᵐ h ∂P, c h ∈ E → (decR (r h)).1.life < ⊤ →
      pullAdd hWin (chR U (c h, r h)) (suR k m (c h, r h)) (M h) = regular hWin ((wordF k c U m v T h).mean k) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace RC := borel_RC
  have : StandardBorelSpace (C × RC) := StandardBorelSpace.prod
  have : MeasurableSpace.CountablySeparated (C × RC) := inferInstance
  have hp : Measurable fun h => (c h, r h) := f.mc.prodMk f.mr
  have hL : ∀ᵐ h₀ ∂P, c h₀ ∈ E → Conf (U (c h₀)) ∧ ContinuousOn (m (c h₀)) H := f.live.mono fun h₀ a h0 => ⟨(a h0).conf, (a h0).cont⟩
  filter_upwards [all_means hp hA hM, f.field hk hG hGe hV hVe, InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) hp,
    CondKernelAe.ae_ae_condExpKernel (m := observed fun h => (c h, r h)) hGe,
    CondKernelAe.ae_ae_condExpKernel (m := observed fun h => (c h, r h)) hread, hL, hVe, hread] with h₀ a1 a2 a3 a4 a5 a6 a7 a8 hE hl
  obtain ⟨hU, hm⟩ := a6 hE
  have hκ : IsProbabilityMeasure (fib P (fun h => (c h, r h)) h₀) := inferInstance
  obtain ⟨-, hconf, hcont, -⟩ := act_eq (k := k) hU hm (a8 hE).1 (a8 hE).2 hl
  have hconf' : Conf (chR U (c h₀, r h₀)) := hconf
  have hcont' : ContinuousOn (suR k m (c h₀, r h₀)) H := hcont
  -- the active field in the fiber
  have hact : ∀ᵐ h ∂fib P (fun h => (c h, r h)) h₀, G h = pullAdd hWin (chR U (c h₀, r h₀)) (suR k m (c h₀, r h₀)) h := by
    filter_upwards [a3, a4, a5] with h b1 b2 b3
    obtain ⟨e1, e2⟩ := Prod.mk.inj b1
    have hE' : c h ∈ E := by rw [e1]; exact hE
    have hl' : (decR (r h)).1.life < ⊤ := by rw [e2]; exact hl
    obtain ⟨b4, -⟩ := act_eq (k := k) (U := U (c h)) (m := m (c h)) (by rw [e1]; exact hU) (by rw [e1]; exact hm) (b3 hE').1 (b3 hE').2 hl'
    rw [← b2 hE']
    refine Eq.trans b4 ?_
    rw [← b1]
    rfl
  have hfld := a2 hE hl
  refine N25_2Pin.fld_ext fun χ => ?_
  rw [hconf'.pull hcont', N25_2.regular_apply (N37_3.locInt_mean k _), a7 hE, ← mean_of_map hG hfld χ, ← a1 (hconf'.push χ)]
  have hi : Integrable (fun h => G h χ) (fib P (fun h => (c h, r h)) h₀) :=
    ((gaussOn_of_map hG hfld).memLp hG QuantumZipper.isOpen_H subset_rfl χ).integrable one_le_two
  have h1 : ∀ᵐ h ∂fib P (fun h => (c h, r h)) h₀, h (hconf'.push χ) = G h χ - ∫ z, suR k m (c h₀, r h₀) z * χ z := by
    filter_upwards [hact] with h b1
    rw [b1, hconf'.pull hcont']
    ring
  rw [integral_congr_ae h1, integral_sub hi (integrable_const _), integral_const]
  simp

end IGBlueprint.Lib.N43_5Fin

