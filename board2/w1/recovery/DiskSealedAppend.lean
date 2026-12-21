
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)
open LQGMetric

/-- Weakly continuous distribution versions agreeing with the stopped
stochastic limits do not change on an already sealed component. -/
theorem ae_diskMean_sealed (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {M : Radial × ℝ≥0 → DiskField} {J : DiskTest → Radial × ℝ≥0 → ℝ}
    (hWeak : ∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life})
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω))) :
    ∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
      ∀ φ : DiskTest,tsupport φ⊆(X ω).residual s\(X ω).dom s → M (X ω,s) φ=M (X ω,t) φ := by
  have hvalid := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ (ae_radial_valid_all hq ha))
  have hLocal (i : DiskBasisIndex) (j : ℕ × ℕ) : ∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
      tsupport (diskLocalTest i j)⊆(X ω).residual s\(X ω).dom s → M (X ω,s) (diskLocalTest i j)=M (X ω,t) (diskLocalTest i j) := by
    let φ := diskLocalTest i j
    obtain ⟨L,hLm,hLc,hFlat,_,hLim⟩ := exists_diskUniformRead_flat hq ha hs hLaw hc hBc φ
    have hEq (t : ℝ≥0) : ∀ᵐ ω ∂P,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) φ=-L (X ω,t) := by
      let T : Ω → ℝ≥0 := fun _ => t
      have hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) := isStoppingTime_const _ t
      have hE := tendstoInMeasure_ae_unique (hStop T hT φ).1 (hLim T hT)
      let S : Set Ω := {ω | (t:ℝ≥0∞)<(X ω).life}
      have hS : MeasurableSet S := measurableSet_lt measurable_const (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
      apply (ae_restrict_iff' hS).1
      filter_upwards [(hStop T hT φ).2,ae_restrict_of_ae (s := S) hE] with ω hm he
      rw [hm]
      exact congrArg Neg.neg he
    have hDy := ae_all_iff.2 fun m => ae_all_iff.2 fun k => hEq (dyad m k)
    filter_upwards [hDy,hWeak,hLc,hFlat] with ω hd hW hC hF s t hst ht hφ
    have hM (u : ℝ≥0) (hu : (u:ℝ≥0∞)<(X ω).life) : M (X ω,u) φ=-L (X ω,u) := by
      have hlim : Tendsto (fun m => dyad m (flr m u)) atTop (𝓝[{w : ℝ≥0 | (w:ℝ≥0∞)<(X ω).life}] u) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr u,Eventually.of_forall fun m => (ENNReal.coe_le_coe.2 (dyad_flr_le m u)).trans_lt hu⟩
      have hh0 : Tendsto (fun t => M (X ω,t) φ) (𝓝[{w : ℝ≥0 | (w:ℝ≥0∞)<(X ω).life}] u) (𝓝 (M (X ω,u) φ)) := hW φ u hu
      have hh := hh0.comp hlim
      have hL := ((hC.neg.tendsto u).comp (tendsto_dyad_flr u))
      exact tendsto_nhds_unique hh (hL.congr fun m => (hd m (flr m u) ((ENNReal.coe_le_coe.2 (dyad_flr_le m u)).trans_lt hu)).symm)
    rw [hM s ((ENNReal.coe_le_coe.2 hst.le).trans_lt ht),hM t ht,hF s t hst ht hφ]
  have hAll := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hLocal i j
  filter_upwards [hvalid,hAll] with ω hv hall s t hst ht φ hφ
  have hs' : (s:ℝ≥0∞)<(X ω).life := (ENNReal.coe_le_coe.2 hst.le).trans_lt ht
  let O := (X ω).residual s\(X ω).dom s
  have hO : IsOpen O := (radial_residual_open hv.1 hs').2.1
  have hOD : O⊆D := fun _ h => h.1.1
  obtain ⟨i,hi,hio⟩ := exists_diskLocalWindow φ.hasCompactSupport.isCompact hO hφ hOD
  let U := diskLocalWindow i
  let inc : Test U →L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have he (ψ : Test U) : (inc ψ : ℂ → ℝ)=ψ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  have hdist : (M (X ω,s)).comp inc=(M (X ω,t)).comp inc := by
    apply injective_distOn_pairings U
    funext j
    change M (X ω,s) (diskLocalTest i j)=M (X ω,t) (diskLocalTest i j)
    exact hall i j s t hst ht ((diskLocalTest_support i j).trans hio)
  let ψ : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hi⟩
  have hψ : inc ψ=φ := TestFunction.ext fun z => congrFun (he ψ) z
  have hh := congrArg (fun T : Fld U => T ψ) hdist
  change M (X ω,s) (inc ψ)=M (X ω,t) (inc ψ) at hh
  rwa [hψ] at hh
