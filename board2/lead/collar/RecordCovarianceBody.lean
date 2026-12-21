
/-- The Borel covariance read for any two original half-plane tests,
obtained by polarization of the countable self-variance reads. -/
def recordCov (φ ψ : HTest) (d : Curve) : ℝ :=
  (recordSelfCov (φ+ψ) d-recordSelfCov φ d-recordSelfCov ψ d)/2

theorem measurable_recordCov (φ ψ : HTest) : Measurable (recordCov φ ψ) := by
  exact (((measurable_recordSelfCov (φ+ψ)).sub (measurable_recordSelfCov φ)).sub
    (measurable_recordSelfCov ψ)).div_const 2

theorem recordCov_read (φ ψ : HTest) {d : Curve} {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (he : d.trace=pt '' Γ) :
    recordCov φ ψ d=greenCov (H\Γ) φ ψ := by
  let D := H\Γ
  have hDo : IsOpen D := QuantumZipper.isOpen_H.sdiff hΓ.isClosed
  have hDH : D⊆H := inter_subset_left
  unfold recordCov
  rw [recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he]
  change (greenCov D (φ+ψ) (φ+ψ)-greenCov D φ φ-greenCov D ψ ψ)/2=greenCov D φ ψ
  rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left hDo hDH (φ+ψ) φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH φ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH ψ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_comm hDo hDH ψ φ]
  ring

theorem record_stage_cov_read {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T)
    (φ ψ : HTest) :
    recordCov φ ψ a.path=greenCov (H\(a.η '' Icc 0 T)) φ ψ := by
  have hc : IsCompact (a.η '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono (fun _ ht => hl.symm ▸ ENNReal.coe_le_coe.2 ht.2))
  exact recordCov_read φ ψ hc (finite_stage_trace hg hT hl)

/-- Transfer the actual conditional covariance identity to a Borel
physical-record equality, without any assumption on the underlying
sample space beyond measurability of the record. -/
theorem launch_record_covariance_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {X : Ω → Stage} {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hZ : Measurable Z)
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ Continuous (X ω).W ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal,pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (φ ψ : HTest) {C : Curve → ℝ} (hC : Measurable C)
    (hcov : ∀ᵐ ω ∂P, C (Z ω)=greenCov (H\(H∩(X ω).track (σ ω).toNNReal)) φ ψ) :
    ∀ᵐ d ∂P.map Z, C d=recordCov φ ψ (launchRecordMap N A d) := by
  apply (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hC
    ((measurable_recordCov φ ψ).comp (measurable_launchRecordMap hA)))).2
  filter_upwards [hgeom,hcov] with ω h hcov
  obtain ⟨hg,hW,hpos,hfin,hle,hZ',hbefore,hterm⟩ := h
  let T := (σ ω).toNNReal
  have ht : 0<T := ENNReal.toNNReal_pos hpos.ne' hfin
  have he : (T:ℝ≥0∞)=σ ω := ENNReal.coe_toNNReal hfin
  have hTl : (T:ℝ≥0∞)≤(X ω).life := he.symm ▸ hle
  have hterminal : (T:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η T)∈A.embed '' N.inner.edge.trace := he.symm ▸ hterm
  let a := actualStoppedStage (X ω) T
  obtain ⟨ha,hap,_,_⟩ := actual_launch_record_stage hN hA hg hW ht hTl hbefore hterminal
  have hCov := record_stage_cov_read ha ht (show a.life=T from rfl) φ ψ
  rw [hap,←hZ'] at hCov
  have htrack : a.η '' Icc 0 T=(X ω).track T := by
    unfold Stage.track
    refine image_congr ?_
    intro t ht
    change (X ω).η (min T t)=(X ω).η t
    rw [min_eq_right ht.2]
  rw [htrack] at hCov
  rw [hcov, hCov,show H\(H∩(X ω).track T)=H\(X ω).track T by ext z; simp; tauto]
