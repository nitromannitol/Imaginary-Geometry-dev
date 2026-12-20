import IGBlueprint.Lib.N21_1DiskWindowFull
import IGBlueprint.Lib.N21_1DiskCertificate
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew IGBlueprint.Lib.SW

/-- The initial residual of a generated radial chain is the whole disk. -/
theorem radial_residual_zero {r : Radial} (h : diskGenerated r.W 0) : r.residual 0=D := by
  unfold Radial.residual Radial.trace Radial.tip
  rw [Icc_self,image_singleton,IGBlueprint.Lib.N20_2.radialTip_time_zero h]
  refine sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz hz' => ?_)
  rw [mem_singleton_iff] at hz'
  subst z
  have hn : ‖cis (r.W 0)‖<1 := by simpa [D,Metric.mem_ball,dist_zero_right] using hz
  rw [norm_cis] at hn
  exact (lt_irrefl _ hn)

/-- Write the restarted-window bracket in absolute radial time. -/
theorem window_sewn_green_absolute {r : Radial} (hc : Continuous r.W) (hv : r.valid) {s t : ℝ≥0}
    (hs : (s:ℝ≥0∞)<r.life) (hst : ((s+t:ℝ≥0):ℝ≥0∞)<r.life) (hvr : (r.rest s).valid)
    {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow (r.rest s).W T θ A C u)
    (hc0 : chordDriver A C θ (r.rest s).W u T 0=0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (r.rest s).W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) (ht : (t:ℝ)<T) (φ ψ : DiskTest) :
    IntervalIntegrable (fun v : ℝ => against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ) volume s (s+t:ℝ≥0) ∧
      ∫ v in (s:ℝ)..((s+t:ℝ≥0):ℝ),against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ =
        greenCov (r.residual s) φ ψ-greenCov (r.residual (s+t)) φ ψ := by
  let F (v : ℝ) := against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ
  have ht0 : (0:ℝ)≤(t:ℝ) := t.2
  have hG := window_sewn_green hc hv hs hst hvr hw hc0 hη hηc ht φ ψ
  have hEq (v : ℝ) (hv : v∈Icc 0 (t:ℝ)) :
      against (r.poisson (s+v.toNNReal)) φ*against (r.poisson (s+v.toNNReal)) ψ=F (v+s) := by
    unfold F
    rw [Real.toNNReal_add hv.1 (NNReal.coe_nonneg s),Real.toNNReal_coe,add_comm v.toNNReal s]
  have hi : IntervalIntegrable (fun v => F (v+s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).1 hG.1).congr_fun hEq measurableSet_Icc)
  have hi' := (IntervalIntegrable.comp_add_right_iff (f := F) (c := (s:ℝ)) (a := 0) (b := (t:ℝ))).1 hi
  have hJ : (∫ v in (0:ℝ)..t,F (v+s))=greenCov (r.residual s) φ ψ-greenCov (r.residual (s+t)) φ ψ := by
    refine (intervalIntegral.integral_congr (fun v hv => (hEq v (by rwa [uIcc_of_le ht0] at hv)).symm)).trans hG.2
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (t:ℝ) (s:ℝ)] at hJ
  exact ⟨by simpa only [NNReal.coe_add,zero_add,add_comm (t:ℝ) (s:ℝ)] using hi',by simpa only [NNReal.coe_add] using hJ⟩

set_option maxHeartbeats 1200000 in
/-- The exact global original-time Green bracket holds on the entire
open lifetime, for all tests and all paths carrying the finite-label
rational-window certificate. -/
theorem radial_tested_green_of_certificate {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (hcert : radialValidityEvent N r)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞)<r.life) (φ ψ : DiskTest) :
    IntervalIntegrable (fun v : ℝ => against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ) volume 0 t ∧
      ∫ v in (0:ℝ)..t,against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ =
        greenCov D φ ψ-greenCov (r.residual t) φ ψ := by
  let F (v : ℝ) := against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ
  have hv := radialValidityEvent_valid hc hcert
  obtain ⟨L,htL,hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htL' : (t:ℝ)<(L:ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 htL)
  let g (v : ℝ) := r.W v.toNNReal
  have hg : Continuous g := continuous_toNNReal_comp hc.1
  have huc := (isCompact_Icc (a := (0:ℝ)) (b := t+2)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (π/8) (by positivity)
  have hdL : 0<(L:ℝ)-t := sub_pos.2 htL'
  obtain ⟨τ,hτ1,hτ2⟩ := exists_rat_btwn (show (0:ℝ)< min (δ/2) (min (1/2) (min (((L:ℝ)-t)/2) (π/32))) by positivity)
  have hτ0 : (0:ℚ)<τ := by exact_mod_cast hτ1
  have hτδ : 2*(τ:ℝ)<δ := by linarith [hτ2.trans_le (min_le_left _ _)]
  have hτb : 2*(τ:ℝ)≤1 := by linarith [hτ2.le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hτL : 2*(τ:ℝ)<(L:ℝ)-t := by linarith [hτ2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have hτπ : 2*(τ:ℝ)≤π/16 := by linarith [hτ2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
  let τ' : ℝ≥0 := (τ:ℝ).toNNReal
  have hτc : (τ':ℝ)=τ := Real.coe_toNNReal _ hτ1.le
  have hsc (n : ℕ) : (((n:ℝ≥0)*τ':ℝ≥0):ℝ)=((n*τ:ℚ):ℝ) := by
    push_cast
    rw [hτc]
  have hsq (n : ℕ) : ((n:ℝ≥0)*τ':ℝ≥0)=((n*τ:ℚ):ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [hsc,Real.coe_toNNReal _ (by positivity)]
  have hstep (n : ℕ) (hn : (n:ℝ≥0)*τ'≤ t) :
      ∃ θ A C u : ℝ → ℝ, IsWindow (r.rest ((n:ℝ≥0)*τ')).W (2*(τ:ℝ)) θ A C u ∧
        chordDriver A C θ (r.rest ((n:ℝ≥0)*τ')).W u (2*(τ:ℝ)) 0=0 ∧
        ∃ η : ℝ → ℂ,InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (r.rest ((n:ℝ≥0)*τ')).W u (2*(τ:ℝ))) (u (2*(τ:ℝ))) η ∧
          ContinuousOn η (Icc 0 (u (2*(τ:ℝ)))) := by
    have hs0 : (0:ℚ)≤ n*τ := by positivity
    have hT0 : (0:ℚ)<2*τ := by positivity
    have hn' : ((n*τ:ℚ):ℝ)≤ t := by rw [← hsc n];exact NNReal.coe_le_coe.2 hn
    have hnL : (((n*τ+2*τ:ℚ):ℝ).toNNReal:ℝ≥0∞)<r.life := by
      refine lt_trans ?_ hL
      apply ENNReal.coe_lt_coe.2
      apply NNReal.coe_lt_coe.1
      rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      push_cast at hn'
      linarith
    have htr (x : ℚ) (hx : ∀ i : Fin N,AvoidsMod x (r.V i.val ((n*τ:ℚ):ℝ).toNNReal)) :=
      radialValidityEvent_traced hc hcert hs0 hT0 hnL hx
    have hcl (v : ℝ) (hv : v∈Icc 0 ((2*τ:ℚ):ℝ)) :
        |r.W (((n*τ:ℚ):ℝ).toNNReal+v.toNNReal)-r.W ((n*τ:ℚ):ℝ).toNNReal|<π/8 := by
      have h1 : ((n*τ:ℚ):ℝ)∈Icc (0:ℝ) (t+2) := ⟨by positivity,by linarith⟩
      have hv' : v≤1 := hv.2.trans (by exact_mod_cast hτb)
      have h2 : ((n*τ:ℚ):ℝ)+v∈Icc (0:ℝ) (t+2) := ⟨by linarith [h1.1,hv.1],by linarith⟩
      have hh := hδc _ h2 _ h1 (by
        rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hv.1]
        have hv'' := hv.2
        push_cast at hv''
        linarith)
      rw [Real.dist_eq] at hh
      simpa only [g,Real.toNNReal_add h1.1 hv.1] using hh
    obtain ⟨θ,A,C,u,hw,hc0,η,hη,hηc⟩ := window_step_word_chart hc.1 (fun i : Fin N => r.V i.val) htr hs0 hT0 (by exact_mod_cast hτπ) hcl
    have he : ((2*τ:ℚ):ℝ)=2*(τ:ℝ) := by push_cast;rfl
    rw [he] at hw hc0 hη hηc
    rw [← hsq n] at hw hc0 hη
    exact ⟨θ,A,C,u,hw,hc0,η,hη,hηc⟩
  have hkey : ∀ n : ℕ,∀ v : ℝ≥0,v≤ t → v≤ (n:ℝ≥0)*τ' →
      IntervalIntegrable F volume 0 v ∧ ∫ x in (0:ℝ)..v,F x=greenCov D φ ψ-greenCov (r.residual v) φ ψ := by
    intro n
    induction n with
    | zero =>
      intro v _ hv0
      have he : v=0 := le_antisymm (by simpa using hv0) bot_le
      subst v
      have hzero : r.residual 0=D := radial_residual_zero (hv.2 0 (lt_of_le_of_lt bot_le ht))
      simp [hzero]
    | succ n ih =>
      intro v hvt hvn
      let s : ℝ≥0 := (n:ℝ≥0)*τ'
      by_cases hvs : v≤ s
      · exact ih v hvt hvs
      have hsv : s≤ v := (not_le.1 hvs).le
      have hst : s≤ t := hsv.trans hvt
      let ρ := v-s
      have he : s+ρ=v := add_tsub_cancel_of_le hsv
      have hρ : ρ≤ τ' := by
        rw [tsub_le_iff_left]
        simpa [s,Nat.cast_succ,add_mul,one_mul] using hvn
      have hρT : (ρ:ℝ)<2*(τ:ℝ) := by
        have hh := NNReal.coe_le_coe.2 hρ
        rw [hτc] at hh
        linarith
      have hsl : (s:ℝ≥0∞)<r.life := (ENNReal.coe_le_coe.2 hst).trans_lt ht
      have hvL : (v:ℝ≥0∞)<r.life := (ENNReal.coe_le_coe.2 hvt).trans_lt ht
      have hsr : ((s+ρ:ℝ≥0):ℝ≥0∞)<r.life := by rwa [he]
      have hrc : Continuous (r.rest s).W ∧ ∀ i,Continuous ((r.rest s).V i) :=
        ⟨hc.1.comp (continuous_const.add continuous_id),fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
      have hcert' : radialValidityEvent N (r.rest s) := by
        rw [show s=((n*τ:ℚ):ℝ).toNNReal from hsq n]
        exact radialValidityEvent_rest hc hcert (by positivity)
      have hvr := radialValidityEvent_valid hrc hcert'
      obtain ⟨θ,A,C,u,hw,hc0,η,hη,hηc⟩ := hstep n hst
      have hloc := window_sewn_green_absolute hc.1 hv hsl hsr hvr hw hc0 hη hηc hρT φ ψ
      change IntervalIntegrable F volume s (s+ρ:ℝ≥0) ∧ _ at hloc
      rw [he] at hloc
      obtain ⟨hi,hval⟩ := ih s hst le_rfl
      exact ⟨hi.trans hloc.1,by rw [← intervalIntegral.integral_add_adjacent_intervals hi hloc.1,hval,hloc.2];ring⟩
  let n := ⌈(t:ℝ)/(τ:ℝ)⌉₊
  have hn : t≤ (n:ℝ≥0)*τ' := by
    apply NNReal.coe_le_coe.1
    rw [NNReal.coe_mul,hτc,NNReal.coe_natCast]
    have hh := Nat.le_ceil ((t:ℝ)/(τ:ℝ))
    exact (div_le_iff₀ hτ1).1 hh
  exact hkey n t le_rfl hn

end IGBlueprint.Lib.N21_1Pair
