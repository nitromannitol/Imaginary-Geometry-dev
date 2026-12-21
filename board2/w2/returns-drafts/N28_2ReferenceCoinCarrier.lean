import IGBlueprint.Lib.N28_2ReferenceBankTrial
import IGBlueprint.Lib.N28_2RecordedTrialAssembly

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

/-- Every fixed conull Borel test of the constant-wall trial cap
holds eventually along the arbitrary prescribed shrinking-bank
sequence. Eventual equivalence of the actual normalized field
laws supplies this assertion separately from the coin-tail event. -/
theorem ae_reference_cap_tail (w : Word) (k c x r : ℝ) (hr : 0<r)
    (hWall : ∀ t∈Ioo (x-r) (x+r),t∉w.marks ∧ w.heights k t=c)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0))
    {E : Set (Fld (hCap 3))} (hE : MeasurableSet E)
    (hFull : ∀ᵐ g∂(gffLaw hWin (fun _=>c)).map (restrictField (hCap 3)),g∈E)
    (R : ℕ→Fld (hCap (2*1))→Fld (hCap 3)) (hR : ∀ n,Measurable (R n))
    (hEq : ∀ᵐ h∂w.field k,∀ᶠ n in atTop,
      R n (restrictField (hCap (2*1)) h)=
        restrictField (hCap 3) (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)) :
    ∀ᵐ h∂(w.field k).map (restrictField (hCap (2*1))),∀ᶠ n in atTop,R n h∈E := by
  let Q := fun n (h : HField)=>restrictField (hCap 3) (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)
  have hW (s : ℝ) : hCap s≤hWin := fun _ hz=>(mem_of_points_hCap hz).1
  have hQm (n : ℕ) : Measurable (Q n) :=
    (N25_2.measurable_restrictField (hW _)).comp (measurable_distPullback _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (reference_bank_zoom_comparison w k c x r hr hWall a y hy ha hyLim).2
  have hGood (n : ℕ) (hn : N≤n) : ∀ᵐ h∂w.field k,Q n h∈E :=
    ae_of_ae_map (hQm n).aemeasurable ((hN n hn).1.ae_le hFull)
  have hAll : ∀ᵐ h∂w.field k,∀ n≥N,Q n h∈E :=
    ae_all_iff.2 fun n=>ae_all_iff.2 fun hn=>hGood n hn
  have hEvent : MeasurableSet {h : Fld (hCap (2*1)) | ∀ᶠ n in atTop,R n h∈E} := by
    rw [show {h : Fld (hCap (2*1)) | ∀ᶠ n in atTop,R n h∈E}=
      ⋃ N : ℕ,⋂ n≥N,(R n) ⁻¹' E by ext h;simp [eventually_atTop]]
    exact MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>hR n hE
  apply (ae_map_iff (N25_2.measurable_restrictField (hW _)).aemeasurable hEvent).2
  filter_upwards [hAll,hEq] with h hh he
  filter_upwards [eventually_ge_atTop N,he] with n hn hne
  rw [hne]
  exact hh n hn

/-- The conditional probability-one reference trial event descends
to the retained normalized cap field as soon as all sufficiently
late trial probabilities are read from that field. Later trials
may use an arbitrary prescribed sequence approaching the bank. -/
theorem ae_reference_coin_cap (w : Word) (k c x r : ℝ) (hr : 0<r)
    (hWall : ∀ t∈Ioo (x-r) (x+r),t∉w.marks ∧ w.heights k t=c)
    (a y : ℕ→ℝ) (hy : ∀ n,0<y n) (ha : Tendsto a atTop (𝓝 x)) (hyLim : Tendsto y atTop (𝓝 0))
    {Y : Type*} [MeasurableSpace Y] (K : Kernel (Fld (hCap 3)) Y) [IsMarkovKernel K]
    {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0<∫⁻ h,K h D∂(gffLaw hWin (fun _=>c)).map (restrictField (hCap 3)))
    (prob : ℕ→Fld (hCap (2*1))→ℝ≥0∞) (hProb : ∀ n,Measurable (prob n))
    (hEq : ∀ᵐ h∂w.field k,∀ᶠ n in atTop,
      prob n (restrictField (hCap (2*1)) h)=
        K (restrictField (hCap 3) (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)) D) :
    ∀ᵐ h∂(w.field k).map (restrictField (hCap (2*1))),coinTailTest prob h := by
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let R := fun h : HField=>restrictField (hCap (2*1)) h
  let p := fun n (h : HField)=>K (restrictField (hCap 3) (distPullback (bank_zoom_bij (a n) (y n) (hy n)) h)) D
  have hW (s : ℝ) : hCap s≤hWin := fun _ hz=>(mem_of_points_hCap hz).1
  have hR : Measurable R := N25_2.measurable_restrictField (hW _)
  have hp (n : ℕ) : Measurable (p n) := (K.measurable_coe hD).comp
    ((N25_2.measurable_restrictField (hW _)).comp (measurable_distPullback _))
  have h := reference_wall_trials w k c x r hr hWall a y hy ha hyLim K hD hPos
  have hE : MeasurableSet {z : HField×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,z.2 n<(p n z.1).toReal} := by
    rw [show {z : HField×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,z.2 n<(p n z.1).toReal}=
        ⋂ N : ℕ,⋃ n≥N,{z | z.2 n<(p n z.1).toReal} by ext z;simp]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurableSet_lt ((measurable_pi_apply n).comp measurable_snd) ((hp n).ennreal_toReal.comp measurable_fst)
  letI : IsProbabilityMeasure (w.field k) := N25_2.isProbabilityMeasure_gffLaw N4_1.hWin_adm' (N4_1.locInt_mean' k w)
  have hFull : ∀ᵐ h∂w.field k,coinTailTest p h := (Measure.ae_prod_iff_ae_ae hE).1 h
  apply (ae_map_iff hR.aemeasurable (measurableSet_coinTailTest prob hProb)).2
  filter_upwards [hFull,hEq] with h hh he
  exact (coinTailTest_congr_eventually (fun n h=>prob n (R h)) p h he).2 hh

end IGBlueprint.Lib.N28_2
