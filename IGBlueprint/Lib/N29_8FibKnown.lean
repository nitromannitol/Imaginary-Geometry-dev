import IGBlueprint.Lib.N29_8FinFib
import IGBlueprint.Lib.N21_2FinOut

/-!
# Node 29.8, one fibre: the character of the path is known from the past of the path

`obs_left`: an adapted left continuous process, read at the clock time of a rational ray time `t`, is known from the
past `J t`. `chr_adapted`: the character of the force mean is adapted. `chr_known`: the clause `Fib.known`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ}

/-- The dyadic number just below `c`. -/
def dn (n : ℕ) (c : ℝ) : ℕ := ⌈c * 2 ^ n⌉₊ - 1

theorem dn_lt {n : ℕ} {c : ℝ} (hc : 0 < c) : (dn n c : ℝ) / 2 ^ n < c ∧ c ≤ (dn n c : ℝ) / 2 ^ n + 1 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : 0 < c * 2 ^ n := by positivity
  have h3 : 1 ≤ ⌈c * 2 ^ n⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h1).ne'
  have h4 : (dn n c : ℝ) = ⌈c * 2 ^ n⌉₊ - 1 := by unfold dn; push_cast [Nat.cast_sub h3]; ring
  have h5 := Nat.ceil_lt_add_one h1.le
  have h6 := Nat.le_ceil (c * 2 ^ n)
  rw [h4]
  constructor
  · rw [div_lt_iff₀ h2]; linarith
  · rw [← add_div, le_div_iff₀ h2]; linarith

/-- **An adapted process at the clock time of a rational ray time.** -/
theorem obs_left (h : Obs P J I Z) {Y : Ω → ℝ≥0 → ℂ} (hY : ∀ u, Measurable[obsF h u] fun ω => Y ω u) (t : ℚ) :
    ∃ g : Ω → ℂ, Measurable[J t] g ∧ ∀ ω, (t : ℝ) ∈ I ω →
      ContinuousWithinAt (Y ω) (Iic (ckt I Z t ω)) (ckt I Z t ω) → g ω = Y ω (ckt I Z t ω) := by
  classical
  set k : ℕ → Ω → ℕ := fun n ω => dn n (ck (I ω) (Z ω) t) with hk
  have hkm : ∀ n, Measurable[J t] (k n) := fun n => by
    have h1 : Measurable fun x : ℝ => dn n x := by
      have h2 : Measurable fun x : ℝ => ⌈x * 2 ^ n⌉₊ := Nat.measurable_ceil.comp (measurable_id.mul_const _)
      exact (measurable_of_countable fun m : ℕ => m - 1).comp h2
    exact h1.comp (ck_meas h t)
  set v : ℕ → ℕ → ℝ≥0 := fun n m => (m : ℝ≥0) / 2 ^ n with hv
  set g : ℕ → Ω → ℂ := fun n => {ω | (t : ℝ) ∈ I ω}.indicator fun ω => Y ω (v n (k n ω)) with hg
  have hpos : ∀ ω, (t : ℝ) ∈ I ω → 0 < ck (I ω) (Z ω) t := fun ω ht => ck_pos (h.run ω) ht
  have hgm : ∀ n, Measurable[J t] (g n) := fun n B hB => by
    have h0 : MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω} := h.mem t
    have h1 : MeasurableSet[J t] (⋃ m : ℕ, ((fun ω => Y ω (v n m)) ⁻¹' B ∩ pastT I Z (fun _ => v n m) t) ∩
        k n ⁻¹' {m}) := @MeasurableSet.iUnion _ _ (J t) _ _ fun m =>
      @MeasurableSet.inter _ (J t) _ _ ((hY (v n m) hB).2 t) (hkm n (measurableSet_singleton m))
    have e : g n ⁻¹' B = (⋃ m : ℕ, ((fun ω => Y ω (v n m)) ⁻¹' B ∩ pastT I Z (fun _ => v n m) t) ∩ k n ⁻¹' {m}) ∪
        ({ω | (t : ℝ) ∈ I ω}ᶜ ∩ {_ω | (0 : ℂ) ∈ B}) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases ht : (t : ℝ) ∈ I ω
      · rw [hg]
        simp only []
        rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ) ∈ I ω} from ht)]
        constructor
        · intro hB'
          refine Or.inl ⟨k n ω, ⟨hB', ht, ?_⟩, rfl⟩
          have := (dn_lt (n := n) (hpos ω ht)).1
          show ((v n (k n ω) : ℝ≥0) : ℝ) < _
          simpa [hv] using this
        · rintro (⟨m, ⟨h2, -⟩, rfl⟩ | ⟨h2, -⟩)
          · exact h2
          · exact absurd ht h2
      · rw [hg]
        simp only []
        rw [indicator_of_notMem (show ω ∉ {ω | (t : ℝ) ∈ I ω} from ht)]
        constructor
        · exact fun h2 => Or.inr ⟨ht, h2⟩
        · rintro (⟨m, ⟨-, h2⟩, -⟩ | ⟨-, h2⟩)
          · exact absurd h2.1 ht
          · exact h2
    rw [e]
    exact @MeasurableSet.union _ (J t) _ _ h1 (@MeasurableSet.inter _ (J t) _ _ (@MeasurableSet.compl _ _ (J t) h0)
      (@MeasurableSet.const _ (J t) _))
  refine ⟨fun ω => limUnder atTop fun n => g n ω, @meas_limC Ω (J t) g hgm, fun ω ht hc => ?_⟩
  refine Tendsto.limUnder_eq ?_
  have hp := hpos ω ht
  have h1 : Tendsto (fun n => v n (k n ω)) atTop (𝓝[Iic (ckt I Z t ω)] (ckt I Z t ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · rw [← NNReal.tendsto_coe]
      have e : ((ckt I Z t ω : ℝ≥0) : ℝ) = ck (I ω) (Z ω) t := Real.coe_toNNReal _ hp.le
      rw [e]
      have h2 : Tendsto (fun n : ℕ => ck (I ω) (Z ω) t - 1 / 2 ^ n) atTop (𝓝 (ck (I ω) (Z ω) t - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        refine this.congr fun n => by rw [div_pow, one_pow]
      rw [sub_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n => ?_) fun n => ?_
      · have := (dn_lt (n := n) hp).2
        simp only [hv, hk]; push_cast; linarith
      · have := (dn_lt (n := n) hp).1
        simp only [hv, hk]; push_cast; exact this.le
    · show v n (k n ω) ≤ ckt I Z t ω
      rw [← NNReal.coe_le_coe, show ((ckt I Z t ω : ℝ≥0) : ℝ) = ck (I ω) (Z ω) t from Real.coe_toNNReal _ hp.le]
      have := (dn_lt (n := n) hp).1
      simp only [hv, hk]; push_cast; exact this.le
  refine (hc.tendsto.comp h1).congr fun n => ?_
  rw [hg]
  simp only [Function.comp_apply]
  rw [indicator_of_mem (show ω ∈ {ω | (t : ℝ) ∈ I ω} from ht)]

/-! ### The character is adapted -/

section
variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → HalfPath} {u : ℝ≥0} (hv : ∀ ω, (X ω).valid)
  (hm : ∀ s ≤ u, Measurable fun ω => (X ω).η s) {V : Ω → ℝ} (hV : Measurable V) (hw : w.legal)
include hv hm

include hV hw in
open scoped Classical in
theorem nz_meas (z : ℂ) : Measurable fun ω =>
    if z ∈ QuantumZipper.H \ Kf (X ω) u then Nz (X ω) q w b u (V ω) 0 z else 0 := by
  have h0 := measurableSet_ext (G := univ) MeasurableSet.univ (fun ω _ => hv ω) hm z
  have h1 := measurable_Gf (G := univ) MeasurableSet.univ (fun ω _ => hv ω) hm z
  have h2 : Measurable fun ω => if z ∈ QuantumZipper.H \ Kf (X ω) u then Lf (X ω) u z else 0 := by
    have h3 := measurable_indicator_canonDerivLog (hitMeas (G := univ) MeasurableSet.univ (fun ω _ => hv ω) hm)
      (Tr_compact fun ω _ => hv ω) (Tr_conn fun ω _ => hv ω) z
    convert h3 using 1
    funext ω
    simp only [indicator, mem_ofPred_eq, Tr, mem_univ, ite_true]
    rfl
  have h4 : ∀ i, Measurable fun ω => VV (X ω) w u i := fun i => by
    have := measurable_mark (G := univ) MeasurableSet.univ (fun ω _ => hv ω) hm (sd w i) (sign_xx hw i)
    simp only [mem_univ, ite_true] at this
    exact this
  simp only [mem_univ, true_and] at h0 h1
  have harg : ∀ {x : Ω → ℝ}, Measurable x → Measurable fun ω =>
      Complex.arg ((if z ∈ QuantumZipper.H \ Kf (X ω) u then Gf (X ω) u z else 0) - (x ω : ℂ)) := fun hx =>
    Complex.measurable_arg.comp (h1.sub (Complex.measurable_ofReal.comp hx))
  have h5 : Measurable fun ω => b - cc q * (2 * Complex.arg ((if z ∈ QuantumZipper.H \ Kf (X ω) u then Gf (X ω) u z else 0) -
      (V ω : ℂ)) + ∑ i, rr w i * Complex.arg ((if z ∈ QuantumZipper.H \ Kf (X ω) u then Gf (X ω) u z else 0) -
        (VV (X ω) w u i : ℂ))) - chi q * (if z ∈ QuantumZipper.H \ Kf (X ω) u then Lf (X ω) u z else 0).im := by
    refine (measurable_const.sub ((((harg hV).const_mul 2).add ?_).const_mul _)).sub
      ((Complex.measurable_im.comp h2).const_mul _)
    exact Finset.measurable_sum _ fun i _ => (harg (h4 i)).const_mul _
  convert h5.indicator h0 using 1
  funext ω
  by_cases hz : z ∈ QuantumZipper.H \ Kf (X ω) u
  · rw [indicator_of_mem (show ω ∈ {ω | z ∈ QuantumZipper.H \ Kf (X ω) u} from hz)]
    simp only [ite_eq_left hz, Nz, NN]; ring
  · rw [indicator_of_notMem (show ω ∉ {ω | z ∈ QuantumZipper.H \ Kf (X ω) u} from hz), ite_eq_right hz]

include hV hw in
open scoped Classical in
/-- The tested mean is measurable. -/
theorem mean_meas (φ : HTest) (hS : MeasurableSet {ω | (X ω).survives φ u}) : Measurable fun ω =>
    if (X ω).survives φ u then ∫ z, (X ω).forceMean q w b u (V ω) 0 z * φ z else 0 := by
  set U : ℂ → Ω → ℝ := fun z ω => if (X ω).survives φ u then
    (if z ∈ QuantumZipper.H \ Kf (X ω) u then Nz (X ω) q w b u (V ω) 0 z else 0) * φ z else 0 with hU
  have h1 : ∀ z, Measurable (U z) := fun z =>
    ((nz_meas (q := q) (b := b) hv hm hV hw z).mul_const _).ite hS measurable_const
  have h2 : ∀ ω, Continuous fun z => U z ω := fun ω => by
    by_cases hs : (X ω).survives φ u
    swap
    · simp only [hU, hs, ite_false]; exact continuous_const
    simp only [hU, hs, ite_true]
    have ha := hv ω
    have hc := Nz_space (q := q) (w := w) (b := b) (e := 0) ha u (V ω)
    have hO : IsOpen (QuantumZipper.H \ Kf (X ω) u) := (hull ha u).isOpen
    have hs' : tsupport φ ⊆ QuantumZipper.H \ Kf (X ω) u := by
      have : tsupport φ ⊆ (X ω).exterior u := hs
      rwa [ext_eq ha] at this
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · refine ((hc z (hs' hz)).continuousAt (hO.mem_nhds (hs' hz))).congr ?_ |>.mul
        φ.contDiff.continuous.continuousAt
      filter_upwards [hO.mem_nhds (hs' hz)] with y hy
      exact (ite_eq_left hy).symm
    · have h3 : ∀ᶠ y in 𝓝 z, (if y ∈ QuantumZipper.H \ Kf (X ω) u then Nz (X ω) q w b u (V ω) 0 y else 0) * φ y = 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h3.mono fun y hy => hy.symm)
  have h3 : Measurable (Function.uncurry U) := measurable_uncurry_of_continuous_of_measurable h2 h1
  have h4 : Measurable fun ω => ∫ z, U z ω := (h3.stronglyMeasurable.integral_prod_left).measurable
  convert h4 using 1
  funext ω
  by_cases hs : (X ω).survives φ u
  · simp only [hU, hs, ite_true]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have h5 : z ∈ (X ω).exterior u := hs hz
      have h6 : z ∈ QuantumZipper.H \ Kf (X ω) u := by rwa [ext_eq (hv ω)] at h5
      simp only [forceMean_eq (hv ω) q w b _ 0 h5, ite_eq_left h6]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  · simp only [hU, hs, ite_false, integral_zero]

end

/-- A compact set outside the hull at a clock time is known. -/
theorem comp_adapted (h : Obs P J I Z) (hd : ∀ ω, (pth I Z ω).driven (W ω)) (u : ℝ≥0) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet[obsF h u] {ω | K ⊆ (pth I Z ω).exterior u} := by
  have key : ∀ t, MeasurableSet[J t] ({ω | K ⊆ (pth I Z ω).exterior u} ∩ pastT I Z (fun _ => u) t) := fun t => by
    have e : {ω | K ⊆ (pth I Z ω).exterior u} ∩ pastT I Z (fun _ => u) t = pastT I Z (fun _ => u) t ∩
        ⋃ q : {q : ℚ // q ≤ t}, pastT I Z (fun _ => u) q ∩
          {ω | ((q : ℚ) : ℝ) ∈ I ω ∧ K ⊆ (pth I Z ω).exterior (ckt I Z q ω)} := by
      ext ω
      have hr := h.run ω
      have hD := driven_drv (pth_valid h ω) (pth_inj h ω) (hd ω) (u + 1)
      simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      rw [and_comm]
      refine and_congr_right fun ht => ⟨fun hs => ?_, ?_⟩
      · obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one u)).1 (comp_right hD hK hs)
        have hv' : (0 : ℝ) < min ((v : ℝ) - u) (ck (I ω) (Z ω) t - u) :=
          lt_min (sub_pos.2 (NNReal.coe_lt_coe.2 hv)) (sub_pos.2 ht.2)
        obtain ⟨q, h1, h2, h3, -⟩ := ex_elig hr u hv'
        have h4 : ck (I ω) (Z ω) q < v := by linarith [min_le_left ((v : ℝ) - u) (ck (I ω) (Z ω) t - u)]
        have h5 : ck (I ω) (Z ω) q < ck (I ω) (Z ω) t := by
          linarith [min_le_right ((v : ℝ) - u) (ck (I ω) (Z ω) t - u)]
        have h0 : (0 : ℝ) ≤ ck (I ω) (Z ω) q := u.coe_nonneg.trans h2.le
        refine ⟨⟨q, by exact_mod_cast (((ck_mono hr).lt_iff_lt h1 ht.1).1 h5).le⟩, ⟨h1, h2⟩, h1, hsub ⟨?_, ?_⟩⟩
        · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; exact h2
        · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; exact h4
      · rintro ⟨q, h1, -, h2⟩
        have h3 : u ≤ ckt I Z q ω := by
          rw [← NNReal.coe_le_coe]; unfold ckt
          rw [Real.coe_toNNReal _ (u.coe_nonneg.trans h1.2.le)]; exact h1.2.le
        rw [ext_eq (pth_valid h ω)] at h2 ⊢
        exact h2.trans (ext_anti h3)
    rw [e]
    refine @MeasurableSet.inter _ (J t) _ _ (past_const h u t) (@MeasurableSet.iUnion _ _ (J t) _ _ fun q => ?_)
    exact h.mono q.2 _ (@MeasurableSet.inter _ (J q) _ _ (past_const h u q) (surv_meas h q hK))
  exact ⟨mem_of_past h key, key⟩

open scoped Classical in
/-- **The character of the path is adapted.** -/
theorem chr_adapted (h : Obs P J I Z) (hd : ∀ ω, (pth I Z ω).driven (W ω)) (hw : w.legal) (φ : HTest) (u : ℝ≥0) :
    Measurable[obsF h u] fun ω => if (pth I Z ω).survives φ u then chr (pth I Z ω) q w b (W ω) φ u else 0 := by
  have hv := pth_valid h
  have hm : ∀ s ≤ u, Measurable[obsF h u] fun ω => (pth I Z ω).η s := fun s hs =>
    (obs_adapted h s).mono ((obsF h).mono hs) le_rfl
  have hV : Measurable[obsF h u] fun ω => W ω u :=
    driver_meas (obs_rc h) hv (pth_inj h) (fun t => obs_adapted h t) hd u
  have hS : MeasurableSet[obsF h u] {ω | (pth I Z ω).survives φ u} := comp_adapted h hd u φ.hasCompactSupport.isCompact
  have h1 := @mean_meas q b w Ω (obsF h u) (pth I Z) u hv hm (fun ω => W ω u) hV hw φ hS
  have h2 : Measurable[obsF h u] fun ω => greenCov ((pth I Z ω).exterior u) φ φ :=
    @N21_2Fin.measurable_greenCov_open Ω (obsF h u) _ (fun ω => ext_open (hv ω) u)
      (fun K hK => comp_adapted h hd u hK) φ φ
  have h3 := (cg_cont.measurable.comp (h1.prodMk h2)).indicator hS
  convert h3 using 1
  funext ω
  by_cases hs : (pth I Z ω).survives φ u
  · rw [indicator_of_mem (show ω ∈ {ω | (pth I Z ω).survives φ u} from hs)]
    simp only [hs, ite_true, Function.comp_apply]; rfl
  · rw [indicator_of_notMem (show ω ∉ {ω | (pth I Z ω).survives φ u} from hs), ite_eq_right hs]

/-- **The clause `Fib.known`**: on surviving tests the character of the mean is known from the past of the path. -/
theorem chr_known (h : Obs P J I Z) (hd : ∀ ω, (pth I Z ω).driven (W ω)) (hw : w.legal) (t : ℚ) (φ : HTest) :
    ∃ v : Ω → ℂ, StronglyMeasurable[J t] v ∧ ∀ ω, (t : ℝ) ∈ I ω →
      (pth I Z ω).survives φ (ckt I Z t ω) → v ω = Ch I Z q w b W φ ω (ckt I Z t ω) := by
  classical
  obtain ⟨g, hg, hg'⟩ := obs_left h (fun u => chr_adapted (q := q) (b := b) h hd hw φ u) t
  refine ⟨g, hg.stronglyMeasurable, fun ω ht hs => ?_⟩
  have hD := driven_drv (pth_valid h ω) (pth_inj h ω) (hd ω) (ckt I Z t ω)
  have h1 := chr_cont (q := q) (b := b) hD hw hs
  rw [hg' ω ht, ite_eq_left hs]
  · rfl
  · refine ((h1 _ self_mem_Iic).congr (fun s hs' => ?_) ?_)
    · exact ite_eq_left (surv_anti (pth_valid h ω) hs' hs)
    · exact ite_eq_left hs

end IGBlueprint.Lib.N29_8Fib
