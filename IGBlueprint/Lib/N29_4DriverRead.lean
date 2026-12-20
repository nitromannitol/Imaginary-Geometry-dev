import IGBlueprint.Lib.N29_4ShiftRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- For a point above the real axis, the cotangent of the argument recovers
the real subtraction in that point. -/
theorem driver_from_point_arg {z : ℂ} (hz : 0 < z.im) (W : ℝ) :
    z.re-z.im*(Real.cos (z-W).arg/Real.sin (z-W).arg) = W := by
  have hne : z-(W : ℂ) ≠ 0 := by intro h; have hh := congrArg im h; simp at hh; linarith
  rw [cos_arg hne,sin_arg,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
  field_simp [hz.ne',norm_ne_zero_iff.2 hne]
  ring

/-- Continuous real inequalities extend from the dense cuts in an open time window. -/
private theorem dense_le_on_open {D S : Set ℝ≥0} (hD : IsOpen D) (hS : Dense S)
    {f g : ℝ≥0 → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (h : ∀ t ∈ D ∩ S, f t ≤ g t) : ∀ t ∈ D, f t ≤ g t := by
  intro t ht
  have hcl := hS.open_subset_closure_inter hD ht
  haveI : (𝓝[D ∩ S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hf' : Tendsto f (𝓝[D ∩ S] t) (𝓝 (f t)) := ((hf t ht).mono inter_subset_left).tendsto
  have hg' : Tendsto g (𝓝[D ∩ S] t) (𝓝 (g t)) := ((hg t ht).mono inter_subset_left).tendsto
  apply le_of_tendsto_of_tendsto hf' hg'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact h v hv

/-- A single surviving high-bump continuous mean in the ordinary case
recovers a continuous driver throughout the open bounded prefix window. -/
theorem ordinary_driver_window {a : HalfPath} (ha : a.valid) {q : ℝ} (hq : 0 < q)
    {w : Word} (hw : w.legal) (b : ℝ) {S : Set ℝ≥0} (hS : Dense S)
    (W : ℝ≥0 → ℝ) (m : ℝ≥0 → HTest → ℝ)
    (hf : ∀ t ∈ S, a.formula q w b t (W t) 0 (m t))
    {T : ℝ≥0} {R r : ℝ} (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    (hr : 8*R+2 < r) (hm : ContinuousOn (fun t => m t (highBump r (by linarith))) (Iic T)) :
    ∃ W' : ℝ≥0 → ℝ, ContinuousOn W' (Iio T) ∧ EqOn W' W (Iio T ∩ S) := by
  let z := (r : ℂ)*I
  let φ := highBump r (by linarith)
  let μ := fun t => m t φ/GFF.bumpMass
  let A := fun t => a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z)
  let θ := fun t => ((b-μ t-chi q*a.argDeriv t z)*Real.sqrt q-A t)/2
  let B := fun t => ‖a.g t z‖+|a.edge .left t|+|a.edge .right t|+1
  let D := Iio T
  have hsub : D ⊆ Iic T := fun v hv => (show v < T from hv).le
  have hr' : 8*R < r := by linarith
  have harg := high_read_continuous ha hR hK hr'
  have hA : ContinuousOn A (Iic T) := (high_weightedArgs_continuous ha hR hK hr' hw .left).add
    (high_weightedArgs_continuous ha hR hK hr' hw .right)
  have hθ : ContinuousOn θ D := (((continuousOn_const.sub (hm.div_const _)).sub
    (continuousOn_const.mul harg.2)).mul continuousOn_const |>.sub hA |>.div_const 2).mono hsub
  have hB : ContinuousOn B D := (((harg.1.norm.add (edge_continuous ha .left).continuousOn.abs).add
    (edge_continuous ha .right).continuousOn.abs).add continuousOn_const).mono hsub
  have hg : ContinuousOn (fun t => a.g t z) D := harg.1.mono hsub
  have hH (t : ℝ≥0) (ht : t ∈ D) : 0 < (a.g t z).im := by
    have hE : z ∈ a.exterior t := highBump_survives ha hR hK hr (hsub ht) (mem_closedBall_self zero_le_one)
    exact (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : z ∈ H \ fillH (a.track t))
  have hθeq (t : ℝ≥0) (ht : t ∈ D ∩ S) : θ t = (a.g t z-W t).arg := by
    have hE := highBump_survives ha hR hK hr (hsub ht.1)
    have hh := formula_bump_read ha (hf t ht.2) zero_lt_one hE
    change m t φ = _ at hh
    rw [one_pow,one_mul] at hh
    have hμ : μ t = a.forceMean q w b t (W t) 0 z := by
      unfold μ
      rw [hh,mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']
    unfold θ A
    rw [hμ]
    unfold HalfPath.forceMean
    field_simp [(Real.sqrt_pos.2 hq).ne']
    ring
  have hineq (t : ℝ≥0) (ht : t ∈ D ∩ S) : (a.g t z).im ≤ Real.sin (θ t)*B t := by
    have hb := (hf t ht.2).1
    have hW : |W t| ≤ |a.edge .left t|+|a.edge .right t| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (a.edge .left t),abs_nonneg (a.edge .right t),hb.1]
      · linarith [le_abs_self (a.edge .right t),abs_nonneg (a.edge .left t),hb.2]
    have hN : ‖a.g t z-(W t : ℂ)‖ ≤ B t := by
      unfold B
      have h0 := norm_sub_le (a.g t z) (W t : ℂ)
      rw [norm_real,Real.norm_eq_abs] at h0
      linarith
    have hN0 : 0 < ‖a.g t z-(W t : ℂ)‖ := norm_pos_iff.2 (by
      intro h0; have hh := congrArg im h0; simp at hh; linarith [hH t ht.1])
    rw [hθeq t ht,sin_arg,sub_im,ofReal_im,sub_zero]
    calc _ = ((a.g t z).im/‖a.g t z-(W t : ℂ)‖)*‖a.g t z-(W t : ℂ)‖ := by rw [div_mul_cancel₀ _ hN0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (div_nonneg (hH t ht.1).le hN0.le)
  have hineq' := dense_le_on_open isOpen_Iio hS (continuous_im.comp_continuousOn hg)
    ((Real.continuous_sin.comp_continuousOn hθ).mul hB) hineq
  have hsin (t : ℝ≥0) (ht : t ∈ D) : 0 < Real.sin (θ t) := by
    have h := (hH t ht).trans_le (hineq' t ht)
    exact pos_of_mul_pos_left h (by dsimp [B]; positivity)
  refine ⟨fun t => (a.g t z).re-(a.g t z).im*(Real.cos (θ t)/Real.sin (θ t)),?_,?_⟩
  · exact (continuous_re.comp_continuousOn hg).sub ((continuous_im.comp_continuousOn hg).mul
      ((Real.continuous_cos.comp_continuousOn hθ).div (Real.continuous_sin.comp_continuousOn hθ) (fun t ht => (hsin t ht).ne')))
  · intro t ht
    change (a.g t z).re-(a.g t z).im*(Real.cos (θ t)/Real.sin (θ t)) = W t
    rw [hθeq t ht]
    exact driver_from_point_arg (hH t ht.1) (W t)

/-- Compatible continuous readings on expanding open windows give one
continuous extension in the original clock. -/
theorem glue_dense_windows {S : Set ℝ≥0} (hS : Dense S) {W : ℝ≥0 → ℝ}
    (h : ∀ j : ℕ, ∃ V : ℝ≥0 → ℝ, ContinuousOn V (Iio ((j : ℝ≥0)+1)) ∧
      EqOn V W (Iio ((j : ℝ≥0)+1) ∩ S)) : ∃ V : ℝ≥0 → ℝ, Continuous V ∧ EqOn V W S := by
  choose V hc he using h
  have hcompat (i j : ℕ) {t : ℝ≥0} (hti : t < (i : ℝ≥0)+1) (htj : t < (j : ℝ≥0)+1) : V i t = V j t := by
    let D := Iio ((i : ℝ≥0)+1) ∩ Iio ((j : ℝ≥0)+1)
    have hD : IsOpen D := isOpen_Iio.inter isOpen_Iio
    have hcl := hS.open_subset_closure_inter hD (show t ∈ D from ⟨hti,htj⟩)
    haveI : (𝓝[D ∩ S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hi : Tendsto (V i) (𝓝[D ∩ S] t) (𝓝 (V i t)) :=
      ((hc i t hti).mono (inter_subset_left.trans inter_subset_left)).tendsto
    have hj : Tendsto (V j) (𝓝[D ∩ S] t) (𝓝 (V j t)) :=
      ((hc j t htj).mono (inter_subset_left.trans inter_subset_right)).tendsto
    apply tendsto_nhds_unique hi
    refine hj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (he j ⟨hv.1.2,hv.2⟩).trans (he i ⟨hv.1.1,hv.2⟩).symm
  let N := fun t : ℝ≥0 => ⌈(t : ℝ)⌉₊
  let U := fun t => V (N t) t
  have hN (t : ℝ≥0) : t < (N t : ℝ≥0)+1 := by
    have hle : t ≤ (N t : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
    exact hle.trans_lt (lt_add_of_pos_right _ (by norm_num))
  have hUeq (j : ℕ) : EqOn U (V j) (Iio ((j : ℝ≥0)+1)) := fun t ht => hcompat (N t) j (hN t) ht
  refine ⟨U,continuous_iff_continuousAt.2 fun t => ?_,fun t ht => he (N t) ⟨hN t,ht⟩⟩
  have ht : Iio ((N t : ℝ≥0)+1) ∈ 𝓝 t := isOpen_Iio.mem_nhds (hN t)
  apply ((hc (N t) t (hN t)).continuousAt ht).congr
  filter_upwards [ht] with v hv
  exact (hUeq (N t) hv).symm

/-- In the ordinary Green-bracket case the driver supplied at the pathwise
dense cuts almost surely has a continuous extension in the original clock. -/
theorem ae_ordinary_driver_extension {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {M : ChordMeans Ω}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t))
    (hc : GreenBrackets P F X M) : ∀ᵐ x ∂P, ∃ V : ℝ≥0 → ℝ, Continuous V ∧ EqOn V (W x) (S x) := by
  let φ : ℕ → HTest := fun j => highBump (j+2) (by
    have hj : 0 ≤ (j : ℝ) := by positivity
    linarith)
  have hcont : ∀ᵐ x ∂P, ∀ j : ℕ, ContinuousOn (fun t => M x t (φ j))
    {t | (t : WithTop ℝ≥0) < (X x).lifetime (φ j) (φ j)} :=
    ae_all_iff.2 fun j => (hc.1 (φ j)).1
  filter_upwards [hX,hs,hcont] with x hx hSx hCx
  apply glue_dense_windows hSx.1
  intro j
  let T : ℝ≥0 := j+1
  obtain ⟨R,hR,hK⟩ := bounded_prefix_radius hx T
  obtain ⟨i,hi⟩ := exists_nat_gt (8*R+2)
  have hr : 8*R+2 < (i : ℝ)+2 := by linarith
  have hB := highBump_survives hx hR hK hr (t := T) le_rfl
  have hsurv : (X x).survives (φ i) T := (GFF.tsupport_bumpFun_subset zero_lt_one).trans hB
  have hl := (survives_iff_lifetime hx (φ i) (φ i) T).1 ⟨hsurv,hsurv⟩
  have hM : ContinuousOn (fun t => M x t (φ i)) (Iic T) := (hCx i).mono fun v hv =>
    (WithTop.coe_le_coe.2 hv).trans_lt hl
  exact ordinary_driver_window hx hq hw b hSx.1 (W x) (M x) hSx.2.2 hR hK hr hM

end IGBlueprint.Lib.N29_4
