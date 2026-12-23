import IGBlueprint.Lib.N51_1FinKrnGrn
import IGBlueprint.Lib.N51_1FinKrnDen
import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N49_2FinTgrCut

/-!
# Node 51.1, `OneStep` and `FieldStep`

`Mks`: the marks solve the radial equation. `cod_det`: the cut determines the coded record. `cell_det`: the cuts and the fields in the cells of a
dense set of targets determine the cut to `q` and the field in its cell (`same_access` with a target `z i` in the cell of `q`). `oneStep`:
near `q` the field is read in the cell, or, if the cut comes near `q`, from the conditional mean given the record (`disc_shrink`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd)
open IGBlueprint.Lib.N49_1Fin (Ur)
open IGBlueprint.Lib.N24_2Fin (cod stp cod_eq dm dm_cod)
open IGBlueprint.Lib.N49_3Fin (toH)

variable {K : ℝ} {w : Word} {q : ℂ} {g g' : HField}

/-! ### The record -/

/-- The marks of a radial path. -/
structure Mks (a : CircleWord) (r : Radial) : Prop where
  cont : ∀ k, Continuous (r.V k)
  zero : ∀ k, a.data.length ≤ k → r.V k = fun _ => 0
  st : ∀ k : a.Idx, r.V k.val 0 = a.v k
  nc : ∀ (k : a.Idx) t, noCollisionTime (fun s => r.V k.val s - r.W s) t
  eq : ∀ (k : a.Idx) t, r.V k.val t = r.V k.val 0 + cotInt (fun s => r.V k.val s - r.W s) t

theorem mks_of {a : CircleWord} {ε q μ : ℝ} {r : Radial} (hg : N35_2Fin.Good a ε q μ r) (h0 : r.atCut a 0 = a) (ho : ∀ i, a.offset i = 0) :
    Mks a r := by
  obtain ⟨B, -, -, hrun, hW⟩ := hg.run
  have gi : ∀ k : a.Idx, r.gap a k = fun t => r.V k.val t - r.W t :=
    fun k => funext fun t => by unfold Radial.gap; rw [ho k, add_zero]
  have hV0 : ∀ k : a.Idx, r.V k.val 0 = a.v k := fun k => by
    have e := congrArg CircleWord.data h0
    have e1 := List.ofFn_injective (e.trans (List.ofFn_get a.data).symm)
    exact congrArg Prod.fst (congrFun e1 k)
  refine ⟨hg.contV, hg.zero, hV0, fun k t => by have := hrun.nc k t; rwa [gi k] at this, fun k t => ?_⟩
  have a1 := hrun.eq k t
  have a2 := hW t
  rw [← gi k]
  have a3 : ∑ i, a.ρ i / 2 * cotInt (r.gap a i) t = (∑ i, a.ρ i * cotInt (r.gap a i) t) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [a3] at a1
  have a4 := congrFun (gi k) t
  have a5 := congrFun (gi k) 0
  linarith

theorem mks_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, Mks (w.circular K q) (radialTarget K w q g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (N35_3.circular35 K w hK.1 hw q hq).1
  obtain ⟨ε', M, hC⟩ := ctx hK hw hq
  have h1 := N35_2Fin.ae_good (μ := 0 / Real.sqrt K) hK0 hε hcl
  have h2 := N24_2Fin.ae_pair hC.data.fst (h1.mono fun r h => mks_of h.1 h.2 (circ_off w K q))
  obtain ⟨hm, hL⟩ := pr_law h35 hK hw hq
  rw [← hL] at h2
  exact ae_of_ae_map hm h2

/-- **The cut determines the coded record.** -/
theorem cod_det (h : Tgt K w q g) (h' : Tgt K w q g') (m : Mks (w.circular K q) (radialTarget K w q g))
    (m' : Mks (w.circular K q) (radialTarget K w q g')) (e : Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q)) :
    Fusion.time (fusedAt K w g q) = Fusion.time (fusedAt K w g' q) ∧
      (∀ s ≤ Fusion.time (fusedAt K w g q), (radialTarget K w q g).W s = (radialTarget K w q g').W s) ∧
      cod (Fusion.time (fusedAt K w g q)) (radialTarget K w q g) = cod (Fusion.time (fusedAt K w g' q)) (radialTarget K w q g') := by
  obtain ⟨e1, e2⟩ := cut_time h.hu h.run h'.run (h.start.trans h'.start.symm) h'.val.1 e
  replace e1 : Fusion.time (fusedAt K w g q) = Fusion.time (fusedAt K w g' q) := e1
  refine ⟨e1, e2, ?_⟩
  rw [← e1, cod_eq h.tame.cset h.tame.life, cod_eq h'.tame.cset h'.tame.life]
  congr 1
  unfold stp
  have a1 : ∀ s, (radialTarget K w q g).W (min (Fusion.time (fusedAt K w g q)) s) = (radialTarget K w q g').W (min (Fusion.time (fusedAt K w g q)) s) :=
    fun s => e2 _ (min_le_left _ _)
  have a2 : ∀ k s, (radialTarget K w q g).V k (min (Fusion.time (fusedAt K w g q)) s) = (radialTarget K w q g').V k (min (Fusion.time (fusedAt K w g q)) s) := by
    intro k s
    by_cases hk : k < (w.circular K q).data.length
    · exact mark_unique h.run.gen.cont h'.run.gen.cont (m.cont k) (m'.cont k) ((m.st ⟨k, hk⟩).trans (m'.st ⟨k, hk⟩).symm)
        (m.nc ⟨k, hk⟩) (m'.nc ⟨k, hk⟩) (m.eq ⟨k, hk⟩) (m'.eq ⟨k, hk⟩) fun x hx => e2 x (hx.trans (min_le_left _ _))
    · rw [m.zero k (not_lt.1 hk), m'.zero k (not_lt.1 hk)]
  simp only [a1, a2]

/-! ### The field in the cell -/

theorem Tgt.ck (h : Tgt K w q g) : Ck q (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) :=
  fused_ck (d := fusedAt K w g q) h.hu h.run _

theorem Tgt.cell_kk (h : Tgt K w q g) : Fusion.cell (fusedAt K w g q) = pt '' (kk q (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) '' H) := by
  rw [h.cell]
  refine (h.ck.K_image.image_eq).symm.trans ?_
  rw [image_image]
  show _ '' (pt '' H) = _
  rw [image_image]
  exact image_congr fun z hz => h.ck.K_pt hz

/-- The cut and the unsigned field determine the field in the cell. -/
theorem field_det (h : Tgt K w q g) (h' : Tgt K w q g') (m : Mks (w.circular K q) (radialTarget K w q g))
    (m' : Mks (w.circular K q) (radialTarget K w q g')) (e : Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q))
    (e' : Fusion.unsigned (fusedAt K w g q) = Fusion.unsigned (fusedAt K w g' q)) (φ : HTest)
    (hφ : ∀ x ∈ tsupport (φ : ℂ → ℝ), pt x ∈ Fusion.cell (fusedAt K w g q)) : g φ = g' φ := by
  obtain ⟨e1, e2, -⟩ := cod_det h h' m m' e
  have c := h.ck
  have hi : radialInv (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) = radialInv (radialTarget K w q g').W (Fusion.time (fusedAt K w g q)) :=
    N23_1.radialInv_eq_of_prefix fun s hs => e2 s hs
  have hW := e2 _ le_rfl
  rw [uns_eq (d := fusedAt K w g q) c, uns_eq (d := fusedAt K w g' q) h'.ck] at e'
  replace e' := neg_injective e'
  have k1 : kk q (radialTarget K w q g').W (Fusion.time (fusedAt K w g' q)) = kk q (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) := by
    rw [← e1]; funext z; unfold kk Gg; rw [hi, hW]
  have k2 : tt (radialTarget K w q g').W (Fusion.time (fusedAt K w g' q)) = tt (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) := by
    rw [← e1]; funext z; unfold tt ldW Gg Tre.ang; rw [hi, hW]
  have e3 : pullAdd hWin (kk q (radialTarget K w q g).W (Fusion.time (fusedAt K w g q))) (fun z => -chi K * tt (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) z) g =
      pullAdd hWin (kk q (radialTarget K w q g).W (Fusion.time (fusedAt K w g q))) (fun z => -chi K * tt (radialTarget K w q g).W (Fusion.time (fusedAt K w g q)) z) g' := by
    refine e'.trans ?_
    show pullAdd hWin (kk q (radialTarget K w q g').W (Fusion.time (fusedAt K w g' q))) (fun z => -chi K * tt (radialTarget K w q g').W (Fusion.time (fusedAt K w g' q)) z) g' = _
    rw [k1, k2]
  refine N49_2Fin.pull_det c.k_diff c.k_inj (fun z hz => c.k_mem hz) (continuousOn_const.mul (tt_cont c)) e3 φ fun x hx => ?_
  have h1 := hφ x hx
  rw [h.cell_kk] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  rwa [← OnePoint.coe_injective hyx]

/-! ### The data determine the cut to `q` and the field in its cell -/

/-- The facts on one field, for the target `q` and the targets `z i`. -/
structure Fine (K : ℝ) (w : Word) (z : ℕ → ℂ) (q : ℂ) (g : HField) : Prop where
  tq : Tgt K w q g
  mq : Mks (w.circular K q) (radialTarget K w q g)
  tz : ∀ i, Tgt K w (z i) g
  mz : ∀ i, Mks (w.circular K (z i)) (radialTarget K w (z i) g)
  sq : ∀ i, pt (z i) ∈ Fusion.cell (fusedAt K w g q) → Fusion.sameAccess (fusedAt K w g q) (fusedAt K w g (z i))
  sz : ∀ i, pt q ∈ Fusion.cell (fusedAt K w g (z i)) → Fusion.sameAccess (fusedAt K w g (z i)) (fusedAt K w g q)

theorem fine_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) {z : ℕ → ℂ} (hz : ∀ i, z i ∈ H) (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, Fine K w z q g := by
  filter_upwards [tgt_ae h35 hK hw hq, mks_ae h35 hK hw hq, ae_all_iff.2 fun i => tgt_ae h35 hK hw (hz i),
    ae_all_iff.2 fun i => mks_ae h35 hK hw (hz i), ae_all_iff.2 fun i => sameStep h35 K w hK hw q hq (z i) (hz i),
    ae_all_iff.2 fun i => sameStep h35 K w hK hw (z i) (hz i) q hq] with g a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- **The data determine the cut to `q` and the field in its cell.** -/
theorem cell_det {z : ℕ → ℂ} (hz : H ⊆ closure (range z)) (h : Fine K w z q g) (h' : Fine K w z q g') (e : dat K w z g = dat K w z g') :
    Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q) ∧
      ∀ φ : HTest, (∀ x ∈ tsupport (φ : ℂ → ℝ), pt x ∈ Fusion.cell (fusedAt K w g q)) → g φ = g' φ := by
  have ho : IsOpen (pt ⁻¹' Fusion.cell (fusedAt K w g q)) := (show IsOpen (Fusion.cell (fusedAt K w g q)) from atPoint_open).preimage OnePoint.continuous_coe
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := mem_closure_iff.1 (hz h.tq.hu) _ ho h.tq.cut.mem
  have e1 : Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g' (z i)) := congrArg Prod.fst (congrFun e i)
  have e2 : Fusion.unsigned (fusedAt K w g (z i)) = Fusion.unsigned (fusedAt K w g' (z i)) := congrArg Prod.snd (congrFun e i)
  obtain ⟨c1, c2, -⟩ := h.sq i hi
  have h1 : pt q ∈ Fusion.cell (fusedAt K w g' (z i)) := by
    have h2 : pt q ∈ Fusion.cell (fusedAt K w g (z i)) := by rw [← c1]; exact h.tq.cut.mem
    show pt q ∈ (Fusion.past (fusedAt K w g' (z i))).atPoint (z i)
    rw [← e1]; exact h2
  obtain ⟨-, c4, -⟩ := h'.sz i h1
  refine ⟨c2.trans (e1.trans c4), fun φ hφ => ?_⟩
  exact field_det (h.tz i) (h'.tz i) (h.mz i) (h'.mz i) e1 e2 φ (by rw [← c1]; exact hφ)

/-! ### Small tests in the disc -/

/-- A small test at `q` is a small test at the centre of the disc. -/
theorem dt_small (hq : q ∈ H) {φ : HTest} {c δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ q.im / 2) (h2 : tsupport (φ : ℂ → ℝ) ⊆ Metric.closedBall q δ)
    (h3 : ∀ x, |φ x| ≤ c / δ ^ 2) : (∀ x ∈ tsupport (φ : ℂ → ℝ), ‖hd q x‖ ≤ δ / q.im) ∧
      tsupport (dt hq φ : ℂ → ℝ) ⊆ Metric.closedBall 0 (δ / q.im) ∧ ∀ y, |dt hq φ y| ≤ 81 / 4 * c / (δ / q.im) ^ 2 := by
  have hy : 0 < q.im := hq
  have hqq : q - star q = ((2 * q.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp; ring
  have hqn : ‖q - star q‖ = 2 * q.im := by
    rw [hqq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hx : ∀ x ∈ tsupport (φ : ℂ → ℝ), ‖x - q‖ ≤ δ := fun x hx => by rw [← dist_eq_norm]; exact h2 hx
  have lo : ∀ x ∈ tsupport (φ : ℂ → ℝ), q.im ≤ ‖x - star q‖ := fun x h => by
    have := norm_sub_norm_le (q - star q) (q - x)
    rw [sub_sub_sub_cancel_left, hqn, norm_sub_rev q x] at this
    linarith [hx x h]
  have up : ∀ x ∈ tsupport (φ : ℂ → ℝ), ‖x - star q‖ ≤ 3 * q.im := fun x h => by
    have := norm_add_le (x - q) (q - star q)
    rw [sub_add_sub_cancel, hqn] at this
    linarith [hx x h]
  have b1 : ∀ x ∈ tsupport (φ : ℂ → ℝ), ‖hd q x‖ ≤ δ / q.im := fun x h => by
    unfold hd; rw [norm_div]
    exact div_le_div₀ h0.le (hx x h) hy (lo x h)
  refine ⟨b1, fun y hy' => ?_, fun y => ?_⟩
  · obtain ⟨x, hx', rfl⟩ := supp_dt hq φ hy'
    exact mem_closedBall_zero_iff.2 (b1 x hx')
  have hc : 0 ≤ c / δ ^ 2 := (abs_nonneg _).trans (h3 0)
  have hc' : 0 ≤ c := by
    have : c = c / δ ^ 2 * δ ^ 2 := by field_simp
    rw [this]; positivity
  by_cases hy' : y ∈ tsupport (dt hq φ : ℂ → ℝ)
  swap
  · rw [image_eq_zero_of_notMem_tsupport hy', abs_zero]; positivity
  obtain ⟨x, hx', rfl⟩ := supp_dt hq φ hy'
  have hxH : x ∈ H := φ.tsupport_subset hx'
  have h4 := N9_5Fin.confPush_val (hd_conf hq) φ hxH
  have h5 : dt hq φ (hd q x) * ‖deriv (hd q) x‖ ^ 2 = φ x := h4
  rw [(hasDerivAt_hd (sub_star hq hxH)).deriv, norm_div, hqn, norm_pow] at h5
  have hn0 : 0 < ‖x - star q‖ := hy.trans_le (lo x hx')
  have h6 : dt hq φ (hd q x) = φ x * (‖x - star q‖ ^ 2 / (2 * q.im)) ^ 2 := by
    rw [← h5]; field_simp
  rw [h6, abs_mul, abs_of_nonneg (a := (‖x - star q‖ ^ 2 / (2 * q.im)) ^ 2) (sq_nonneg _)]
  have h7 : (‖x - star q‖ ^ 2 / (2 * q.im)) ^ 2 ≤ (9 / 2 * q.im) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ (by linarith)]
    nlinarith [up x hx', hn0]
  refine (mul_le_mul (h3 x) h7 (sq_nonneg _) hc).trans (le_of_eq ?_)
  have := h0.ne'
  field_simp
  ring

/-! ### The step -/

/-- **The step `OneStep`.** -/
theorem oneStep : OneStep := by
  rintro h35 K w hK hw z hz q hq φ ⟨c, δ, hδ, hφ⟩
  have hy : 0 < q.im := hq
  obtain ⟨ε, M, hC⟩ := ctx hK hw hq
  obtain ⟨Z, f, hZm, hf, hZ, hlim⟩ := disc_shrink hC
  obtain ⟨hm, hL⟩ := pr_law h35 hK hw hq
  set P := w.field K with hP
  set b : ℕ → ℝ := fun n => δ n / q.im with hbd
  have hb : Tendsto b atTop (𝓝 0) := by have := hδ.div_const q.im; rwa [zero_div] at this
  have hgood : ∀ᶠ n in atTop, (0 < δ n ∧ tsupport (φ n : ℂ → ℝ) ⊆ Metric.closedBall q (δ n) ∧ ∀ x, |φ n x| ≤ c / δ n ^ 2) ∧ δ n ≤ q.im / 2 :=
    hφ.and ((hδ.eventually (gt_mem_nhds (show 0 < q.im / 2 by linarith))).mono fun _ h => h.le)
  have key := hlim (fun n => dt hq (φ n)) (81 / 4 * c) b hb (hgood.mono fun n ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨div_pos h1 hy, (dt_small hq h1 h4 h2 h3).2⟩)
  have hcm : ∀ ψ : DiskTest, Measurable fun z : Rcd => f z ψ := fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp hf
  -- the reading
  let G : ℕ → HField × Rcd → ℝ := fun n p => if p.2 ∈ Near (b n) then f p.2 (dt hq (φ n)) - tcs K (dt hq (φ n)) else p.1 (φ n)
  have hG : ∀ n, Measurable (G n) := fun n => Measurable.ite (measurable_snd (meas_near _)) (((hcm _).comp measurable_snd).sub_const _)
    ((LQGMetric.measurable_distOn_apply _).comp measurable_fst)
  have hZg : AEMeasurable (fun g => Z (pr K w q g)) P := hZm.comp_aemeasurable hm
  have hZe : ∀ᵐ g ∂P, Z (pr K w q g) = (Fusion.time (fusedAt K w g q), cod (Fusion.time (fusedAt K w g q)) (radialTarget K w q g)) := by
    rw [← hL] at hZ; exact ae_of_ae_map hm hZ
  let good : ℕ → Prop := fun n => (0 < δ n ∧ tsupport (φ n : ℂ → ℝ) ⊆ Metric.closedBall q (δ n) ∧ ∀ x, |φ n x| ≤ c / δ n ^ 2) ∧ δ n ≤ q.im / 2
  refine ⟨fun n g => if good n then G n (g, Z (pr K w q g)) else 0, fun n => ?_, fun n => ?_, ?_⟩
  · by_cases hn : good n
    · simp only [ite_eq_left hn]; exact (hG n).comp_aemeasurable (aemeasurable_id.prodMk hZg)
    · simp only [ite_eq_right hn]; exact aemeasurable_const
  · by_cases hn : good n
    swap
    · simp only [ite_eq_right hn]; exact Dtm.const 0
    simp only [ite_eq_left hn]
    have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
    refine ⟨_, (fine_ae h35 hK hw hzH hq).and hZe, ?_⟩
    rintro g ⟨h1, h2⟩ g' ⟨h1', h2'⟩ e
    obtain ⟨e1, e2⟩ := cell_det hz.1.2 h1 h1' e
    obtain ⟨e3, -, e5⟩ := cod_det h1.tq h1'.tq h1.mq h1'.mq e1
    have e6 : Z (pr K w q g) = Z (pr K w q g') := by rw [h2, h2', e5, e3]
    show G n (g, Z (pr K w q g)) = G n (g', Z (pr K w q g'))
    rw [← e6]
    show (if _ then _ else _ : ℝ) = if _ then _ else _
    by_cases h3 : Z (pr K w q g) ∈ Near (b n)
    · rw [ite_eq_left h3, ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right h3]
      refine e2 (φ n) fun x hx => ?_
      have h4 : Metric.closedBall (0 : ℂ) (b n) ⊆ dm (Z (pr K w q g)).1 (Z (pr K w q g)).2 := not_not.1 h3
      rw [h2] at h4
      replace h4 : Metric.closedBall (0 : ℂ) (b n) ⊆ dm (Fusion.time (fusedAt K w g q)) (cod (Fusion.time (fusedAt K w g q)) (radialTarget K w q g)) := h4
      rw [dm_cod h1.tq.tame.cset h1.tq.tame.life] at h4
      have hxH : x ∈ H := (φ n).tsupport_subset hx
      have h5 := h4 (mem_closedBall_zero_iff.2 ((dt_small hq hn.1.1 hn.2 hn.1.2.1 hn.1.2.2).1 x hx))
      rw [h1.tq.cell, ← toH_hd hq hxH]
      exact ⟨_, ⟨_, h5, rfl⟩, rfl⟩
  · refine key.congr' ?_
    filter_upwards [hgood] with n hn
    have hSm : MeasurableSet (Z ⁻¹' Near (b n)) := hZm (meas_near _)
    have hhm : Measurable fun x : DiskPair => ENNReal.ofReal ((x.2 (dt hq (φ n)) - f (Z x) (dt hq (φ n))) ^ 2) :=
      ((((LQGMetric.measurable_distOn_apply _).comp measurable_snd).sub ((hcm _).comp hZm)).pow_const 2).ennreal_ofReal
    rw [← lintegral_indicator hSm, ← hL, lintegral_map' (hhm.indicator hSm).aemeasurable hm]
    refine lintegral_congr fun g => ?_
    show _ = ENNReal.ofReal ((g (φ n) - if good n then G n (g, Z (pr K w q g)) else 0) ^ 2)
    rw [ite_eq_left (show good n from hn)]
    show _ = ENNReal.ofReal ((g (φ n) - if Z (pr K w q g) ∈ Near (b n) then _ else _) ^ 2)
    by_cases h3 : Z (pr K w q g) ∈ Near (b n)
    · rw [ite_eq_left h3, indicator_of_mem (show pr K w q g ∈ Z ⁻¹' Near (b n) from h3)]
      show ENNReal.ofReal ((diskTargetField K q g (dt hq (φ n)) - _) ^ 2) = _
      rw [read_half K hq]
      congr 2; ring
    · rw [ite_eq_right h3, indicator_of_notMem (show pr K w q g ∉ Z ⁻¹' Near (b n) from h3), sub_self]
      simp

/-- **The step `FieldStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.fieldStep : FieldStep := field_of oneStep denStep

end IGBlueprint.Lib.N51_1Fin.Krn
