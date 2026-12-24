import IGBlueprint.Lib.N63_5FinBkd
import IGBlueprint.Lib.N50_2FinRad
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N51_1FinKrnSid
import IGBlueprint.Lib.N7_1Field

/-!
# Node 63.5: the radial path as one function of the target and of the field, for each word

`meas_RTw`: it is measurable. `rgd_prod`: for a law of the target on the half-plane, and an independent field of the word, the path to the target is almost surely complete.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (sn sn_mem sn_eq meas_sn meas_dtf)
open IGBlueprint.Lib.N50_2Fin (Rgd rlim meas_rlim tip_rat cont_tip)
open IGBlueprint.Lib.N47_2Fin (Whole)

variable {K : ℝ} {w : Word}

/-! ### The word on the circle -/

/-- The marks of the word on the circle, as functions of the target. -/
def mrk (K : ℝ) (w : Word) : List (ℂ → ℝ × ℝ × ℤ) :=
  ((0, 0) :: w.right).map (fun q u => (2 * (u - ((q.1 : ℝ) : ℂ)).arg, q.2, 0)) ++ [fun _ => (fullTurn, w.balance K, 0)] ++
    ((0, 0) :: w.left).reverse.map (fun q u => (2 * (u - ((q.1 : ℝ) : ℂ)).arg + fullTurn, q.2, 0))

theorem data_mrk (u : ℂ) : (w.circular K u).data = (mrk K w).map fun f => f u := by
  unfold mrk Word.circular
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem meas_loc (x : ℝ) : Measurable fun u : ℂ => 2 * (u - (x : ℂ)).arg :=
  (Complex.measurable_arg.comp (measurable_id.sub_const _)).const_mul 2

theorem mrk_meas : ∀ f ∈ mrk K w, Measurable f := by
  intro f hf
  unfold mrk at hf
  rcases List.mem_append.1 hf with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      exact (meas_loc q.1).prodMk measurable_const
    · rw [List.mem_singleton.1 h]; exact measurable_const
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
    exact ((meas_loc q.1).add_const _).prodMk measurable_const

theorem meas_list {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {M : List (A → B)} (h : ∀ f ∈ M, Measurable f) :
    Measurable fun a => M.map fun f => f a := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
  show Measurable fun a => (M.map fun f => f a)[i]?
  simp only [List.getElem?_map]
  rcases hi : M[i]? with _ | f
  · exact measurable_const
  · exact RMk.measurable_some' (h f (List.mem_of_getElem? hi))

theorem meas_circ (K : ℝ) (w : Word) : Measurable fun u : ℂ => w.circular K u := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.1 ?_
  refine Measurable.prodMk (meas_loc 0) ?_
  show Measurable fun u => (w.circular K u).data
  simp only [data_mrk]
  exact meas_list mrk_meas

theorem sum_get {A : Type} (l : List A) (f : A → ℝ) : ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]; congr 1
  exact (List.ofFn_getElem_eq_map l f)

theorem meas_sum {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {M : List (A → B)} (h : ∀ f ∈ M, Measurable f) {g : B → ℝ} (hg : Measurable g) :
    Measurable fun a => (M.map fun f => g (f a)).sum := by
  induction M with
  | nil => exact measurable_const
  | cons f M ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg.comp (h f List.mem_cons_self)).add (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem meas_const (K : ℝ) (w : Word) : Measurable fun u : ℂ => w.diskConstant K (sn u) := by
  have hm : ContinuousOn (w.mean K) H := by
    have h := (N7_1F.mean_spec K w).1
    exact h.continuousOn
  have h1 : Measurable fun u : ℂ => w.mean K (sn u) :=
    (continuousOn_iff_continuous_domRestrict.1 hm).measurable.comp (meas_sn.subtype_mk (h := sn_mem))
  have h2 : ∀ u, (w.circular K u).harmonic K 0 0 = 0 - (2 * (u - ((0 : ℝ) : ℂ)).arg + ((mrk K w).map fun f => (f u).2.1 * (f u).1).sum / 2) / Real.sqrt K := fun u => by
    unfold CircleWord.harmonic
    simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero, Finset.sum_const_zero]
    congr 2
    have h3 : ∑ i, (w.circular K u).ρ i * (w.circular K u).v i = ((w.circular K u).data.map fun p => p.2.1 * p.1).sum :=
      sum_get (w.circular K u).data fun p => p.2.1 * p.1
    rw [h3, data_mrk, List.map_map]
    rfl
  unfold Word.diskConstant
  simp only [h2]
  have h3 : Measurable fun u => ((mrk K w).map fun f => (f u).2.1 * (f u).1).sum :=
    meas_sum mrk_meas (g := fun p : ℝ × ℝ × ℤ => p.2.1 * p.1) (by fun_prop)
  exact (h1.sub_const _).sub (measurable_const.sub ((((meas_loc 0).comp meas_sn).add ((h3.comp meas_sn).div_const _)).div_const _))

/-! ### The path -/

/-- The path as one function of the target and of the field. -/
def RTw (K : ℝ) (w : Word) (p : ℂ × HField) : Radial :=
  IGBlueprint.jointDisk K 0 ((w.diskConstant K (sn p.1), w.circular K (sn p.1)), diskTargetField K (sn p.1) p.2)

theorem meas_RTw (hK : 0 < K) (w : Word) : Measurable (RTw K w) := by
  have h0 : Measurable (IGBlueprint.jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h2 : Measurable fun p : ℂ × HField => diskTargetField K (sn p.1) p.2 := by
    have h := (meas_dtf K).comp (measurable_swap (α := ℂ) (β := HField))
    exact h
  have h1 : Measurable (Prod.fst : ℂ × HField → ℂ) := measurable_fst
  have h4 := (meas_const K w).comp h1
  have h5 := ((meas_circ K w).comp meas_sn).comp h1
  exact h0.comp ((h4.prodMk h5).prodMk h2)

theorem RTw_eq {v : ℂ} (hv : v ∈ H) (g : HField) : RTw K w (v, g) = N33_1Rep.radialTarget K w v g := by
  unfold RTw
  show IGBlueprint.jointDisk K 0 ((w.diskConstant K (sn v), w.circular K (sn v)), diskTargetField K (sn v) g) = _
  rw [sn_eq hv]; rfl

/-- The measurable set of paths. -/
def rst (N : ℕ) : Set (ℂ × Radial) := {p | (p.2 ∈ N21_3.Cset ∧ p.2.life = ⊤) ∧ (N21_1Pair.radialValidityEvent N p.2 ∧ rlim p.2) ∧ p.2.W 0 = 2 * p.1.arg}

theorem meas_rst (N : ℕ) : MeasurableSet (rst N) := by
  refine MeasurableSet.inter (MeasurableSet.inter (measurable_snd N21_3.measurableSet_Cset)
    ((N21_2Fin.measurable_radlife.comp measurable_snd) (measurableSet_singleton ⊤))) (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_)
  · exact measurable_snd (measurableSet_setOfPred.2 (N21_1Pair.measurable_radialValidityEvent N))
  · exact measurable_snd (measurableSet_setOfPred.2 meas_rlim)
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radW 0).comp measurable_snd) ((Complex.measurable_arg.comp measurable_fst).const_mul 2)

theorem rgd_of' {N : ℕ} {v : ℂ} {r : Radial} (h : (v, r) ∈ rst N) : Rgd v r := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have hA := N40_2Cor.allGen_of_event h2 h1 h3
  have hv := N21_1Pair.radialValidityEvent_valid h1 h3
  refine ⟨⟨h2, hv, ?_, h1.1⟩, hA, h5⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h4 n
  refine ⟨N + 1, fun t ht => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  have hc : ContinuousAt (fun s : ℝ => ‖r.tip s.toNNReal‖) t := ((cont_tip hA).comp continuous_real_toNNReal).norm.continuousAt
  by_contra hlt
  push Not at hlt
  have h6 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), 1 / ((n : ℝ) + 1) < ‖r.tip s.toNNReal‖ :=
    hc.eventually (lt_mem_nhds (by show _ < ‖r.tip (t : ℝ).toNNReal‖; rw [Real.toNNReal_coe]; exact hlt))
  have h7 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), (N : ℝ) < s := lt_mem_nhds (by
    have : ((N + 1 : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    push_cast at this; linarith)
  obtain ⟨_, ⟨q, rfl⟩, s1, s2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty (h6.and h7)
  have h8 := hN q s2.le
  rw [tip_rat hA] at h8
  exact absurd h8 (not_le.2 s1)

/-- For each fixed target almost every path is in the set. -/
theorem rst_ae (h35 : N51_1Fin.Open35_3) (hK : narrow K) (hw : w.branching K) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ g ∂w.field K, (v, RTw K w (v, g)) ∈ rst (mrk K w).length := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hv
  have h2 := N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 (N35_3.circular35 K w hK.1 hw v hv).1.1
  rw [← hL, data_mrk, List.length_map] at h2
  filter_upwards [ae_of_ae_map hm h2, N49_5Fin.whole_ae h35 hK hw hv, N51_1Fin.Krn.tgt_ae h35 hK hw hv] with g b e t
  rw [RTw_eq hv]
  refine ⟨⟨t.tame.cset, t.tame.life⟩, ⟨b, fun n => ?_⟩, t.start⟩
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 e.1.lim) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  refine ⟨N, fun t ht => ?_⟩
  have h4 := hT (t : ℝ).toNNReal (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ((Nat.cast_nonneg N).trans ht)]; exact hN.trans ht))
  rw [dist_zero_right] at h4
  rw [tip_rat e.2.1]; exact h4.le

/-- **The path to a random target is complete.** -/
theorem rgd_prod (h35 : N51_1Fin.Open35_3) (hK : narrow K) (hw : w.branching K) {ν : Measure ℂ} [SFinite ν] (hν : ∀ᵐ v ∂ν, v ∈ H) :
    ∀ᵐ p ∂ν.prod (w.field K), p.1 ∈ H ∧ Rgd p.1 (RTw K w p) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hE : MeasurableSet {p : ℂ × HField | (p.1, RTw K w p) ∈ rst (mrk K w).length} := (measurable_fst.prodMk (meas_RTw hK0 w)) (meas_rst _)
  have h1 : ∀ᵐ p ∂ν.prod (w.field K), (p.1, RTw K w p) ∈ rst (mrk K w).length :=
    (Measure.ae_prod_iff_ae_ae hE).2 (hν.mono fun v hv => rst_ae h35 hK hw hv)
  have h2 : ∀ᵐ p ∂ν.prod (w.field K), p.1 ∈ H := Measure.quasiMeasurePreserving_fst.ae hν
  filter_upwards [h1, h2] with p a b
  exact ⟨b, rgd_of' a⟩

end IGBlueprint.Lib.N63_5Fin
