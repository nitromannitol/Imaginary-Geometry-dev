import IGBlueprint.Lib.N27_3FinPairDef

/-!
# Node 27.3, piece K2: the past and the chart at the tip, read from a record

`arc`: the past of a record with continuous coordinates; its closure is the past if the ray is geometric
(`closure_arc`), and it is measurable in the record (`meas_arc`). `exists_bank`: the chart at the tip is
measurable in the record at every point. `bkChart_bank`: it is a chart at the boundary of every set which
does not meet the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K2

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (F E Hull mapOf hull_trace mapOf_trace mem_punc norm_E E_ne E_cont E_diff E_eq
  capOf_trace)
open IGBlueprint.Lib.N22_1Fin (Good measurableSet_good measurable_rayU measurable_rayX measurable_rayη
  measurable_planeRay_of good_absolute)

/-! ### Measurable coordinates of a record -/

/-- Records with continuous coordinates. -/
def GoodR : Set Rcd := {r | r.2 ∈ Good}

theorem meas_goodR : MeasurableSet GoodR := measurable_snd measurableSet_good

theorem meas_ite {α : Type} [MeasurableSpace α] {f : Rcd → α} (d : α)
    (h : Measurable fun r : GoodR => f r.1) :
    Measurable (open Classical in fun r => if r ∈ GoodR then f r else d) := by
  classical
  exact Measurable.dite (s := GoodR) (f := fun r : GoodR => f r.1) (g := fun _ => d) h
    measurable_const meas_goodR

/-- A coordinate of the ray at a time which depends on the record. -/
theorem meas_at {β : Type} [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {u : PlaneRay → ℝ → β}
    (hc : ∀ e ∈ Good, Continuous (u e)) (hm : ∀ t, Measurable fun e : PlaneRay => u e t)
    {τ : GoodR → ℝ} (hτ : Measurable τ) : Measurable fun r : GoodR => u r.1.2 (τ r) := by
  have hj : Measurable (Function.uncurry fun (t : ℝ) (r : GoodR) => u r.1.2 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun r => hc r.1.2 r.2)
      (fun t => (hm t).comp (measurable_snd.comp measurable_subtype_coe))
  exact hj.comp (hτ.prodMk measurable_id)

open Classical in
/-- The ray which stands still after the time of the record. -/
def absR (r : Rcd) : PlaneRay := if r ∈ GoodR then r.2.absolute r.1 else default

theorem absR_eq {r : Rcd} (h : r ∈ GoodR) : absR r = r.2.absolute r.1 := ite_eq_left h

theorem absR_good {r : Rcd} (h : r ∈ GoodR) : absR r ∈ Good := by
  rw [absR_eq h]; exact good_absolute h _

open Classical in
theorem meas_absR : Measurable absR := by
  have hT : ∀ t, Measurable fun r : GoodR => min r.1.1 t := fun t =>
    (measurable_fst.comp measurable_subtype_coe).min measurable_const
  refine meas_ite default (measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_)
  · exact meas_at (u := fun e => e.U) (fun e he => he.1) measurable_rayU (hT t)
  · exact meas_at (u := fun e => e.X) (fun e he => he.2.2) measurable_rayX (hT t)
  · exact meas_at (u := fun e => e.η) (fun e he => he.2.1) measurable_rayη (hT t)
  · have : (fun r : GoodR => decide (Continuous (r.1.2.absolute r.1.1).U ∧
        Continuous (r.1.2.absolute r.1.1).η)) = fun _ => true :=
      funext fun r => decide_eq_true ⟨(good_absolute r.2 _).1, (good_absolute r.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun r : GoodR => decide (Continuous (r.1.2.absolute r.1.1).X)) = fun _ => true :=
      funext fun r => decide_eq_true (good_absolute r.2 _).2.2
    rw [this]; exact measurable_const

open Classical in
/-- The driver at the time of the record. -/
def drv (r : Rcd) : ℝ := if r ∈ GoodR then r.2.U r.1 else 0

theorem meas_drv : Measurable drv :=
  meas_ite 0 (meas_at (u := fun e => e.U) (fun _ he => he.1) measurable_rayU
    (measurable_fst.comp measurable_subtype_coe))

/-! ### The past as a random set -/

open Classical in
/-- The past without the starting point. -/
def arc (z : ℂ) (r : Rcd) : Set ℂ := if r ∈ GoodR then range fun u => (absR r).η u + z else ∅

theorem arc_eq {z : ℂ} {r : Rcd} (h : r ∈ GoodR) : arc z r = range fun u => (absR r).η u + z :=
  ite_eq_left h

theorem isPreconnected_arc (z : ℂ) (r : Rcd) : IsPreconnected (arc z r) := by
  by_cases h : r ∈ GoodR
  · rw [arc_eq h]
    exact isPreconnected_range ((absR_good h).2.1.add continuous_const)
  · rw [arc, ite_eq_right h]; exact isPreconnected_empty

theorem meas_arc (z : ℂ) {C : Set ℂ} (hC : IsCompact C) : MeasurableSet {r | Disjoint C (arc z r)} := by
  have hV : IsOpen ((fun w => w + z) ⁻¹' C)ᶜ :=
    (hC.isClosed.preimage (continuous_id.add continuous_const)).isOpen_compl
  have he : {r | Disjoint C (arc z r)} = GoodRᶜ ∪ (absR ⁻¹' N24_3Fin.leftSet ⟨_, hV⟩)ᶜ := by
    ext r
    by_cases h : r ∈ GoodR
    · have h1 : absR r ∈ N24_3Fin.leftSet ⟨_, hV⟩ ↔ ∃ u, (absR r).η u + z ∈ C := by
        constructor
        · rintro ⟨-, u, hu⟩
          exact ⟨u, not_not.1 hu⟩
        · rintro ⟨u, hu⟩
          exact ⟨absR_good h, u, not_not.2 hu⟩
      simp only [mem_union, mem_compl_iff, h, not_true, false_or, mem_preimage, h1, mem_ofPred_eq, arc_eq h,
        disjoint_right, mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_exists]
    · simp only [mem_union, mem_compl_iff, h, not_false_iff, true_or, iff_true, mem_ofPred_eq]
      rw [arc, ite_eq_right h]; exact disjoint_empty _
  rw [he]
  exact meas_goodR.compl.union (meas_absR (N24_3Fin.leftSet_meas _)).compl

theorem isClosed_hul {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) : IsClosed (hul z r) :=
  ((hull_trace hg le_rfl).comp.image (continuous_id.add continuous_const)).isClosed

theorem closure_arc {z : ℂ} {r : Rcd} (h : r ∈ GoodR) (hg : r.2.geometricTo r.1) :
    closure (arc z r) = hul z r := by
  rw [arc_eq h, absR_eq h]
  refine Subset.antisymm (closure_minimal ?_ (isClosed_hul hg)) ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, mem_insert_of_mem _ ⟨min r.1 u, mem_Iic.2 (min_le_left _ _), rfl⟩, rfl⟩
  · rintro _ ⟨w, rfl | ⟨u, hu, rfl⟩, rfl⟩
    · have h1 : Tendsto (fun u => (r.2.absolute r.1).η u + z) atBot (𝓝 (0 + z)) := by
        refine Tendsto.add_const z (hg.1.congr' ?_)
        filter_upwards [eventually_le_atBot r.1] with u hu
        show _ = r.2.η (min r.1 u)
        rw [min_eq_right hu]
      exact mem_closure_of_tendsto h1 (Eventually.of_forall fun u => mem_range_self u)
    · refine subset_closure ⟨u, ?_⟩
      show r.2.η (min r.1 u) + z = _
      rw [min_eq_right hu]

/-! ### The chart at the tip -/

section Hull

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The past as a point of the space of compact sets. -/
def hullR (r : Rcd) : NonemptyCompacts ℂ :=
  limUnder atTop fun n : ℕ => N21_3.finNC fun i : Fin (n + 1) =>
    (absR r).η ((((Encodable.decode (α := ℚ) (i : ℕ)).getD 0 : ℚ)) : ℝ)

theorem meas_hullR : Measurable hullR :=
  (StronglyMeasurable.limUnder fun _ => ((N21_3.continuous_finNC _).measurable.comp
    (measurable_pi_iff.2 fun _ => (measurable_rayη _).comp meas_absR)).stronglyMeasurable).measurable

theorem coe_hullR {r : Rcd} (h : r ∈ GoodR) (hg : r.2.geometricTo r.1) :
    (hullR r : Set ℂ) = r.2.trace r.1 := by
  have hgood : N21_3.GoodRay r.2 := ⟨h.2.1, hg.1⟩
  have he : (fun n : ℕ => N21_3.finNC fun i : Fin (n + 1) =>
      (absR r).η ((((Encodable.decode (α := ℚ) (i : ℕ)).getD 0 : ℚ)) : ℝ)) = N21_3.gridNC r.2 r.1 := by
    funext n
    refine congrArg N21_3.finNC (funext fun i => ?_)
    rw [absR_eq h]
    exact congrArg r.2.η (min_comm _ _)
  have h1 : hullR r = N21_3.hullNC r.2 r.1 := by
    unfold hullR
    rw [he]; exact (N21_3.tendsto_gridNC hgood r.1).limUnder_eq
  rw [h1, N21_3.coe_hullNC hgood, (hull_trace hg le_rfl).comp.isClosed.closure_eq]

/-- Compact sets with a normalized exterior map. -/
def HS : Set (NonemptyCompacts ℂ) :=
  {K | (0 : ℂ) ∈ (K : Set ℂ) ∧ ∃ s, reciprocalDisk (K : Set ℂ) s (mapOf (K : Set ℂ))}

/-- One function reads the exterior charts of all hulls. -/
theorem exists_chart_read : ∃ ψ : NonemptyCompacts ℂ × ℂ → ℂ, Measurable ψ ∧
    ∀ q ∈ HS ×ˢ ball (0 : ℂ) 1, ψ q = N21_3.recipChart (mapOf (q.1 : Set ℂ)) q.2 := by
  refine N21_3.exists_measurable_eqOn (S := HS ×ˢ ball (0 : ℂ) 1)
    (φ := fun q => N21_3.recipChart (mapOf (q.1 : Set ℂ)) q.2) fun q hq L hL hLt => ?_
  have h1 : Tendsto (fun n => (L n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hLt
  have h2 : Tendsto (fun n => (L n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hLt
  choose t ht using fun n => (hL n).1.2
  obtain ⟨t₀, ht₀⟩ := hq.1.2
  have hloc := N21_3.tendstoLocallyUniformlyOn_recipChart ht ht₀
    (fun n => (hL n).1.1) hq.1.1 q.1.isCompact (N21_3.hConv_of_tendsto h1)
  exact hloc.tendsto_comp ((N21_3.differentiableOn_recipChart ht₀ hq.1.1).continuousOn _ hq.2) hq.2
    (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun n => (hL n).2⟩)

end Hull

theorem E_punc {u : ℂ} (hu : u ∈ H) (x : ℝ) : E (u - x) ∈ (N21_3.puncDisc : Set ℂ) := by
  refine mem_punc.2 ⟨?_, E_ne _⟩
  rw [norm_E, Real.exp_lt_one_iff, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact neg_lt_zero.2 hu

/-- **The chart at the tip is measurable in the record.** -/
theorem exists_bank (z : ℂ) {u : ℂ} (hu : u ∈ H) : ∃ b : Rcd → ℂ, Measurable b ∧
    ∀ r ∈ GoodR, r.2.geometricTo r.1 → b r = N27_3Fin.bank z r u := by
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := exists_chart_read
  refine ⟨fun r => (ψ (hullR r, E (u - (drv r : ℂ))))⁻¹ + z, ?_, fun r hr hg => ?_⟩
  · refine ((hψ.comp (meas_hullR.prodMk ?_)).inv).add_const z
    exact E_cont.measurable.comp (measurable_const.sub (Complex.measurable_ofReal.comp meas_drv))
  · have hK := coe_hullR hr hg
    have hH := hull_trace hg le_rfl
    have hw := E_punc hu (r.2.U r.1)
    have hd : drv r = r.2.U r.1 := ite_eq_left hr
    have h1 := hψe (hullR r, E (u - (r.2.U r.1 : ℂ)))
      ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, hw.1⟩
    beta_reduce
    rw [hd, h1, hK, N21_3.recipChart_eq hH.spec hw, inv_inv]
    rfl

/-- The chart at the tip near a real point. -/
theorem bank_tendsto {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) (t : ℝ) :
    Tendsto (N27_3Fin.bank z r) (𝓝[H] (t : ℂ)) (𝓝 (F (r.2.trace r.1) (E ((t : ℂ) - (r.2.U r.1 : ℂ))) + z)) := by
  have hH := hull_trace hg le_rfl
  have hn : ‖E ((t : ℂ) - (r.2.U r.1 : ℂ))‖ = 1 := by rw [norm_E]; simp
  refine Tendsto.add_const z ?_
  refine (hH.F_cont _ ⟨mem_closedBall_zero_iff.2 hn.le, E_ne _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((E_cont.comp (continuous_id.sub continuous_const)).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have h1 := mem_punc.1 (E_punc hu (r.2.U r.1))
    exact ⟨mem_closedBall_zero_iff.2 h1.1.le, h1.2⟩

theorem bank_real_mem {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) (t : ℝ) :
    F (r.2.trace r.1) (E ((t : ℂ) - (r.2.U r.1 : ℂ))) + z ∈ hul z r :=
  ⟨_, (hull_trace hg le_rfl).F_circle (by rw [norm_E]; simp), rfl⟩

theorem bank_tip {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) :
    F (r.2.trace r.1) (E (((0 : ℝ) : ℂ) - (r.2.U r.1 : ℂ))) + z = tipOf z r := by
  have hH := hull_trace hg le_rfl
  have h1 := (hg.2.2.2 r.1 le_rfl).2.1.2
  have h2 : E (((0 : ℝ) : ℂ) - (r.2.U r.1 : ℂ)) = cis (r.2.w r.1) := by
    rw [N29_6Fin.cis_w, ← N24_3Fin.E_ofReal]; congr 1; push_cast; ring
  have hn : ‖cis (r.2.w r.1)‖ = 1 := N27_1Fin.norm_cis _
  have h0 : cis (r.2.w r.1) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have h3 := hH.mapOf_eq hn.le h0
  rw [mapOf_trace hg le_rfl] at h3
  rw [h2]
  show _ + z = r.2.η r.1 + z
  congr 1
  exact OnePoint.coe_injective (h3.symm.trans h1)

/-- **The chart at the tip is a boundary chart of every set off the past.** -/
theorem bkChart_bank {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) {Ω : Set ℂ} (hΩ : Disjoint Ω (hul z r))
    {δ : ℝ} (hδ : 0 < δ) (hm : MapsTo (N27_3Fin.bank z r) (H ∩ ball 0 δ) Ω) :
    BkChart Ω (N27_3Fin.bank z r) 0 (min δ 1) (tipOf z r) := by
  have hH := hull_trace hg le_rfl
  refine ⟨lt_min hδ one_pos, ?_, ?_, ?_, fun t _ L hL hLc => ?_, ?_⟩
  · have h1 : DifferentiableOn ℂ (fun u : ℂ => E (u - (r.2.U r.1 : ℂ))) H :=
      (E_diff.comp (differentiable_id.sub_const _)).differentiableOn
    exact ((hH.F_diff.comp h1 fun u hu => E_punc hu _).add_const z).mono inter_subset_left
  · intro u hu v hv h
    have h1 := hH.F_inj (E_punc hu.1 _) (E_punc hv.1 _) (add_right_cancel h)
    obtain ⟨n, hn⟩ := E_eq h1
    have h2 : u = v + n * (2 * π) := by linear_combination hn
    have h3 : dist u v < 2 := by
      have h4 := (dist_triangle_right u v ((0 : ℝ) : ℂ)).trans_lt (add_lt_add
        (hu.2.trans_le (min_le_right δ 1)) (hv.2.trans_le (min_le_right δ 1)))
      linarith
    have h5 : dist u v = |(n : ℝ)| * (2 * π) := by
      rw [h2, dist_eq_norm, add_sub_cancel_left,
        show ((n : ℂ) * (2 * π)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : n = 0 := by
      by_contra h7
      have h8 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h7
      nlinarith [Real.pi_gt_three]
    rw [h2, h6]; simp
  · rw [Complex.ofReal_zero]
    exact hm.mono_left (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)))
  · refine (bank_tendsto hg t).eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
    exact disjoint_left.1 hΩ (hL h) (bank_real_mem hg t)
  · have := bank_tendsto (z := z) hg 0
    rwa [bank_tip hg] at this

end IGBlueprint.Lib.N27_3K2
