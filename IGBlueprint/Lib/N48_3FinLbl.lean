import IGBlueprint.Lib.N48_3FinCur
import IGBlueprint.Lib.N48_3FinPth
import IGBlueprint.Lib.ExtWangWuLevelContact
import IGBlueprint.Lib.N48_3FinDrv
import IGBlueprint.Lib.N44_2FinLab

/-!
# Node 48.3, `StageStep`: the labels as observed times

`Good`: the almost sure facts of the reversed graph at one field. `ms`: the good fields as a measurable set.
`toLab`: the times of the labels, with what is read from the pieces up to them, are the observed times `Lab` of node 44.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (pairG)

/-- **A piece up to an earlier label** is a piece of the piece. -/
theorem cut_cut {c : Curve} {p : Sph} {s t : ℝ} (hs : s = c.firstTime {p}) (hs1 : c.run s = p) (h0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    p ∈ (c.part 0 t).trace ∧ (c.part 0 t).through {p} = c.through {p} := by
  have ht0 : 0 < t := h0.trans_lt hst
  have htI : t ∈ unitInterval := ⟨ht0.le, ht1⟩
  have hdI : s / t ∈ unitInterval := ⟨by positivity, (div_le_one ht0).2 hst.le⟩
  have h1 : (c.part 0 t).run (s / t) = p := by rw [part_run c htI hdI, mul_div_cancel₀ _ ht0.ne', hs1]
  refine ⟨⟨s / t, hdI, h1⟩, ?_⟩
  have h2 : (c.part 0 t).firstTime {p} = s / t := by
    refine le_antisymm (N16_1Fin.firstTime_le hdI h1) (N16_1Fin.le_firstTime hdI fun v hv h3 => ?_)
    rw [part_run c htI hv] at h3
    rw [div_le_iff₀ ht0, hs, mul_comm]
    exact N16_1Fin.firstTime_le ⟨mul_nonneg ht0.le hv.1, (mul_le_mul ht1 hv.2 hv.1 zero_le_one).trans (one_mul 1).le⟩ h3
  show (c.part 0 t).part 0 ((c.part 0 t).firstTime {p}) = c.part 0 (c.firstTime {p})
  rw [h2, N1_1.part_part c htI hdI, mul_div_cancel₀ _ ht0.ne', hs]

variable {K : ℝ} {G : HGraph} {z : SeedList} {X : HField → HalfPath} {τ : HField → ℝ≥0 → ℝ} {T : ℕ → HField → ℝ≥0}
  {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace HField)} {W : ℕ → HField → ℝ}

theorem Follows.mem_Ico {a : Curve} {x : HalfPath} {σ : ℝ≥0 → ℝ} (h : Follows a x σ) (t : ℝ≥0) : σ t ∈ Ico (0:ℝ) 1 := h.range ▸ mem_range_self t

local instance : Denumerable ℚ≥0 := Denumerable.ofEncodableOfInfinite _

/-- The almost sure facts at one field. -/
structure Good (K : ℝ) (G : HGraph) (z : SeedList) (X : HField → HalfPath) (τ : HField → ℝ≥0 → ℝ) (T : ℕ → HField → ℝ≥0) (R : ℕ → Curve → ℝ≥0)
    (W : ℕ → HField → ℝ) (g : HField) : Prop where
  fol : Follows (pairG K G g) (X g) (τ g)
  vis : ∀ i, τ g (T i g) = (pairG K G g).firstTime {pt (z i)}
  run : ∀ i, (pairG K G g).run (τ g (T i g)) = pt (z i)
  dv : (pairG K G g).denseVisits z
  mem : ∀ i, W i g ∈ Icc ((X g).edge .left (T i g)) ((X g).edge .right (T i g))
  read : ∀ i, R i (cutAt K G z i g) = T i g

section
variable {R : ℕ → Curve → ℝ≥0} {g : HField}

theorem Good.eta (h : Good K G z X τ T R W g) (i : ℕ) : (X g).η (T i g) = z i :=
  OnePoint.coe_injective ((h.fol.run _).symm.trans (h.run i))

theorem Good.lt_iff (h : Good K G z X τ T R W g) (hz : Function.Injective z) (i j : ℕ) :
    T i g < T j g ↔ i ≠ j ∧ pt (z i) ∈ (cutAt K G z j g).trace := by
  have hc : cutAt K G z j g = (pairG K G g).part 0 (τ g (T j g)) := by rw [h.vis]; rfl
  constructor
  · intro h1
    refine ⟨fun h2 => by subst h2; exact lt_irrefl _ h1, ?_⟩
    rw [hc]
    exact (cut_cut (h.vis i) (h.run i) (h.fol.mem_Ico _).1 (h.fol.mono h1) (h.fol.mem_Ico _).2.le).1
  · rintro ⟨h1, h2⟩
    rw [hc, h.fol.past] at h2
    obtain ⟨_, ⟨t, ht, rfl⟩, h3⟩ := h2
    have h4 : (pairG K G g).run (τ g t) = pt (z i) := (h.fol.run t).trans h3
    have h5 : τ g (T i g) ≤ τ g t := by
      rw [h.vis]; exact N16_1Fin.firstTime_le ⟨(h.fol.mem_Ico t).1, (h.fol.mem_Ico t).2.le⟩ h4
    refine lt_of_le_of_ne ((h.fol.mono.le_iff_le.1 h5).trans ht.2) fun h6 => h1 (hz ?_)
    rw [← h.eta i, h6, h.eta j]

theorem Good.cut (h : Good K G z X τ T R W g) {i j : ℕ} (hij : T i g < T j g) : (cutAt K G z j g).byLabel (z i) = cutAt K G z i g := by
  have hc : cutAt K G z j g = (pairG K G g).part 0 (τ g (T j g)) := by rw [h.vis]; rfl
  rw [hc]
  exact (cut_cut (h.vis i) (h.run i) (h.fol.mem_Ico _).1 (h.fol.mono hij) (h.fol.mem_Ico _).2.le).2

theorem Good.inj (h : Good K G z X τ T R W g) (hz : Function.Injective z) {i j : ℕ} (hij : T i g = T j g) : i = j :=
  hz (by rw [← h.eta i, hij, h.eta j])

end

/-- An enumeration of the nonnegative rational times. -/
def rt (i : ℕ) : ℝ≥0 := ((Denumerable.eqv ℚ≥0).symm i : ℚ≥0)

theorem rt_inj : Function.Injective rt := fun i j h => (Denumerable.eqv ℚ≥0).symm.injective (by unfold rt at h; exact_mod_cast h)
theorem rt_dense {s t : ℝ≥0} (h : s < t) : ∃ i, s < rt i ∧ rt i < t := by
  obtain ⟨r, h1, h2, h3⟩ := (NNReal.lt_iff_exists_rat_btwn s t).1 h
  obtain ⟨r', rfl⟩ : ∃ r' : ℚ≥0, (r' : ℚ) = r := ⟨⟨r, h1⟩, rfl⟩
  refine ⟨Denumerable.eqv ℚ≥0 r', ?_⟩
  have e : rt (Denumerable.eqv ℚ≥0 r') = Real.toNNReal (r' : ℚ) := by
    unfold rt
    rw [Equiv.symm_apply_apply]
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (by exact_mod_cast h1)]
    norm_cast
  rw [e]; exact ⟨h2, h3⟩

/-- **The almost sure facts hold on a measurable set.** -/
theorem exists_good (hd : ∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) (hO : Obs K G z X τ T F)
    (hW : ∀ᵐ g ∂JJ K, ∀ i, W i g ∈ Icc ((X g).edge .left (T i g)) ((X g).edge .right (T i g))) :
    ∃ (R : ℕ → Curve → ℝ≥0) (S : Set HField), (∀ i, Measurable (R i)) ∧ MeasurableSet S ∧ JJ K Sᶜ = 0 ∧ ∀ g ∈ S, Good K G z X τ T R W g := by
  choose R hR hR' using fun i => (hO.time i).2
  have h1 : ∀ᵐ g ∂JJ K, Good K G z X τ T R W g := by
    filter_upwards [hO.path, hd, hW, ae_all_iff.2 hR'] with g a1 a2 a3 a4
    exact ⟨a1.1, a1.2, fun i => by rw [a1.2 i]; exact (N36_2Fin.first_mem (a2.1 i)).2, a2, a3, a4⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  exact ⟨R, Nᶜ, hR, n2.compl, by rwa [compl_compl], fun g hg => not_not.1 fun h => hg (n1 h)⟩

/-! ### The observed times -/

open scoped Classical in
/-- The path, off the good set a fixed path. -/
def Xg (S : Set HField) (X : HField → HalfPath) (g₀ g : HField) : HalfPath := if g ∈ S then X g else X g₀

open scoped Classical in
/-- The times, off the good set the rational times. -/
def Tg (S : Set HField) (T : ℕ → HField → ℝ≥0) (i : ℕ) (g : HField) : ℝ≥0 := if g ∈ S then T i g else rt i

/-- **The labels are observed times.** -/
theorem toLab {R : ℕ → Curve → ℝ≥0} {S : Set HField} (hG : Fill K G) (hz : inHalf z) (hO : Obs K G z X τ T F) (hR : ∀ i, Measurable (R i))
    (hS : MeasurableSet S) (hS0 : JJ K Sᶜ = 0) (hg : ∀ g ∈ S, Good K G z X τ T R W g) {g₀ : HField} (h0 : g₀ ∈ S) :
    N44_2Fin.Lab (JJ K) (fun i => readSigma (JJ K) (cutAt K G z i)) (fun _ => univ) (Tg S T) (Xg S X g₀) := by
  classical
  have hSae : ∀ᵐ g ∂JJ K, g ∈ S := by rw [ae_iff]; exact hS0
  have hcm : ∀ i, Measurable (cutAt K G z i) := fun i => meas_cutAt hG i
  have hSk : ∀ i, MeasurableSet[readSigma (JJ K) (cutAt K G z i)] S := fun i => by
    have := @MeasurableSet.compl _ _ (readSigma (JJ K) (cutAt K G z i)) (N42_1Fin.readSigma_null (F := cutAt K G z i) Sᶜ hS.compl hS0)
    rwa [compl_compl] at this
  have hTe : ∀ i, Tg S T i = fun g => if g ∈ S then R i (cutAt K G z i g) else rt i := fun i => funext fun g => by
    unfold Tg; by_cases h : g ∈ S
    · simp only [h, ite_true]; exact ((hg g h).read i).symm
    · simp only [h, ite_false]
  have hTm : ∀ i, Measurable[readSigma (JJ K) (cutAt K G z i)] (Tg S T i) := fun i => by
    refine N42_1Fin.measurable_readSigma_of (hR i) ?_ (hSae.mono fun g h => by rw [hTe]; exact ite_eq_left h)
    rw [hTe]; exact Measurable.ite hS ((hR i).comp (hcm i)) measurable_const
  refine ⟨fun i => N42_1Fin.readSigma_le _, fun i s hs h => N42_1Fin.readSigma_null s hs h, fun i => @MeasurableSet.univ _ (readSigma _ _), hTm,
    fun i t => ?_, fun i j A hA => ?_, fun g i j _ _ h => ?_, fun g s t hst => ?_, fun g => ?_⟩
  · -- the path up to the label
    rw [indicator_univ]
    intro C hC
    have hlt : MeasurableSet[readSigma (JJ K) (cutAt K G z i)] {g | t < Tg S T i g} := hTm i measurableSet_Ioi
    have h1 : MeasurableSet[readSigma (JJ K) (cutAt K G z i)] ({g | (X g).η t ∈ C} ∩ {g | t < T i g} ∩ S) := by
      obtain ⟨-, h2⟩ := (hO.mem t _).1 (hO.adapted t hC)
      have h3 := N25_1Fin.known_inter (h2 i) (N42_1Fin.mem_readSigma.1 (hSk i)).2
      refine N42_1Fin.mem_readSigma.2 ⟨?_, h3⟩
      have e : {g | (X g).η t ∈ C} ∩ {g | t < T i g} ∩ S = {g | (X g).η t ∈ C} ∩ {g | t < Tg S T i g} ∩ S := by
        ext g; simp only [mem_inter_iff, mem_ofPred_eq]
        refine and_congr_left fun h => ?_
        rw [show Tg S T i g = T i g from ite_eq_left h]
      rw [e]
      exact ((F.le t _ (hO.adapted t hC)).inter (N42_1Fin.readSigma_le _ _ hlt)).inter hS
    have e : (fun g => (Xg S X g₀ g).η (min t (Tg S T i g))) ⁻¹' C =
        ({g | (X g).η t ∈ C} ∩ {g | t < T i g} ∩ S) ∪ ({g | t < Tg S T i g}ᶜ ∩ S ∩ {_g | z i ∈ C}) ∪ (Sᶜ ∩ {_g | (X g₀).η (min t (rt i)) ∈ C}) := by
      ext g
      by_cases h : g ∈ S
      · have e1 : Xg S X g₀ g = X g := ite_eq_left h
        have e2 : Tg S T i g = T i g := ite_eq_left h
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, e1, e2, h, and_true, not_true, false_and, or_false]
        rcases lt_or_ge t (T i g) with h2 | h2
        · rw [min_eq_left h2.le]; simp [h2]
        · rw [min_eq_right h2, (hg g h).eta i]; simp [not_lt.2 h2]
      · have e1 : Xg S X g₀ g = X g₀ := ite_eq_right h
        have e2 : Tg S T i g = rt i := ite_eq_right h
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, e1, e2, h, and_false, false_and, false_or, not_false_eq_true, true_and]
    rw [e]
    refine @MeasurableSet.union _ (readSigma _ _) _ _ (@MeasurableSet.union _ (readSigma _ _) _ _ h1 (@MeasurableSet.inter _ (readSigma _ _) _ _
      (@MeasurableSet.inter _ (readSigma _ _) _ _ (@MeasurableSet.compl _ _ (readSigma _ _) hlt) (hSk i)) ?_))
      (@MeasurableSet.inter _ (readSigma _ _) _ _ (@MeasurableSet.compl _ _ (readSigma _ _) (hSk i)) ?_)
    · exact @MeasurableSet.const _ (readSigma _ _) _
    · exact @MeasurableSet.const _ (readSigma _ _) _
  · -- earlier labels
    obtain ⟨h1, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hA
    have hb : Measurable fun c : Curve => c.byLabel (z i) := N37_3.measurable_through isClosed_singleton
    have hd : MeasurableSet {c : Curve | pt (z i) ∈ c.trace} := by
      exact ExtWangWuLevel.measurableSet_mem_trace_pair.preimage (measurable_const.prodMk measurable_id)
    refine N22_1Fin.mem_readSigma.2 ⟨(h1.inter .univ).inter (MeasurableSet.univ.inter (measurableSet_lt ((hTm i).mono (N42_1Fin.readSigma_le _) le_rfl)
      ((hTm j).mono (N42_1Fin.readSigma_le _) le_rfl))), ((fun c : Curve => c.byLabel (z i)) ⁻¹' C) ∩ ({c | pt (z i) ∈ c.trace} ∩ {_c | i ≠ j}),
      (hb hC).inter (hd.inter (.const _)), ?_⟩
    filter_upwards [h2, hSae] with g a1 a2
    have e1 : ∀ i, Tg S T i g = T i g := fun i => ite_eq_left a2
    simp only [mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq, mem_preimage, e1, a1]
    have h3 := (hg g a2).lt_iff hz.2 i j
    constructor
    · rintro ⟨h4, h5⟩
      rw [(hg g a2).cut h5]; exact ⟨h4, (h3.1 h5).2, (h3.1 h5).1⟩
    · rintro ⟨h4, h5, h6⟩
      have h7 := h3.2 ⟨h6, h5⟩
      rw [(hg g a2).cut h7] at h4; exact ⟨h4, h7⟩
  · by_cases hs : g ∈ S
    · rw [show Tg S T i g = T i g from ite_eq_left hs, show Tg S T j g = T j g from ite_eq_left hs] at h
      exact (hg g hs).inj hz.2 h
    · rw [show Tg S T i g = rt i from ite_eq_right hs, show Tg S T j g = rt j from ite_eq_right hs] at h
      exact rt_inj h
  · by_cases hs : g ∈ S
    · obtain ⟨i, h1, h2⟩ := times_dense (T := fun i => T i g) (hg g hs).fol (hg g hs).vis (hg g hs).dv s t hst
      refine ⟨i, mem_univ _, ?_⟩
      rw [show Tg S T i g = T i g from ite_eq_left hs]; exact ⟨h1, h2⟩
    · obtain ⟨i, h1, h2⟩ := rt_dense hst
      refine ⟨i, mem_univ _, ?_⟩
      rw [show Tg S T i g = rt i from ite_eq_right hs]; exact ⟨h1, h2⟩
  · by_cases hs : g ∈ S
    · rw [show Xg S X g₀ g = X g from ite_eq_left hs]; exact (hg g hs).fol.valid
    · rw [show Xg S X g₀ g = X g₀ from ite_eq_right hs]; exact (hg g₀ h0).fol.valid

end IGBlueprint.Lib.N48_3Fin
