import IGBlueprint.Lib.N40_4FinSvw

/-!
# Node 40.4: the residual given the two walls and the past of the switched ray

`run_residual`: given the walls and the ray of a plan up to a fixed time `q`, the field of the sector is a harmonic function
off all three paths plus a free field with zero boundary values there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode rayDecode_rayCode good_absolute StopData Pit nearTest mass_nearTest)
open IGBlueprint.StrictPlan (run)

/-! ### The complement of countably many coded paths -/

section Off
variable {ι : Type}

/-- The complement of coded paths. -/
def offL (c : ι → RayPath) : Set ℂ := (closure (insert 0 (⋃ i, range (rayDecode (c i)).η)))ᶜ

theorem subset_offL {K : Set ℂ} (hK : IsCompact K) (hn : K.Nonempty) (c : ι → RayPath) : K ⊆ offL c ↔
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ infDist 0 K ∧ ∀ i, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode (c i)).η q) K := by
  set S := insert 0 (⋃ i, range (rayDecode (c i)).η) with hS
  have hd : Continuous fun z : ℂ => infDist z K := continuous_infDist_pt K
  constructor
  · intro h
    have h1 : Disjoint K (closure S) := disjoint_left.2 fun z hz hz' => h hz hz'
    obtain ⟨δ, hδ, h2⟩ := h1.exists_thickenings hK isClosed_closure
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hδ
    have key : ∀ z ∈ S, 1 / ((n : ℝ) + 1) ≤ infDist z K := fun z hz => by
      by_contra h3
      have h4 : z ∈ thickening δ K := (mem_thickening_iff_infDist_lt hn).2 ((not_le.1 h3).trans hn')
      exact disjoint_left.1 h2 h4 (self_subset_thickening hδ _ (subset_closure hz))
    exact ⟨n, key 0 (mem_insert _ _), fun i q => key _ (mem_insert_of_mem _ (mem_iUnion.2 ⟨i, q, rfl⟩))⟩
  · rintro ⟨n, h0, h1⟩ z hz hz'
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hcl : IsClosed {w : ℂ | 1 / ((n : ℝ) + 1) ≤ infDist w K} := isClosed_le continuous_const hd
    have hsub : S ⊆ {w : ℂ | 1 / ((n : ℝ) + 1) ≤ infDist w K} := by
      rintro w (rfl | hw)
      · exact h0
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hw
        exact Rat.denseRange_cast.induction_on (p := fun s => 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode (c i)).η s) K) s
          (hcl.preimage (rayDecode_good (c i)).2.1) (h1 i)
    have h2 := closure_minimal hsub hcl hz'
    rw [mem_ofPred_eq, infDist_zero_of_mem hz] at h2
    linarith

theorem measurable_gcL [Countable ι] (f : ℂ → ℝ) : Measurable fun c : ι → RayPath => greenCov (offL c) f f := by
  refine N21_2Fin.measurable_greenCov_open (fun c => isClosed_closure.isOpen_compl) (fun K hK => ?_) f f
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp
  have e : {c : ι → RayPath | K ⊆ offL c} = ⋃ n : ℕ, ({_c | 1 / ((n : ℝ) + 1) ≤ infDist 0 K} ∩ ⋂ i, ⋂ q : ℚ,
      {c | 1 / ((n : ℝ) + 1) ≤ infDist ((rayDecode (c i)).η q) K}) := by
    ext c
    rw [mem_ofPred_eq, subset_offL hK hn]
    simp
  change MeasurableSet {c : ι → RayPath | K ⊆ offL c}
  rw [e]
  have hm : Measurable fun z : ℂ => infDist z K := (continuous_infDist_pt K).measurable
  refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_)
  exact measurableSet_le measurable_const (hm.comp ((N22_1Fin.measurable_rayη (q : ℝ)).comp
    (measurable_rayDecode.comp (measurable_pi_apply i))))

end Off

/-- The coded paths in the record. -/
def cds (z : Walls × RayPath) : Option (Bool × ℕ) → RayPath
  | none => z.2
  | some (true, n) => rayCode (z.1.1 n)
  | some (false, n) => rayCode (z.1.2 n)

theorem measurable_cds : Measurable cds := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with _ | ⟨_ | _, n⟩
  · exact measurable_snd
  · exact measurable_rayCode.comp ((measurable_pi_apply n).comp (measurable_snd.comp measurable_fst))
  · exact measurable_rayCode.comp ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst))

theorem range_pieces {c : PlaneRay} (h : Thr c) : (⋃ n, range (rayDecode (rayCode (c.sequence n))).η) = range c.η := by
  have e : ∀ n, rayDecode (rayCode (c.sequence n)) = c.sequence n := fun n => rayDecode_rayCode (good_absolute h.st.1 _)
  ext z
  simp only [e, mem_iUnion]
  constructor
  · rintro ⟨n, s, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := full_unbounded h s
    exact ⟨n, s, congrArg c.η (min_eq_right (hn n le_rfl).le)⟩

theorem closed_off3 {a b c : PlaneRay} {q : ℝ} (ha : IsClosed (insert 0 (range a.η))) (hb : IsClosed (insert 0 (range b.η)))
    (hc : c.generated) : IsClosed (off3 a b c q)ᶜ := by
  unfold off3; rw [compl_compl]
  exact (ha.union hb).union (N24_3Fin.hull_trace (hc q) (le_refl q)).comp.isClosed

theorem offL_eq {a b c : PlaneRay} (ha : Thr a) (hb : Thr b) (hc : Thr c) {q : ℝ} (ha' : IsClosed (insert 0 (range a.η)))
    (hb' : IsClosed (insert 0 (range b.η))) : offL (cds ((a.sequence, b.sequence), rayCode (c.absolute q))) = off3 a b c q := by
  have h1 : range (c.absolute q).η = c.η '' Iic q := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨min q s, min_le_left q s, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, congrArg c.η (min_eq_right hs)⟩
  have e : insert 0 (⋃ i, range (rayDecode (cds ((a.sequence, b.sequence), rayCode (c.absolute q)) i)).η) = (off3 a b c q)ᶜ := by
    unfold off3; rw [compl_compl, iUnion_option]
    have e1 : (⋃ i : Bool × ℕ, range (rayDecode (cds ((a.sequence, b.sequence), rayCode (c.absolute q)) (some i))).η) =
        range a.η ∪ range b.η := by
      refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (range_pieces ha) (range_pieces hb))
      ext z
      simp only [mem_iUnion, mem_union, Prod.exists, Bool.exists_bool]
      exact or_comm
    rw [e1]
    show insert 0 (range (rayDecode (rayCode (c.absolute q))).η ∪ (range a.η ∪ range b.η)) = _
    rw [rayDecode_rayCode (good_absolute hc.st.1 q), h1]
    unfold PlaneRay.trace
    ext z; simp only [mem_insert_iff, mem_union]; tauto
  unfold offL
  rw [e, (closed_off3 ha' hb' hc.gen).closure_eq, compl_compl]

/-! ### The residual -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {γ : Ω → Fin 3 → Ray} {a b c : Ω → PlaneRay} {i : Ω → ℤ}

theorem Tri.shut (T : Tri P p γ a b c i) : ∀ᵐ x ∂P, Thr (a x) ∧ Thr (b x) ∧ IsClosed (insert 0 (range (a x).η)) ∧
    IsClosed (insert 0 (range (b x).η)) := by
  filter_upwards [T.na, T.nb] with x h1 ⟨d, m, h2, h3, h4⟩
  have k := slit_compl_closed h3 h4
  refine ⟨thr_of_nice h1.1, ?_, slit_compl_closed h1.1 h1.2, by rw [h2]; exact k⟩
  rw [h2]; exact thr_add (thr_of_nice h3) m

theorem Tri.offL (T : Tri P p γ a b c i) (q : ℝ) : ∀ᵐ x ∂P, offL (cds (trc a b c q x)) = off3 (a x) (b x) (c x) q := by
  filter_upwards [T.shut, T.fc] with x ⟨h1, h2, h3, h4⟩ h5
  exact offL_eq h1 h2 h5 h3 h4

theorem Tri.gc_known (T : Tri P p γ a b c i) (q : ℝ) (φ : ℂ → ℝ) :
    AEStronglyMeasurable[readSigma P (trc a b c q)] (fun x => greenCov (off3 (a x) (b x) (c x) q) φ φ) P := by
  refine (aesm_read (T.aem_trc q) ((measurable_gcL φ).comp measurable_cds)).congr ?_
  filter_upwards [T.offL q] with x hx
  show greenCov (N40_4Fin.offL _) φ φ = _
  rw [hx]

theorem Tri.pit (T : Tri P p γ a b c i) (q : ℝ) (h0 : ∀ᵐ x ∂P, volume (range (a x).η) = 0 ∧ volume (range (b x).η) = 0) :
    ∀ᵐ x ∂P, Pit (off3 (a x) (b x) (c x) q) := by
  filter_upwards [T.na, T.nb, T.shut, T.fc, h0] with x h1 ⟨d, m, h2, h3, h4⟩ h5 h6 h7
  have hT := N24_3Fin.hull_trace (h6.gen q) (le_refl q)
  have e1 : (off3 (a x) (b x) (c x) q)ᶜ = insert 0 (range (a x).η) ∪ insert 0 (range (b x).η) ∪ (c x).trace q := compl_compl _
  have hc1 := slit_compl_connected h1.1 h1.2
  have hc2 : IsConnected (insert 0 (range (b x).η)) := by
    have k := slit_compl_connected h3 h4
    rw [h2]; exact k
  refine ⟨closed_off3 h5.2.2.1 h5.2.2.2 h6.gen, ?_, ?_, ⟨(a x).η 0, ?_, h1.2.ne 0⟩, ?_⟩
  · rw [e1]
    exact (hc1.union ⟨0, mem_insert _ _, mem_insert _ _⟩ hc2).union ⟨0, .inl (mem_insert _ _), mem_insert _ _⟩ hT.conn
  · rw [e1]; exact .inl (.inl (mem_insert _ _))
  · rw [e1]; exact .inl (.inl (.inr (mem_range_self 0)))
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h8 : ((c x).trace q)ᶜ ⊆ insert 0 (range (a x).η) ∪ insert 0 (range (b x).η) := fun z hz => by
    have : z ∈ (off3 (a x) (b x) (c x) q)ᶜ := by rw [hne]; exact fun h => h
    rw [e1] at this
    exact this.resolve_right hz
  have h9 : volume ((c x).trace q)ᶜ = 0 := by
    refine measure_mono_null h8 (measure_union_null ?_ ?_)
    · rw [insert_eq]; exact measure_union_null (measure_singleton 0) h7.1
    · rw [insert_eq]; exact measure_union_null (measure_singleton 0) h7.2
  have h10 := (hT.comp.isClosed.isOpen_compl.measure_eq_zero_iff volume).1 h9
  have h11 : (univ : Set ℂ) = (c x).trace q := (compl_empty_iff.1 h10).symm
  exact NoncompactSpace.noncompact_univ (h11 ▸ hT.comp)

end IGBlueprint.Lib.N40_4Fin
