import IGBlueprint.Lib.N30_3FinTdA

/-!
# Node 30.3, `TiltDown`: plates are read from the records

`exists_fw`: windows which exhaust the flat set of `v` around each seed. `rd_hit`: the event that `v` is a
plate on all observed sets of a prolonged run is read from its record. `hit_snoc`: one more request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinTd

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv LQGMetric
  LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {n m k : ℕ}

/-- Windows which exhaust the flat set around the seeds. -/
theorem exists_fw {U : Window} {z : Fin n → ℂ} {v : ℂ → ℝ} (hz : ∀ l, z l ∈ Flat v)
    (hzU : ∀ l, z l ∈ points U) :
    ∃ W : ℕ → Fin n → Window, (∀ k l, exitWindow (W k l) (around U (z l))) ∧
      (∀ k l, (· + z l) '' closure (points (W k l)) ⊆ Flat v) ∧
      ∀ (p : Seed) (g : Fin n → Ray), (∀ i, Rg p (around U (z i)) (g i)) → ∀ (l : Fin n) (c : RayCut),
        c ≠ .full → c.valid (around U (z l)) (g l) →
          (c.pointsSeen U (z l) (g l) ⊆ Flat v ↔ ∃ k, c = .seed ∨ tcv c < ex U z W g l k) := by
  choose W hW using fun l => exists_wins (O := flatW v U) (z := z l) ⟨hz l, hzU l⟩
  have hO : flatW v U ≤ U := fun w hw => hw.2
  have hin : ∀ l k, insideCompactly (W l k) (around U (z l)) := fun l k =>
    inside_around hO ((hW l).cpt k) ((hW l).sub k)
  have hE : ∀ l k, exitWindow (W l k) (around U (z l)) := fun l k => ⟨(hW l).zero k, (hW l).conn k, hin l k⟩
  refine ⟨fun k l => W l k, fun k l => hE l k, ?_, fun p g hg l c hc hv => ?_⟩
  · rintro k l _ ⟨w, hw, rfl⟩
    exact ((hW l).sub k w hw).1
  · cases c with
    | full => exact absurd rfl hc
    | seed => exact ⟨fun _ => ⟨0, Or.inl rfl⟩, fun _ => singleton_subset_iff.2 (hz l)⟩
    | cut t =>
      have h1 := seen_sub (hg l) (hzU l) hv
      have h2 : (RayCut.cut t).pointsSeen U (z l) (g l) ⊆ Flat v ↔
          (Ray.front U (z l) (g l) t).finiteTrace ⊆ points (flatW v U) :=
        ⟨fun h w hw => ⟨h hw, h1 hw⟩, fun h w hw => (h hw).1⟩
      rw [h2, (hg l).front_sub_iff (hW l) (hin l) hv]
      refine exists_congr fun k => ?_
      rw [xt_eq (hg l) (hE l k)]
      simp [tcv, ex]

/-! ### Prefixes -/

theorem pre_eq {s : Schedule n m} {s' : Schedule n k} (h : (List.ofFn s).IsPrefix (List.ofFn s')) :
    ∃ hmk : m ≤ k, ∀ i, s i = s' (Fin.castLE hmk i) := by
  have hl : m ≤ k := by simpa using h.length_le
  refine ⟨hl, fun i => ?_⟩
  have h1 := h.getElem (i := i) (by simp)
  simp only [List.getElem_ofFn] at h1
  exact h1

theorem pre_of {s : Schedule n m} {s' : Schedule n k} (hmk : m ≤ k)
    (h : ∀ i, s i = s' (Fin.castLE hmk i)) : (List.ofFn s).IsPrefix (List.ofFn s') := by
  refine List.prefix_iff_getElem.2 ⟨by simpa using hmk, fun i hi => ?_⟩
  have hi' : i < m := by simpa using hi
  simpa using h ⟨i, hi'⟩

variable {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}
  {ρ : SurveyRun d k Ω} {v : ℂ → ℝ} {a : Charges m}

theorem ae_rg (hs : d.samples P r.h r.γ) (h : Ext P r ρ) :
    ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (ρ.γ x i) := by
  rw [h.γ]; exact (N30_2FinG.ae_rays hs).2

theorem ae_val (h : Ext P r ρ) :
    ∀ᵐ x ∂P, ∀ i, (ρ.s x i).atCut.valid (around d.b.U (d.z (ρ.s x i).label)) (ρ.γ x (ρ.s x i).label) :=
  ae_all_iff.2 fun j => (h.geo.2 j).1

/-- An active request exists in every prolonged run. -/
theorem ae_pos (hp : ∀ᵐ x ∂P, x ∈ r.positive) (h : Ext P r ρ) : ∀ᵐ x ∂P, x ∈ ρ.positive := by
  filter_upwards [hp, h.pre] with x ⟨i, hi⟩ h2
  obtain ⟨hmk, h3⟩ := pre_eq h2
  exact ⟨Fin.castLE hmk i, by rw [← h3 i]; exact hi⟩

section Read

variable [NeZero n]

omit [MeasurableSpace Ω] in
theorem entry_run (ρ : SurveyRun d k Ω) (x : Ω) (i : Fin k) : entry (ρ.Z x) i =
    rep1 d.b.U d.z (ρ.γ x) .geometric 0 (ρ.s x i) := entry_record _ _ _ _ _ _

/-- The observed set of a request lies in the flat set: this is read from the record. -/
theorem rd_seen (hs : d.samples P r.h r.γ) (h : Ext P r ρ) (hz : ∀ l, d.z l ∈ Flat v) (i : Fin k) :
    Rd P ρ.Z {x | (ρ.s x i).seen d.b.U d.z (ρ.γ x) ⊆ Flat v} := by
  obtain ⟨W, hW, -, hWe⟩ := exists_fw hz fun l => (hs.2.2.2.2.2.2.1 l).1
  have hm := measurable_entry (α := Entry n) i
  refine ⟨⋃ q, {L | (entry L i).2.1 = .seed} ∪ {L | entry L i ∈ OutE d.b.U d.z W q}ᶜ, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun q => (((measurable_fst.comp measurable_snd).comp hm) measurableSet_seed).union
      (hm (measurableSet_OutE d.b.U d.z W q)).compl
  · filter_upwards [ae_rg hs h, ae_val h, h.cpt] with x h1 h2 h3
    refine (hWe d.p (ρ.γ x) h1 (ρ.s x i).label (ρ.s x i).atCut (h3 i) (h2 i)).trans ?_
    simp only [mem_iUnion]
    refine exists_congr fun q => ?_
    refine (before_iff (b := (ρ.s x i).showMark) h1 hW q (h3 i)).trans ?_
    show _ ↔ (entry (ρ.Z x) i).2.1 = .seed ∨ entry (ρ.Z x) i ∉ OutE d.b.U d.z W q
    rw [entry_run]

omit [MeasurableSpace Ω] in
theorem fl_run (ρ : SurveyRun d k Ω) (x : Ω) : fl (ρ.Z x) = flags (ρ.s x) := by
  funext i
  show (if (entry (ρ.Z x) i).2.1 = .seed then true else false) = _
  rw [entry_run]; rfl

omit [MeasurableSpace Ω] in
theorem lb_run (ρ : SurveyRun d k Ω) (x : Ω) (i : Fin k) : lb (ρ.Z x) i = (ρ.s x i).label := by
  show (entry (ρ.Z x) i).1 = _
  rw [entry_run]; rfl

/-- **Plates are read from the record.** -/
theorem rd_hit (hs : d.samples P r.h r.γ) (h : Ext P r ρ) (hz : ∀ l, d.z l ∈ Flat v) :
    Rd P ρ.Z (Hit r ρ v a) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x₀, hx₀⟩ := h.pre.exists
  obtain ⟨hmk, -⟩ := pre_eq hx₀
  let Q : Set ((Fin k → Bool) × (Fin k → Fin n)) := {q | (d.b.U = ⊤ → ∀ i, q.1 i = false →
    (∀ j < i, q.1 j = true) → ⌊v (d.z (q.2 i))⌋ = 0) ∧
      ∀ i : Fin m, (if q.1 (Fin.castLE hmk i) = false then ⌊v (d.z (q.2 (Fin.castLE hmk i)))⌋ else 0) = a i}
  have hQ : MeasurableSet ((fun L : Reports n => (fl (m := k) L, lb (m := k) L)) ⁻¹' Q) :=
    (measurable_fl.prodMk measurable_lb) (Set.to_countable Q).measurableSet
  have h1 : Rd P ρ.Z (⋃ i, {x | (ρ.s x i).seen d.b.U d.z (ρ.γ x) ⊆ Flat v}ᶜ)ᶜ :=
    (Rd.iUnion fun i => (rd_seen hs h hz i).compl).compl
  refine (h1.inter (Rd.pre hQ)).congr ?_
  filter_upwards [h.pre] with x hx
  obtain ⟨_, h2⟩ := pre_eq hx
  have h3 : ∀ j, flags (ρ.s x) j = false ↔ ρ.active x j := flags_iff (ρ.s x)
  have h4 : ∀ j, flags (ρ.s x) j = true ↔ ¬ ρ.active x j := flags_iff' (ρ.s x)
  have h5 : ∀ i, chg r v x i = if ρ.active x (Fin.castLE hmk i) then
      ⌊v (d.z (ρ.s x (Fin.castLE hmk i)).label)⌋ else 0 := fun i => by
    unfold chg SurveyRun.active; rw [h2 i]
  have h6 : x ∈ ρ.Z ⁻¹' ((fun L : Reports n => (fl (m := k) L, lb (m := k) L)) ⁻¹' Q) ↔
      (d.b.U = ⊤ → ∀ i, ρ.active x i → (∀ j < i, ¬ ρ.active x j) → chg ρ v x i = 0) ∧ chg r v x = a := by
    show ((d.b.U = ⊤ → ∀ i, fl (ρ.Z x) i = false → (∀ j < i, fl (ρ.Z x) j = true) →
      ⌊v (d.z (lb (ρ.Z x) i))⌋ = 0) ∧ ∀ i : Fin m, (if fl (ρ.Z x) (Fin.castLE hmk i) = false then
        ⌊v (d.z (lb (ρ.Z x) (Fin.castLE hmk i)))⌋ else 0) = a i) ↔ _
    rw [fl_run, funext_iff]
    simp only [lb_run, h3, h4, h5]
    refine and_congr_left fun _ => imp_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [chg, ite_eq_left hi]
  rw [mem_inter_iff, h6]
  simp only [mem_compl_iff, mem_iUnion, not_exists, not_not]
  exact (and_assoc (a := ∀ i, (ρ.s x i).seen d.b.U d.z (ρ.γ x) ⊆ Flat v)).symm

end Read

/-! ### One more request -/

variable {l : Ω → Fin n} {c : Ω → RayCut} {x : Ω}

omit [MeasurableSpace Ω] in
theorem snoc_s (x : Ω) (i : Fin k) : (snocRun ρ l c).s x i.castSucc = ρ.s x i :=
  Fin.snoc_castSucc (α := fun _ => Request n) _ _ _

omit [MeasurableSpace Ω] in
theorem snoc_last (x : Ω) : (snocRun ρ l c).s x (Fin.last k) = ⟨l x, c x, false⟩ :=
  Fin.snoc_last (α := fun _ => Request n) _ _

omit [MeasurableSpace Ω] in
theorem hit_snoc (hx : x ∈ ρ.positive) : x ∈ Hit r (snocRun ρ l c) v a ↔
    x ∈ Hit r ρ v a ∧ (c x).pointsSeen d.b.U (d.z (l x)) (ρ.γ x (l x)) ⊆ Flat v := by
  obtain ⟨i₀, hi₀⟩ := hx
  have h1 : ∀ i, (snocRun ρ l c).active x i.castSucc ↔ ρ.active x i := fun i => by
    unfold SurveyRun.active; rw [snoc_s]
  have h2 : ∀ i, chg (snocRun ρ l c) v x i.castSucc = chg ρ v x i := fun i => by
    unfold chg SurveyRun.active; rw [snoc_s]
  have h3 : (∀ i, ((snocRun ρ l c).s x i).seen d.b.U d.z ((snocRun ρ l c).γ x) ⊆ Flat v) ↔
      (∀ i, (ρ.s x i).seen d.b.U d.z (ρ.γ x) ⊆ Flat v) ∧
        (c x).pointsSeen d.b.U (d.z (l x)) (ρ.γ x (l x)) ⊆ Flat v := by
    rw [Fin.forall_fin_succ']
    simp only [snoc_s, snoc_last]
    exact Iff.rfl
  have h4 : (∀ i, (snocRun ρ l c).active x i → (∀ j < i, ¬ (snocRun ρ l c).active x j) →
      chg (snocRun ρ l c) v x i = 0) ↔
      ∀ i, ρ.active x i → (∀ j < i, ¬ ρ.active x j) → chg ρ v x i = 0 := by
    rw [Fin.forall_fin_succ']
    have h5 : ¬ ∀ j < Fin.last k, ¬ (snocRun ρ l c).active x j := fun h =>
      h i₀.castSucc (Fin.castSucc_lt_last i₀) ((h1 i₀).2 hi₀)
    refine ⟨fun h i hi hj => ?_, fun h => ⟨fun i hi hj => ?_, fun _ hj => absurd hj h5⟩⟩
    · rw [← h2]
      refine h.1 i ((h1 i).2 hi) fun j hji => ?_
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hji.trans (Fin.castSucc_lt_last i)))
      rw [h1]; exact hj j' (Fin.castSucc_lt_castSucc_iff.1 hji)
    · rw [h2]
      exact h i ((h1 i).1 hi) fun j hji => by
        rw [← h1]; exact hj j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hji)
  show ((∀ i, _) ∧ (_ → ∀ i, _)) ∧ _ ↔ ((_ ∧ _) ∧ _) ∧ _
  rw [h3, h4]
  tauto

theorem ext_snoc (h : Ext P r ρ) (hg : (snocRun ρ l c).geometric P) (hf : ∀ᵐ x ∂P, c x ≠ .full)
    (hl : ∀ᵐ x ∂P, c x ≠ .seed → ∃ i, r.active x i ∧ l x = (r.s x i).label) :
    Ext P r (snocRun ρ l c) := by
  refine ⟨h.h, h.γ, hg, ?_, ?_, ?_⟩
  · filter_upwards [h.cpt, hf] with x h1 h2
    refine Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩
    · rw [snoc_s]; exact h1 i
    · rw [snoc_last]; exact h2
  · filter_upwards [h.pre] with x hx
    refine hx.trans ?_
    show (List.ofFn (ρ.s x)).IsPrefix (List.ofFn (Fin.snoc (ρ.s x) _ : Schedule n (k + 1)))
    rw [ofFn_snoc]
    exact List.prefix_append _ _
  · filter_upwards [h.lab, hl] with x h1 h2
    refine Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩
    · unfold SurveyRun.active; rw [snoc_s]; exact h1 i
    · unfold SurveyRun.active; rw [snoc_last]; exact h2

end IGBlueprint.Lib.N30_3FinTd
