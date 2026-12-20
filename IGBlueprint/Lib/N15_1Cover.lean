import IGBlueprint.Lib.N15_1Back
import InteractingSLE.Spec.Supplement.GB10Proof
import InteractingSLE.Spec.Wire.Thm1415Current14
import InteractingSLE.Spec.Supplement.GW4CLocSafe

/-!
# Node 15.1 (D): the counterflow covers the gaps, densely

* `first_lt_last`, `ends_mem_closure`, `frontier_sub_piece`: generic facts on a gap chamber of two
  simple curves visited backwards by `c`.
* `cf_run`, `cf_time`, `cf_ft_visit`: the times of the counterflow path read through `Phi ∘ tauI`.
* `cf_ft_enter`, `cf_le_exit`, `cf_lt_exit`: the first times of the ends of a shaped pocket.
* `chord_covered`, `chord_dense`: the clauses `covered` and `dense` of `FrontierCore`, from Leo's
  GB11 traversal facts (`GW4Reg.notMem_closure_before_entry`, `GW4Reg.mem_closure_of_traversal`,
  `GW4Reg.notMem_relDom_of_exit_lt`) and the Baire step `GW4Reg.not_forall_walls`.
* `cf_visits_pole`, `cf_visits_zero`: the two ends of the walks are visited once.
* `ae_noArc`: GB10 for the centred counterflow, every generating trace.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-! ### Gap chambers in general -/

section General

variable {L R c : Curve} {C : Chamber}

theorem trace_between_iff {A : Curve} {x y : Sph} (h : A.precedes x y) (z : Sph) :
    z ∈ (A.between x y).trace ↔ ∃ s ∈ Icc (A.firstTime {x}) (A.firstTime {y}), A.run s = z := by
  have hx := N17_2Step.firstTime_spec h.1
  have hy := N17_2Step.firstTime_spec h.2.1
  unfold Curve.between
  rw [trace_part A hx.1.1 h.2.2 hy.1.2]
  exact Iff.rfl

theorem ends_mem_closure (hC : C.gap L R) : C.enter ∈ closure C.U ∧ C.leave ∈ closure C.U := by
  have hp := hC.2.2.1
  have hfr := hC.2.2.2.2.1
  have hx := N17_2Step.firstTime_spec hp.1
  have hy := N17_2Step.firstTime_spec hp.2.1
  have hmem : ∀ z, z = C.enter ∨ z = C.leave → z ∈ frontier C.U := by
    rintro z (rfl | rfl) <;> rw [hfr] <;> refine Or.inl ((trace_between_iff hp _).2 ?_)
    · exact ⟨_, ⟨hp.2.2, le_rfl⟩, hy.2⟩
    · exact ⟨_, ⟨le_rfl, hp.2.2⟩, hx.2⟩
  exact ⟨frontier_subset_closure (hmem _ (Or.inl rfl)), frontier_subset_closure (hmem _ (Or.inr rfl))⟩

theorem first_lt_last (hbL : BackwardsOn c L) (hC : C.gap L R) (hne : C.enter ≠ C.leave) :
    C.first c < C.last c := by
  have hp := (hbL.2 _ hC.2.2.1.1 _ hC.2.2.1.2.1).1 hC.2.2.1
  refine lt_of_le_of_ne hp.2.2 fun h => hne ?_
  rw [← (N17_2Step.firstTime_spec hp.1).2, ← (N17_2Step.firstTime_spec hp.2.1).2]
  exact congrArg c.run h

theorem frontier_sub_piece (hLs : L.Simple) (hRs : R.Simple) (hbL : BackwardsOn c L)
    (hbR : BackwardsOn c R) (hC : C.gap L R) : frontier C.U ⊆ (C.piece c).trace := by
  have hpc := (hbL.2 _ hC.2.2.1.1 _ hC.2.2.1.2.1).1 hC.2.2.1
  have key : ∀ A : Curve, A.Simple → BackwardsOn c A → A.precedes C.leave C.enter →
      (A.between C.leave C.enter).trace ⊆ (C.piece c).trace := by
    intro A hAs hbA hp x hx
    obtain ⟨y, hy, rfl⟩ := (trace_between_iff hp _).1 hx
    have hyI : y ∈ unitInterval :=
      ⟨(N17_2Step.firstTime_spec hp.1).1.1.trans hy.1, hy.2.trans (N17_2Step.firstTime_spec hp.2.1).1.2⟩
    have hxA : A.run y ∈ A.trace := ⟨y, hyI, rfl⟩
    have hft := firstTime_run hAs hyI
    have h1 : c.precedes (A.run y) C.leave :=
      (hbA.2 _ hp.1 _ hxA).1 ⟨hp.1, hxA, by rw [hft]; exact hy.1⟩
    have h2 : c.precedes C.enter (A.run y) :=
      (hbA.2 _ hxA _ hp.2.1).1 ⟨hxA, hp.2.1, by rw [hft]; exact hy.2⟩
    refine (trace_between_iff hpc _).2 ⟨_, ⟨h2.2.2, h1.2.2⟩, (N17_2Step.firstTime_spec h1.1).2⟩
  rw [hC.2.2.2.2.1]
  rintro x (hx | hx)
  · exact key L hLs hbL hC.2.2.1 hx
  · exact key R hRs hbR hC.2.2.2.1 hx

end General

/-! ### Times of the counterflow -/

section Times

variable {a : Stage} (hg : a.generated) (hl : a.life = ⊤)

theorem cf_run (t : ℝ≥0) :
    (a.path.map exchange).run (N4_3Rep.Phi (cfRaw hg hl) (tauI t)) = exchange (pt (a.η t)) := by
  rw [cf_eq hg hl, run_ofRaw_Phi (cf_clock hg hl), cfRaw_tau]

include hg hl in
theorem cf_run_one : (a.path.map exchange).run 1 = pt 0 := by
  have h := run_ofRaw_Phi (cf_clock hg hl) 1
  rw [N4_3Rep.Phi_one _ (cf_clock hg hl), cfRaw_one, ← cf_eq hg hl] at h
  exact h

theorem cf_time {y : ℝ} (hy : y ∈ unitInterval) :
    y = 1 ∨ ∃ t, y = N4_3Rep.Phi (cfRaw hg hl) (tauI t) := by
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj (cfRaw hg hl) (cf_clock hg hl) ⟨y, hy⟩
  rcases (w.2.2).lt_or_eq with h | h
  · obtain ⟨t, rfl⟩ := cfRaw_lt_one h
    exact Or.inr ⟨t, by rw [hw]⟩
  · left
    have h1 : w = 1 := Subtype.ext h
    rw [h1, N4_3Rep.Phi_one _ (cf_clock hg hl)] at hw
    have := congrArg Subtype.val hw
    simp only [Set.Icc.coe_one] at this
    exact this.symm

theorem tau_lt_of {t t' : ℝ≥0}
    (h : (N4_3Rep.Phi (cfRaw hg hl) (tauI t) : ℝ) < N4_3Rep.Phi (cfRaw hg hl) (tauI t')) : t < t' := by
  by_contra hc
  exact absurd (N4_3Rep.Phi_mono (cfRaw hg hl) (tau_strictMono.monotone (not_lt.1 hc)))
    (not_le.2 h)

theorem Phi_tau_mono {t t' : ℝ≥0} (h : t ≤ t') :
    (N4_3Rep.Phi (cfRaw hg hl) (tauI t) : ℝ) ≤ N4_3Rep.Phi (cfRaw hg hl) (tauI t') :=
  N4_3Rep.Phi_mono (cfRaw hg hl) (tau_strictMono.monotone h)

theorem Phi_tau_zero : (N4_3Rep.Phi (cfRaw hg hl) (tauI 0) : ℝ) = 0 := by
  have h0 : tauI 0 = 0 := Subtype.ext (by simp [tauI])
  rw [h0, N4_3Rep.Phi_zero _ (cf_clock hg hl)]
  rfl

theorem cf_ft_visit {z : ℂ} {t₀ : ℝ≥0} (h0 : a.η t₀ ≠ 0) (hz : -(a.η t₀)⁻¹ = z)
    (hfv : InteractingSLE.Theorem14.GB11.firstVisit a.η z = t₀) :
    (a.path.map exchange).firstTime {pt z} = N4_3Rep.Phi (cfRaw hg hl) (tauI t₀) :=
  cf_ft_pt hg hl h0 hz fun t ht htz => by
    have h := InteractingSLE.Theorem14.GB11.firstVisit_le (γ := a.η) ht
    rw [htz, hfv] at h
    exact_mod_cast h

include hg hl in
/-- **The pole is visited once**, given no return of the trace to `0`. -/
theorem cf_visits_pole (hnr : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) :
    (a.path.map exchange).visits pole = 1 := by
  have h : (a.path.map exchange).times pole = {0} := by
    ext y
    simp only [Curve.times, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hrun⟩
      rcases cf_time hg hl hy with rfl | ⟨t, rfl⟩
      · rw [cf_run_one hg hl] at hrun; exact absurd hrun (OnePoint.coe_ne_infty 0)
      · rw [cf_run] at hrun
        rcases eq_zero_or_pos t with rfl | ht
        · exact Phi_tau_zero hg hl
        · rw [N6_3.exchange_pt (hnr t ht)] at hrun
          exact absurd hrun (OnePoint.coe_ne_infty _)
    · rintro rfl
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      have := cf_run hg hl 0
      rw [Phi_tau_zero hg hl, (hl ▸ hg.1 : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η).1,
        N6_3.exchange_zero] at this
      exact this
  rw [Curve.visits, h, encard_singleton]

include hg hl in
/-- **The point `0` is visited once**, at the end. -/
theorem cf_visits_zero : (a.path.map exchange).visits (pt 0) = 1 := by
  have h : (a.path.map exchange).times (pt 0) = {1} := by
    ext y
    simp only [Curve.times, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hrun⟩
      rcases cf_time hg hl hy with rfl | ⟨t, rfl⟩
      · rfl
      · rw [cf_eq hg hl, run_ofRaw_Phi (cf_clock hg hl)] at hrun
        exact absurd hrun (cfRaw_ne_zero hg hl _ (tau_lt_one t))
    · rintro rfl
      exact ⟨⟨zero_le_one, le_rfl⟩, cf_run_one hg hl⟩
  rw [Curve.visits, h, encard_singleton]

end Times

/-! ### The ends of a shaped pocket -/

section Pocket

open InteractingSLE InteractingSLE.Theorem14

variable {a : Stage} (hg : a.generated) (hl : a.life = ⊤) {γL γR : ℝ≥0 → ℂ}

include hg hl in
theorem cf_ft_enter (hB : GB11.IsGB11Barrier γR γL a.η) {V : Set ℂ} {s t : ℝ≥0} {u v : ℝ≥0∞}
    (hs : GW4Reg.IsPocketShape γR γL V s t u v) :
    (a.path.map exchange).firstTime {entryOf γR u} =
      N4_3Rep.Phi (cfRaw hg hl) (tauI (GW4Reg.entryTime a.η γR u)) := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  rcases eq_or_ne u ⊤ with hu | hu
  · have he : GW4Reg.entryTime a.η γR u = 0 := by rw [GW4Reg.entryTime, if_pos hu]
    rw [he, Phi_tau_zero hg hl]
    unfold entryOf
    rw [if_pos hu]
    exact cf_ft_pole hg hl
  · obtain ⟨h1, h2, h3⟩ := GW4Reg.entryTime_spec hγc hB hs hu
    unfold entryOf
    rw [if_neg hu]
    exact cf_ft_visit hg hl h2 h3 h1.symm

include hg hl in
theorem cf_le_exit (hB : GB11.IsGB11Barrier γR γL a.η) (hR0 : γR 0 = 0) {s r : ℝ≥0}
    (h : (r : ℝ≥0∞) ≤ GB11.firstVisit a.η (γR s)) :
    (N4_3Rep.Phi (cfRaw hg hl) (tauI r) : ℝ) ≤ (a.path.map exchange).firstTime {pt (γR s)} := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  rcases eq_zero_or_pos s with rfl | hs
  · rw [hR0, cf_ft_zero hg hl]; exact (N4_3Rep.Phi _ _).2.2
  · obtain ⟨σ, hσ, h0, hz⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R hs)
    rw [cf_ft_visit hg hl h0 hz hσ.symm]
    rw [← hσ] at h
    exact Phi_tau_mono hg hl (by exact_mod_cast h)

include hg hl in
theorem cf_lt_exit (hB : GB11.IsGB11Barrier γR γL a.η) (hR0 : γR 0 = 0) {s r : ℝ≥0}
    (h : (N4_3Rep.Phi (cfRaw hg hl) (tauI r) : ℝ) < (a.path.map exchange).firstTime {pt (γR s)}) :
    (r : ℝ≥0∞) < GB11.firstVisit a.η (γR s) := by
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  rcases eq_zero_or_pos s with rfl | hs
  · rw [hR0, GW4Reg.firstVisit_zero_eq_top]; exact ENNReal.coe_lt_top
  · obtain ⟨σ, hσ, h0, hz⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R hs)
    rw [cf_ft_visit hg hl h0 hz hσ.symm] at h
    rw [← hσ]
    exact_mod_cast tau_lt_of hg hl h

variable (hL : Supp9B.IsProperCurve γL) (hR : Supp9B.IsProperCurve γR)
  (hL0 : γL 0 = 0) (hR0 : γR 0 = 0)
  (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
  (hshape : GW4Reg.WalkPocketShape γR γL)

include hL hR hL0 hR0 hco hshape in
theorem gap_form : ∀ C : Chamber, C.gap (chordOf hL) (chordOf hR) →
    ∃ V ∈ betweenComponents (range γR) (range γL), ∃ s t u v,
      GW4Reg.IsPocketShape γR γL V s t u v ∧ C = chamberOf γR V s u := by
  intro C hC
  obtain ⟨V, hV, hU⟩ := hC.2.1
  rw [chordOf_finiteTrace, chordOf_finiteTrace] at hV
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  exact ⟨V, hV, s, t, u, v, hs, (chord_gap_of hL hR hL0 hR0 hco hV hs).2 C hC hU⟩

include hR in
theorem enter_ne_leave {V : Set ℂ} {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) :
    entryOf γR u ≠ pt (γR s) := by
  unfold entryOf
  split_ifs with hu
  · exact (OnePoint.coe_ne_infty _).symm
  · intro h
    have h' := hR.2.1 (OnePoint.coe_injective h)
    have hlt := hs.lt
    rw [← h', ENNReal.coe_toNNReal hu] at hlt
    exact lt_irrefl _ hlt

include hg hl hL hR hL0 hR0 hco hshape in
/-- **The `covered` clause of `FrontierCore`**: the counterflow traverses each gap inside its closure
and passes over its whole frontier. -/
theorem chord_covered (hB : GB11.IsGB11Barrier γR γL a.η) (hWc : Continuous a.W) (hW0 : a.W 0 = 0)
    (hno : GB10.NoSimpleArcInterval a.η ⊤) (hnr : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0)
    (hbL : BackwardsOn (a.path.map exchange) (chordOf hL))
    (hbR : BackwardsOn (a.path.map exchange) (chordOf hR)) :
    ∀ C : Chamber, C.gap (chordOf hL) (chordOf hR) → C.covered (a.path.map exchange) := by
  intro C hC
  obtain ⟨V, hV, s, t, u, v, hs, rfl⟩ := gap_form hL hR hL0 hR0 hco hshape C hC
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hpc := (hbL.2 _ hC.2.2.1.1 _ hC.2.2.1.2.1).1 hC.2.2.1
  have hends := ends_mem_closure hC
  refine ⟨hpc.1, hpc.2.1, first_lt_last hbL hC (enter_ne_leave hR hs), ?_,
    frontier_sub_piece (chordOf_simple hL) (chordOf_simple hR) hbL hbR hC⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (trace_between_iff hpc _).1 hx
  have hfe := N17_2Step.firstTime_spec hpc.1
  have hfl := N17_2Step.firstTime_spec hpc.2.1
  rcases eq_or_lt_of_le hy.1 with h1 | h1
  · rw [← h1, hfe.2]; exact hends.1
  rcases eq_or_lt_of_le hy.2 with h2 | h2
  · rw [h2, hfl.2]; exact hends.2
  have hyI : y ∈ unitInterval := ⟨hfe.1.1.trans h1.le, h2.le.trans hfl.1.2⟩
  rcases cf_time hg hl hyI with rfl | ⟨r, rfl⟩
  · exact absurd (h2.trans_le hfl.1.2) (lt_irrefl _)
  have h1' : (a.path.map exchange).firstTime {entryOf γR u} <
      (N4_3Rep.Phi (cfRaw hg hl) (tauI r) : ℝ) := h1
  rw [cf_ft_enter hg hl hB hs] at h1'
  have hτ : GW4Reg.entryTime a.η γR u ≤ r := (tau_lt_of hg hl h1').le
  have hσ := cf_lt_exit hg hl hB hR0 (s := s) h2
  have hr0 : 0 < r := by
    rcases eq_zero_or_pos r with rfl | h
    · rw [Phi_tau_zero hg hl] at h1; exact absurd h1 (not_lt.2 hfe.1.1)
    · exact h
  have hη := hnr r hr0
  have hmem := GW4Reg.mem_closure_of_traversal hWc hW0 hγ hno hB hshape hV hs r hτ hσ hη
  rw [cf_run hg hl, N6_3.exchange_pt hη]
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hmem, rfl⟩

include hg hl hL hR hL0 hR0 hco hshape in
/-- **The `dense` clause of `FrontierCore`**: every nontrivial time window meets the inside of a gap
(Baire: the trace spends no time interval on the walls). -/
theorem chord_dense (hB : GB11.IsGB11Barrier γR γL a.η) (hWc : Continuous a.W) (hW0 : a.W 0 = 0)
    (hno : GB10.NoSimpleArcInterval a.η ⊤) (hbL : BackwardsOn (a.path.map exchange) (chordOf hL)) :
    ∀ s₀ t₀ : ℝ, 0 ≤ s₀ → s₀ < t₀ → t₀ ≤ 1 → ∃ C : Chamber, C.gap (chordOf hL) (chordOf hR) ∧
      (Ioo s₀ t₀ ∩ C.inside (a.path.map exchange)).Nonempty := by
  intro s₀ t₀ hs₀ hst ht₀
  have hγ : IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  set y₁ := s₀ + (t₀ - s₀) / 3 with hy₁d
  set y₂ := s₀ + 2 * (t₀ - s₀) / 3 with hy₂d
  have h1 : s₀ < y₁ := by rw [hy₁d]; linarith
  have h12 : y₁ < y₂ := by rw [hy₁d, hy₂d]; linarith
  have h2 : y₂ < t₀ := by rw [hy₂d]; linarith
  obtain ⟨r₁, hr₁⟩ := (cf_time hg hl (⟨by linarith, by linarith⟩ : y₁ ∈ unitInterval)).resolve_left
    (by linarith)
  obtain ⟨r₂, hr₂⟩ := (cf_time hg hl (⟨by linarith, by linarith⟩ : y₂ ∈ unitInterval)).resolve_left
    (by linarith)
  have hr : r₁ < r₂ := tau_lt_of hg hl (by rw [← hr₁, ← hr₂]; exact h12)
  have hnot := GW4Reg.not_forall_walls hγc hno hB.1 hB.2.1 hr
  simp only [not_forall, not_or, exists_prop] at hnot
  obtain ⟨r, hrI, hη, hwall⟩ := hnot
  obtain ⟨V, hV, hpV⟩ : ∃ V ∈ betweenComponents (range γR) (range γL), -(a.η r)⁻¹ ∈ V := by
    rcases hB.2.2.2.2.1 r hη with h | ⟨V, hV, hpV⟩
    · exact absurd h hwall
    · exact ⟨V, hV, hpV⟩
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  have hgap := (chord_gap_of hL hR hL0 hR0 hco hV hs).1
  set y := (N4_3Rep.Phi (cfRaw hg hl) (tauI r) : ℝ) with hyd
  have hrun : (a.path.map exchange).run y = pt (-(a.η r)⁻¹) := by
    rw [hyd, cf_run hg hl, N6_3.exchange_pt hη]
  have hpc := (hbL.2 _ hgap.2.2.1.1 _ hgap.2.2.1.2.1).1 hgap.2.2.1
  have hne : ∀ z ∈ (a.path.map exchange).trace, (z = pole ∨ ∃ q ∈ range γR, z = pt q) →
      (a.path.map exchange).firstTime {z} ≠ y := by
    intro z hz hzf h
    have hrz := (N17_2Step.firstTime_spec hz).2
    rw [h, hrun] at hrz
    rcases hzf with rfl | ⟨q, hq, rfl⟩
    · exact OnePoint.coe_ne_infty _ hrz
    · exact hwall (Or.inl (OnePoint.coe_injective hrz ▸ hq))
  have hτ : GW4Reg.entryTime a.η γR u ≤ r := by
    by_contra hlt
    exact GW4Reg.notMem_closure_before_entry hγ hB hV hs r (not_le.1 hlt) hη (subset_closure hpV)
  have hσ : (r : ℝ≥0∞) ≤ GB11.firstVisit a.η (γR s) := by
    by_contra hlt
    exact GW4Reg.notMem_relDom_of_exit_lt hWc hW0 hγ hB.1 hB.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2
      (pocket_open hL hR hL0 hR0 hV) (GW4Fix.CLoc.subset_H_of_mem_betweenComponents hV) hs
      (not_le.1 hlt) hpV
  have hle1 : (a.path.map exchange).firstTime {entryOf γR u} ≤ y := by
    rw [cf_ft_enter hg hl hB hs]; exact Phi_tau_mono hg hl hτ
  have hle2 : y ≤ (a.path.map exchange).firstTime {pt (γR s)} := cf_le_exit hg hl hB hR0 hσ
  have hentry : entryOf γR u = pole ∨ ∃ q ∈ range γR, entryOf γR u = pt q := by
    unfold entryOf
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, mem_range_self _, rfl⟩
  refine ⟨_, hgap, y, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hr₁] at h1; exact h1.trans_le (Phi_tau_mono hg hl hrI.1)
  · rw [hr₂] at h2; exact (Phi_tau_mono hg hl hrI.2).trans_lt h2
  · exact lt_of_le_of_ne hle1 (hne _ hpc.1 hentry)
  · exact lt_of_le_of_ne hle2 fun h => hne _ hpc.2.1 (Or.inr ⟨_, mem_range_self _, rfl⟩) h.symm

end Pocket

/-! ### Closed inputs and the walks -/

section Closed

open InteractingSLE InteractingSLE.Theorem14

/-- **GB10 for the centred counterflow**: almost surely no generating trace spends a time interval in
a simple arc. -/
theorem ae_noArc {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} {W' : ℝ≥0 → Ω → ℝ}
    {ζ' : Ω → ℝ≥0∞} (hcf : IsCenteredCounterflowDriver κ P h W' ζ') (hζ' : ∀ᵐ ω ∂P, ζ' ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ γ : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W' t ω) ⊤ γ →
      GB10.NoSimpleArcInterval γ ⊤ := by
  obtain ⟨b', J', h', -, -, hfl⟩ := id hcf
  obtain ⟨h'', 𝓕, VL, VR, B, -, hcoup⟩ := hfl
  have hG := GB10.gb10Statement.{0} (16 / κ) (GW4Ident.four_lt_sixteen_div hκ hκ4) _ _ _ _
    (Theorem15.isOrderedForceWord_flowLine b' J' 0) P 𝓕 W' VL VR B ζ' hcoup.1
  filter_upwards [hG, hζ'] with ω hGω hζω
  rw [hζω] at hGω
  exact hGω

end Closed

end IGBlueprint.Lib.N15_1
