import IGBlueprint.Lib.N65_4FinStr

/-!
# Node 65.4: a turned strand does not visit the marks and the closed stretches on the side of the turn

After more than half a turn the readings on one side can be below `crit k`, so `StrandOK` need not hold. `Vis k s v a`: on the side `s` the strand visits
no site and no point with a reading of at least `avoid k`. It holds almost surely when the readings on the side `s` are above `crit k`. This is so on the
side `s` of the turn. `slit_visAt`: it holds for the turned strands behind the cuts of 65.1. The proofs are adapted from `N42_1FinVisit`, `N42_1FinNull`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin

/-- The visits of the strand `a` to the side `s`. -/
def Vis (k : ℝ) (s : Side) (v : Word) (a : Stage) : Prop :=
  a ∈ N4_6Gen.Gen ∧ ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ a.life → (a.η t).im = 0 → 0 < s.sign * (a.η t).re →
    (a.η t).re ∉ v.sites s ∧ v.cum s |(a.η t).re| < avoid k

theorem Vis.visit {k : ℝ} {s : Side} {v : Word} {a : Stage} (h : Vis k s v a) {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {x : ℝ}
    (hx : x ∈ s.ray) (he : a.η t = (x : ℂ)) : x ∉ v.sites s ∧ v.cum s |x| < avoid k := by
  have h3 := h.2 t h0 ht (by rw [he]; simp) (by rw [he]; exact hx)
  rwa [he, Complex.ofReal_re] at h3

theorem vis_of {k : ℝ} {s : Side} {v : Word} (hv : v.ordered) {a : Stage} (h : Reg v a) (hl : 0 < a.life)
    (h1 : ∀ m ∈ v.atSide s, m.1 ∈ s.ray → ∀ t, a.toDrive.swallows m.1 t → a.η t ≠ (m.1 : ℂ))
    (h2 : ∀ p q : ℚ, (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) → Disjoint a.path.realTrace (Ioo (p : ℝ) q)) : Vis k s v a := by
  refine ⟨N4_6Gen.mem_gen_of_regular (regular_of h hl), fun t ht0 ht h3 h4 => ?_⟩
  set x := (a.η t).re with hxd
  have hx : x ∈ s.ray := h4
  have he : a.η t = (x : ℂ) := Complex.ext (by simp [hxd]) (by simp [h3])
  have hns : x ∉ v.sites s := by
    rintro ⟨b, hb⟩
    exact h1 (x, b) hb hx t (h.swallow ht0 ht hx he) he
  refine ⟨hns, not_le.1 fun hr => ?_⟩
  have hm : x ∉ v.marks := fun hm => by
    obtain ⟨m, h3, h4⟩ := mark_side hv hx hm
    exact hns ⟨m.2, by rw [← h4]; exact h3⟩
  have h3 : ∀ᶠ z in 𝓝 x, z ∈ s.ray ∧ z ∉ v.marks ∧ v.cum s |z| = v.cum s |x| := by
    have h4 : ∀ᶠ z in 𝓝 x, z ∈ s.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
    have h5 : ∀ᶠ z in 𝓝 x, z ∉ v.marks := (N7_1H.finite_marks v).isClosed.isOpen_compl.mem_nhds hm
    filter_upwards [h4, h5, heights_near 1 v hm] with z h6 h7 h8
    exact ⟨h6, h7, by rw [cum_heights one_pos hv h6 h7, cum_heights one_pos hv hx hm, h8]⟩
  obtain ⟨l, u, ⟨hl', hu'⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hl'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu'
  have hsub : Ioo (p : ℝ) q ⊆ Ioo l u := Ioo_subset_Ioo hp1.le hq2.le
  have h4 := h2 p q ⟨v.cum s |x|, ⟨isOpen_Ioo, isConnected_Ioo (hp2.trans hq1), fun z hz => (hlu (hsub hz)).1, fun z hz => (hlu (hsub hz)).2.2⟩, hr⟩
  have h5 : x ∈ a.path.realTrace := by
    show pt ((x : ℝ) : ℂ) ∈ a.path.trace
    rw [← he]
    exact mem_path h.gen t
  exact disjoint_left.1 h4 h5 ⟨hp2, hq1⟩

/-- **The visits of almost every stage** to a side with readings above `crit k`. -/
theorem ae_vis {k : ℝ} (hk : flowing k) {v : Word} (hw : v.ready) {s : Side} (hc : ∀ x ∈ s.ray, crit k < v.cum s |x|) :
    ∀ᵐ a ∂stageLaw k v, Vis k s v a := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ᵐ a ∂stageLaw k v, ∀ m ∈ v.atSide s, m.1 ∈ s.ray → ∀ t, a.toDrive.swallows m.1 t → a.η t ≠ (m.1 : ℂ) := by
    have h2 : ∀ m : {m // m ∈ v.atSide s}, ∀ᵐ a ∂stageLaw k v, m.1.1 ∈ s.ray → ∀ t, a.toDrive.swallows m.1.1 t → a.η t ≠ (m.1.1 : ℂ) := by
      rintro ⟨m, hm⟩
      by_cases h : m.1 ∈ s.ray
      · filter_upwards [N4_4.n4_4 k v s m.1 hk' hw ⟨m.2, hm⟩ h (hc _ h)] with a ha _
        exact ha
      · exact .of_forall fun a h' => absurd h' h
    have : Countable {m // m ∈ v.atSide s} := (List.finite_toSet (v.atSide s)).to_subtype.to_countable
    filter_upwards [ae_all_iff.2 h2] with a ha m hm
    exact ha ⟨m, hm⟩
  have h2 : ∀ᵐ a ∂stageLaw k v, ∀ p q : ℚ, (∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r) → Disjoint a.path.realTrace (Ioo (p : ℝ) q) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases h : ∃ r, OpenReading v s (Ioo (p : ℝ) q) r ∧ avoid k ≤ r
    · obtain ⟨r, hr, hr'⟩ := h
      have h3 := N5_1Full.n5_1_full k v s _ r hk' hw hr hr'
      have hp : AEMeasurable Stage.path (stageLaw k v) := PathMeasurable.aemeasurable_path hk.1 hw.1
      filter_upwards [ae_of_ae_map hp h3] with a ha _
      exact ha
    · exact .of_forall fun a h' => absurd h' h
  filter_upwards [N7_2Fin.ae_facts hk' hw, ae_inj hk hw, ae_life hk.1 hw, h1, h2] with a h3 h4 h5 h6 h7
  exact vis_of hw.1 ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h4⟩ h5 h6 h7

/-- The event is null-measurable. -/
theorem null_vis {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {V : Ω → Word} {X : Ω → Stage} (P : Measure Ω) [SFinite P] (k : ℝ) (s : Side)
    (hV : Measurable V) (hX : Measurable X) : NullMeasurableSet {ω | Vis k s (V ω) (X ω)} P := by
  set Y := contVer X with hY
  have hYf : Measurable fun q : Ω × ℝ≥0 => Y q.1 := (measurable_contVer hX).comp measurable_fst
  have hVf : Measurable fun q : Ω × ℝ≥0 => V q.1 := hV.comp measurable_fst
  have hlf : Measurable fun q : Ω × ℝ≥0 => (Y q.1).life := meas_life hYf
  have hcoe : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have hη : Measurable fun q : Ω × ℝ≥0 => (Y q.1).η q.2 := meas_eta_at hYf (fun q => contVer_cont X q.1) measurable_snd
  have hre : Measurable fun q : Ω × ℝ≥0 => ((Y q.1).η q.2).re := Complex.measurable_re.comp hη
  have c7 : NullMeasurableSet {ω | ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ (Y ω).life → ((Y ω).η t).im = 0 → 0 < s.sign * ((Y ω).η t).re →
      ((Y ω).η t).re ∉ (V ω).sites s ∧ (V ω).cum s |((Y ω).η t).re| < avoid k} P := by
    refine null_forall P (p := fun ω t => 0 < t → (t : ℝ≥0∞) ≤ (Y ω).life → ((Y ω).η t).im = 0 → 0 < s.sign * ((Y ω).η t).re →
        ((Y ω).η t).re ∉ (V ω).sites s ∧ (V ω).cum s |((Y ω).η t).re| < avoid k)
      ((measurableSet_lt measurable_const measurable_snd).imp ((measurableSet_le hcoe hlf).imp
        ((measurableSet_eq_fun (Complex.measurable_im.comp hη) measurable_const).imp
          ((measurableSet_lt measurable_const (hre.const_mul _)).imp
            ((measurableSet_sites hVf s hre).compl.inter (measurableSet_lt (measurable_cum hVf s hre.abs) measurable_const))))))
  convert (hX N4_6Gen.measurableSet_gen).nullMeasurableSet.inter c7 using 1
  ext ω
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by show ∀ t, _; rw [show Y ω = X ω from ite_eq_left h1]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : Y ω = X ω := ite_eq_left h1
    change ∀ t : ℝ≥0, _ at h2
    rw [h3] at h2
    exact ⟨h1, h2⟩

/-- The reading after a turn. -/
theorem turnW_cum (k : ℝ) (w : Word) (δ : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (turnW k w δ).cum s r = w.cum s r + s.sign * (δ * chi k / lam k) := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s <;> simp [turnW, Word.atSide, Side.select, Side.sign, hr] <;> ring

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l φ : ℝ} {i : BoundaryTurn} {s : Side}

theorem turnW_more (hk : flowing k) (hφ : 0 ≤ s.sign * (φ - i.θ)) (x : ℝ) :
    (turnW k w (i.θ - l)).cum s |x| ≤ (turnW k w (φ - l)).cum s |x| := by
  rw [turnW_cum k w _ s (abs_nonneg x), turnW_cum k w _ s (abs_nonneg x)]
  have h1 : 0 ≤ chi k / lam k := div_nonneg (N43_1Fin.chi_pos hk).le (N42_1Fin.lam_pos hk.1).le
  have h2 : s.sign * ((φ - l) * chi k / lam k) - s.sign * ((i.θ - l) * chi k / lam k) = s.sign * (φ - i.θ) * (chi k / lam k) := by ring
  nlinarith [mul_nonneg hφ h1]

/-- The reading on the side of the turn exceeds `crit k`. -/
theorem turn_crit (hk : flowing k) (h : Fit k b u f q w l) (ha : b.permits k u) (hi : i ∈ u) (hφ : 0 ≤ s.sign * (φ - i.θ)) {x : ℝ} (hx : x ∈ s.ray) :
    crit k < (turnW k w (φ - l)).cum s |x| := (h.crit hk.1 ha hi hx).trans_le (turnW_more hk hφ x)

/-! ### The strands behind the cuts -/

/-- The strand with the angle `φ` has the visits of `Vis` on the side `s`. -/
def VisAt (k φ : ℝ) (s : Side) (c : Outward) : Prop := c.state.runs k φ → Vis k s (c.state.turn k φ) (c.state.strand k φ)

theorem Same.visAt {c c' : Outward} (e : Same c c') (h : VisAt k φ s c') : VisAt k φ s c := by
  intro hr
  have h1 := e.turn (k := k) φ
  rw [h1, e.strand (k := k) hr.1 φ]
  refine h ⟨by rw [← e.done]; exact hr.1, ?_⟩
  rw [← h1]; exact hr.2

theorem fib_visAt {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} (hk : flowing k) (ha : b.permits k u) (hi : i ∈ u)
    (hφ : 0 ≤ s.sign * (φ - i.θ)) (hF : FibOK κ k b u S) : ∀ᵐ h ∂κ, VisAt k φ s (S.out h) := by
  by_cases hd : S.done = false
  swap
  · exact Eventually.of_forall fun h hr => absurd hr.1 hd
  by_cases hr : (S.turn k (foreverTurn φ .left)).ready
  · have h1 : ∀ᵐ p ∂coupled k (S.turn k (foreverTurn φ .left)), Vis k s (S.turn k (foreverTurn φ .left)) p.1 := by
      have h2 := ae_vis hk hr (s := s) fun x hx => turn_crit hk (hF.sst.conf hd).1 ha hi hφ hx
      rw [← N15_6.coupled_fst hk.1 hr.1] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    rw [← strand_law hk hF hd hr] at h1
    filter_upwards [ae_of_ae_map ((hF.sst.meas_strand hd (foreverTurn φ .left)).prodMk
      (hF.sst.meas_src hd (foreverTurn φ .left))).aemeasurable h1] with h h2 _
    exact h2
  · exact Eventually.of_forall fun h hr' => absurd hr'.2 hr

/-- The event is null-measurable. -/
theorem null_visAt {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q] {c : Ω → Outward}
    (h : MO c Q) : NullMeasurableSet {ω | VisAt k φ s (c ω)} Q := by
  have hr : MeasurableSet {w : Word | w.ready} := measurableSet_ready measurable_id
  have hA : NullMeasurableSet {ω | (c ω).state.done = false} Q := h.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have hac : Q.restrict {ω | (c ω).state.done = false} ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hd : ∀ᵐ ω ∂Q.restrict {ω | (c ω).state.done = false}, (c ω).state.done = false := ae_restrict_mem₀ hA
  have h2 := h.mono hac
  have hv := aem_turn (k := k) h2 (foreverTurn φ .left)
  have ha := aem_strand (k := k) h2 hd (foreverTurn φ .left)
  have hT := (hv.nullMeasurableSet_preimage hr.compl).union ((null_vis (Q.restrict {ω | (c ω).state.done = false}) k s hv.measurable_mk ha.measurable_mk).congr (by
    filter_upwards [ha.ae_eq_mk, hv.ae_eq_mk] with ω h5 h6
    exact propext (by show Vis k s _ _ ↔ Vis k s _ _; rw [← h5, ← h6]; exact Iff.rfl) : _ =ᵐ[_] {ω | Vis k s ((c ω).state.turn k φ) ((c ω).state.strand k φ)}))
  obtain ⟨t, -, ht, hte⟩ := hT.exists_measurable_superset_ae_eq
  have h3 : ∀ᵐ ω ∂Q, (c ω).state.done = false → (ω ∈ t ↔ (¬ ((c ω).state.turn k φ).ready ∨
      Vis k s ((c ω).state.turn k φ) ((c ω).state.strand k φ))) :=
    (ae_restrict_iff'₀ hA).1 hte.mem_iff
  refine (hA.compl.union ht.nullMeasurableSet).congr ?_
  filter_upwards [h3] with ω e1
  refine propext ?_
  show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.runs k φ → _)
  by_cases e : (c ω).state.done = false
  · refine ⟨fun e2 hr' => ((e1 e).1 (e2.resolve_left fun e3 => e3 e)).resolve_left fun e3 => e3 hr'.2, fun e2 => Or.inr ((e1 e).2 ?_)⟩
    by_cases hr' : ((c ω).state.turn k φ).ready
    · exact Or.inr (e2 ⟨e, hr'⟩)
    · exact Or.inl hr'
  · exact ⟨fun _ hr' => absurd hr'.1 e, fun _ => Or.inl e⟩

theorem ae_visAt (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) (hi : i ∈ u) (hφ : 0 ≤ s.sign * (φ - i.θ)) :
    ∀ᵐ g ∂b.law, ∀ n, VisAt k φ s (Outward.atStage k b u g n) := by
  have := prob_law hk hb
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_visAt h.mo).compl ?_
  filter_upwards [h.fibers] with ω₀ a1
  filter_upwards [a1.2.1, fib_visAt hk ha hi hφ a1.2.2] with ω e1 e2
  exact Same.visAt e1 e2

open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing moved_valid profile_valid slit_inv slit_ae slit_state slit_permits live_of_available side_mem)
open IGBlueprint.Lib.N47_3Fin (shiftT after pre after_valid after_permits)

theorem inv_visAt {P : Measure HField} [IsProbabilityMeasure P] {v : BoundaryPlan} {c : HField → Outward} {n : ℕ} {C : Type} [MeasurableSpace C]
    [StandardBorelSpace C] {d : HField → C} {Φ : C → Skel} {γ : WordLog → C} (hk : flowing k) (hv : v.valid) (h : Inv P k b u c n d Φ γ)
    (hG : ∀ᵐ ω ∂P, (c ω).state.done = false → ((c ω).stepMean k).permits k v) (hi : i ∈ v) (hφ : 0 ≤ s.sign * (φ - i.θ)) :
    ∀ᵐ ω ∂P, (c ω).state.done = false → ∀ m, VisAt k φ s (runOf k (after v (c ω).log) (c ω) m) := by
  have key : ∀ m, ∀ᵐ ω ∂P, (c ω).state.done = false → VisAt k φ s (runL k v (c ω) m) := fun m =>
    inv_transferL (q := fun l b' g => VisAt k φ s (pre l (Outward.atStage k b' (after v l) g m))) hk.1 h hG
      (fun l b' hb' hp => (ae_visAt (i := shiftT l i) hk hb' (after_valid hv l) (after_permits hp l) (List.mem_map_of_mem hi) hφ).mono fun g hg => hg m)
      (null_live h (null_visAt (inv_runL hk hv h hG m).1))
  filter_upwards [ae_all_iff.2 key] with ω e1 e2 m
  exact e1 m e2

end IGBlueprint.Lib.N65_4Fin
