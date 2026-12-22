import IGBlueprint.Lib.N30_2FinFPlane
import IGBlueprint.Lib.N30_2FinFStub
import IGBlueprint.Lib.N27_5FinHR

/-!
# Node 30.2, step F: the relative integer of two requests at one seed

`wall_stub`: what the stub of a ray sees is a compact connected set which contains the seed and reaches the fixed radius.
`stub_diff`: the geometric records of two stubs at one seed determine the difference of their integers.
`common_seed_of`: a pair of positive requests at one seed stores two stubs at a small random radius `ρ/(k+1)`, so its geometric
record determines the difference of the integers. The countably many cases (labels and `k`) are put together by
`recovers_glue`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N30_2FinF

open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_2Fin

/-- A countable family of measurable readings. -/
theorem recovers_glue {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [Countable ι] [Nonempty ι]
    {X₁ : Ω → X} {Y₁ : Ω → ℤ} (hX : AEMeasurable X₁ P) (S : ι → Set X) (f : ι → X → ℤ) (hS : ∀ i, MeasurableSet (S i))
    (hf : ∀ i, Measurable (f i)) (h1 : ∀ᵐ x ∂P, ∃ i, X₁ x ∈ S i) (h2 : ∀ i, ∀ᵐ x ∂P, X₁ x ∈ S i → f i (X₁ x) = Y₁ x) :
    Recovers P X₁ Y₁ := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨F, hF, hFe⟩ := exists_measurable_piecewise (disjointed fun n => S (e n))
    (MeasurableSet.disjointed fun n => hS (e n)) (fun n => f (e n)) (fun n => hf (e n)) (fun m n hmn x hx =>
      absurd hx.2 (Set.disjoint_left.1 (disjoint_disjointed _ hmn) hx.1))
  refine ⟨hX, F, hF, ?_⟩
  filter_upwards [h1, ae_all_iff.2 h2] with x ⟨i, hi⟩ hx
  obtain ⟨n, rfl⟩ := he i
  have h3 : X₁ x ∈ ⋃ n, disjointed (fun n => S (e n)) n := by
    rw [iUnion_disjointed]; exact mem_iUnion.2 ⟨n, hi⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 h3
  rw [hFe m hm]
  exact hx _ (disjointed_subset (fun n => S (e n)) m hm)

/-! ### The stub as a set -/

section

variable {n : ℕ} {p : Seed} {U W : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {a : Fin n} {ρ : ℝ}

/-- The trace of the stub. -/
def hole (w : ℂ) (W : Window) (g : Ray) : Set ℂ := (· + w) '' (g 0).trace (tm W g)

/-- **What the stub sees.** -/
theorem wall_stub (h : Rg p (around U (z a)) (γ a)) (hz : z a ∈ points U) (hW : points W = ball 0 ρ) (hρ : 0 < ρ)
    (hW0 : points W ⊆ points (exhauster (around U (z a)) 0)) :
    points (Schedule.outside U z γ (oneCut a none W 0 γ)) = points U \ hole (z a) W (γ a) ∧
      IsCompact (hole (z a) W (γ a)) ∧ IsPreconnected (hole (z a) W (γ a)) ∧ z a ∈ hole (z a) W (γ a) ∧
      (∃ w ∈ hole (z a) W (γ a), ρ ≤ dist w (z a)) ∧ hole (z a) W (γ a) ⊆ points U := by
  have h0 : (0 : ℂ) ∈ points W := by rw [hW]; exact mem_ball_self hρ
  have hA := h.adm 0
  have ht : tm W (γ a) ≤ Ray.endTime (around U (z a)) (γ a) 0 := by
    rw [tm_eq h]; exact hA.le_exit h0 hW0
  have hk : N30_2Cpl.clockLevel (around U (z a)) (γ a) (tm W (γ a)) = 0 := Nat.le_zero.1 (Nat.sInf_le ht)
  have hs : (Ray.front U (z a) (γ a) (tm W (γ a))).finiteTrace = hole (z a) W (γ a) := by
    rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto, hk]; rfl
  have hc : IsCompact (hole (z a) W (γ a)) :=
    (isCompact_trace' hA.continuous_η hA.tendsto _).image (continuous_id.add continuous_const)
  have hun : (⋃ j, (oneCut a none W 0 γ j).seen U z γ) = hole (z a) W (γ a) := by
    refine (iUnion_const (ι := Fin 1) (Ray.front U (z a) (γ a) ((γ a 0).exitTime W)).finiteTrace).trans ?_
    show (Ray.front U (z a) (γ a) ((γ a 0).exitTime W)).finiteTrace = _
    rw [← tm_eq h, hs]
  refine ⟨?_, hc, ?_, ⟨0, mem_insert _ _, zero_add _⟩, ?_, ?_⟩
  · rw [points_outside, hun, hc.isClosed.closure_eq]
  · exact ((trace_isConnected hA.tendsto hA.continuous_η.continuousOn).image _
      (continuous_id.add continuous_const).continuousOn).isPreconnected
  · refine ⟨_, ⟨_, mem_insert_of_mem _ ⟨tm W (γ a), mem_Iic.2 le_rfl, rfl⟩, rfl⟩, ?_⟩
    have h1 := (leaves0 h h0 hW0).1
    rw [← tm_eq h, hW, mem_ball_zero_iff, not_lt] at h1
    show ρ ≤ dist (_ + z a) (z a)
    rwa [dist_eq_norm, add_sub_cancel_right]
  · rw [← hs]
    exact seen_sub h hz (c := .cut (tm W (γ a))) ⟨0, ht⟩

end

/-! ### Two stubs -/

/-- `recovers_plane` in a window which is the plane. -/
theorem recovers_top {Ω X : Type} {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} (hU : U = ⊤) {R : Ω → X} (hR : AEMeasurable R P) {p : ℝ} (hp : 0 < p) (z : ℂ)
    {r : ℝ} (hr : 0 < r) {h : Ω → Fld U} (hh : AEMeasurable h P) {M₁ M₂ : Ω → Fld U} (hM₁ : AEMeasurable M₁ P)
    (hM₂ : AEMeasurable M₂ P) (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) {A₁ A₂ : Ω → Window} {K₁ K₂ : Ω → Set ℂ} {k₁ k₂ : Ω → ℤ}
    (hgeo₁ : ∀ᵐ ω ∂P, points (A₁ ω) = points U \ K₁ ω ∧ IsCompact (K₁ ω) ∧ IsPreconnected (K₁ ω) ∧ z ∈ K₁ ω ∧
      ∃ w ∈ K₁ ω, r ≤ dist w z)
    (hgeo₂ : ∀ᵐ ω ∂P, points (A₂ ω) = points U \ K₂ ω ∧ IsCompact (K₂ ω) ∧ IsPreconnected (K₂ ω) ∧ z ∈ K₂ ω ∧
      ∃ w ∈ K₂ ω, r ≤ dist w z)
    (hc₁ : GreenGiven P G₁ (fun ω => h ω - M₁ ω) (fun _ => 0) (points ∘ A₁))
    (hc₂ : GreenGiven P G₂ (fun ω => h ω - M₂ ω) (fun _ => 0) (points ∘ A₂))
    {m₁ m₂ : X → Fld U} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hs₁ : ∀ᵐ ω ∂P, M₁ ω = m₁ (R ω) + (p * (k₁ ω : ℝ)) • regular U fun _ => 1)
    (hs₂ : ∀ᵐ ω ∂P, M₂ ω = m₂ (R ω) + (p * (k₂ ω : ℝ)) • regular U fun _ => 1) :
    Recovers P R fun ω => k₁ ω - k₂ ω := by
  subst hU
  have e : ∀ K : Set ℂ, points (⊤ : Window) \ K = Kᶜ := fun K => (compl_eq_univ_sdiff K).symm
  simp only [e] at hgeo₁ hgeo₂
  exact recovers_plane hR hp z hr hh hM₁ hM₂ hG₁ hG₂ hgeo₁ hgeo₂ hc₁ hc₂ hm₁ hm₂ hs₁ hs₂

/-- **The records of two stubs at one seed determine the difference of the integers.** -/
theorem stub_diff {n : ℕ} (d : Survey n) (H1 : OneRequest d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) {a b : Fin n} (hab : d.z b = d.z a) {W : Window}
    {ρ : ℝ} (hρ : 0 < ρ) (hW : points W = ball 0 ρ) (hWe : exitWindow W (around d.b.U (d.z a)))
    (hW0 : points W ⊆ points (exhauster (around d.b.U (d.z a)) 0)) (hWU : closedBall (d.z a) ρ ⊆ points d.b.U) :
    ∃ G : Reports n × Reports n → ℤ, Measurable G ∧
      ∀ᵐ x ∂P, G (rep a W (γ x a), rep b W (γ x b)) = ix W (γ x a) - ix W (γ x b) := by
  have hf := hs.2.2.2
  have := hf.2.1
  have hrg : ∀ i, ∀ᵐ x ∂P, Rg d.p (around d.b.U (d.z i)) (γ x i) := fun i =>
    N27_5FinHR.ae_rg1 hs.1 hf.1 (hf.2.2.2.1 i)
  have hγ : ∀ i, AEMeasurable (fun x => γ x i) P := fun i => (hf.2.2.2.1 i).2.1
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hf.2.2.2.1 i).1
  have hp := N21_3Fin.r_pos hs.1
  have hh : AEMeasurable h P := hf.2.2.1.1
  have hR : AEMeasurable (fun x => (rep a W (γ x a), rep b W (γ x b))) P :=
    ((meas_rep a W).comp_aemeasurable (hγ a)).prodMk ((meas_rep b W).comp_aemeasurable (hγ b))
  obtain ⟨-, M₁, f₁, hf₁, ⟨-, hM₁, -, -, hc₁⟩, hs₁⟩ := H1 P h γ hs a none W 0 hWe hW0
  obtain ⟨-, M₂, f₂, hf₂, ⟨-, hM₂, -, -, hc₂⟩, hs₂⟩ := H1 P h γ hs b none W 0 (by rwa [hab]) (by rwa [hab])
  have g₁ : ∀ᵐ x ∂P, _ := (hrg a).mono fun x hx => wall_stub hx (hz a) hW hρ hW0
  have g₂ : ∀ᵐ x ∂P, _ := (hrg b).mono fun x hx => wall_stub hx (hz b) hW hρ (by rwa [hab])
  rw [hab] at g₂
  -- the mean of a stub
  have key : ∀ (i : Fin n) (M : Ω → Fld d.b.U) (f : Reports n → Fld d.b.U), (∀ᵐ x ∂P, ∀ g,
      (d.b.U ≠ ⊤ → plateau (d.b.wall (Schedule.outside d.b.U d.z (γ x) (oneCut i none W 0 (γ x)))) d.b.U g 1) →
        M x = f (Schedule.record d.b.U d.z (γ x) (oneCut i none W 0 (γ x)) .geometric) +
          (((oneCut i none W 0 (γ x) 0).index d.b.U d.z (γ x) : ℝ) * d.p.r) •
            turnMean d.b.U (d.b.wall (Schedule.outside d.b.U d.z (γ x) (oneCut i none W 0 (γ x)))) g) →
      (∀ᵐ x ∂P, points (Schedule.outside d.b.U d.z (γ x) (oneCut i none W 0 (γ x))) =
        points d.b.U \ hole (d.z a) W (γ x i) ∧ hole (d.z a) W (γ x i) ⊆ points d.b.U) →
      ∀ᵐ x ∂P, ∀ g, (d.b.U ≠ ⊤ → plateau (hole (d.z a) W (γ x i)) d.b.U g 1) →
        M x = f (rep i W (γ x i)) + (d.p.r * (ix W (γ x i) : ℝ)) • turnMean d.b.U (hole (d.z a) W (γ x i)) g := by
    intro i M f hM hg
    filter_upwards [hM, hg, hrg i] with x h1 ⟨h2, h3⟩ h4 g h5
    have h6 : d.b.wall (Schedule.outside d.b.U d.z (γ x) (oneCut i none W 0 (γ x))) = hole (d.z a) W (γ x i) := by
      show points d.b.U \ points _ = _
      rw [h2, Set.sdiff_sdiff_right_self]
      exact inter_eq_self_of_subset_right h3
    rw [h6] at h1
    rw [h1 g h5, record_stub h4, index_stub h4, mul_comm d.p.r]
  have k₁ := key a M₁ f₁ hs₁ (g₁.mono fun x hx => ⟨hx.1, hx.2.2.2.2.2⟩)
  have k₂ := key b M₂ f₂ hs₂ (g₂.mono fun x hx => ⟨hx.1, hx.2.2.2.2.2⟩)
  suffices hR' : Recovers P (fun x => (rep a W (γ x a), rep b W (γ x b))) fun x => ix W (γ x a) - ix W (γ x b) by
    obtain ⟨-, G, hG, h1⟩ := hR'
    exact ⟨G, hG, h1⟩
  clear key hs₁ hs₂ H1
  rcases bg_cases hf.1 with ⟨hU, U, m, hb, hgr, -, -⟩ | ⟨hU, -⟩
  · have hU' : Greenian d.b.U := by rw [hb]; exact hgr
    have hpl : ∀ K : Set ℂ, ∃ g : LQGMetric.MarkovZB.zsSub (points d.b.U), IsCompact K → K ⊆ points d.b.U →
        plateau K d.b.U g.1 1 := fun K => by
      by_cases hK : IsCompact K ∧ K ⊆ points d.b.U
      · obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hK.1 hK.2
        exact ⟨⟨g, hg.1, hg.2.1, hg.2.2.1⟩, fun _ _ => hg⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hK⟩
    choose pl hpl using hpl
    have e : ∀ K g, turnMean d.b.U K g = plateU d.b.U K g := fun K g => ite_eq_right hU
    refine N30_2CommonSeedAnalytic.recovers_relative_mark_of_stubs
      (K₁ := fun x => hole (d.z a) W (γ x a)) (K₂ := fun x => hole (d.z a) W (γ x b)) (g₁ := fun x => pl (hole (d.z a) W (γ x a)))
      (g₂ := fun x => pl (hole (d.z a) W (γ x b))) hU'.1 hU'.2 hR hp (d.z a) hρ hWU hh hM₁ hM₂
      (N21_3.readSigma_le _ _) (N21_3.readSigma_le _ _) ?_ ?_ hc₁ hc₂ (hf₁.comp measurable_fst) (hf₂.comp measurable_snd) ?_ ?_
    · exact g₁.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hpl _ hx.2.1 hx.2.2.2.2.2⟩
    · exact g₂.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hpl _ hx.2.1 hx.2.2.2.2.2⟩
    · filter_upwards [k₁, g₁] with x h1 h2
      rw [h1 _ fun _ => hpl _ h2.2.1 h2.2.2.2.2.2, e]; rfl
    · filter_upwards [k₂, g₂] with x h1 h2
      rw [h1 _ fun _ => hpl _ h2.2.1 h2.2.2.2.2.2, e]; rfl
  · have e : ∀ K g, turnMean d.b.U K g = regular d.b.U fun _ => 1 := fun K g => ite_eq_left hU
    refine recovers_top hU hR hp (d.z a) hρ hh hM₁ hM₂ (N21_3.readSigma_le _ _) (N21_3.readSigma_le _ _)
      (K₁ := fun x => hole (d.z a) W (γ x a)) (K₂ := fun x => hole (d.z a) W (γ x b)) ?_ ?_ hc₁ hc₂
      (hf₁.comp measurable_fst) (hf₂.comp measurable_snd) ?_ ?_
    · exact g₁.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
    · exact g₂.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
    · filter_upwards [k₁] with x h1
      rw [h1 0 fun h => absurd hU h, e]; rfl
    · filter_upwards [k₂] with x h1
      rw [h1 0 fun h => absurd hU h, e]; rfl

/-! ### Reading from the pair -/

/-- The condition on one stored entry: the label, positive, and the cut is after the exit of the small window. -/
def Later {n : ℕ} (a : Fin n) (W : Window) (v : Entry n) : Prop :=
  v.1 = a ∧ v.2.1 ≠ .seed ∧ tm W v.2.2.2 < tcv v.2.1 ∧ etaAt (tm W v.2.2.2, v.2.2.2 0) ∉ points W

theorem meas_later {n : ℕ} (a : Fin n) (W : Window) : MeasurableSet {v : Entry n | Later a W v} := by
  have h1 : Measurable fun v : Entry n => v.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun v : Entry n => v.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun v : Entry n => tm W v.2.2.2 := (meas_tm W).comp h2
  have h4 : Measurable fun v : Entry n => etaAt (tm W v.2.2.2, v.2.2.2 0) :=
    meas_etaAt.comp (h3.prodMk ((measurable_pi_apply 0).comp h2))
  exact (measurable_fst (measurableSet_singleton a)).inter ((h1 measurableSet_seed).compl.inter
    ((measurableSet_lt h3 (measurable_tcv.comp h1)).inter (h4 W.isOpen.measurableSet).compl))

section

variable {n : ℕ} {p : Seed} {U W : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {q : Request n}

/-- **The stub from a stored entry.** -/
theorem entry_stub (h : Rg p (around U (z q.label)) (γ q.label)) (h0 : (0 : ℂ) ∈ points W)
    (hW : points W ⊆ points (exhauster (around U (z q.label)) 0)) {s : ℝ} (hc : q.atCut = .cut s) :
    (tm W (γ q.label) < s → Later q.label W (rep1 U z γ .geometric 0 q)) ∧
    (Later q.label W (rep1 U z γ .geometric 0 q) →
      rep q.label W (rep1 U z γ .geometric 0 q).2.2.2 = rep q.label W (γ q.label) ∧
      ix W (rep1 U z γ .geometric 0 q).2.2.2 = ix W (γ q.label) - q.index U z γ) := by
  have e : (rep1 U z γ .geometric 0 q).2.2.2 =
      Ray.addIndex (fun m => (γ q.label m).absolute s) (-q.index U z γ) := by
    show (if q.atCut = .seed then default else Ray.addIndex (q.atCut.sample (γ q.label))
      (-(if q.shows .geometric then 0 else q.index U z γ))) = _
    rw [ite_eq_right (by rw [hc]; exact RayCut.noConfusion), hc]
    rfl
  have e1 : (rep1 U z γ .geometric 0 q).2.1 = .cut s := hc
  have key : tm W (γ q.label) < s → _ := transfer h h0 hW s (-q.index U z γ)
  constructor
  · intro hs
    obtain ⟨h1, -, -, h2⟩ := key hs
    refine ⟨rfl, by rw [e1]; exact RayCut.noConfusion, ?_, ?_⟩
    · rw [e, e1, h1]; exact hs
    · rw [e, h1]; exact h2
  · rintro ⟨-, -, h1, h2⟩
    rw [e, e1] at h1
    rw [e] at h2 ⊢
    obtain ⟨h3, h4, h5, -⟩ := key (lt_of_entry h h0 s _ h1 h2)
    refine ⟨?_, by rw [h5, sub_eq_add_neg]⟩
    unfold rep
    rw [h3, h4]

end

/-- Small windows at the seeds. -/
theorem exists_windows {n : ℕ} (d : Survey n) {p : Seed} (H : ∀ i, ∃ g, Rg p (around d.b.U (d.z i)) g) :
    ∃ (Wk : Fin n → ℕ → Window) (ρ : Fin n → ℝ), ∀ i, 0 < ρ i ∧ ∀ k, points (Wk i k) = ball 0 (ρ i / (k + 1)) ∧
      exitWindow (Wk i k) (around d.b.U (d.z i)) ∧ points (Wk i k) ⊆ points (exhauster (around d.b.U (d.z i)) 0) ∧
      closedBall (d.z i) (ρ i / (k + 1)) ⊆ points d.b.U := by
  have h1 : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (0 : ℂ) ρ ⊆ points (exhauster (around d.b.U (d.z i)) 0) := fun i => by
    obtain ⟨g, hg⟩ := H i
    exact Metric.nhds_basis_closedBall.mem_iff.1 ((exhauster (around d.b.U (d.z i)) 0).isOpen.mem_nhds (hg.ex.1 0).1.1)
  choose ρ hρ hb using h1
  refine ⟨fun i k => ⟨ball 0 (ρ i / (k + 1)), isOpen_ball⟩, ρ, fun i => ⟨hρ i, fun k => ?_⟩⟩
  obtain ⟨g, hg⟩ := H i
  have hk : 0 < ρ i / ((k : ℝ) + 1) := div_pos (hρ i) (by positivity)
  have hle : ρ i / ((k : ℝ) + 1) ≤ ρ i := div_le_self (hρ i).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs : closedBall (0 : ℂ) (ρ i / (k + 1)) ⊆ points (exhauster (around d.b.U (d.z i)) 0) :=
    (closedBall_subset_closedBall hle).trans (hb i)
  have hV : points (exhauster (around d.b.U (d.z i)) 0) ⊆ points (around d.b.U (d.z i)) :=
    subset_closure.trans (hg.ex.1 0).1.2.2.2
  refine ⟨rfl, ⟨mem_ball_self hk, (convex_ball _ _).isConnected ⟨0, mem_ball_self hk⟩, ?_⟩,
    ball_subset_closedBall.trans hs, fun w hw => ?_⟩
  · show IsCompact (closure (ball (0 : ℂ) _)) ∧ closure (ball (0 : ℂ) _) ⊆ _
    rw [closure_ball _ hk.ne']
    exact ⟨isCompact_closedBall _ _, hs.trans hV⟩
  · have h2 : w - d.z i ∈ closedBall (0 : ℂ) (ρ i / (k + 1)) := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hw
    have h3 := hV (hs h2)
    have h4 : (w - d.z i) + d.z i ∈ points d.b.U := mem_around.1 h3
    rwa [sub_add_cancel] at h4

/-- **Step F of node 30.2: the relative integer of two requests at one seed.** -/
theorem common_seed_of {n : ℕ} (d : Survey n) (m : ℕ) : CommonSeedOf d m := by
  intro H1 Ω _ P r hs ha hc i j
  have hf := hs.2.2.2
  have := hf.2.1
  have hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i) := ae_all_iff.2 fun i =>
    N27_5FinHR.ae_rg1 hs.1 hf.1 (hf.2.2.2.1 i)
  obtain ⟨x₀, hx₀⟩ := hrg.exists
  have : NeZero n := ⟨(Fin.pos (r.s x₀ i).label).ne'⟩
  obtain ⟨Wk, ρ, hW⟩ := exists_windows d fun i => ⟨_, hx₀ i⟩
  have hZ : AEMeasurable (r.pairData i j) P := by
    refine aemeasurable_pair i j ?_
    obtain ⟨Ψ, hΨ, h1⟩ := record_disc hrg ha .geometric
    exact (hΨ.comp_aemeasurable (N25_1Fin.aemeasurable_record_all ha)).congr (h1.mono fun x hx => hx.symm)
  have hG : ∀ q : Fin n × Fin n × ℕ, ∃ G : Reports n × Reports n → ℤ, Measurable G ∧ (d.z q.2.1 = d.z q.1 →
      ∀ᵐ x ∂P, G (rep q.1 (Wk q.1 q.2.2) (r.γ x q.1), rep q.2.1 (Wk q.1 q.2.2) (r.γ x q.2.1)) =
        ix (Wk q.1 q.2.2) (r.γ x q.1) - ix (Wk q.1 q.2.2) (r.γ x q.2.1)) := by
    rintro ⟨a, b, k⟩
    by_cases hab : d.z b = d.z a
    · obtain ⟨h1, h2, h3, h4⟩ := (hW a).2 k
      obtain ⟨G, hG, h5⟩ := stub_diff d H1 hs hab (div_pos (hW a).1 (by positivity)) h1 h2 h3 h4
      exact ⟨G, hG, fun _ => h5⟩
    · exact ⟨0, measurable_const, fun h => absurd h hab⟩
  choose G hGm hG using hG
  let S : Option (Fin n × Fin n × ℕ) → Set (Reports n)
    | none => {l | (entry l 0).2.1 = .seed ∨ (entry l 1).2.1 = .seed ∨ d.z (entry l 0).1 ≠ d.z (entry l 1).1}
    | some q => {l | d.z q.2.1 = d.z q.1 ∧ Later q.1 (Wk q.1 q.2.2) (entry l 0) ∧ Later q.2.1 (Wk q.1 q.2.2) (entry l 1)}
  let f : Option (Fin n × Fin n × ℕ) → Reports n → ℤ
    | none => fun _ => 0
    | some q => fun l => G q (rep q.1 (Wk q.1 q.2.2) (entry l 0).2.2.2, rep q.2.1 (Wk q.1 q.2.2) (entry l 1).2.2.2) -
        ix (Wk q.1 q.2.2) (entry l 0).2.2.2 + ix (Wk q.1 q.2.2) (entry l 1).2.2.2
  have hray : ∀ k, Measurable fun l : Reports n => (entry l k).2.2.2 := fun k =>
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry k)))
  have hcut : ∀ k, Measurable fun l : Reports n => (entry l k).2.1 := fun k =>
    measurable_fst.comp (measurable_snd.comp (measurable_entry k))
  have hlab : ∀ k, Measurable fun l : Reports n => (entry l k).1 := fun k => measurable_fst.comp (measurable_entry k)
  -- the entries of the pair
  have he0 : ∀ x, entry (r.pairData i j x) 0 = rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x i) := fun x => by
    show entry (Request.report _ _ _ _ _) 0 = _
    rw [report_geometric]; rfl
  have he1 : ∀ x, entry (r.pairData i j x) 1 = rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x j) := fun x => by
    show entry (Request.report _ _ _ _ _) 1 = _
    rw [report_geometric]; rfl
  have hcu : ∀ x, Schedule.noFull (r.s x) → ∀ k, (r.s x k).atCut ≠ .seed → ∃ s, (r.s x k).atCut = .cut s := by
    intro x hx k hk
    rcases hq : (r.s x k).atCut with _ | s | _
    · exact absurd hq hk
    · exact ⟨s, rfl⟩
    · exact absurd hq (hx k)
  refine recovers_glue hZ S f ?_ ?_ ?_ ?_
  · rintro (_ | q)
    · exact (hcut 0 measurableSet_seed).union ((hcut 1 measurableSet_seed).union
        (((hlab 0).prodMk (hlab 1)) (Set.toFinite {t : Fin n × Fin n | d.z t.1 ≠ d.z t.2}).measurableSet))
    · exact (MeasurableSet.const _).inter ((measurable_entry 0 (meas_later _ _)).inter (measurable_entry 1 (meas_later _ _)))
  · rintro (_ | q)
    · exact measurable_const
    · exact (((hGm q).comp (((meas_rep _ _).comp (hray 0)).prodMk ((meas_rep _ _).comp (hray 1)))).sub
        ((meas_ix _).comp (hray 0))).add ((meas_ix _).comp (hray 1))
  · filter_upwards [hrg, hc] with x h1 h2
    by_cases h3 : r.pairData i j x ∈ S none
    · exact ⟨none, h3⟩
    have h4 : ¬((entry (r.pairData i j x) 0).2.1 = .seed ∨ (entry (r.pairData i j x) 1).2.1 = .seed ∨
      d.z (entry (r.pairData i j x) 0).1 ≠ d.z (entry (r.pairData i j x) 1).1) := h3
    rw [he0, he1] at h4
    push Not at h4
    obtain ⟨h5, h6, h7⟩ := h4
    change d.z (r.s x i).label = d.z (r.s x j).label at h7
    obtain ⟨s, hs⟩ := hcu x h2 i h5
    obtain ⟨t, ht⟩ := hcu x h2 j h6
    obtain ⟨k, hk1, hk2⟩ := ((tm_small (h1 (r.s x i).label) (fun k => ((hW (r.s x i).label).2 k).1) (hW _).1 s).and
      (tm_small (h1 (r.s x j).label) (fun k => ((hW (r.s x i).label).2 k).1) (hW _).1 t)).exists
    obtain ⟨-, w2, w3, -⟩ := (hW (r.s x i).label).2 k
    refine ⟨some ((r.s x i).label, (r.s x j).label, k), h7.symm, ?_, ?_⟩
    · rw [he0]; exact (entry_stub (h1 _) w2.1 w3 hs).1 hk1
    · rw [he1]; exact (entry_stub (h1 _) w2.1 (by rwa [← h7]) ht).1 hk2
  · rintro (_ | ⟨a, b, k⟩)
    · refine ae_of_all _ fun x hx => ?_
      have h4 : (entry (r.pairData i j x) 0).2.1 = .seed ∨ (entry (r.pairData i j x) 1).2.1 = .seed ∨
        d.z (entry (r.pairData i j x) 0).1 ≠ d.z (entry (r.pairData i j x) 1).1 := hx
      rw [he0, he1] at h4
      refine (ite_eq_right ?_).symm
      rintro ⟨h5, h6, h7⟩
      rcases h4 with h4 | h4 | h4
      exacts [h5 h4, h6 h4, h4 h7]
    · by_cases hab : d.z b = d.z a
      swap
      · exact ae_of_all _ fun x hx => absurd hx.1 hab
      filter_upwards [hrg, hc, hG (a, b, k) hab] with x h1 h2 h3 hx
      obtain ⟨-, h4, h5⟩ := hx
      show G (a, b, k) (rep a (Wk a k) (entry (r.pairData i j x) 0).2.2.2,
        rep b (Wk a k) (entry (r.pairData i j x) 1).2.2.2) - ix (Wk a k) (entry (r.pairData i j x) 0).2.2.2 +
          ix (Wk a k) (entry (r.pairData i j x) 1).2.2.2 = _
      change Later a (Wk a k) (entry (r.pairData i j x) 0) at h4
      change Later b (Wk a k) (entry (r.pairData i j x) 1) at h5
      rw [he0] at h4 ⊢
      rw [he1] at h5 ⊢
      obtain rfl : (r.s x i).label = a := h4.1
      obtain rfl : (r.s x j).label = b := h5.1
      have h6 : r.active x i := h4.2.1
      have h7 : r.active x j := h5.2.1
      obtain ⟨s, hs⟩ := hcu x h2 i h6
      obtain ⟨t, ht⟩ := hcu x h2 j h7
      obtain ⟨-, w2, w3, -⟩ := (hW (r.s x i).label).2 k
      obtain ⟨u1, u2⟩ := (entry_stub (h1 _) w2.1 w3 hs).2 h4
      obtain ⟨v1, v2⟩ := (entry_stub (h1 _) w2.1 (by rwa [hab]) ht).2 h5
      rw [ite_eq_left ⟨h6, h7, hab.symm⟩, u1, v1, u2, v2]
      have h8 : r.J x i = (r.s x i).index d.b.U d.z (r.γ x) - r.origin x := ite_eq_left h6
      have h9 : r.J x j = (r.s x j).index d.b.U d.z (r.γ x) - r.origin x := ite_eq_left h7
      rw [h3, h8, h9]
      ring

end IGBlueprint.Lib.N30_2FinF
