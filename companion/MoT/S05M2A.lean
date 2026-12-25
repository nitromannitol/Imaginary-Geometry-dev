import IGBlueprint.Lib.N28_2P2cComp
import IGBlueprint.Lib.N27_4WindowChartMeas
import MoT.S05M2Def

/-! # Piece M2, part (a): random open sets, their components, complements of random compact sets -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace InteractingSLE

namespace MoT.S05M2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `K ⊆ W` is a measurable condition on the open set `W`, for compact `K`. -/
theorem meas_sub {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {W : Window | K ⊆ points W} := by
  have h := (Lib.N27_4.measurableSet_window_compact_diff hK).compl
  have e : {W : Window | (K \ points W).Nonempty}ᶜ = {W : Window | K ⊆ points W} := by
    ext W
    simp only [mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty, sdiff_eq_empty]
  rwa [e] at h

theorem meas_ball {U : Ω → Window} (hU : Measurable U) (c : ℂ) (r : ℝ) :
    MeasurableSet {ω | closedBall c r ⊆ points (U ω)} := hU (meas_sub (isCompact_closedBall c r))

theorem window_iff {U : Ω → Window} :
    Measurable U ↔ ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
      MeasurableSet {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω)} := by
  refine ⟨fun h q r _ => meas_ball h _ _, fun h => ?_⟩
  refine measurable_generateFrom ?_
  rintro _ ⟨O, hO, rfl⟩
  have e : U ⁻¹' {V : Window | (O \ points V).Nonempty} =
      ⋃ q : ℚ × ℚ, ⋃ r : ℚ, ⋃ _ : 0 < r ∧ closedBall (rpt q) (r : ℝ) ⊆ O,
        {ω | closedBall (rpt q) (r : ℝ) ⊆ points (U ω)}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_compl_iff, exists_prop]
    constructor
    · rintro ⟨x, hx, hxU⟩
      obtain ⟨k, hk, hkO⟩ := exists_ratDisc hO hx
      have hr : 0 < ratDiscRadius k := dist_nonneg.trans_lt (mem_ball.1 hk)
      exact ⟨(ratDiscData k).1, (ratDiscData k).2, ⟨Rat.cast_pos.1 hr, hkO⟩,
        fun hs => hxU (hs (ball_subset_closedBall hk))⟩
    · rintro ⟨q, r, ⟨-, hO'⟩, hn⟩
      obtain ⟨x, hx, hxU⟩ := not_subset.1 hn
      exact ⟨x, hO' hx, hxU⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun hr =>
    (h q r hr.1).compl

/-- Membership of a moving point in a random open set. -/
theorem meas_mem : MeasurableSet {p : Window × ℂ | p.2 ∈ points p.1} :=
  Lib.N4_6ChartMeas.measurableSet_domain_prod (U := fun W : Window => points W) (fun W => W.isOpen)
    fun z r => meas_sub (isCompact_closedBall z r)

theorem meas_cpt : Measurable fun p : Window × ℂ => cpt p.1 p.2 :=
  window_iff.2 fun q r _ => Lib.N28_2P2c.meas_disc_comp (W := fun p : Window × ℂ => points p.1) (c := Prod.snd)
    (fun p => p.1.isOpen) (fun c r => meas_ball measurable_fst c r) measurable_snd (rpt q) r

theorem meas_lead (e : ℕ → ℂ) (n : ℕ) : MeasurableSet {U : Window | Lead e U n} := by
  have h1 : MeasurableSet {U : Window | e n ∈ points U} :=
    (measurable_id.prodMk measurable_const : Measurable fun U : Window => (U, e n)) meas_mem
  have h2 : ∀ j, MeasurableSet {U : Window | e j ∈ points (cpt U (e n))} := fun j =>
    ((meas_cpt.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const :
      Measurable fun U : Window => (cpt U (e n), e j)) meas_mem
  have h : {U : Window | Lead e U n} =
      {U | e n ∈ points U} ∩ ⋂ j, ⋂ _ : j < n, {U | e j ∈ points (cpt U (e n))}ᶜ := by
    ext U
    simp only [Lead, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [h]
  exact h1.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (h2 j).compl)

theorem cpt_eq {U : Window} {x y : ℂ} (h : y ∈ points (cpt U x)) : cpt U x = cpt U y :=
  TopologicalSpace.Opens.ext (connectedComponentIn_eq h)

theorem mem_cpt {U : Window} {x : ℂ} (h : x ∈ points U) : x ∈ points (cpt U x) := mem_connectedComponentIn h

theorem cpt_sub (U : Window) (x : ℂ) : points (cpt U x) ⊆ points U := connectedComponentIn_subset _ _

theorem unique_lead {e : ℕ → ℂ} (he : DenseRange e) {U : Window} {z : ℂ} (hz : z ∈ points U) :
    ∃! n, Lead e U n ∧ z ∈ points (cpt U (e n)) := by
  classical
  have hex : ∃ n, e n ∈ points (cpt U z) := he.exists_mem_open (cpt U z).isOpen ⟨z, mem_cpt hz⟩
  have h0 := Nat.find_spec hex
  have h1 := cpt_eq h0
  refine ⟨Nat.find hex, ⟨⟨cpt_sub _ _ h0, fun j hj => ?_⟩, ?_⟩, ?_⟩
  · rw [← h1]; exact Nat.find_min hex hj
  · rw [← h1]; exact mem_cpt hz
  · rintro m ⟨⟨hm, hm'⟩, hzm⟩
    have h2 : cpt U (e m) = cpt U z := cpt_eq hzm
    have h3 : e m ∈ points (cpt U z) := h2 ▸ mem_cpt hm
    refine le_antisymm (not_lt.1 fun hlt => hm' _ hlt ?_) (Nat.find_min' hex h3)
    rw [h2]; exact h0

theorem points_win {F : Set ℂ} (hF : IsClosed F) : points (win Fᶜ) = Fᶜ := hF.isOpen_compl.interior_eq

theorem off_hits {F : Ω → Set ℂ} (hF : ∀ ω, IsClosed (F ω))
    (h : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → MeasurableSet {ω | (closedBall (rpt q) (r : ℝ) ∩ F ω).Nonempty}) :
    Measurable fun ω => win (F ω)ᶜ := by
  refine window_iff.2 fun q r hr => ?_
  have e : {ω | closedBall (rpt q) (r : ℝ) ⊆ points (win (F ω)ᶜ)} =
      {ω | (closedBall (rpt q) (r : ℝ) ∩ F ω).Nonempty}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, points_win (hF ω), subset_compl_iff_disjoint_right,
      not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  rw [e]
  exact (h q r hr).compl

theorem off_compacts [MeasurableSpace (Compacts ℂ)] [BorelSpace (Compacts ℂ)] :
    Measurable fun K : Compacts ℂ => win (K : Set ℂ)ᶜ :=
  off_hits (fun K => K.isCompact.isClosed) fun q r _ => by
    have h := (Compacts.isClosed_inter_nonempty_of_isClosed
      (isClosed_closedBall (x := rpt q) (ε := (r : ℝ)))).measurableSet
    simpa only [inter_comm] using h

theorem off_image {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {T : Set X}
    (hT : IsCompact T) {η : Ω → X → ℂ} (hc : ∀ ω, ContinuousOn (η ω) T) (hm : ∀ t ∈ T, Measurable fun ω => η ω t) :
    Measurable fun ω => win (η ω '' T)ᶜ := by
  refine off_hits (fun ω => (hT.image_of_continuousOn (hc ω)).isClosed) fun q r _ => ?_
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense T
  have e : {ω | (closedBall (rpt q) (r : ℝ) ∩ η ω '' T).Nonempty} =
      ⋂ n : ℕ, ⋃ t ∈ s, {ω | dist (η ω (t : X)) (rpt q) < r + 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    have hcd : ContinuousOn (fun t => dist (η ω t) (rpt q)) T :=
      continuous_dist.comp_continuousOn ((hc ω).prodMk continuousOn_const)
    constructor
    · rintro ⟨_, hx, t, ht, rfl⟩ n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ho : IsOpen {t : T | dist (η ω (t : X)) (rpt q) < r + 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (continuousOn_iff_continuous_domRestrict.1 hcd) continuous_const
      obtain ⟨u, hu, hus⟩ := hsd.exists_mem_open ho ⟨⟨t, ht⟩, by
        have := mem_closedBall.1 hx
        show dist (η ω t) (rpt q) < _
        linarith⟩
      exact ⟨u, hu, hus⟩
    · intro h
      obtain ⟨t1, -, -⟩ := h 0
      obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn ⟨t1, t1.2⟩ hcd
      refine ⟨η ω t, mem_closedBall.2 (le_of_forall_pos_lt_add fun ε hε => ?_), t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨u, -, hu⟩ := h n
      have h2 : dist (η ω t) (rpt q) ≤ dist (η ω (u : X)) (rpt q) := hmin u.2
      linarith
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hs fun t _ =>
    measurableSet_lt ((hm t t.2).dist measurable_const) measurable_const

end MoT.S05M2
