import IGBlueprint.Lib.N79_1FedBevPst

/-!
# `BadEvent` of node 79.1: the family of paths of the past

`past_family`: for almost every code, the past up to a rational time is the union of the images of countably many measurable paths. The times are the rational times
and the last time at which there is a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N24_2Fin (pc pd)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N27_1Fin (proj_null)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {α : ℝ → ℝ} {G : Set Cod}

/-- What is known of the boundary values. -/
structure Edg (I : AnnularCut) (x : ℝ) (α : ℝ → ℝ) : Prop where
  marked : I.marked
  tip : TipRead I
  mem : x ∈ Ioo 0 I.modulus
  cont : Continuous α
  arg : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))
  map : ∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))

theorem Vs_iff (hE : Edg I x α) (hG : ∀ z ∈ G, Rn p I (pd z).1) {z : Cod} (hz : z ∈ G) {q : ℝ≥0 × C(unitInterval, ℂ)} :
    (z, q) ∈ Vs I α x G ↔ ∃ A Pt, Rp I x (pd z).1 A q.1 Pt ∧ ∀ v, q.2 v = Pt (tm q.1 v) :=
  Iff.trans ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩ (val_iff hE.marked hE.tip hE.mem hE.cont hE.arg (hG z hz))

/-- Two paths of a code agree where both are given. -/
theorem two_paths (hE : Edg I x α) (hG : ∀ z ∈ G, Rn p I (pd z).1) {z : Cod} (hz : z ∈ G) {A A' : Curve} {τ τ' : ℝ≥0} {Pt Pt' : ℝ≥0 → ℂ}
    (h : Rp I x (pd z).1 A τ Pt) (h' : Rp I x (pd z).1 A' τ' Pt') {u : ℝ≥0} (hu : u ≤ τ) (hu' : u ≤ τ') : Pt u = Pt' u := by
  have hA := (hG z hz).run.gen
  rcases le_total τ τ' with hl | hl
  · exact path_eq hE.marked hE.tip hA h h' hl ⟨zero_le, hu⟩
  · exact (path_eq hE.marked hE.tip hA h' h hl ⟨zero_le, hu'⟩).symm

/-- The path up to a measurable time. -/
theorem path_at (hE : Edg I x α) (hG : ∀ z ∈ G, Rn p I (pd z).1) (hm : MeasurableSet G) {Q : Measure Cod} [IsFiniteMeasure Q] (hQ : ∀ᵐ z ∂Q, z ∈ G)
    {σ : Cod → ℝ≥0} (hσ : Measurable σ) : ∃ (E : Set Cod) (f : Cod → C(unitInterval, ℂ)), MeasurableSet E ∧ Measurable f ∧
      ∀ᵐ z ∂Q, (z ∈ E ↔ ∃ A τ Pt, Rp I x (pd z).1 A τ Pt ∧ σ z ≤ τ) ∧
        ∀ A τ Pt, Rp I x (pd z).1 A τ Pt → σ z ≤ τ → ∀ v, f z v = Pt (tm (σ z) v) := by
  have hR : MeasurableSet (Vs I α x G ∩ {q | σ q.1 ≤ q.2.1}) :=
    (Vs_meas hE.marked hE.tip hE.mem hE.cont hE.map hG hm).inter (measurableSet_le (hσ.comp measurable_fst) (measurable_fst.comp measurable_snd))
  have hval : ∀ {z : Cod} {q : ℝ≥0 × C(unitInterval, ℂ)} {A : Curve} {Pt : ℝ≥0 → ℂ}, Rp I x (pd z).1 A q.1 Pt → (∀ v, q.2 v = Pt (tm q.1 v)) → σ z ≤ q.1 →
      ∀ v, cutp σ (z, q) v = Pt (tm (σ z) v) := fun {z q A Pt} h h1 h2 v => by
    show q.2 (pls q.1 (tm (σ z) v)) = _
    rw [h1, tm_pls h.pos ((tm_le _ v).trans h2)]
  obtain ⟨E, f, h1, h2, h3⟩ := sel (IGBlueprint.Lib.N24_2Fin.stdAe_std Q) hR (cutp_meas hσ) (by
    filter_upwards [hQ] with z hz q q' hq hq'
    obtain ⟨A, Pt, a1, a2⟩ := (Vs_iff hE hG hz).1 hq.1
    obtain ⟨A', Pt', b1, b2⟩ := (Vs_iff hE hG hz).1 hq'.1
    ext v : 1
    rw [hval a1 a2 hq.2, hval b1 b2 hq'.2]
    exact two_paths hE hG hz a1 b1 ((tm_le _ v).trans hq.2) ((tm_le _ v).trans hq'.2))
  refine ⟨E, f, h1, h2, ?_⟩
  filter_upwards [h3, hQ] with z ⟨a, b⟩ hz
  have key : ∀ A τ Pt, Rp I x (pd z).1 A τ Pt → ∃ Y : C(unitInterval, ℂ), ∀ v, Y v = Pt (tm τ v) := fun A τ Pt h =>
    ⟨⟨fun v => Pt (tm τ v), h.cont.comp_continuous (tm_cont.comp (continuous_const.prodMk continuous_id)) fun v => ⟨zero_le, tm_le τ v⟩⟩, fun _ => rfl⟩
  refine ⟨a.trans ⟨?_, ?_⟩, fun A τ Pt h hle v => ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨A, Pt, a1, -⟩ := (Vs_iff hE hG hz).1 hq.1
    exact ⟨A, _, Pt, a1, hq.2⟩
  · rintro ⟨A, τ, Pt, h, hle⟩
    obtain ⟨Y, hY⟩ := key A τ Pt h
    exact ⟨(τ, Y), (Vs_iff hE hG hz).2 ⟨A, Pt, h, hY⟩, hle⟩
  · obtain ⟨Y, hY⟩ := key A τ Pt h
    rw [← b (τ, Y) ⟨(Vs_iff hE hG hz).2 ⟨A, Pt, h, hY⟩, hle⟩]
    exact hval h hY hle v

/-- The last time before `s` at which there is a path. -/
def lst (I : AnnularCut) (x : ℝ) (s : ℝ≥0) (z : Cod) : ℝ := sSup {a | ∃ A τ Pt, Rp I x (pd z).1 A τ Pt ∧ a = min (τ : ℝ) s}

theorem lst_bdd (s : ℝ≥0) (z : Cod) : BddAbove {a : ℝ | ∃ A τ Pt, Rp I x (pd z).1 A τ Pt ∧ a = min (τ : ℝ) s} :=
  ⟨s, by rintro a ⟨A, τ, Pt, -, rfl⟩; exact min_le_right _ _⟩

theorem lst_nonneg (s : ℝ≥0) (z : Cod) : 0 ≤ lst I x s z :=
  Real.sSup_nonneg (by rintro a ⟨A, τ, Pt, -, rfl⟩; positivity)

theorem lst_meas (hE : Edg I x α) (hG : ∀ z ∈ G, Rn p I (pd z).1) (hm : MeasurableSet G) {Q : Measure Cod} [IsFiniteMeasure Q] (hQ : ∀ᵐ z ∂Q, z ∈ G)
    (s : ℝ≥0) : AEMeasurable (lst I x s) Q := by
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Ioi (mδ := NullMeasurableSpace.instMeasurableSpace (μ := Q)) (f := lst I x s) fun a => ?_
  show NullMeasurableSet {z | a < lst I x s z} Q
  by_cases ha : a < 0
  · have : {z | a < lst I x s z} = univ := eq_univ_of_forall fun z => ha.trans_le (lst_nonneg s z)
    rw [this]; exact nullMeasurableSet_univ
  have hR : MeasurableSet (Vs I α x G ∩ {q | a < min (q.2.1 : ℝ) s}) :=
    (Vs_meas hE.marked hE.tip hE.mem hE.cont hE.map hG hm).inter
      (measurableSet_lt measurable_const ((measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)).min measurable_const))
  refine (proj_null (IGBlueprint.Lib.N24_2Fin.stdAe_std Q) hR).congr ?_
  filter_upwards [hQ] with z hz
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨q, h1, h2⟩
    obtain ⟨A, Pt, a1, -⟩ := (Vs_iff hE hG hz).1 h1
    exact (show a < min (q.1 : ℝ) s from h2).trans_le (le_csSup (lst_bdd s z) ⟨A, _, Pt, a1, rfl⟩)
  · have h : a < lst I x s z := h
    by_cases hne : {a : ℝ | ∃ A τ Pt, Rp I x (pd z).1 A τ Pt ∧ a = min (τ : ℝ) s}.Nonempty
    · obtain ⟨b, ⟨A, τ, Pt, h1, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne h
      exact ⟨(τ, ⟨fun v => Pt (tm τ v), h1.cont.comp_continuous (tm_cont.comp (continuous_const.prodMk continuous_id)) fun v => ⟨zero_le, tm_le τ v⟩⟩),
        (Vs_iff hE hG hz).2 ⟨A, Pt, h1, fun _ => rfl⟩, h2⟩
    · unfold lst at h
      rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty] at h
      exact absurd h ha

/-- **The past is a countable union of measurable paths.** -/
theorem past_family (hE : Edg I x α) {Q : Measure Cod} [IsFiniteMeasure Q] (hQ : ∀ᵐ z ∂Q, Rn p I (pd z).1) (s : ℚ≥0) :
    ∃ (E : Option ℚ≥0 → Set Cod) (f : Option ℚ≥0 → Cod → C(unitInterval, ℂ)), (∀ n, MeasurableSet (E n)) ∧ (∀ n, Measurable (f n)) ∧
      ∀ᵐ z ∂Q, ∀ w : Sph, w ∈ Past I x (pd z).1 s ↔ ∃ n, z ∈ E n ∧ ∃ v, w = pt (f n z v) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hG : ∀ z ∈ Nᶜ, Rn p I (pd z).1 := fun z hz => by_contra fun h => hz (hN h)
  have hGQ : ∀ᵐ z ∂Q, z ∈ Nᶜ := by rw [ae_iff]; simpa using hN0
  have hL := lst_meas hE hG hNm.compl hGQ (s : ℝ≥0)
  set σ : Option ℚ≥0 → Cod → ℝ≥0 := fun n => n.elim (fun z => (hL.mk _ z).toNNReal) fun q _ => q with hσ
  have hσm : ∀ n, Measurable (σ n) := by
    rintro (_ | q)
    · exact hL.measurable_mk.real_toNNReal
    · exact measurable_const
  choose E f h1 h2 h3 using fun n => path_at hE hG hNm.compl hGQ (hσm n)
  refine ⟨fun n => n.elim (E none) fun q => if q ≤ s then E (some q) else ∅, f, ?_, h2, ?_⟩
  · rintro (_ | q)
    · exact h1 none
    · show MeasurableSet (if q ≤ s then E (some q) else ∅)
      split_ifs
      exacts [h1 _, .empty]
  filter_upwards [ae_all_iff.2 h3, hL.ae_eq_mk, hGQ] with z h hl hz w
  have hs0 : σ none z ≤ s := by
    show (hL.mk _ z).toNNReal ≤ s
    rw [← hl]
    exact Real.toNNReal_le_iff_le_coe.2 (Real.sSup_le (by rintro a ⟨A, τ, Pt, -, rfl⟩; exact min_le_right _ _) (by positivity))
  have hsn : ((σ none z : ℝ≥0) : ℝ) = lst I x s z := by
    show ((hL.mk _ z).toNNReal : ℝ) = _
    rw [← hl]; exact Real.coe_toNNReal _ (lst_nonneg _ z)
  constructor
  · rintro ⟨A, τ, Pt, hP, u, hus, huτ, rfl⟩
    have hu : (u : ℝ) ≤ lst I x s z :=
      (le_min (by exact_mod_cast huτ) (by exact_mod_cast hus)).trans (le_csSup (lst_bdd _ z) ⟨A, τ, Pt, hP, rfl⟩)
    rcases hu.eq_or_lt with he | hlt
    · have he' : u = σ none z := NNReal.eq (he.trans hsn.symm)
      have hle : σ none z ≤ τ := he' ▸ huτ
      refine ⟨none, ((h none).1).2 ⟨A, τ, Pt, hP, hle⟩, 1, ?_⟩
      rw [(h none).2 A τ Pt hP hle, he']; simp [tm]
    · have hne : {a : ℝ | ∃ A τ Pt, Rp I x (pd z).1 A τ Pt ∧ a = min (τ : ℝ) (s : ℝ≥0)}.Nonempty := ⟨_, A, τ, Pt, hP, rfl⟩
      obtain ⟨b, ⟨A', τ', Pt', hP', rfl⟩, h4⟩ := exists_lt_of_lt_csSup hne hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h4
      have hq0 : 0 ≤ q := by exact_mod_cast (u.coe_nonneg.trans hq1.le : (0:ℝ) ≤ q)
      lift q to ℚ≥0 using hq0
      have hq2' := lt_min_iff.1 hq2
      have hu' : u < (q : ℝ≥0) := by exact_mod_cast hq1
      have hqτ : (q : ℝ≥0) ≤ τ' := by exact_mod_cast hq2'.1.le
      have hqs : q ≤ s := by
        have h5 : ((q : ℚ) : ℝ) < ((s : ℝ≥0) : ℝ) := hq2'.2
        have h6 : ((s : ℝ≥0) : ℝ) = ((s : ℚ) : ℝ) := by
          rw [show ((s : ℝ≥0) : ℝ) = (s : ℝ) from rfl]; norm_cast
        rw [h6] at h5
        exact_mod_cast (Rat.cast_lt.1 h5).le
      refine ⟨some q, ?_, pls q u, ?_⟩
      · show z ∈ (if q ≤ s then E (some q) else ∅)
        rw [ite_eq_left hqs]
        exact ((h (some q)).1).2 ⟨A', τ', Pt', hP', hqτ⟩
      · rw [(h (some q)).2 A' τ' Pt' hP' hqτ, show tm (σ (some q) z) (pls q u) = u from tm_pls (zero_le.trans_lt hu') hu'.le,
          two_paths hE hG hz hP hP' huτ (hu'.le.trans hqτ)]
  · rintro ⟨n, hn, v, rfl⟩
    have key : σ n z ≤ s ∧ z ∈ E n := by
      rcases n with _ | q
      · exact ⟨hs0, hn⟩
      · have hn : z ∈ (if q ≤ s then E (some q) else ∅) := hn
        by_cases hqs : q ≤ s
        · rw [ite_eq_left hqs] at hn
          exact ⟨show ((q : ℚ≥0) : ℝ≥0) ≤ s by exact_mod_cast hqs, hn⟩
        · rw [ite_eq_right hqs] at hn; exact absurd hn (notMem_empty _)
    obtain ⟨A, τ, Pt, hP, hle⟩ := ((h n).1).1 key.2
    exact ⟨A, τ, Pt, hP, _, (tm_le _ v).trans key.1, (tm_le _ v).trans hle, by rw [(h n).2 A τ Pt hP hle]⟩

end IGBlueprint.Lib.N79_1FedBev
