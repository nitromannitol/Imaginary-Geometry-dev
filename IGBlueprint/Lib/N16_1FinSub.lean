import IGBlueprint.Lib.N16_1FinThr

/-!
# Node 16.1: folds of parts, of images under charts, and of stages

-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Folds and reparametrizations -/

theorem foldR_ne {q : ℝ} {p : Sph × Sph} (h : p ∈ foldR q) : p.1 ≠ p.2 := by
  obtain ⟨y, z, -, h1, rfl⟩ := h
  intro h2
  have := N15_5Fin.realPt_injective h2
  linarith

theorem ord_of_ofFun {q : ℝ} {F : ℝ → Sph} (hF : ContinuousOn F I) (h : Ord (foldR q) (Curve.ofFun F).run) :
    Ord (foldR q) F := by
  have h' := h
  obtain ⟨s, hs, t, ht, -, hR⟩ := h
  have hm : ∀ u ∈ I, ∃ v ∈ I, F v = (Curve.ofFun F).run u := fun u hu => by
    have h1 : (Curve.ofFun F).run u ∈ (Curve.ofFun F).trace := ⟨u, hu, rfl⟩
    rw [N5_2.trace_ofFun hF] at h1
    exact h1
  obtain ⟨s', hs', e1⟩ := hm s hs
  obtain ⟨t', ht', e2⟩ := hm t ht
  exact (ord_ofFun hF (clock_of_ne hF hs' ht' (by rw [e1, e2]; exact foldR_ne hR))).1 h'

theorem ord_to_ofFun {q : ℝ} {F : ℝ → Sph} (hF : ContinuousOn F I) (h : Ord (foldR q) F) :
    Ord (foldR q) (Curve.ofFun F).run := by
  have h' := h
  obtain ⟨s, hs, t, ht, -, hR⟩ := h
  exact (ord_ofFun hF (clock_of_ne hF hs ht (foldR_ne hR))).2 h'

theorem part_cont (c : Curve) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ContinuousOn (fun s => c.run (a + (b - a) * s)) I ∧ ∀ s ∈ I, a + (b - a) * s ∈ Icc a b := by
  have hm : ∀ s ∈ I, a + (b - a) * s ∈ Icc a b := by
    intro s hs
    have h1 : 0 ≤ (b - a) * s := mul_nonneg (by linarith) hs.1
    have h2 : (b - a) * s ≤ b - a := mul_le_of_le_one_right (by linarith) hs.2
    exact ⟨by linarith, by linarith⟩
  exact ⟨(N1_2.continuousOn_run c).comp (by fun_prop) fun s hs =>
    ⟨ha.1.trans (hm s hs).1, (hm s hs).2.trans hb.2⟩, hm⟩

/-- A fold of a part. -/
theorem fold_part {q : ℝ} {c : Curve} {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (h : Fold q (c.part a b)) : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s ≤ t ∧ (c.run s, c.run t) ∈ foldR q := by
  obtain ⟨hc, hm⟩ := part_cont c ha hb hab
  obtain ⟨s, hs, t, ht, hst, hR⟩ := ord_of_ofFun hc h
  exact ⟨_, hm s hs, _, hm t ht, by gcongr, hR⟩

theorem fold_part_of {q : ℝ} {c : Curve} {a b s t : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (hR : (c.run s, c.run t) ∈ foldR q) : Fold q (c.part a b) := by
  have hab := hs.1.trans hs.2
  obtain ⟨hc, hm⟩ := part_cont c ha hb hab
  refine ord_to_ofFun hc ?_
  have hlt : a < b := by
    refine lt_of_le_of_ne hab fun e => foldR_ne hR ?_
    have h1 : s = a := le_antisymm (hs.2.trans e.ge) hs.1
    have h2 : t = a := le_antisymm (ht.2.trans e.ge) ht.1
    rw [h1, h2]
  have hp : 0 < b - a := sub_pos.2 hlt
  have key : ∀ r ∈ Icc a b, (r - a) / (b - a) ∈ I ∧ a + (b - a) * ((r - a) / (b - a)) = r := fun r hr =>
    ⟨⟨div_nonneg (by linarith [hr.1]) hp.le, (div_le_one hp).2 (by linarith [hr.2])⟩, by field_simp; ring⟩
  refine ⟨_, (key s hs).1, _, (key t ht).1, by gcongr, ?_⟩
  simp only [(key s hs).2, (key t ht).2]
  exact hR

/-- **Folds under a chart** which is increasing on the negative axis. -/
theorem fold_map {q q' : ℝ} {c : Curve} (hc : c.trace ⊆ closure half) {f : SphereMap}
    (hf : ContinuousOn f (closure half))
    (hm : ∀ y z, q < y → y < z → (f (realPt (-z)), f (realPt (-y))) ∈ foldR q') (h : Fold q c) :
    Fold q' (c.map f) := by
  have hF : ContinuousOn (f ∘ c.run) I :=
    hf.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩
  refine ord_to_ofFun hF ?_
  obtain ⟨s, hs, t, ht, hst, y, z, h1, h2, h3⟩ := h
  refine ⟨s, hs, t, ht, hst, ?_⟩
  have e1 := congrArg Prod.fst h3
  have e2 := congrArg Prod.snd h3
  simp only at e1 e2
  rw [Function.comp_apply, Function.comp_apply, e1, e2]
  exact hm y z h1 h2

/-! ### Folds of a stage -/

/-- Times of a stage and of its path. -/
theorem Nice.fold_times {a : Stage} (h : Nice a) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    {x y : ℝ} (hx : a.path.run s = realPt x) (hy : a.path.run t = realPt y) (hxy : x ≠ y) :
    ∃ S T : ℝ≥0, S ≤ T ∧ a.η S = (x : ℂ) ∧ a.η T = (y : ℂ) ∧ ∀ r < T, ∃ u ∈ I, u ≤ t ∧ a.path.run u = pt (a.η r) := by
  have hr : ∀ u : I, a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) u) = PathMeasurable.raw a u :=
    fun u => by rw [h.path_eq]; exact N42_1Fin.run_Phi' h.clock_pos u
  have key : ∀ s ∈ I, ∀ x : ℝ, a.path.run s = realPt x → ∃ S : ℝ≥0, a.η S = (x : ℂ) ∧
      (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI S) : ℝ) = s := by
    intro s hs x hx
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) h.clock_pos ⟨s, hs⟩
    have hsu : a.path.run s = PathMeasurable.raw a u := by rw [← hr u, hu]
    rcases tauI_cases u with rfl | ⟨T, rfl⟩
    · rw [hsu, h.raw_one] at hx
      exact absurd hx.symm (OnePoint.coe_ne_infty _)
    · rw [hsu, h.raw_tau] at hx
      exact ⟨T, OnePoint.coe_injective hx, by rw [hu]⟩
  obtain ⟨S, hS, hS'⟩ := key s hs x hx
  obtain ⟨T, hT, hT'⟩ := key t ht y hy
  refine ⟨S, T, ?_, hS, hT, fun r hrT => ⟨_, (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI r)).2, ?_, ?_⟩⟩
  · by_contra hn
    have h1 : (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI T) : ℝ) ≤
        N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI S) :=
      N4_3Rep.Phi_mono (PathMeasurable.raw a) (N15_1.tau_strictMono.monotone (not_le.1 hn).le)
    rw [hS', hT'] at h1
    have h2 : s = t := le_antisymm hst h1
    rw [h2, hy] at hx
    exact hxy (N15_5Fin.realPt_injective hx).symm
  · have h1 : (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI r) : ℝ) ≤
        N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI T) :=
      N4_3Rep.Phi_mono (PathMeasurable.raw a) (N15_1.tau_strictMono.monotone hrT.le)
    rwa [hT'] at h1
  · rw [hr, h.raw_tau]

theorem Nice.fold_of {a : Stage} (h : Nice a) {S T : ℝ≥0} (hST : S ≤ T) {y z : ℝ} (hy : 0 < y) (hyz : y < z)
    (hS : a.η S = ((-z : ℝ) : ℂ)) (hT : a.η T = ((-y : ℝ) : ℂ)) : Fold 0 a.path := by
  have hr : ∀ u : I, a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) u) = PathMeasurable.raw a u :=
    fun u => by rw [h.path_eq]; exact N42_1Fin.run_Phi' h.clock_pos u
  refine ⟨_, (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI S)).2, _,
    (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI T)).2,
    N4_3Rep.Phi_mono (PathMeasurable.raw a) (N15_1.tau_strictMono.monotone hST), y, z, hy, hyz, ?_⟩
  rw [hr, hr, h.raw_tau, h.raw_tau, hS, hT]
  rfl

end IGBlueprint.Lib.N16_1Fin
