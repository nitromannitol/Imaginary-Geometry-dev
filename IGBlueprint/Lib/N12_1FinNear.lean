import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N12_1FinLoc
import IGBlueprint.Lib.N6_5FinTwo

/-!
# Node 12.1: initial stubs and traces near the root

For simple curves with the same start, having a common initial stub is the same as having the same
trace near the start (`rel_of_near`, `near_of_rel`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq rad rad_pos rad_anti stub_stub measurable_stub Germ outside outside_eq)

/-- The same trace near `p`. -/
def Near (p : Sph) (A B : Set Sph) : Prop := ∀ᶠ x in 𝓝 p, x ∈ A ↔ x ∈ B

theorem Near.symm {p : Sph} {A B : Set Sph} (h : Near p A B) : Near p B A := h.mono fun _ h => h.symm
theorem Near.trans {p : Sph} {A B C : Set Sph} (h : Near p A B) (h' : Near p B C) : Near p A C :=
  (h.and h').mono fun _ h => h.1.trans h.2
theorem Near.refl (p : Sph) (A : Set Sph) : Near p A A := Eventually.of_forall fun _ => Iff.rfl
theorem Near.rfl' {p : Sph} {A B : Set Sph} (h : A = B) : Near p A B := h ▸ Near.refl p A

/-- Removing a compact set which misses `p` changes nothing near `p`. -/
theorem near_union {p : Sph} {A K : Set Sph} (hK : IsClosed K) (hp : p ∉ K) : Near p (A ∪ K) A := by
  filter_upwards [hK.isOpen_compl.mem_nhds hp] with x hx
  exact or_iff_left hx

theorem exists_small {p : Sph} {P : Sph → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ x ∈ sBall p (rad M), P x := by
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 h
  obtain ⟨M₀, h1⟩ := exists_rad (S := Uᶜ) hUo.isClosed_compl.isCompact (y := p) (fun h => h hpU)
  refine ⟨M₀, fun M hM x hx => hU ?_⟩
  by_contra hn
  exact h1 M hM hn hx

theorem ball_nhds (p : Sph) {r : ℝ} (hr : 0 < r) : ∀ᶠ x in 𝓝 p, x ∈ sBall p r := by
  have h := (N6_3.isClosed_outside p r).isOpen_compl.mem_nhds (x := p) (by
    rw [outside_eq]
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, CurveBorel.sdist_self]
    exact hr)
  filter_upwards [h] with x hx
  by_contra hn
  exact hx hn

/-- The first exit of a simple curve from a small ball. -/
theorem exit_facts {C : Curve} (hC : C.Simple) {r : ℝ} (hr : 0 < r) (hf : C.finish ∈ outside C.start r) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ C.stub r = C.part 0 a ∧ C.run a ∈ outside C.start r ∧
      ∀ t ∈ Ico 0 a, C.run t ∈ sBall C.start r := by
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ := N6_1C.exists_first (N6_3.isClosed_outside C.start r) C ⟨1, by
    rw [← N17_2Chart.run_coe]; exact hf⟩
  refine ⟨C.firstTime (outside C.start r), N6_3.firstTime_outside_pos C hr, N6_1C.firstTime_le_one _ _,
    N6_3.stub_eq C r, by rw [← hu, N17_2Chart.run_coe]; exact hu', fun t ht => ?_⟩
  have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans (N6_1C.firstTime_le_one _ _)⟩
  have := N6_1C.rep_not_mem_of_lt C (outside C.start r) (u := ⟨t, htI⟩) ht.2
  rw [← N17_2Chart.run_coe] at this
  by_contra hn
  exact this hn

/-- A piece of `C` inside the ball is a piece of `D`. -/
theorem inside_sub {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h0 : C.start = D.start) {r : ℝ}
    (hr : 0 < r) {a b : ℝ} (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : ∀ t ∈ Ico 0 a, C.run t ∈ sBall C.start r) (hbo : D.run b ∈ outside D.start r)
    (h : ∀ x ∈ sBall C.start r, x ∈ C.trace → x ∈ D.trace) :
    C.run '' Ico 0 a ⊆ D.run '' Ico 0 b := by
  rintro _ ⟨t, ht, rfl⟩
  have hsub : Icc 0 t ⊆ Ico 0 a := fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hsI : Icc 0 t ⊆ unitInterval := fun x hx => ⟨hx.1, (hx.2.trans ht.2.le).trans ha1⟩
  have hpre : IsPreconnected (C.run '' Icc 0 t) :=
    isPreconnected_Icc.image _ ((N1_2.continuousOn_run C).mono hsI)
  have hsD : C.run '' Icc 0 t ⊆ range D.rep := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← N7_1C.trace_eq_range]
    exact h _ (ha x (hsub hx)) ⟨x, hsI hx, rfl⟩
  have hemb : IsClosedEmbedding D.rep := D.rep.continuous.isClosedEmbedding (N7_1C.injective_rep hD)
  set S : Set unitInterval := D.rep ⁻¹' (C.run '' Icc 0 t) with hS
  have hSc : IsPreconnected S := by
    rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsD]
    exact hpre
  have h0S : (0 : unitInterval) ∈ S := by
    refine ⟨0, ⟨le_rfl, ht.1⟩, ?_⟩
    rw [← N17_2Chart.run_coe]
    exact h0
  obtain ⟨u, hu⟩ := hsD ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  have huS : u ∈ S := ⟨t, ⟨ht.1, le_rfl⟩, hu.symm⟩
  refine ⟨u, ⟨u.2.1, ?_⟩, by rw [N17_2Chart.run_coe]; exact hu⟩
  by_contra hn
  have hbS : (⟨b, hb.le, hb1⟩ : unitInterval) ∈ S :=
    hSc.ordConnected.out h0S huS ⟨Subtype.coe_le_coe.1 hb.le, Subtype.coe_le_coe.1 (not_lt.1 hn)⟩
  obtain ⟨x, hx, he⟩ := hbS
  rw [← N17_2Chart.run_coe] at he
  have := ha x (hsub hx)
  rw [he, h0] at this
  exact hbo this

theorem finish_ne {C : Curve} (hC : C.Simple) : C.finish ≠ C.start := fun h =>
  one_ne_zero (hC (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ unitInterval) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ unitInterval) h)

theorem closure_run {C : Curve} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    closure (C.run '' Ico 0 a) = C.run '' Icc 0 a := by
  have hc : ContinuousOn C.run (Icc 0 a) := (N1_2.continuousOn_run C).mono (Icc_subset_Icc_right ha1)
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image_of_continuousOn hc).isClosed
  · have h := (closure_Ico ha.ne ▸ hc : ContinuousOn C.run (closure (Ico 0 a))).image_closure
    rwa [closure_Ico ha.ne] at h

/-- **The trace near the start fixes small stubs.** -/
theorem rel_of_near {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h0 : C.start = D.start)
    (h : Near C.start C.trace D.trace) : Rel stubSeq C D := by
  have h1 : ∀ᶠ x in 𝓝 C.start, x ≠ C.finish ∧ x ≠ D.finish :=
    ((continuous_id.tendsto _).eventually (isOpen_ne.mem_nhds (finish_ne hC).symm)).and
      ((continuous_id.tendsto _).eventually (isOpen_ne.mem_nhds (show C.start ≠ D.finish from h0 ▸ (finish_ne hD).symm)))
  obtain ⟨M, hM⟩ := exists_small (h.and h1)
  have hM := hM M le_rfl
  have hr := rad_pos M
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := exit_facts hC hr (by
    by_contra hn; exact (hM _ (not_not.1 hn)).2.1 rfl)
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := exit_facts hD hr (by
    by_contra hn; exact (hM _ (h0 ▸ not_not.1 hn)).2.2 rfl)
  have e1 : C.run '' Ico 0 a = D.run '' Ico 0 b := Subset.antisymm
    (inside_sub hC hD h0 hr a2 b1 b2 a5 b4 fun x hx => (hM x hx).1.1)
    (inside_sub hD hC h0.symm hr b2 a1 a2 b5 a4 fun x hx => (hM x (h0 ▸ hx)).1.2)
  have e2 : C.run '' Icc 0 a = D.run '' Icc 0 b := by
    rw [← closure_run a1 a2, ← closure_run b1 b2, e1]
  have e3 : C.run a = D.run b := by
    obtain ⟨t, ht, he⟩ : C.run a ∈ D.run '' Icc 0 b := e2 ▸ ⟨a, ⟨a1.le, le_rfl⟩, rfl⟩
    rcases ht.2.lt_or_eq with h2 | h2
    · exact absurd (h0 ▸ he ▸ b5 t ⟨ht.1, h2⟩) a4
    · rw [← he, h2]
  refine ⟨M, ?_⟩
  show C.stub (rad M) = D.stub (rad M)
  rw [a3, b3]
  exact IGBlueprint.Lib.N6_5Fin.part_ext hC hD le_rfl a1 a2 le_rfl b1 b2 e2 h0 e3

theorem stub_near {C : Curve} (hC : C.Simple) (n : ℕ) : Near C.start (stubSeq n C).trace C.trace := by
  have hr := rad_pos n
  set a := C.firstTime (outside C.start (rad n)) with ha
  have h1 : 0 < a := N6_3.firstTime_outside_pos C hr
  have h2 : a ≤ 1 := N6_1C.firstTime_le_one _ _
  have e : (stubSeq n C).trace = C.run '' Icc 0 a := N15_1.trace_part C le_rfl h1.le h2
  have hK : IsCompact (C.run '' Icc a 1) :=
    isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run C).mono (Icc_subset_Icc_left h1.le))
  have e2 : C.trace = C.run '' Icc 0 a ∪ C.run '' Icc a 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc h1.le h2]; rfl
  rw [e, e2]
  refine (near_union hK.isClosed ?_).symm
  rintro ⟨t, ht, he⟩
  have := hC (⟨h1.le.trans ht.1, ht.2⟩ : t ∈ unitInterval) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ unitInterval) he
  linarith [ht.1]

theorem stub_start (C : Curve) (n : ℕ) : (stubSeq n C).start = C.start := N1_1J.part_start _ _ _

/-- **Small stubs fix the trace near the start.** -/
theorem near_of_rel {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : Rel stubSeq C D) :
    C.start = D.start ∧ Near C.start C.trace D.trace := by
  obtain ⟨n, hn⟩ := h
  have e : C.start = D.start := by rw [← stub_start C n, hn, stub_start]
  refine ⟨e, (stub_near hC n).symm.trans ?_⟩
  rw [hn, e]
  exact stub_near hD n

/-- A chart carries sets which agree near a point to sets which agree near its image. -/
theorem near_map {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    {A B : Set Sph} (hA : A ⊆ closure half) (hB : B ⊆ closure half) {p : Sph} (hp : p ∈ closure half)
    (h : Near p A B) : Near (f p) (f '' A) (f '' B) := by
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 h
  have hK : IsCompact (closure half \ U) := (isClosed_closure.sdiff hUo).isCompact
  have hK' : IsClosed (f '' (closure half \ U)) := (hK.image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hn : f p ∉ f '' (closure half \ U) := by
    rintro ⟨q, hq, he⟩
    exact hq.2 (hi hq.1 hp he ▸ hpU)
  filter_upwards [hK'.isOpen_compl.mem_nhds hn] with y hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxU : x ∈ U := by by_contra h'; exact hy ⟨x, ⟨hA hx, h'⟩, rfl⟩
    exact ⟨x, (hU hxU).1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxU : x ∈ U := by by_contra h'; exact hy ⟨x, ⟨hB hx, h'⟩, rfl⟩
    exact ⟨x, (hU hxU).2 hx, rfl⟩

/-- The image of a common initial stub in one chart. -/
theorem rel_map {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    {C D : Curve} (hC : C.Simple) (hD : D.Simple) (hCs : C.trace ⊆ closure half) (hDs : D.trace ⊆ closure half)
    (h : Rel stubSeq C D) : Rel stubSeq (C.map f) (D.map f) := by
  obtain ⟨h0, h1⟩ := near_of_rel hC hD h
  obtain ⟨c1, -, c2⟩ := N7_3Fin.map_facts hCs hf
  obtain ⟨d1, -, d2⟩ := N7_3Fin.map_facts hDs hf
  refine rel_of_near (N7_3Fin.simple_map hC hCs hf hi) (N7_3Fin.simple_map hD hDs hf hi)
    (by rw [c1, d1, h0]) ?_
  rw [c1, c2, d2]
  exact near_map hf hi hCs hDs (hCs (N7_3Fin.start_mem C)) h1

end IGBlueprint.Lib.N12_1Fin
