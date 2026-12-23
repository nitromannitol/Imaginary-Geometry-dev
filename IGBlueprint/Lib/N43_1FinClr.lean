import IGBlueprint.Lib.N43_1FinBase
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N9_4FinLnd

/-!
# Node 43.1: chords of words without marks at the opening

`bare_transfer`: by the comparison of node 4.1 the beginning of such a chord is almost surely the
beginning of a good chord without forces. `clear_hits`: every stretch of the chord whose past lies in
the open half-plane is represented by the codes of dense seeds and a basis of windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N27_1Fin (kcap inest karc CapChart hat kcap_region)
open IGBlueprint.Lib.N27_5Fin (mid points_mid)

local notation "I" => unitInterval

theorem bare_transfer {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {u : Word} (hu : u.ready)
    (hun : unobstructed N u) (h0 : ∀ s, u.cum s 0 = 0) {Q : Curve × HField → Prop}
    (hQ : ∀ᵐ w ∂paired k Word.bare, Q w) :
    ∀ᵐ w' ∂paired k u, ∃ w, Q w ∧ w.1.through N.inner.edge.trace = w'.1.through N.inner.edge.trace ∧
      restrictField N.middle.inside w.2 = restrictField N.middle.inside w'.2 := by
  have hb := N4_6.ready_bare
  have v0 := N4_6.idLaunch_valid hN hb
  have v1 := N4_6.idLaunch_valid hN hu
  have hE := ((N4_1Final.n4_1 k hk).1 N _ _ hN v0 v1 (N4_6.matches_of_flat hN k hb.1 hu.1
    (N4_6.unobstructed_bare N) hun fun s => (N4_6.cum_bare s).trans (h0 s).symm)).1
  have hpr : IsProbabilityMeasure (paired k Word.bare) := N4_1.isProbabilityMeasure_paired hk hb.1
  have h1 : ∀ᵐ y ∂(N4_6.idLaunch Word.bare).experiment N k, ∃ w, Q w ∧
      y = (w.1.through N.inner.edge.trace, restrictField N.middle.inside w.2) := by
    have hpr' : IsFiniteMeasure (paired k (N4_6.idLaunch Word.bare).word) := by
      show IsFiniteMeasure (paired k Word.bare); infer_instance
    refine N27_3Fin.ae_map_ae (N4_1.experiment_aemeasurable hN v0 hk) ?_
    filter_upwards [hQ, N4_1.ae_paired_geom hk hb.1] with w h1 h2
    exact ⟨w, h1, Prod.ext (N4_6.segment_id hN hb h2.1 h2.2) (N4_6.localField_id hN k _ _)⟩
  have h2 := hE.2.ae_le h1
  filter_upwards [ae_of_ae_map (N4_1.experiment_aemeasurable hN v1 hk) h2,
    N4_1.ae_paired_geom hk hu.1] with w' ⟨w, a1, a2⟩ a3
  refine ⟨w, a1, ?_, ?_⟩
  · exact (congrArg Prod.fst a2).symm.trans (N4_6.segment_id hN hu a3.1 a3.2)
  · exact (congrArg Prod.snd a2).symm.trans (N4_6.localField_id hN k _ _)

theorem hat_id {z : ℂ} : hat id id z = z := by unfold hat; split_ifs <;> rfl

theorem chart_id {δ : ℝ} (hδ : 0 < δ) : CapChart id δ id := by
  refine ⟨hδ, differentiableOn_id, injOn_id _, fun z hz => hz, ?_, rfl, fun z _ => rfl⟩
  exact ⟨differentiableOn_id, injOn_id _, fun z _ h => h, fun z _ h => h, fun z _ h => h, fun t _ => by
    rw [show deriv id (t : ℂ) = 1 from deriv_id _]; simp⟩

/-- The inner edge of the nest of plain caps. -/
theorem edge_id {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    (inest id id a D).inner.edge.trace = pt '' (karc a (D / 4) '' I) := by
  have hreg := (chart_id (δ := D + 1) (by linarith)).icap_region (a := a) (d := D / 4) ha (by linarith)
    (by linarith)
  show (Curve.ofFun (pt ∘ (hat id id ∘ karc a (D / 4)))).trace = _
  rw [N27_1Fin.edge_trace hreg.arc.cont, image_comp]
  congr 1
  rw [show hat id id = id from funext fun z => hat_id, image_id]

/-- Two curves with the same beginning have the same stretches before the cut. -/
theorem stretch_same {S : Set Sph} {c c' : Curve} (h : c.through S = c'.through S) {t t' : ℝ} (ht : 0 < t)
    (htt : t < t') (ht1 : t' ≤ 1) (hS : ∀ s ∈ Icc 0 t', c'.run s ∉ S) (hi : InjOn c'.run (Icc 0 t')) :
    ∃ T T', 0 < T ∧ T < T' ∧ T' ≤ 1 ∧ c'.part t t' = c.part T T' ∧ c.run T = c'.run t ∧
      ∀ x ∈ Icc 0 T', ∃ y ∈ Icc 0 t', c.run x = c'.run y := by
  set F := c.firstTime S with hF
  set F' := c'.firstTime S with hF'
  have f0 := N4_1.firstTime_mem c S
  have f0' := N4_1.firstTime_mem c' S
  have ht0 : 0 < t' := ht.trans htt
  have hF1 : t' ≤ F' := N61_1.le_firstTime_of ht1 fun s hs hst =>
    hS s ⟨hs.1, hst.le⟩
  have hFp : 0 < F' := ht0.trans_le hF1
  have e : Curve.ofRaw (partOf c'.rep 0 F') = Curve.ofRaw (partOf c.rep 0 F) := by
    rw [← part_eq_partOf, ← part_eq_partOf]; exact h.symm
  have key : ∀ (d : Curve) (G : ℝ), ∀ x ∈ I, ex (partOf d.rep 0 G) x = d.run (G * x) := fun d G x hx => by
    rw [ex_partOf _ hx, run_ex]; congr 1; ring
  have m1 : ∀ x ∈ Icc 0 (t' / F'), x ∈ I ∧ F' * x ∈ Icc 0 t' := fun x hx =>
    ⟨⟨hx.1, hx.2.trans ((div_le_one hFp).2 hF1)⟩, mul_nonneg hFp.le hx.1, by
      have := mul_le_mul_of_nonneg_left hx.2 hFp.le
      rwa [mul_div_cancel₀ _ hFp.ne'] at this⟩
  obtain ⟨r, r', h1, h2, h3, h4, h5, -, h6, -⟩ := twin_parts e (s := t / F') (s' := t' / F') (div_pos ht hFp)
    (div_lt_div_of_pos_right htt hFp) ((div_le_one hFp).2 hF1) (fun x hx y hy hxy => by
      rw [key _ _ x (m1 x hx).1, key _ _ y (m1 y hy).1] at hxy
      exact mul_left_cancel₀ hFp.ne' (hi (m1 x hx).2 (m1 y hy).2 hxy))
  have hst : c.run 0 = c'.run 0 := by
    have h7 := congrArg Curve.start e
    rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h7
    have h8 := key c F 0 ⟨le_rfl, zero_le_one⟩
    have h9 := key c' F' 0 ⟨le_rfl, zero_le_one⟩
    rw [mul_zero] at h8 h9
    rw [← h8, ← h9]
    have z0 : ∀ q : RawCurve, ex q 0 = q 0 := fun q => ex_coe q 0
    rw [z0, z0]
    exact h7.symm
  have rI : r ∈ I := ⟨h1.le, h2.le.trans h3⟩
  have rI' : r' ∈ I := ⟨(h1.trans h2).le, h3⟩
  have hs1 := m1 (t / F') ⟨(div_pos ht hFp).le, (div_lt_div_of_pos_right htt hFp).le⟩
  have h4' : c.run (F * r) = c'.run t := by
    rw [← key c F r rI, h5, key _ _ _ hs1.1, mul_div_cancel₀ _ hFp.ne']
  have hFpos : 0 < F := by
    refine lt_of_le_of_ne f0.1 fun h7 => ht.ne ?_
    rw [← h7, zero_mul, hst] at h4'
    exact hi ⟨le_rfl, ht0.le⟩ ⟨ht.le, htt.le⟩ h4'
  refine ⟨F * r, F * r', mul_pos hFpos h1, mul_lt_mul_of_pos_left h2 hFpos,
    (mul_le_of_le_one_right f0.1 h3).trans f0.2, ?_, h4', fun x hx => ?_⟩
  · rw [partOf_partOf _ hs1.1 (m1 (t' / F') ⟨(div_pos ht0 hFp).le, le_rfl⟩).1, partOf_partOf _ rI rI'] at h4
    have e2 : ∀ x : ℝ, 0 + (F' - 0) * (x / F') = x := fun x => by
      rw [sub_zero, zero_add, mul_div_cancel₀ _ hFp.ne']
    rw [e2, e2, sub_zero, zero_add, zero_add] at h4
    rw [part_eq_partOf, part_eq_partOf]
    exact h4
  · have hx' : x / F ∈ Icc 0 r' := ⟨div_nonneg hx.1 hFpos.le, (div_le_iff₀ hFpos).2 (by linarith [hx.2])⟩
    obtain ⟨y, hy, h7⟩ := h6 _ hx'
    refine ⟨F' * y, (m1 y hy).2, ?_⟩
    rw [key _ _ _ ⟨hx'.1, hx'.2.trans h3⟩, key _ _ _ (m1 y hy).1, mul_div_cancel₀ _ hFpos.ne'] at h7
    exact h7

/-- A compact piece of a curve from the origin lies in a high cap. -/
theorem exists_high {c : Curve} (h0 : c.start = pt 0) {t d : ℝ} (hd : 0 < d)
    (hH : ∀ s ∈ Ioc 0 t, c.run s ∈ pt '' H) : ∃ n : ℕ, ∀ s ∈ Ioc 0 t, c.run s ∈ pt '' kcap ((n : ℝ) + 1) d := by
  have hr0 : c.run 0 = pt 0 := h0
  -- the plain cap together with the lower half-plane near the origin is open
  set V : ℕ → Set Sph := fun n => pt '' {z : ℂ | z.re ^ 2 + z.im ^ 2 - 2 * ((n : ℝ) + 1) * z.im < d ^ 2} with hV
  have hVo : ∀ n, IsOpen (V n) := fun n => (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)
  have hK : IsCompact (c.run '' Icc 0 t) := isCompact_Icc.image (N17_2Window.continuous_run c)
  have him : ∀ s ∈ Icc 0 t, ∃ z : ℂ, 0 ≤ z.im ∧ c.run s = pt z ∧ (s = 0 → z = 0) := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · exact ⟨0, le_rfl, by rw [← h1, hr0], fun _ => rfl⟩
    · obtain ⟨z, hz, h2⟩ := hH s ⟨h1, hs.2⟩
      exact ⟨z, (show (0 : ℝ) < z.im from hz).le, h2.symm, fun h3 => absurd h3 h1.ne'⟩
  have hcov : c.run '' Icc 0 t ⊆ ⋃ n, V n := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, hr0]
      exact mem_iUnion.2 ⟨0, 0, by simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im]; nlinarith, rfl⟩
    · obtain ⟨z, hz, h2⟩ := hH s ⟨h1, hs.2⟩
      obtain ⟨n₀, hn₀⟩ := N27_1Fin.kcap_exhaust hz d
      obtain ⟨n, hn⟩ := exists_nat_ge n₀
      exact mem_iUnion.2 ⟨n, z, (hn₀ ((n : ℝ) + 1) (by linarith)).2, h2⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hVo hcov
  refine ⟨F.sup id, fun s hs => ?_⟩
  obtain ⟨z, hz, h2⟩ := hH s hs
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hF ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩)
  obtain ⟨hnF, y, hy, h3⟩ := mem_iUnion.1 hn
  rw [← h2] at h3
  obtain rfl := OnePoint.coe_injective h3
  have h4 : (n : ℝ) ≤ (F.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnF
  have h5 : (0 : ℝ) < y.im := hz
  have h6 : y.re ^ 2 + y.im ^ 2 - 2 * ((n : ℝ) + 1) * y.im < d ^ 2 := hy
  exact ⟨y, ⟨hz, by nlinarith⟩, h2⟩

theorem restrict_restrict {Y M O : Window} (hO : O ≤ M) (hM : M ≤ Y) (g : Fld Y) :
    restrictField O (restrictField M g) = restrictField O g := by
  rw [← N27_3Fin.pullAdd_self hO, ← N27_3Fin.pullAdd_self hM, ← N27_3Fin.pullAdd_self (hO.trans hM)]
  have q4 := N4_6FieldCompose.pullAdd_comp (U := Y) (V := M) (W := O) (f := fun v => v) (g := fun v => v)
    (a := fun _ => 0) (b := fun _ => 0) differentiableOn_id (injOn_id _) (fun v hv => hM hv)
    continuousOn_const differentiableOn_id (injOn_id _) (fun v hv => hO hv) continuousOn_const g
  exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero 0) g)

/-- **Stretches of a chord without marks at the opening are represented.** -/
theorem clear_hits {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {u : Word} (hu : u.ready) (h0 : ∀ s, u.cum s 0 = 0) {D : ℝ} (hD : 0 < D)
    (hun : ∀ s, ∀ x ∈ u.sites s, |x| ≤ D / 2 → x = 0) {q₀ : ℕ → ℂ} (hq₀ : denseList hWin q₀) {ι₀ : Type}
    [Countable ι₀] {w₀ : ι₀ → Window × Window} (hw₀ : Basis (points hWin) w₀) :
    ∀ᵐ w ∂paired k u, ∀ t t', 0 < t → t < t' → t' < 1 → (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' H) →
      ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ H → w.1.run t ∈ pt '' O →
        (w.1.part t t').trace ⊆ pt '' D' →
        Hits RepW (.flow k 0 0) 0 q₀ w₀ w.2 O D' (w.1.part t t') := by
  have key : ∀ n : ℕ, ∀ᵐ w' ∂paired k u, ∃ w : Curve × HField,
      ((w.1.Simple ∧ w.1.start = pt 0 ∧ w.1.trace ⊆ closure half ∧ w.1.finish = pole) ∧
        ∀ t t', 0 < t → t < t' → t' ≤ 1 →
        (∀ s ∈ Ioc 0 t', w.1.run s ∈ pt '' kcap ((n : ℝ) + 1) (D / 4)) →
        ∀ O D' : Set ℂ, IsOpen O → IsOpen D' → D' ⊆ points (mid ((n : ℝ) + 1) D) → w.1.run t ∈ pt '' O →
          (w.1.part t t').trace ⊆ pt '' D' →
          Hits RepW (.flow k 0 0) 0 q₀ w₀ w.2 O D' (w.1.part t t')) ∧
      w.1.through (pt '' (karc ((n : ℝ) + 1) (D / 4) '' I)) = w'.1.through (pt '' (karc ((n : ℝ) + 1) (D / 4) '' I)) ∧
      restrictField (mid ((n : ℝ) + 1) D) w.2 = restrictField (mid ((n : ℝ) + 1) D) w'.2 := by
    intro n
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN : (inest id id ((n : ℝ) + 1) D).valid := (chart_id (δ := D + 1) (by linarith)).inest_valid ha hD (by linarith)
    have e1 : (inest id id ((n : ℝ) + 1) D).middle.inside = mid ((n : ℝ) + 1) D := by
      show win (id '' kcap ((n : ℝ) + 1 + 1) (D / 3)) = win (kcap ((n : ℝ) + 1 + 1) (D / 3))
      rw [image_id]
    have hu' : unobstructed (inest id id ((n : ℝ) + 1) D) u := fun s x hx hx' => hun s x hx (by
      have h2 : x ∈ Icc (hat id id ((-(D / 2) : ℝ) : ℂ)).re (hat id id ((D / 2 : ℝ) : ℂ)).re := hx'
      rw [hat_id, hat_id, Complex.ofReal_re, Complex.ofReal_re] at h2
      exact abs_le.2 h2)
    have h1 := bare_transfer hk.1 hN hu hu' h0 ((bare_facts hk).and (bare_cap hk hS hF ha hD hq₀ hw₀))
    rw [edge_id ha hD, e1] at h1
    exact h1
  filter_upwards [ae_all_iff.2 key, N4_1.ae_paired_geom hk.1 hu.1,
    ae_of_ae_map measurable_fst.aemeasurable (by
      have h1 := IGBlueprint.Lib.N9_4Fin.ae_inj ⟨hk.1, hk.2.le⟩ hu
      rw [← N15_6.paired_fst hk.1 hu.1] at h1
      exact h1 : ∀ᵐ c ∂(paired k u).map Prod.fst, InjOn c.run (Ico 0 1))] with w' h1 ⟨h2, h3⟩ h4 t t' ht htt ht1 hH O D' hO hD' hDH hrO htr
  obtain ⟨n, hn⟩ := exists_high h2 (d := D / 4) (by linarith) hH
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨w, ⟨⟨b1, b2, b3, b4⟩, b5⟩, b6, b7⟩ := h1 n
  obtain ⟨T, T', c1, c2, c3, c4, c5, c6⟩ := stretch_same b6 ht htt ht1.le (fun s hs hs' => by
      rcases hs.1.eq_or_lt with h5 | h5
      · rw [← h5, show w'.1.run 0 = pt 0 from h2] at hs'
        obtain ⟨_, ⟨y, hy, rfl⟩, h6⟩ := hs'
        have h7 := N27_1Fin.karc_normSq ha (d := D / 4) (by linarith) y
        rw [OnePoint.coe_injective h6] at h7
        simp only [Complex.zero_re, Complex.zero_im] at h7
        nlinarith
      · obtain ⟨_, ⟨y, hy, rfl⟩, h6⟩ := hs'
        obtain ⟨z, hz, h7⟩ := hn s ⟨h5, hs.2⟩
        have h8 := N27_1Fin.karc_normSq ha (d := D / 4) (by linarith) y
        have h9 := hz.2
        rw [OnePoint.coe_injective (h7.trans h6.symm)] at h9
        exact h9.ne h8) (fun x hx y hy hxy => h4 (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1, hx.2.trans_lt ht1⟩)
        (show y ∈ Ico (0 : ℝ) 1 from ⟨hy.1, hy.2.trans_lt ht1⟩) hxy)
  have hcap : ∀ s ∈ Ioc 0 T', w.1.run s ∈ pt '' kcap ((n : ℝ) + 1) (D / 4) := fun s hs => by
    obtain ⟨y, hy, h5⟩ := c6 s ⟨hs.1.le, hs.2⟩
    rw [h5]
    refine hn y ⟨lt_of_le_of_ne hy.1 fun h6 => ?_, hy.2⟩
    rw [← h6, show w'.1.run 0 = pt 0 from h2, ← show w.1.run 0 = pt 0 from b2] at h5
    exact hs.1.ne' (b1 ⟨hs.1.le, hs.2.trans c3⟩ ⟨le_rfl, zero_le_one⟩ h5)
  have hM : IsOpen (points (mid ((n : ℝ) + 1) D)) := (mid ((n : ℝ) + 1) D).isOpen
  have htr' : (w.1.part T T').trace ⊆ pt '' (D' ∩ points (mid ((n : ℝ) + 1) D)) := by
    refine (subset_inter (c4 ▸ htr) ?_).trans (image_inter OnePoint.coe_injective).symm.subset
    rw [← c4]
    rw [part_eq_partOf, N19_2.trace_ofRaw]
    rintro _ ⟨x, rfl⟩
    rw [← ex_coe, ex_partOf _ x.2, ← run_ex]
    exact image_mono (kcap_mid hD) (hn _ ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩)
  obtain ⟨j, l, d1, d2, d3⟩ := b5 T T' c1 c2 c3 hcap O _ hO (hD'.inter hM) inter_subset_right (c5 ▸ hrO) htr'
  refine ⟨j, l, d1, d2.trans inter_subset_left, ?_⟩
  have e3 : restrictField (w₀ l).2 w.2 = restrictField (w₀ l).2 w'.2 := by
    have m1 : (w₀ l).2 ≤ mid ((n : ℝ) + 1) D := (subset_closure.trans d2).trans inter_subset_right
    have m2 : mid ((n : ℝ) + 1) D ≤ hWin := fun u hu => N27_5Fin.mid_up hu
    rw [← restrict_restrict m1 m2, ← restrict_restrict m1 m2, b7]
  rw [← c4, e3] at d3
  exact d3

end IGBlueprint.Lib.N43_1Fin
