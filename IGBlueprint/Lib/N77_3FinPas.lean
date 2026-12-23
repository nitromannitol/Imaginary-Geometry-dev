import IGBlueprint.Lib.N77_3FinZer
import IGBlueprint.Lib.N77_3FinBack
import IGBlueprint.Lib.N8_1FinVal

/-!
# Node 77.3: the null events of stopped chords correspond under an inclusion

`pass`: let `F` be an inclusion of the half-plane with one missing interval on the right, and let the partial sums of the
ready words `w` and `v` agree through `F` off this interval. Consider the chords up to their first visits of the closed sets
`V` and `V'`, which correspond under `F`. On the paths which do not meet the missing interval, the two laws have the same
null events, read through `F`. The chords may end on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N10_6Fin (Tm)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit)

local notation "farL" => N6_4Fin.far

variable {F L : SphereMap} {a b k j j' p q : ℝ} {w v : Word} {V V' D : Set Sph} {M M₁ M₂ : Set Curve}

/-- A property of almost every stage, as a property of almost every path. -/
theorem stage_path (hk : ordinary k) (hw : w.ready) {P : Stage → Prop} (h : ∀ᵐ c ∂stageLaw k w, P c) :
    ∀ᵐ X ∂chordal k w, ∃ c, c.path = X ∧ P c := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hw
  rw [← h2] at h
  filter_upwards [ae_of_ae_map h1.aemeasurable h, h3] with X h4 h5
  exact ⟨_, h5.1, h4⟩

theorem pt0_far {j : ℝ} (hj : 0 < j) : pt 0 ∉ farL j := fun h => by
  rw [← N7_3Fin.realPt_zero, real_far] at h; exact absurd h (not_le.2 hj)

/-- The lens maps the closed half-plane without its missing interval off a smaller interval. -/
theorem lens_off (I : Incl L p q) (h : ∀ x : ℝ, x ∉ Icc p q → ∃ y : ℝ, y ∉ Icc a b ∧ L (realPt x) = realPt y) {x : Sph}
    (hx : x ∈ Off p q) : L x ∈ Off a b := by
  refine ⟨I.mapsCl hx.1, ?_⟩
  rintro ⟨y, hy, e⟩
  rcases N5_3Fin.half_cases hx.1 with h1 | rfl | ⟨u, rfl⟩
  · exact real_notMem y (e ▸ I.maps h1)
  · rw [I.top] at e; exact OnePoint.coe_ne_infty _ e
  · obtain ⟨z, hz, e'⟩ := h u fun hu => hx.2 ⟨u, hu, rfl⟩
    rw [e'] at e
    exact hz (N6_4Fin.realPt_inj e ▸ hy)

/-- The far parts and the stopping sets correspond through a lens. -/
theorem lens_match (IL : Incl L p q) (h : ∀ x : ℝ, x ∉ Icc p q → ∃ y : ℝ, y ∉ Icc a b ∧ L (realPt x) = realPt y)
    (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) (hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V') :
    ∀ x ∈ Off p q, L x ∈ farL j ∪ V ↔ (F ∘ L) x ∈ farL j' ∪ V' := fun _ hx =>
  or_congr (far_match I hj hj' (lens_off IL h hx)) (hm _ (lens_off IL h hx))

/-- The setting of the comparison: an inclusion, two words with corresponding marks and partial sums, two stopping sets. -/
structure Setting (k : ℝ) (F : SphereMap) (a b j j' : ℝ) (w v : Word) (V V' : Set Sph) (M₁ M₂ : Set Curve) : Prop where
  hk : ordinary k
  I : Incl F a b
  hj : j ∈ Ioo a b
  hj' : realPt j' ∉ F '' closure half
  hw : w.ready
  hv : v.ready
  same : Same k F a b w v
  fit : Fit F a b w v
  hV : IsClosed V
  hV' : IsClosed V'
  hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V'
  h0 : pt 0 ∉ V
  H : Mtc F a b M₁ M₂

namespace Setting

theorem zero (T : Setting k F a b j j' w v V V' M₁ M₂) : pt 0 ∉ farL j ∪ V ∧ pt 0 ∉ farL j' ∪ V' := by
  have hO : pt 0 ∈ Off a b := ⟨N17_2Chart.pt_zero_mem, by
    rintro ⟨y, hy, e⟩
    rw [← N7_3Fin.realPt_zero] at e
    rw [N7_3Fin.realPt_inj e] at hy
    exact absurd hy.1 (not_le.2 T.I.apos)⟩
  refine ⟨fun h => h.elim (pt0_far (T.I.apos.trans T.hj.1)) T.h0, fun h => h.elim (pt0_far (gap_pos T.I T.hj')) fun h => ?_⟩
  exact T.h0 ((T.hm _ hO).2 (by rw [T.I.zero]; exact h))

theorem closed (T : Setting k F a b j j' w v V V' M₁ M₂) : IsClosed (farL j ∪ V) ∧ IsClosed (farL j' ∪ V') :=
  ⟨(N6_4Fin.isClosed_far j).union T.hV, (N6_4Fin.isClosed_far j').union T.hV'⟩

/-- Room between a compact set and the missing interval. -/
theorem room {K : Set Sph} (hK : IsCompact K) (hKO : K ⊆ Off a b) (ha0 : 0 < a) (hab : a < b) :
    ∃ p q : ℚ, (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < (q : ℝ) ∧ Disjoint K (realPt '' Icc (p : ℝ) q) := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hU : IsOpen (realPt ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage hc
  have hsub : ∀ x ∈ Icc a b, realPt x ∈ Kᶜ := fun x hx h => (hKO h).2 ⟨x, hx, rfl⟩
  obtain ⟨δ₁, h1, h1'⟩ := Metric.isOpen_iff.1 hU a (hsub a ⟨le_rfl, hab.le⟩)
  obtain ⟨δ₂, h2, h2'⟩ := Metric.isOpen_iff.1 hU b (hsub b ⟨hab.le, le_rfl⟩)
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (max_lt ha0 (show a - δ₁ < a by linarith))
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show b < b + δ₂ by linarith)
  refine ⟨p, q, (le_max_left _ _).trans_lt p1, p2, q1, disjoint_right.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have p1' := (le_max_right _ _).trans_lt p1
  rcases lt_or_ge x a with h | h
  · exact h1' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1])
  rcases le_or_gt x b with h' | h'
  · exact hsub x ⟨h, h'⟩
  · exact h2' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2])

/-- The lens at rational data, and its composition with the inclusion. -/
theorem lens_pack (T : Setting k F a b j j' w v V V' M₁ M₂) {p q r : ℝ} (p1 : 0 < p) (p2 : p < a) (q1 : b < q)
    (r1 : 0 < r) (r2 : r < 1) : Incl (lens p q r) p (lensQ p q r) ∧ Incl (F ∘ lens p q r) p (lensQ p q r) ∧
      realPt j ∉ lens p q r '' closure half ∧ (∀ x ∈ Off p (lensQ p q r), lens p q r x ∈ Off a b) ∧
      ∀ x ∈ Off p (lensQ p q r), lens p q r x ∈ farL j ∪ V ↔ (F ∘ lens p q r) x ∈ farL j' ∪ V' := by
  have h₀ : p < q := by linarith [T.I.ab]
  have IL : Incl (lens p q r) p (lensQ p q r) := lens_incl p1 h₀ r1 r2
  have hre : ∀ x : ℝ, x ∉ Icc p (lensQ p q r) → ∃ y : ℝ, y ∉ Icc a b ∧ lens p q r (realPt x) = realPt y := fun x hx => by
    obtain ⟨y, hy, he⟩ := lens_real p1 h₀ r1 hx
    exact ⟨y, fun h => hy ⟨p2.le.trans h.1, h.2.trans q1.le⟩, he⟩
  exact ⟨IL, T.I.comp IL hre, lens_gap h₀ r1 r2 p1 ⟨p2.trans T.hj.1, T.hj.2.trans q1⟩, fun x hx => lens_off IL hre hx,
    lens_match IL hre T.I T.hj T.hj' T.hm⟩

/-- **From the second word to the first one.** -/
theorem fwd (T : Setting k F a b j j' w v V V' M₁ M₂) (h : ∀ᵐ Y ∂chordal k v, Y.through V' ∉ M₂) :
    ∀ᵐ X ∂chordal k w, X.through V ∉ M₁ := by
  have hk := T.hk
  have I := T.I
  obtain ⟨z1, z2⟩ := T.zero
  obtain ⟨c1, c2⟩ := T.closed
  set D := farL j ∪ V with hD
  set D' := farL j' ∪ V' with hD'
  rw [zer_iff hk T.hw T.hV c1 z1 T.H.m1]
  have hY := stage_path hk T.hv ((ok_ae hk T.hv c2 z2).and ((zer_iff hk T.hv T.hV' c2 z2 T.H.m2).1 h))
  have hX := stage_path hk T.hw (ok_ae hk T.hw c1 z1)
  have hall : ∀ᵐ X ∂chordal k w, ∀ p q r : ℚ, (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < (q : ℝ) ∧ (0 : ℝ) < r ∧ (r : ℝ) < 1 →
      ∀ c, Ok w D c → c.path = X → (X.through D).trace ⊆ lens p q r '' Off p (lensQ p q r) →
        Zer k w V D M₁ c := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro r
    by_cases hh : (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < (q : ℝ) ∧ (0 : ℝ) < r ∧ (r : ℝ) < 1
    swap
    · exact Eventually.of_forall fun X e1 => absurd e1 hh
    obtain ⟨p1, p2, q1, r1, r2⟩ := hh
    obtain ⟨IL, IG, hgap, hoff, hmL⟩ := T.lens_pack p1 p2 q1 r1 r2
    obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := couple_gen (N4_1Final.n4_1 k hk.1).1 (N4_1Final.n4_1 k hk.1).2 hk.1 I T.hw T.hv
      T.same p1 p2 q1 r1 r2
    have e1 : J.map (fun x => x.1.1) = chordal k w := by
      rw [← N15_6.paired_fst hk.1 T.hw.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
      rfl
    have t1 := hX
    rw [← e1] at t1
    have t1' := ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable t1
    have t2 := hY
    rw [← N15_6.paired_fst hk.1 T.hv.1] at t2
    have t2' := ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable t2))
    have key : ∀ᵐ x ∂J, ∀ c, Ok w D c → c.path = x.1.1 →
        (x.1.1.through D).trace ⊆ lens p q r '' Off p (lensQ p q r) → Zer k w V D M₁ c := by
      filter_upwards [hJe, t2'] with x hx ⟨d, h2, h3, h4⟩ c h5 h6 h7
      have hsim := h5.simple
      rw [h6] at hsim
      have hli := h5.line
      rw [h6] at hli
      have hsim' := h3.simple
      rw [h2] at hsim'
      have hli' := h3.line
      rw [h2] at hli'
      obtain ⟨ξ, hξ⟩ := trail IL IG hgap hsim hsim' hli.zero hli.sub hli'.zero hli'.sub hx c1 subset_union_left z1 c2 hmL h7
      have hξh : ξ.trace ⊆ closure half := hξ.sub.trans off_sub
      have e2 : x.2.1.through D' = (x.1.1.through D).map F := by
        rw [← hξ.one, N17_2Chart.map_map cpt_half cpt_half hξh IL.cont IL.mapsCl I.cont, ← hξ.two]
      have e3 : (x.1.1.through D).trace ⊆ Off a b := by
        rw [← hξ.one, N6_4Fin.trace_map_on cpt_half hξh IL.cont]
        rintro _ ⟨y, hy, rfl⟩; exact hoff _ (hξ.sub hy)
      refine (link_zer hk I T.hj T.hj' T.hw.1 T.hv.1 T.fit T.hV T.hV' T.hm T.h0 T.H h5 h3 z1 z2 ?_ ?_).2 h4
      · rw [h6]; exact e3
      · rw [h6, h2]; exact e2
    have := AeFactor.ae_map_of_ae (measurable_fst.comp measurable_fst)
      (p := fun X : Curve => ∀ c, Ok w D c → c.path = X →
        (X.through D).trace ⊆ lens p q r '' Off p (lensQ p q r) → Zer k w V D M₁ c) key
    rw [show J.map (Prod.fst ∘ Prod.fst) = chordal k w from e1] at this
    exact this.mono fun X hX _ => hX
  have hall' := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 T.hw.1) hall
  filter_upwards [hall', ok_ae hk T.hw c1 z1] with c h1 h2
  by_cases h3 : (c.path.through D).trace ⊆ Off a b
  swap
  · exact zer_out hk T.hV c1 z1 subset_union_right T.H.sub1 h2 h3
  have hK := N4_1.isCompact_trace (c.path.through D)
  obtain ⟨p, q, p1, p2, q1, p3⟩ := room hK h3 I.apos I.ab
  have h₀ : (p : ℝ) < q := by linarith [I.ab]
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover p1 h₀ hK (h3.trans off_sub) p3
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have r0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt r1
  refine h1 p q r ⟨p1, p2, q1, r0, r2⟩ c h2 rfl fun y hy => ?_
  obtain ⟨z, hz, hn, he⟩ := hcov r ⟨(le_max_left _ _).trans_lt r1, r2⟩ r0 y hy
  exact ⟨z, ⟨hz, hn⟩, he⟩

/-- **From the first word to the second one.** -/
theorem bwd (T : Setting k F a b j j' w v V V' M₁ M₂) (h : ∀ᵐ X ∂chordal k w, X.through V ∉ M₁) :
    ∀ᵐ Y ∂chordal k v, Y.through V' ∉ M₂ := by
  have hk := T.hk
  have I := T.I
  obtain ⟨z1, z2⟩ := T.zero
  obtain ⟨c1, c2⟩ := T.closed
  set D := farL j ∪ V with hD
  set D' := farL j' ∪ V' with hD'
  rw [zer_iff hk T.hv T.hV' c2 z2 T.H.m2]
  have hX := stage_path hk T.hw ((ok_ae hk T.hw c1 z1).and ((zer_iff hk T.hw T.hV c1 z1 T.H.m1).1 h))
  have hall : ∀ᵐ Y ∂chordal k v, ∀ p q r : ℚ, (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < (q : ℝ) ∧ (0 : ℝ) < r ∧ (r : ℝ) < 1 →
      ∀ d, Ok v D' d → d.path = Y → (Y.through D').trace ⊆ (F ∘ lens p q r) '' Off p (lensQ p q r) →
        Zer k v V' D' M₂ d := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro r
    by_cases hh : (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < (q : ℝ) ∧ (0 : ℝ) < r ∧ (r : ℝ) < 1
    swap
    · exact Eventually.of_forall fun X e1 => absurd e1 hh
    obtain ⟨p1, p2, q1, r1, r2⟩ := hh
    obtain ⟨IL, IG, -, hoff, hmL⟩ := T.lens_pack p1 p2 q1 r1 r2
    obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := couple_back (N4_1Final.n4_1 k hk.1).1 (N4_1Final.n4_1 k hk.1).2 hk.1 I T.hw T.hv
      T.same p1 p2 q1 r1 r2
    have hgap : realPt j' ∉ (F ∘ lens p q r) '' closure half := by
      rintro ⟨x, hx, e⟩; exact T.hj' ⟨_, IL.mapsCl hx, e⟩
    have e1 : J.map (fun x => x.1.1) = chordal k v := by
      rw [← N15_6.paired_fst hk.1 T.hv.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
      rfl
    have t2 := hX
    rw [← N15_6.paired_fst hk.1 T.hw.1] at t2
    have t2' := ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable t2))
    have key : ∀ᵐ x ∂J, ∀ d, Ok v D' d → d.path = x.1.1 →
        (x.1.1.through D').trace ⊆ (F ∘ lens p q r) '' Off p (lensQ p q r) → Zer k v V' D' M₂ d := by
      filter_upwards [hJe, t2'] with x hx ⟨c, h2, h3, h4⟩ d h5 h6 h7
      have hsim := h5.simple
      rw [h6] at hsim
      have hli := h5.line
      rw [h6] at hli
      have hsim' := h3.simple
      rw [h2] at hsim'
      have hli' := h3.line
      rw [h2] at hli'
      obtain ⟨ξ, hξ⟩ := trail IG IL hgap hsim hsim' hli.zero hli.sub hli'.zero hli'.sub hx c2 subset_union_left z2 c1
        (fun y hy => (hmL y hy).symm) h7
      have hξh : ξ.trace ⊆ closure half := hξ.sub.trans off_sub
      have e2 : x.1.1.through D' = (x.2.1.through D).map F := by
        rw [← hξ.two, N17_2Chart.map_map cpt_half cpt_half hξh IL.cont IL.mapsCl I.cont, ← hξ.one]
      have e3 : (x.2.1.through D).trace ⊆ Off a b := by
        rw [← hξ.two, N6_4Fin.trace_map_on cpt_half hξh IL.cont]
        rintro _ ⟨y, hy, rfl⟩; exact hoff _ (hξ.sub hy)
      refine (link_zer hk I T.hj T.hj' T.hw.1 T.hv.1 T.fit T.hV T.hV' T.hm T.h0 T.H h3 h5 z1 z2 ?_ ?_).1 h4
      · rw [h2]; exact e3
      · rw [h6, h2]; exact e2
    have := AeFactor.ae_map_of_ae (measurable_fst.comp measurable_fst)
      (p := fun X : Curve => ∀ d, Ok v D' d → d.path = X →
        (X.through D').trace ⊆ (F ∘ lens p q r) '' Off p (lensQ p q r) → Zer k v V' D' M₂ d) key
    rw [show J.map (Prod.fst ∘ Prod.fst) = chordal k v from e1] at this
    exact this.mono fun X hX _ => hX
  have hall' := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 T.hv.1) hall
  filter_upwards [hall', ok_ae hk T.hv c2 z2] with d h1 h2
  by_cases h3 : (d.path.through D').trace ⊆ F '' Off a b
  swap
  · exact zer_out hk T.hV' c2 z2 subset_union_right T.H.sub2 h2 h3
  have hct := N4_1.isCompact_trace (d.path.through D')
  have hK : IsCompact (closure half ∩ F ⁻¹' (d.path.through D').trace) :=
    (I.cont.preimage_isClosed_of_isClosed isClosed_closure hct.isClosed).isCompact
  have hKO : closure half ∩ F ⁻¹' (d.path.through D').trace ⊆ Off a b := fun x hx => by
    obtain ⟨y, hy, e⟩ := h3 hx.2
    rwa [← I.inj hy.1 hx.1 e]
  obtain ⟨p, q, p1, p2, q1, p3⟩ := room hK hKO I.apos I.ab
  have h₀ : (p : ℝ) < q := by linarith [I.ab]
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover p1 h₀ hK inter_subset_left p3
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have r0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt r1
  refine h1 p q r ⟨p1, p2, q1, r0, r2⟩ d h2 rfl fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := h3 hy
  obtain ⟨z, hz, hn, he⟩ := hcov r ⟨(le_max_left _ _).trans_lt r1, r2⟩ r0 x ⟨hx.1, hy⟩
  exact ⟨z, ⟨hz, hn⟩, congrArg F he⟩

end Setting

/-- **The null events of the stopped chords correspond under an inclusion**: one missing interval on the right. -/
theorem pass (hk : ordinary k) (I : Incl F a b) (hw : w.ready) (hv : v.ready) (hf : Fit F a b w v) (hV : IsClosed V)
    (hV' : IsClosed V') (hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V') (h0 : pt 0 ∉ V) (H : Mtc F a b M₁ M₂) :
    (∀ᵐ X ∂chordal k w, X.through V ∉ M₁) ↔ ∀ᵐ Y ∂chordal k v, Y.through V' ∉ M₂ := by
  obtain ⟨w', v', w1, v1, s1, f1, e1, e2⟩ := fit_same hk.1 I hw hv hf
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  obtain ⟨j', hj'⟩ := I.gap
  have T : Setting k F a b j j' w' v' V V' M₁ M₂ := ⟨hk, I, hj, hj', w1, v1, s1, f1, hV, hV', hm, h0, H⟩
  rw [← e1, ← e2]
  exact ⟨T.bwd, T.fwd⟩

end IGBlueprint.Lib.N77_3Fin.Sup
