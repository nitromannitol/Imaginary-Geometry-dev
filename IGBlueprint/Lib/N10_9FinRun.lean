import IGBlueprint.Lib.N10_9FinLo
import IGBlueprint.Lib.N10_9FinJt
import IGBlueprint.Lib.N10_9MiFin

/-!
# Node 10.9: from node 10.7 to the shields

`run_le`: the shield of a run has given patterns near the tested end at all prescribed sites with probability at most a small
error plus `2 m` times a bound for the image of one chord under charts with a flat wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The flat side seen from the start of a direction. -/
def sd (b : Bool) (s : Side) : Side := if b then s.opp else s

/-- A pattern seen from the start of a direction. -/
def Op (b : Bool) (O : Set Tr) : Set Tr := if b then Fx O else O

/-- A level seen from the start of a direction. -/
def lb (b : Bool) (ℓ : ℝ) : ℝ := if b then -ℓ else ℓ

/-- The law of the sample of a direction. -/
def refl' (k : ℝ) (s : Side) (u : Wall) (e : End) (b : Bool) (x y : ℝ) : Measure Curve :=
  chordal k (.two ((sd b s).select (-2 + |e.displacement u|) (avoid k))
    ((sd b s).select (avoid k) (-2 + |e.displacement u|)) x y)

theorem occ_cb (b : Bool) (c : Curve) (O : Set Tr) : Occ c.rep O ↔ Occ (cb b c).rep (Op b O) := by
  cases b
  · exact Iff.rfl
  · exact occ_ce' c O

theorem isOpen_Op (b : Bool) {O : Set Tr} (hO : IsOpen O) : IsOpen (Op b O) := by
  cases b
  · exact hO
  · exact isOpen_Fx hO

theorem sel_low {σ : Side} {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : -2 < σ.select a b := by cases σ <;> assumption

theorem two_sub {k l r x y : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᵐ c ∂chordal k (.two l r x y), c.trace ⊆ closure half :=
  (N10_8Fin.Two.good hk hl hr hx hy (Or.inl rfl)).mono fun _ hc => hc.2.2.2.1

variable {k : ℝ} {s : Side} {u : Wall} {e : End}

theorem refl_sub (hk : ordinary k) (h0 : e.displacement u ≠ 0) (b : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᵐ c ∂refl' k s u e b x y, c.trace ⊆ closure half := by
  have h1 : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 h0]
  have h2 := N9_3Fin.avoid_low hk
  exact two_sub hk (sel_low h1 h2) (sel_low h2 h1) hx hy

/-- **The bound for one leg.** -/
theorem leg_bound (hk : ordinary k) (h0 : e.displacement u ≠ 0) {M : Curve} (hM : Middle M) {T : TailPlan} {m : ℕ}
    {P : Measure (HField × (Leg → Curve))} (hP : T.samples ⟨k, s, u, M⟩ e m P) {i : Leg} (hi : i.2 < m) {d ε : ℝ}
    {ι : Type} (S : Finset ι) {O : ι → Set Tr} (hO : ∀ j, IsOpen (O j)) {ℓ : ι → ℝ} {g : ℝ} (hg : 0 ≤ g)
    (hd : ∀ j ∈ S, d + g + 1 ≤ e.sign * ℓ j)
    (hn : ∀ j ∈ S, ∀ x ∈ O j, x.1 ∈ e.near (e.sign * ℓ j + g) ∧ x.2.1 ∈ e.near (e.sign * ℓ j + g) ∧
      x.2.2 ∈ e.near (e.sign * ℓ j + g)) {θ : ℝ≥0∞}
    (hC : ∀ (Φ : SphereMap) (x y : ℝ), Pos ε x y → Ban Φ (sd i.1 s) (cb i.1 M).trace (eB i.1 e) (d / 2) →
      refl' k s u e i.1 x y {w | ∀ j ∈ S, Occ (Φ ∘ w.rep) (Op i.1 (O j) ∪ Rt (lb i.1 (ℓ j)) g)} ≤ θ) :
    P {p | RunOK ⟨k, s, u, M⟩ e p.1 ∧ (∀ j ∈ S, Occ (shield ((⟨k, s, u, M⟩ : SideRun).all p.1)).rep (O j)) ∧
      (⟨k, s, u, M⟩ : SideRun).single e d p.1 i ∧ T.available ⟨k, s, u, M⟩ e i p.1 ∧
      T.scene ⟨k, s, u, M⟩ e i p.1 d ε ∧
      let c := (p.2 i).map (T.chart ⟨k, s, u, M⟩ e i p.1)
      SameEndVisits (e.near d) ((⟨k, s, u, M⟩ : SideRun).activeOut p.1 i e) (if i.away e then c else c.rev)} ≤ θ := by
  obtain ⟨hPp, -, hG⟩ := hP
  set r : SideRun := ⟨k, s, u, M⟩ with hr
  set A : Set (HField × (Leg → Curve)) := {p | T.available r e i p.1}
  have hfm : Measurable fun z : (Option (ℕ → Curve × Word × Bool × SphereMap) × (ℕ → Curve × Word × Bool × SphereMap)) ×
      Curve × SphereMap × ℝ × ℝ => (Jb i.1 ∘ z.2.2.1 : SphereMap) :=
    Measurable.of_eval fun q => (Jb_cont i.1).measurable.comp
      ((measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have key := given_occ (hG i hi) hfm S
    (O := fun j => Op i.1 (O j) ∪ Rt (lb i.1 (ℓ j)) g) (fun j => (isOpen_Op _ (hO j)).union (isOpen_Rt _ _))
    (good := fun z => Pos ε z.2.2.2.1 z.2.2.2.2 ∧
      Ban (Jb i.1 ∘ z.2.2.1) (sd i.1 s) (cb i.1 M).trace (eB i.1 e) (d / 2)) (θ := θ)
    fun z hz => ⟨hz.2.zp.cont, refl_sub hk h0 i.1 hz.1.nonneg.1 hz.1.nonneg.2, hC _ _ _ hz.1 hz.2⟩
  refine le_trans ?_ (key.trans (mul_le_of_le_one_right' ?_))
  swap
  · rw [Measure.restrict_apply_univ]; exact prob_le_one
  refine le_trans (measure_mono ?_) (Measure.le_restrict_apply A _)
  rintro p ⟨hR, hocc, hsg, hav, hsc, hv⟩
  have hgl := sgl_of hR hsg h0
  refine ⟨⟨⟨?_, leg_ban hR hgl hsc⟩, fun hw j hj => ?_⟩, hav⟩
  · have h1 := hsc.2.2.2
    show Pos ε (T.gaps r e i p.1).1 (T.gaps r e i p.1).2
    by_cases ha : i.away e
    · refine Or.inl ?_
      unfold TailPlan.gaps
      rw [ite_eq_left ha]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right ha] at h1
      exact Or.inr h1.2.2
  · have hs : (eB i.1 e).sign * lb i.1 (ℓ j) = e.sign * ℓ j := eB_sign i.1 e (ℓ j)
    refine occ_union.2 (leg_occ hR hM hgl hsg hw hv hg (by rw [hs]; exact hd j hj) (O := Op i.1 (O j)) ?_
      ((occ_cb i.1 _ _).1 (hocc j hj)))
    rw [hs]
    have h1 := hn j hj
    rcases hb : i.1 with _ | _
    · intro x hx
      obtain ⟨a, b, c⟩ := h1 x hx
      have k1 : ∀ q, q ∈ e.near (e.sign * ℓ j + g) → q ∈ (eB false e).near (e.sign * ℓ j + g) := fun q hq =>
        (Jb_near false e).1 hq
      exact ⟨k1 _ a, k1 _ b, k1 _ c⟩
    · intro x hx
      obtain ⟨a, b, c⟩ := h1 _ hx
      have k1 : ∀ q, exchange q ∈ e.near (e.sign * ℓ j + g) → q ∈ (eB true e).near (e.sign * ℓ j + g) := fun q hq =>
        (Jb_near true e).1 hq
      exact ⟨k1 _ c, k1 _ b, k1 _ a⟩

/-- The shield of a run is a random variable. -/
theorem shield_aem (hk : ordinary k) (hu : u.valid) {M : Curve} (hM : Middle M) :
    AEMeasurable (fun h => shield ((⟨k, s, u, M⟩ : SideRun).all h)) (⟨k, s, u, M⟩ : SideRun).law := by
  have hpr : IsProbabilityMeasure (⟨k, s, u, M⟩ : SideRun).law := N7_1F.isProb_word k _
  have h1 := all_meas (M := fun _ => M) (H := id) (u := u) (P := (⟨k, s, u, M⟩ : SideRun).law) (Y := fun _ => ())
    ⟨hk, hu, aemeasurable_const, Eventually.of_forall fun _ => hM, N7_3Fin.first hk (inSide_valid hM s hu)⟩
  exact (N17_2Rev.continuous_rev.measurable.comp measurable_snd).comp_aemeasurable h1

/-- **From node 10.7 to the shield of one run.** -/
theorem run_le (hk : ordinary k) (hu : u.valid) (s : Side) (e : End) : ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ M, Middle M → ∀ d : ℝ, 0 < d → ∀ {ι : Type} (S : Finset ι) {O : ι → Set Tr}, (∀ j, IsOpen (O j)) →
    ∀ {ℓ : ι → ℝ} {g : ℝ}, 0 ≤ g → (∀ j ∈ S, d + g + 1 ≤ e.sign * ℓ j) →
    (∀ j ∈ S, ∀ x ∈ O j, x.1 ∈ e.near (e.sign * ℓ j + g) ∧ x.2.1 ∈ e.near (e.sign * ℓ j + g) ∧
      x.2.2 ∈ e.near (e.sign * ℓ j + g)) → ∀ {θ : ℝ≥0∞},
    (e.displacement u ≠ 0 → ∀ (b : Bool) (Φ : SphereMap) (x y : ℝ), Pos ε x y →
      Ban Φ (sd b s) (cb b M).trace (eB b e) (d / 2) →
      refl' k s u e b x y {w | ∀ j ∈ S, Occ (Φ ∘ w.rep) (Op b (O j) ∪ Rt (lb b (ℓ j)) g)} ≤ θ) →
    (e.displacement u = 0 → ∀ S' : Curve, halfChord S' → S'.Simple →
      S'.trace ∩ e.near d = closure s.physicalRay ∩ e.near d → ¬ ∀ j ∈ S, Occ S'.rep (O j)) →
    (⟨k, s, u, M⟩ : SideRun).law {h | ∀ j ∈ S, Occ (shield ((⟨k, s, u, M⟩ : SideRun).all h)).rep (O j)} ≤
      ENNReal.ofReal (C * Real.exp (-c * d)) + 2 * m * θ := by
  obtain ⟨c₀, hc0, hpos⟩ := Mi.exists_low hu e
  obtain ⟨m, C, c, ε, hC, hc, hε, H⟩ := N10_9MkFin.n10_7_marks k hk s e u hu c₀ hc0
  refine ⟨m, C, c, ε, hC, hc, hε, fun M hM d hd {ι} S {O} hO {ℓ g} hg hdl hn {θ} h1 h0 => ?_⟩
  obtain ⟨T, P, -, hP, hbad⟩ := H u hu rfl rfl hpos M hM d hd
  set r : SideRun := ⟨k, s, u, M⟩ with hr
  have hPp := hP.1
  have hlaw := hP.2.1
  have hok : ∀ᵐ p ∂P, RunOK r e p.1 := by
    have h2 : ∀ᵐ h ∂r.law, RunOK r e h :=
      Drn.ok hk (⟨rfl, rfl, hu, hM, rfl, rfl⟩ : Drn k s u.bottom (u.steps.map Prod.snd) r) e
    rw [← hlaw] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  set A : Set HField := {h | ∀ j ∈ S, Occ (shield (r.all h)).rep (O j)} with hA
  have hAm : NullMeasurableSet A r.law := by
    have e1 : A = ⋂ j ∈ S, {h | Occ (shield (r.all h)).rep (O j)} := by ext; simp [hA]
    rw [e1]
    exact .biInter S.countable_toSet fun j _ =>
      (shield_aem hk hu hM).nullMeasurableSet_preimage (measurableSet_occ_rep (hO j))
  have e2 : r.law A = P {p | p.1 ∈ A} := by
    rw [← hlaw] at hAm ⊢
    exact Measure.map_apply₀ measurable_fst.aemeasurable hAm
  rw [e2]
  set B : Set (HField × (Leg → Curve)) := {p | ¬ T.success r e m d ε p} with hB
  have hBle : P B ≤ ENNReal.ofReal (C * Real.exp (-c * d)) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hbad
  by_cases hz : e.displacement u = 0
  · refine (measure_mono_ae ?_).trans (hBle.trans le_self_add)
    filter_upwards [hok] with p hR hp hsuc
    have h2 := hsuc.2
    rw [ite_eq_left (show e.displacement r.u = 0 from hz)] at h2
    obtain ⟨s1, s2⟩ := shield_simple hR hM
    refine h0 hz _ s1 s2 ?_ hp
    show ((r.all p.1).2.rev).trace ∩ _ = _
    rw [N14_1.trace_rev_eq]; exact h2.2.2
  · set E : Bool → ℕ → Set (HField × (Leg → Curve)) := fun b n =>
      {p | RunOK r e p.1 ∧ (∀ j ∈ S, Occ (shield (r.all p.1)).rep (O j)) ∧ r.single e d p.1 (b, n) ∧
        T.available r e (b, n) p.1 ∧ T.scene r e (b, n) p.1 d ε ∧
        let c := (p.2 (b, n)).map (T.chart r e (b, n) p.1)
        SameEndVisits (e.near d) (r.activeOut p.1 (b, n) e) (if Leg.away (b, n) e then c else c.rev)} with hE
    have hEle : ∀ b, ∀ n ∈ Finset.range m, P (E b n) ≤ θ := fun b n hn' =>
      leg_bound hk hz hM hP (i := (b, n)) (Finset.mem_range.1 hn') S hO hg hdl hn (h1 hz b)
    have hcov : ∀ᵐ p ∂P, p ∈ {p : HField × (Leg → Curve) | p.1 ∈ A} →
        p ∈ B ∪ ((⋃ n ∈ Finset.range m, E false n) ∪ ⋃ n ∈ Finset.range m, E true n) := by
      filter_upwards [hok] with p hR hp
      by_cases hsuc : T.success r e m d ε p
      · have h2 := hsuc.2
        rw [ite_eq_right (show ¬ e.displacement r.u = 0 from hz)] at h2
        obtain ⟨⟨b, n⟩, g1, g2, g3, g4, g5⟩ := h2
        have hmem : p ∈ E b n := ⟨hR, hp, g2, g3, g4, g5⟩
        refine Or.inr ?_
        cases b
        · exact Or.inl (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 g1, hmem⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 g1, hmem⟩)
      · exact Or.inl hsuc
    have hsum : ∀ b, P (⋃ n ∈ Finset.range m, E b n) ≤ m * θ := fun b => by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hEle b)).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add hBle ?_))
    refine (measure_union_le _ _).trans ((add_le_add (hsum _) (hsum _)).trans (le_of_eq ?_))
    ring

end IGBlueprint.Lib.N10_9Fin
