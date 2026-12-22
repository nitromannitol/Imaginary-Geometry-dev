import IGBlueprint.Lib.N10_9RwFin
import IGBlueprint.Lib.N10_9MkFin

/-!
# Node 10.9: the missing sites of a strip chain (step S9)

`simple_null`, `run_tail`: a side run with a fixed middle path has a simple end at depth `d` outside an event of
exponentially small probability. `simple_mono`: a simple end stays one at larger depths, so the missing sites of one
row cost one factor each (`row_le`). `missing_tail`, `missing_sp`: step S9 of node 10.9.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

namespace Mi

/-! ### Larger depths -/

theorem near_anti {e : End} {d d' : ℝ} (h : d ≤ d') : e.near d' ⊆ e.near d := fun _ hz =>
  N10_8Fin.low_mono (neg_le_neg h) hz

theorem cap_eq {A B N N' : Set Sph} (hN : N' ⊆ N) (h : A ∩ N = B ∩ N) : A ∩ N' = B ∩ N' := by
  rw [← inter_eq_self_of_subset_right hN, ← inter_assoc, h, inter_assoc]

/-- **A simple end at depth `d` is one at every larger depth.** -/
theorem simple_mono {r : SideRun} {e : End} {d d' : ℝ} (h : d ≤ d') {f : HField} (H : r.simpleEnd e d f) :
    r.simpleEnd e d' f := by
  have hN := near_anti (e := e) h
  refine ⟨fun i hi h0 hm => H.1 i hi h0 (hN hm), ?_⟩
  have H2 := H.2
  split_ifs at H2 ⊢ with h0
  · exact ⟨fun j hj => (H2.1 j hj).mono_right hN, cap_eq hN H2.2.1, cap_eq hN H2.2.2⟩
  · obtain ⟨i, h1, h2, h3, h4, h5⟩ := H2
    exact ⟨i, h1, h2, fun j hj hji => (h3 j hj hji).mono_right hN, cap_eq hN h4,
      fun z hz => h5 ⟨hN hz.1, hz.2⟩⟩

/-! ### One side run with a fixed middle path -/

/-- **The simple end of one side run is null measurable.** -/
theorem simple_null {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) {M : Curve} (hM : Middle M)
    (e : End) (d : ℝ) :
    NullMeasurableSet {f | (⟨k, s, u, M⟩ : SideRun).simpleEnd e d f} (⟨k, s, u, M⟩ : SideRun).law := by
  have hv := inSide_valid hM s hu
  have hpr : IsProbabilityMeasure (⟨k, s, u, M⟩ : SideRun).law := N7_1F.isProb_word k _
  exact end_null (u := u) (M := fun _ => M) (H := id) e d (P := (⟨k, s, u, M⟩ : SideRun).law) (Y := fun _ => ())
    ⟨hk, hu, aemeasurable_const, Eventually.of_forall fun _ => hM, N7_3Fin.first hk hv⟩

/-- A number below all positions of a wall, or below all their inverses. -/
theorem exists_low {u : Wall} (hu : u.valid) (e : End) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ i, if e = .bottom then c₀ ≤ u.pos i else u.pos i ≤ c₀⁻¹ := by
  obtain ⟨a, ha, h⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ min (u.pos i) (u.pos i)⁻¹ := by
    rcases isEmpty_or_nonempty u.Idx with h0 | h0
    · exact ⟨1, one_pos, fun i => h0.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => min (u.pos i) (u.pos i)⁻¹
      exact ⟨_, lt_min (hu.2 i) (inv_pos.2 (hu.2 i)), hi⟩
  refine ⟨a, ha, fun i => ?_⟩
  split_ifs
  · exact (h i).trans (min_le_left _ _)
  · exact (le_inv_comm₀ ha (hu.2 i)).1 ((h i).trans (min_le_right _ _))

/-- **No simple end at depth `d`: exponentially small probability,** uniformly in the middle path. -/
theorem run_tail {k : ℝ} (hk : ordinary k) (s : Side) (e : End) {u : Wall} (hu : u.valid) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ M, Middle M → ∀ d : ℝ, 0 < d →
      (⟨k, s, u, M⟩ : SideRun).law {f | ¬ (⟨k, s, u, M⟩ : SideRun).simpleEnd e d f} ≤
        ENNReal.ofReal (C * Real.exp (-c * d)) := by
  obtain ⟨c₀, h0, hpos⟩ := exists_low hu e
  obtain ⟨m, C, c, ε, hC, hc, -, H⟩ := N10_9MkFin.n10_7_marks k hk s e u hu c₀ h0
  refine ⟨C, c, hC, hc, fun M hM d hd => ?_⟩
  obtain ⟨T, P, -, ⟨hP, hlaw, -⟩, h⟩ := H u hu rfl rfl hpos M hM d hd
  have hn := (simple_null hk s hu hM e d).compl
  rw [← hlaw] at hn ⊢
  have e1 := Measure.map_apply₀ measurable_fst.aemeasurable hn
  have hsub : Prod.fst ⁻¹' {f | (⟨k, s, u, M⟩ : SideRun).simpleEnd e d f}ᶜ ⊆
      {p | ¬ T.success ⟨k, s, u, M⟩ e m d ε p} := by
    intro p hp hs
    refine hp ⟨hs.1, ?_⟩
    have h2 := hs.2
    split_ifs at h2 ⊢ with h3
    · exact h2
    · obtain ⟨i, -, h4, -⟩ := h2
      exact ⟨i, h4⟩
  exact (le_of_eq e1).trans ((measure_mono hsub).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).2 h))

/-! ### One row -/

/-- The hidden event of a row, as a condition on the middle path and the fields. -/
def Hid (p : Profile) (k : ℝ) (e : End) (d : ℝ) (M : Curve) (f : HField × HField) : Prop :=
  ∀ s : Side, (p.run k s M).simpleEnd e d (s.select f.1 f.2)

theorem hid_mono {p : Profile} {k : ℝ} {e : End} {d d' : ℝ} (h : d ≤ d') {M : Curve} {f : HField × HField}
    (H : Hid p k e d M f) : Hid p k e d' M f := fun s => simple_mono h (H s)

/-- **The fresh fields of a row** miss the depth `d` with exponentially small probability. -/
theorem fresh_tail {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) (e : End) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ M, Middle M → ∀ d : ℝ, 0 < d →
      p.freshFields k M {f | ¬ Hid p k e d M f} ≤ ENNReal.ofReal (C * Real.exp (-c * d)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := run_tail hk .left e (hp.1 .left)
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := run_tail hk .right e (hp.1 .right)
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, by positivity, fun M hM d hd => ?_⟩
  have i1 : ∀ s, IsProbabilityMeasure (p.run k s M).law := fun s => N7_1F.isProb_word k _
  set A : Set HField := {f | ¬ (p.run k .left M).simpleEnd e d f}
  set B : Set HField := {f | ¬ (p.run k .right M).simpleEnd e d f}
  have hsub : {f | ¬ Hid p k e d M f} ⊆ A ×ˢ univ ∪ univ ×ˢ B := fun f hf => by
    by_contra h
    refine hf fun s => ?_
    cases s
    · exact not_not.1 fun h1 => h (Or.inl ⟨h1, trivial⟩)
    · exact not_not.1 fun h1 => h (Or.inr ⟨trivial, h1⟩)
  have hA : p.freshFields k M (A ×ˢ univ) = (p.run k .left M).law A := by
    show ((p.run k .left M).law.prod (p.run k .right M).law) _ = _
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hB : p.freshFields k M (univ ×ˢ B) = (p.run k .right M).law B := by
    show ((p.run k .left M).law.prod (p.run k .right M).law) _ = _
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hexp : ∀ c : ℝ, min c₁ c₂ ≤ c → Real.exp (-c * d) ≤ Real.exp (-min c₁ c₂ * d) := fun c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hc) hd.le)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hA, hB, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add
    ((H₁ M hM d hd).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hexp _ (min_le_left _ _)) hC₁.le)))
    ((H₂ M hM d hd).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hexp _ (min_le_right _ _)) hC₂.le)))

/-- **The missing sites of one row cost one factor each:** they are missing only if the farthest is. -/
theorem row_le {p : Profile} {k : ℝ} {e : End} {M : Curve} {C c θ L D : ℝ} (hC : 0 < C) (hD : 0 < D) (hL : 0 ≤ L)
    (h : ∀ d : ℝ, 0 < d → p.freshFields k M {f | ¬ Hid p k e d M f} ≤ ENNReal.ofReal (C * Real.exp (-c * d)))
    (h1 : Real.exp (-(c / 2) * L) ≤ θ) (h2 : C * Real.exp (-(c / 2) * D) ≤ θ) (T : Finset ℕ) :
    p.freshFields k M {f | ∀ i ∈ T, ¬ Hid p k e ((D + i * L) / 2) M f} ≤ ENNReal.ofReal (θ ^ T.card) := by
  have i1 : ∀ s, IsProbabilityMeasure (p.run k s M).law := fun s => N7_1F.isProb_word k _
  have i2 : IsProbabilityMeasure (p.freshFields k M) :=
    inferInstanceAs (IsProbabilityMeasure ((p.run k .left M).law.prod (p.run k .right M).law))
  rcases hT : T.card with - | n
  · rw [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  obtain ⟨i, hi, hni⟩ : ∃ i ∈ T, n ≤ i := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (fun i hi => Finset.mem_range.2 (hcon i hi) : T ⊆ Finset.range n)
    rw [Finset.card_range] at this
    omega
  have hd : 0 < (D + n * L) / 2 := by positivity
  have hle : (D + n * L) / 2 ≤ (D + i * L) / 2 := by gcongr
  have hsub : {f | ∀ i ∈ T, ¬ Hid p k e ((D + i * L) / 2) M f} ⊆ {f | ¬ Hid p k e ((D + n * L) / 2) M f} :=
    fun f hf hH => hf i hi (hid_mono hle hH)
  refine (measure_mono hsub).trans ((h _ hd).trans (ENNReal.ofReal_le_ofReal ?_))
  have e1 : C * Real.exp (-c * ((D + n * L) / 2)) = Real.exp (-(c / 2) * L) ^ n * (C * Real.exp (-(c / 2) * D)) := by
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [e1, pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le h1 n) h2 (by positivity)
    (pow_nonneg ((Real.exp_pos _).le.trans h1) n)

theorem site_null {p : Profile} {k : ℝ} (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {P : Measure Chain}
    (hP : StripChain p k P) (e : End) (L D : ℝ) (u : Site) :
    NullMeasurableSet {X | BandTests.missing p k e L D u X} P := (hidden_null p k hp hw hk hP u.1 e _).compl

end Mi

open Mi

/-- **S9, one site.** -/
theorem missing_tail (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L D : ℝ, 0 ≤ L → 0 < D → ∀ P, StripChain p k P → ∀ i : Site,
      P.real {X | BandTests.missing p k e L D i X} ≤ C * Real.exp (-c * (D + i.2 * L)) := by
  obtain ⟨C, c, hC, hc, H⟩ := fresh_tail hp hk e
  refine ⟨C, c / 2, hC, by positivity, fun L D hL hD P hP u => ?_⟩
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨-, hmid, hG, -⟩ := hP.2 u.1
  have hd : 0 < (D + u.2 * L) / 2 := by positivity
  have key := peel hG (a := fun _ => True) (b := fun z f => ¬ Hid p k e ((D + u.2 * L) / 2) z.1 f)
    (by simp) (site_null hp hw hk hP e L D u) (hmid.mono fun X hX => H _ hX _ hd)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun X hX => ?_).trans
    (key.trans ((mul_le_mul' le_rfl prob_le_one).trans (le_of_eq ?_))))
  · exact ⟨trivial, hX⟩
  · rw [mul_one]
    congr 3; ring

/-- **S9, finitely many sites.** -/
theorem missing_sp (p : Profile) (k : ℝ) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) {θ : ℝ}
    (hθ : 0 < θ) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ P, StripChain p k P → Sp P θ (BandTests.missing p k e L D) := by
  obtain ⟨C, c, hC, hc, H⟩ := fresh_tail hp hk e
  have ht : Tendsto (fun x : ℝ => Real.exp (-(c / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have ht' : Tendsto (fun x : ℝ => C * Real.exp (-(c / 2) * x)) atTop (𝓝 0) := by
    simpa using ht.const_mul C
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually_le_const hθ)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (ht'.eventually_le_const hθ)
  refine ⟨max L₀ 1, by positivity, fun L hL => ⟨max D₀ 1, by positivity, fun D hD P hP => ?_⟩⟩
  have hL0 : 0 ≤ L := zero_le_one.trans ((le_max_right _ _).trans hL)
  have hDp : 0 < D := one_pos.trans_le ((le_max_right _ _).trans hD)
  have hPp := hP.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine sp_rows hθ.le fun j T S hS => ?_
  obtain ⟨-, hmid, hG, -⟩ := hP.2 j
  have e1 : ∀ X : Chain, (∀ u ∈ S, BandTests.missing p k e L D u (rb j (X.past j))) ↔
      ∀ u ∈ S, BandTests.missing p k e L D u X := fun X => forall₂_congr fun u hu => by
    show ¬ Hid p k e _ (rb j (X.past j) u.1).1 (rb j (X.past j) u.1).2 ↔ ¬ Hid p k e _ (X u.1).1 (X u.1).2
    rw [rb_lt (hS u hu)]
  have key := peel hG (a := fun z => ∀ u ∈ S, BandTests.missing p k e L D u (rb j z))
    (b := fun z f => ∀ i ∈ T, ¬ Hid p k e ((D + i * L) / 2) z.1 f)
    (by simp only [e1]; exact null_all (site_null hp hw hk hP e L D) S)
    (null_row (site_null hp hw hk hP e L D) j T) (hmid.mono fun X hX =>
      row_le hC hDp hL0 (H _ hX) (hL₀ L ((le_max_left _ _).trans hL)) (hD₀ D ((le_max_left _ _).trans hD)) T)
  simp only [e1] at key
  exact key

end IGBlueprint.Lib.N10_9Fin
