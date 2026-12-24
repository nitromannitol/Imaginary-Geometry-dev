import IGBlueprint.Lib.N11_4SubArcs
import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N11_4SraBox
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N10_9CpFin

/-! # Node 11.4, `HullStep`: sets which depend on a curve, and limits

`Usc K R`: limits of points of `R a`, `a ∈ K`, lie in `R` of the limit curve. `cuts`: the two parts of a curve at a time, and a point after it, along converging curves.
* `early S a`: the points of `a` before a visit of `S`. `late K Z a`: what follows `a` on the members of `K` which begin with `a`, as long as it stays in `Z`.
* `tails K S V`: the tails of members of `K` which begin in `S`; compact. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- Limits of points of `R a` lie in `R` of the limit. -/
def Usc {X : Type} [TopologicalSpace X] (K : Set X) (R : X → Set Sph) : Prop :=
  ∀ (a : ℕ → X) (a₀ : X) (p : ℕ → Sph), (∀ n, a n ∈ K) → a₀ ∈ K → Tendsto a atTop (𝓝 a₀) → (∀ n, p n ∈ R (a n)) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ q ∈ R a₀, Tendsto (fun n => p (k n)) atTop (𝓝 q)

theorem usc_const {X : Type} [TopologicalSpace X] {K : Set X} {S : Set Sph} (hS : IsClosed S) : Usc K fun _ => S := fun _ _ p _ _ _ hp => by
  obtain ⟨q, hq, k, hk, h⟩ := hS.isCompact.tendsto_subseq hp
  exact ⟨k, hk, q, hq, h⟩

theorem usc_union {X : Type} [TopologicalSpace X] {K : Set X} {R T : X → Set Sph} (hR : Usc K R) (hT : Usc K T) : Usc K fun a => R a ∪ T a := by
  intro a a₀ p ha h₀ hl hp
  by_cases h : ∃ᶠ n in atTop, p n ∈ R (a n)
  · obtain ⟨k, hk, h⟩ := extraction_of_frequently_atTop h
    obtain ⟨m, hm, q, hq, hl'⟩ := hR (a ∘ k) a₀ (p ∘ k) (fun n => ha _) h₀ (hl.comp hk.tendsto_atTop) h
    exact ⟨k ∘ m, hk.comp hm, q, Or.inl hq, hl'⟩
  · have h : ∃ᶠ n in atTop, p n ∈ T (a n) := ((not_frequently.1 h).mono fun n hn => (hp n).resolve_left hn).frequently
    obtain ⟨k, hk, h⟩ := extraction_of_frequently_atTop h
    obtain ⟨m, hm, q, hq, hl'⟩ := hT (a ∘ k) a₀ (p ∘ k) (fun n => ha _) h₀ (hl.comp hk.tendsto_atTop) h
    exact ⟨k ∘ m, hk.comp hm, q, Or.inr hq, hl'⟩

/-- The set may be read from a part of the key. -/
theorem usc_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} {K' : Set Y} {R : Y → Set Sph} (hR : Usc K' R) {f : X → Y} (hf : Continuous f)
    (hm : ∀ a ∈ K, f a ∈ K') : Usc K fun a => R (f a) := fun a a₀ p ha h₀ hl hp =>
  hR (f ∘ a) (f a₀) p (fun n => hm _ (ha n)) (hm _ h₀) ((hf.tendsto a₀).comp hl) hp

theorem usc_empty {X : Type} [TopologicalSpace X] {K : Set X} : Usc K fun _ => (∅ : Set Sph) := usc_const isClosed_empty

theorem usc_closed {X : Type} [TopologicalSpace X] {K : Set X} {R : X → Set Sph} (hR : Usc K R) {a : X} (ha : a ∈ K) : IsClosed (R a) := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  obtain ⟨k, hk, q', hq', h⟩ := hR (fun _ => a) a p (fun _ => ha) ha tendsto_const_nhds hp
  exact tendsto_nhds_unique h (hq.comp hk.tendsto_atTop) ▸ hq'

/-- **The two parts at a time, and a later point.** -/
theorem cuts {m : ℕ → Curve} {c : Curve} (hl : Tendsto m atTop (𝓝 c)) (hc : c.Simple) (s u : ℕ → ℝ) (hs : ∀ n, s n ∈ I) (hu : ∀ n, u n ∈ I) (hsu : ∀ n, s n ≤ u n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ s₀ ∈ I, ∃ u₀ ∈ I, s₀ ≤ u₀ ∧ Tendsto (fun n => (m (k n)).part 0 (s (k n))) atTop (𝓝 (c.part 0 s₀)) ∧
      Tendsto (fun n => (m (k n)).part (s (k n)) 1) atTop (𝓝 (c.part s₀ 1)) ∧ Tendsto (fun n => (m (k n)).run (s (k n))) atTop (𝓝 (c.run s₀)) ∧
      Tendsto (fun n => (m (k n)).run (u (k n))) atTop (𝓝 (c.run u₀)) := by
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨k₁, hk₁, s₀, hs₀, u₀, hu₀, -, e1, e2, e3⟩ := N11_4S.tendsto_sub hl s u hs hu
  have hl₁ := hl.comp hk₁.tendsto_atTop
  obtain ⟨k₂, hk₂, z, hz, s₁, hs₁, f0, f1, f2, -⟩ := N11_4S.tendsto_sub hl₁ (fun _ => 0) (fun n => s (k₁ n)) (fun _ => I0) fun n => hs _
  have hl₂ := hl₁.comp hk₂.tendsto_atTop
  obtain ⟨k₃, hk₃, s₂, hs₂, w, hw, g0, g1, g2, -⟩ := N11_4S.tendsto_sub hl₂ (fun n => s (k₁ (k₂ n))) (fun _ => 1) (fun n => hs _) fun _ => I1
  have ez : z = 0 := by
    refine hc hz I0 (tendsto_nhds_unique f1 ?_)
    exact ((N4_3Start.continuous_start.tendsto c).comp hl₂ : _)
  have ew : w = 1 := by
    refine hc hw I1 (tendsto_nhds_unique g2 ?_)
    exact ((N17_2Ends.continuous_finish.tendsto c).comp (hl₂.comp hk₃.tendsto_atTop) : _)
  have e4 : s₁ = s₀ := hc hs₁ hs₀ (tendsto_nhds_unique f2 (e1.comp hk₂.tendsto_atTop))
  have e5 : s₂ = s₀ := hc hs₂ hs₀ (tendsto_nhds_unique g1 (e1.comp (hk₂.comp hk₃).tendsto_atTop))
  subst ez ew e4 e5
  exact ⟨k₁ ∘ k₂ ∘ k₃, hk₁.comp (hk₂.comp hk₃), s₂, hs₂, u₀, hu₀, e3 hsu, f0.comp hk₃.tendsto_atTop, g0, e1.comp (hk₂.comp hk₃).tendsto_atTop,
    e2.comp (hk₂.comp hk₃).tendsto_atTop⟩

theorem sub_lim {K : Set Curve} (hK : compactCurves K) {c : ℕ → Curve} (hc : ∀ n, c n ∈ K) : ∃ d ∈ K, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (c ∘ k) atTop (𝓝 d) := by
  obtain ⟨d, hd, k, hk, h⟩ := hK.2 c hc
  exact ⟨d, hd, k, hk, (CurveMeas.directedLimit_iff _ _).1 h⟩

/-! ### The points before a visit -/

/-- The points of `a` before a visit of `S`. -/
def early (S : Set Sph) (a : Curve) : Set Sph := {q | ∃ u ∈ I, ∃ v ∈ I, u ≤ v ∧ a.run u = q ∧ a.run v ∈ S}

theorem early_usc {K : Set Curve} (hs : ∀ a ∈ K, a.Simple) {S : Set Sph} (hS : IsClosed S) : Usc K (early S) := by
  intro a a₀ p _ h₀ hl hp
  choose u hu v hv huv e1 e2 using hp
  obtain ⟨k, hk, u₀, hu₀, v₀, hv₀, h, -, -, f1, f2⟩ := cuts hl (hs _ h₀) u v hu hv huv
  refine ⟨k, hk, _, ⟨u₀, hu₀, v₀, hv₀, h, rfl, hS.mem_of_tendsto f2 (Eventually.of_forall fun n => e2 _)⟩, ?_⟩
  simpa only [e1] using f1

/-- The union over a compact family. -/
theorem union_closed {K : Set Curve} (hK : compactCurves K) {R : Curve → Set Sph} (hR : Usc K R) : IsClosed (⋃ a ∈ K, R a) := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  have hp' : ∀ n, ∃ a ∈ K, p n ∈ R a := fun n => by simpa only [mem_iUnion, exists_prop] using hp n
  choose a ha hp' using hp'
  obtain ⟨d, hd, k, hk, h⟩ := sub_lim hK ha
  obtain ⟨m, hm, q', hq', h'⟩ := hR (a ∘ k) d (p ∘ k) (fun n => ha _) hd h fun n => hp' _
  exact mem_iUnion₂.2 ⟨d, hd, tendsto_nhds_unique h' (hq.comp (hk.comp hm).tendsto_atTop) ▸ hq'⟩

theorem early_sub (S : Set Sph) (a : Curve) : early S a ⊆ a.trace := by
  rintro _ ⟨u, hu, -, -, -, rfl, -⟩; exact ⟨u, hu, rfl⟩

/-- The set before the visits, with `S`, is connected. -/
theorem early_conn {S : Set Sph} (hS : IsPreconnected S) (a : Curve) : IsPreconnected (S ∪ early S a) := by
  have e : S ∪ early S a = S ∪ ⋃ v ∈ {v | v ∈ I ∧ a.run v ∈ S}, (S ∪ a.run '' Icc 0 v) := by
    ext q
    constructor
    · rintro (h | ⟨u, hu, v, hv, huv, rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr (mem_iUnion₂.2 ⟨v, ⟨hv, h⟩, Or.inr ⟨u, ⟨hu.1, huv⟩, rfl⟩⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨v, ⟨hv, hv'⟩, h' | ⟨u, hu, rfl⟩⟩ := mem_iUnion₂.1 h
        · exact Or.inl h'
        · exact Or.inr ⟨u, ⟨hu.1, hu.2.trans hv.2⟩, v, hv, hu.2, rfl, hv'⟩
  rw [e]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have : (⋃ v ∈ {v | v ∈ I ∧ a.run v ∈ (∅ : Set Sph)}, ((∅ : Set Sph) ∪ a.run '' Icc 0 v)) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨v, ⟨-, h⟩, -⟩ := mem_iUnion₂.1 hq
      exact h
    rw [this, union_empty]; exact isPreconnected_empty
  · have h2 : IsPreconnected (⋃₀ insert S {T | ∃ v ∈ I, a.run v ∈ S ∧ T = S ∪ a.run '' Icc 0 v}) := by
      refine isPreconnected_sUnion x _ ?_ ?_
      · rintro _ (rfl | ⟨v, -, -, rfl⟩)
        exacts [hx, Or.inl hx]
      · rintro _ (rfl | ⟨v, hv, h, rfl⟩)
        · exact hS
        · exact hS.union _ h ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩ (N11_4Sra.run_conn a le_rfl hv.2)
    convert h2 using 1
    rw [sUnion_insert]
    congr 1
    ext q
    simp only [mem_iUnion, mem_sUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨v, ⟨h1, h2⟩, h3⟩ => ⟨_, ⟨v, h1, h2, rfl⟩, h3⟩, fun ⟨_, ⟨v, h1, h2, h4⟩, h3⟩ => ⟨v, ⟨h1, h2⟩, h4 ▸ h3⟩⟩

/-! ### What follows -/

/-- What follows `a` on the members of `K` which begin with `a` and stay in `Z` afterwards. -/
def late (K : Set Curve) (Z : Set Sph) (a : Curve) : Set Sph :=
  {q | ∃ c ∈ K, ∃ s ∈ I, ∃ u ∈ I, s ≤ u ∧ c.part 0 s = a ∧ (c.part s 1).trace ⊆ Z ∧ c.run u = q}

theorem late_usc {K' K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) {Z : Set Sph} (hZ : IsClosed Z) : Usc K' (late K Z) := by
  intro a a₀ p _ _ hl hp
  choose c hc s hs' u hu hsu e1 e2 e3 using hp
  obtain ⟨d, hd, j, hj, hcd⟩ := sub_lim hK hc
  obtain ⟨k, hk, s₀, hs₀, u₀, hu₀, h, f0, f1, -, f3⟩ := cuts hcd (hs _ hd) (s ∘ j) (u ∘ j) (fun _ => hs' _) (fun _ => hu _) fun _ => hsu _
  refine ⟨j ∘ k, hj.comp hk, _, ⟨d, hd, s₀, hs₀, u₀, hu₀, h, ?_, ?_, rfl⟩, ?_⟩
  · refine tendsto_nhds_unique f0 ?_
    simp only [Function.comp_apply, e1]
    exact hl.comp (hj.comp hk).tendsto_atTop
  · exact (N17_2Chart.isClosed_traceIn hZ).mem_of_tendsto f1 (Eventually.of_forall fun n => e2 _)
  · simpa only [Function.comp_apply, e3] using f3

/-- The tails of the members of `K` from a visit of `S` on. -/
def tails (K : Set Curve) (S : Set Sph) : Set Curve := {b | ∃ c ∈ K, ∃ s ∈ I, c.run s ∈ S ∧ c.part s 1 = b}

theorem tails_compact {K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) {S : Set Sph} (hS : IsClosed S) : compactCurves (tails K S) := by
  refine N10_9Fin.compact_curves (isCompact_iff_isSeqCompact.2 fun b hb => ?_)
  choose c hc s hs' h1 h2 using hb
  obtain ⟨d, hd, j, hj, hcd⟩ := sub_lim hK hc
  obtain ⟨k, hk, s₀, hs₀, -, -, -, -, f1, f2, -⟩ := cuts hcd (hs _ hd) (s ∘ j) (s ∘ j) (fun _ => hs' _) (fun _ => hs' _) fun _ => le_rfl
  refine ⟨_, ⟨d, hd, s₀, hs₀, hS.mem_of_tendsto f2 (Eventually.of_forall fun n => h1 _), rfl⟩, j ∘ k, hj.comp hk, ?_⟩
  simp only [Function.comp_apply, h2] at f1
  exact f1

/-- The first parts of the members of `K` which end in `S`. -/
def heads (K : Set Curve) (S : Set Sph) : Set Curve := {b | ∃ c ∈ K, ∃ s ∈ I, c.run s ∈ S ∧ c.part 0 s = b}

theorem heads_compact {K : Set Curve} (hK : compactCurves K) (hs : ∀ c ∈ K, c.Simple) {S : Set Sph} (hS : IsClosed S) : IsCompact (heads K S) := by
  refine isCompact_iff_isSeqCompact.2 fun b hb => ?_
  choose c hc s hs' h1 h2 using hb
  obtain ⟨d, hd, j, hj, hcd⟩ := sub_lim hK hc
  obtain ⟨k, hk, s₀, hs₀, -, -, -, f1, -, f2, -⟩ := cuts hcd (hs _ hd) (s ∘ j) (s ∘ j) (fun _ => hs' _) (fun _ => hs' _) fun _ => le_rfl
  refine ⟨_, ⟨d, hd, s₀, hs₀, hS.mem_of_tendsto f2 (Eventually.of_forall fun n => h1 _), rfl⟩, j ∘ k, hj.comp hk, ?_⟩
  simp only [Function.comp_apply, h2] at f1
  exact f1

end IGBlueprint.Lib.N11_4Tge
