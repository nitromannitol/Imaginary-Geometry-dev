import IGBlueprint.Lib.N11_4GeoStmt
import IGBlueprint.Lib.S2_N11_4FreeModel
import IGBlueprint.Lib.N13_1FinFrame

/-!
# Node 11.4: the labels of one configuration keep apart

Everything of a used label hugs the chord which uses it; the chords of a good configuration are far
from one another. From the draft `N11_4SchemeRoot` of the other group, over `N11_4GeoApart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

theorem low_mono' {h h' : ℝ} (hh : h ≤ h') {p : Sph} (hp : low h p) : low h' p := by
  rcases hp with h0 | ⟨h0, h1⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h0, h1.trans_le hh⟩

theorem high_mono' {h h' : ℝ} (hh : h' ≤ h) {p : Sph} (hp : high h p) : high h' p := by
  rcases hp with h0 | ⟨h0, h1⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h0, hh.trans_lt h1⟩

theorem turn_cont (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

/-- Everything of a used label hugs the curve which uses it. -/
theorem held {ρ L g : ℝ} {e : End} {X : ArcLabel} {F : BoxData} {K : Set Curve} {ts : Set Tube}
    {c : Curve} (ht : TightOne ρ L e X F K ts) (hu : Uses X e (moveHeight g c)) :
    (∀ x ∈ K, Hugs ρ (30 * L) g g c x.trace) ∧ Hugs ρ (30 * L) g g c X.B.area ∧
      ∀ T ∈ ts, ∀ k, k + 1 < T.n → Hugs ρ (30 * L) g g c (closure (T.patch k)) := by
  obtain ⟨h1, -, h3, h4⟩ := ht _ hu
  exact ⟨fun x hx => hugs_of_near (h1 x hx), hugs_of_near h3,
    fun T hT k hk => (hugs_of_near (h4 T hT k hk)).closure⟩

theorem held_long {ρ L g : ℝ} {e : End} {X : ArcLabel} {c : Curve} (ht : TightLong ρ L e X)
    (hu : Uses X e (moveHeight g c)) (h2 : X.uses e true (moveHeight g c)) :
    ∀ k, k + 1 < X.longer.n → Hugs ρ (30 * L) g g c (closure (X.longer.patch k)) :=
  fun k hk => (hugs_of_near (ht _ hu h2 k hk)).closure

theorem closure_patchAt (e : End) (o : ℝ) (T : Tube) (k : ℕ) :
    closure (patchAt e o T k) = dilation (Real.exp (e.sign * o)) '' closure (T.patch k) :=
  dil_closure _ _

theorem trace_movedTo (e : End) (o : ℝ) (x : Curve) :
    (movedTo e o x).trace = dilation (Real.exp (e.sign * o)) '' x.trace :=
  Lib.N30_2Trace.trace_map x (dil_cont _)

/-- Membership in the levels of an end after a dilation. -/
theorem dil_near (e : End) (t d : ℝ) (z : Sph) :
    dilation (Real.exp (e.sign * t)) z ∈ e.near (d + t) ↔ z ∈ e.near d := by
  rw [← N11_4F.near_dil e t d (dilation (Real.exp (e.sign * t)) z), N11_4GeoA.dil_cancel]

theorem not_near_of_band (e : End) {r M : ℝ} (hr : r ≤ M) {p : Sph} (hp : p ∈ band 0 r) :
    p ∉ e.near M := by
  obtain ⟨h1, h2⟩ := hp
  rw [zero_add] at h1
  rw [zero_sub] at h2
  cases e
  · exact fun h => h2 (low_mono' (neg_le_neg hr) h)
  · exact fun h => h1 (high_mono' hr (near_top.1 h))

/-- The closure of the levels beyond `d` lies beyond every smaller level. -/
theorem closure_near (e : End) {d d' : ℝ} (h : d' < d) : closure (e.near d) ⊆ e.near d' := by
  have key : ∀ z, z ∈ closure {q | low (-d) q} → low (-d') z := by
    intro z hz
    have hc : IsClosed {q | ¬ high (-d) q} := (N14_1.isOpen_high _).isClosed_compl
    have hs : {q | low (-d) q} ⊆ {q | ¬ high (-d) q} := fun q hq hq' => high_low le_rfl hq' hq
    have hn := closure_minimal hs hc hz
    by_contra hl
    exact hn (not_low_high (by linarith) hl)
  intro z hz
  exact key _ ((map_mem_closure (turn_cont e) hz fun q hq => hq))

/-- The last patch of a tube moved by `o` misses a box moved by `o'`. -/
theorem last_box {e : End} {L n o o' : ℝ} {T : Tube} {k : ℕ} {B : EndBox}
    (hT : T.patch k = e.near (n * L)) (hB : B.area ⊆ band 0 (L / 2)) (hL : 0 < L)
    (hn : 8 ≤ n) (ho : o' - o ≤ L) :
    Disjoint (closure (patchAt e o T k)) (boxAt e o' B) := by
  have h8 : 8 * L ≤ n * L := mul_le_mul_of_nonneg_right hn hL.le
  rw [closure_patchAt, hT, Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have h1 := closure_near e (show L / 2 + (o' - o) < n * L by linarith) hz
  have h2 := (dil_near e o _ z).2 h1
  rw [← hwz, show L / 2 + (o' - o) + o = L / 2 + o' by ring] at h2
  exact not_near_of_band e le_rfl (hB hw) ((dil_near e o' _ w).1 h2)

/-- Two used labels whose curves are far are apart. -/
theorem apart_pair {ρ L h μ D o o' n n' : ℝ} {e : End} {c c' : Curve} {X Y : ArcLabel}
    (K : Setting ρ (30 * L) h (40 * L) μ c c') (hL : 0 < L)
    (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L)
    (ho : o' - o ≤ L) (ho' : o - o' ≤ L)
    (hA : Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c X.B.area)
    (hA' : Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' Y.B.area)
    (hT : ∀ k, k + 1 < X.broad.n →
      Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c (closure (X.broad.patch k)))
    (hT' : ∀ k, k + 1 < Y.broad.n →
      Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' (closure (Y.broad.patch k)))
    (hb : X.B.area ⊆ band 0 (L / 2)) (hb' : Y.B.area ⊆ band 0 (L / 2))
    (hn : 8 ≤ n) (hn' : 8 ≤ n') (hz : X.broad.patch (X.broad.n - 1) = e.near (n * L))
    (hz' : Y.broad.patch (Y.broad.n - 1) = e.near (n' * L)) : Apart e o o' X Y := by
  have fr : ∀ v : ℝ, e.sign * D + e.sign * v = e.sign * (D + v) := fun v => (mul_add _ _ _).symm
  have box : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (boxAt e o X.B) :=
    hA.frame _ _ (fr o)
  have box' : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (boxAt e o' Y.B) :=
    hA'.frame _ _ (fr o')
  refine ⟨K.disjoint box box' r r', ?_, ?_⟩
  · rw [tubeAt, (finite_Iio _).closure_biUnion, disjoint_iUnion₂_left]
    intro k hk
    by_cases h1 : k + 1 < X.broad.n
    · have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (patchAt e o X.broad k)) := by
        rw [closure_patchAt]; exact (hT k h1).frame _ _ (fr o)
      exact K.disjoint q box' r r'
    · have : k = X.broad.n - 1 := by
        have : k < X.broad.n := hk
        omega
      subst this
      exact last_box hz hb' hL hn ho
  · rw [tubeAt, (finite_Iio _).closure_biUnion, disjoint_iUnion₂_right]
    intro k hk
    by_cases h1 : k + 1 < Y.broad.n
    · have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (closure (patchAt e o' Y.broad k)) := by
        rw [closure_patchAt]; exact (hT' k h1).frame _ _ (fr o')
      exact K.disjoint box q r r'
    · have : k = Y.broad.n - 1 := by
        have : k < Y.broad.n := hk
        omega
      subst this
      exact (last_box hz' hb hL hn' ho').symm

theorem clear_pair {ρ L h μ D o o' m : ℝ} {e : End} {c c' : Curve} {S T : Tube}
    (K : Setting ρ (30 * L) h (40 * L) μ c c')
    (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L)
    (hT : ∀ k, k + 1 < S.n →
      Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c (closure (S.patch k)))
    (hT' : ∀ k, k + 1 < T.n →
      Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' (closure (T.patch k))) :
    Clear e o o' m S T := by
  intro k l hk hl
  have fr : ∀ v : ℝ, e.sign * D + e.sign * v = e.sign * (D + v) := fun v => (mul_add _ _ _).symm
  have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (patchAt e o S k)) := by
    rw [closure_patchAt]; exact (hT k hk).frame _ _ (fr o)
  have q' : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (closure (patchAt e o' T l)) := by
    rw [closure_patchAt]; exact (hT' l hl).frame _ _ (fr o')
  exact (K.disjoint q q' r r').mono_left sdiff_subset

theorem common_radius {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (mono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') (h : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  choose δ hδ hP using h
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · have : Fintype ι := Fintype.ofFinite ι
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty δ :=
      (Finset.lt_inf'_iff _).2 fun i _ => hδ i
    exact ⟨_, hpos, fun i => mono i _ _ hpos (Finset.inf'_le _ (Finset.mem_univ i)) (hP i)⟩

theorem route_mono {T : Tube} {e : End} {B : EndBox} {δ δ' : ℝ} {x r : Curve} (h : δ' ≤ δ)
    (hr : Route T e B δ x r) : Route T e B δ' x r := by
  obtain ⟨a, ha, hb⟩ := hr.room
  refine ⟨hr.start, hr.finish, hr.simple, hr.inside, hr.off, hr.out, a, ha, fun i hi z hz => ?_⟩
  exact (inter_subset_inter_left _ fun y hy => lt_of_lt_of_le hy h).trans (hb i hi z hz)

theorem routed_mono {e : End} {δ δ' s t : ℝ} {X : ArcLabel} {FX : BoxData} {Y : Side → ArcLabel}
    {FY : Side → BoxData} {active : Side → Prop} (h : δ' ≤ δ)
    (hr : Routed e δ s t X FX Y FY active) : Routed e δ' s t X FX Y FY active := by
  intro x hx y hy
  obtain ⟨r, q, h1, h2, h3⟩ := hr x hx y hy
  exact ⟨r, q, route_mono h h1, fun i hi => route_mono h (h2 i hi), h3⟩

theorem noInterval_mono {c c' : Curve} {s : Side} (h : c'.trace ⊆ c.trace)
    (hc : noRealInterval c s) : noRealInterval c' s :=
  subset_eq_empty (interior_mono (inter_subset_inter_left _ (preimage_mono h))) hc

theorem wallShape_mono {p : Profile} {e : End} {s : Side} {c c' : Curve} (h : c'.trace ⊆ c.trace)
    (hc : WallShape p e s c) : WallShape p e s c' := by
  unfold WallShape at hc ⊢
  split_ifs with h0
  · rw [ite_eq_left h0] at hc
    exact h.trans hc
  · rw [ite_eq_right h0] at hc
    exact ⟨hc.1.mono_left h, noInterval_mono h hc.2⟩

/-! ### The middle and the shields meet only at the ends -/

theorem shield_chord {w : Walks} (hw : w.proper) (s : Side) : halfChord (walkArc w s false) := by
  have hp := N13_1Fin.pr_of_usable hw.1
  cases s
  · exact hp.chordL
  · exact hp.chordR

theorem walk_meet {w : Walks} (hw : w.proper) {s s' : Side} (h : s ≠ s') :
    ∀ p ∈ (walkArc w s false).trace, p ∈ (walkArc w s' false).trace → p = pt 0 ∨ p = pole := by
  intro p h1 h2
  have hp := N13_1Fin.pr_of_usable hw.1
  cases s <;> cases s'
  · exact absurd rfl h
  · exact hp.meet p h1 h2
  · exact hp.meet p h2 h1
  · exact absurd rfl h

theorem central_meet {u : Curve} {w : Walks} (hw : w.proper) (hu : central u (shields w))
    (s : Side) : ∀ p ∈ u.trace, p ∈ (walkArc w s false).trace → p = pt 0 ∨ p = pole := by
  intro p h1 h2
  have hB := N13_1Fin.btw_of_usable hw.1
  have hs := shield_chord hw s
  rcases N9_3Fin.trace_split _ h1 with h3 | h3 | h3
  · rcases N9_3Fin.trace_split _ h2 with h4 | h4 | h4
    · have hb : bank (betweenChart (shields w).1 (shields w).2) s =
          (walkArc w s false).openTrace := by
        cases s
        · exact hB.left
        · exact hB.right
      rw [← hb] at h4
      obtain ⟨x, hx, ex⟩ := h4
      obtain ⟨y, hy, ey⟩ := hu.2 h3
      have hxc : x ∈ closure half := by
        obtain ⟨r, -, rfl⟩ := hx
        exact N7_3Fin.realPt_mem r
      have := hB.emb.inj (subset_closure hy) hxc (ey.trans ex.symm)
      subst this
      obtain ⟨r, -, hr⟩ := hx
      obtain ⟨z, hz, ez⟩ := hy
      have : z = (r : ℂ) := OnePoint.coe_injective (ez.trans hr.symm)
      subst this
      exact absurd (show 0 < ((r : ℂ)).im from hz) (by simp)
    · exact Or.inl (h4.trans hs.1)
    · exact Or.inr (h4.trans hs.2.1)
  · exact Or.inl (h3.trans hu.1.1.1)
  · exact Or.inr (h3.trans hu.1.1.2.1)

theorem moved_chord {c : Curve} (g : ℝ) (h1 : halfChord c) (h2 : c.Simple) :
    halfChord (moveHeight g c) ∧ (moveHeight g c).Simple :=
  ⟨Lib.N6_5.halfChord_map_dilation h1 (Real.exp_pos _),
    Lib.N6_5.simple_map_dilation h2 (Real.exp_pos _)⟩

/-- What a realized triple gives: the middle, the other middle and the two walks, their labels,
their separation in the zoom and the points where they meet. -/
theorem config {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests} {d : Data} {i h j a b}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL : 0 < L) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16)
    (hnar : ∀ i c, (d.mid i).longer.follows c → (d.mid i).broad.follows c)
    (hf : d.Realized p e L T i h j a b) :
    ∃ (D : ℝ) (u v : Curve) (c : Side → Curve),
      (0 ≤ (a : ℝ) * L ∧ (a : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        0 ≤ (b : ℝ) * L ∧ (b : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        ((max a b : ℕ) : ℝ) * L ≤ L) ∧
      (Uses (d.mid i) e (moveHeight (e.sign * (D + a * L)) u) ∧
        (d.mid i).uses e true (moveHeight (e.sign * (D + a * L)) u)) ∧
      (Uses (d.mid j) e (moveHeight (e.sign * (D + b * L)) v) ∧
        (d.mid j).uses e true (moveHeight (e.sign * (D + b * L)) v)) ∧
      (∀ s, e.wallValue (p.wall s) ≠ 0 →
        Uses (d.edge h s) e (moveHeight (e.sign * (D + (max a b : ℕ) * L)) (c s))) ∧
      (halfChord u ∧ u.Simple ∧ ∀ s, halfChord (c s) ∧ (c s).Simple) ∧
      (∀ s, ∀ q ∈ u.trace, q ∈ (c s).trace → q = pt 0 ∨ q = pole) ∧
      (∀ s s', s ≠ s' → ∀ q ∈ (c s).trace, q ∈ (c s').trace → q = pt 0 ∨ q = pole) ∧
      (∀ s, Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin u (c s)) ∧
      (∀ s, Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + b * L)) (40 * L) T.margin v (c s)) ∧
      ∀ s s', s ≠ s' →
        Lib.N11_4GeoA.Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin (c s) (c s') := by
  have hμ : 0 < T.margin := hT.1
  obtain ⟨ha, hb, -, D, u, w, v, hw', hu, hv, -, g1, g2, f1, f2, f3⟩ := hf
  have cast1 : ∀ n : ℕ, n ≤ 1 → 0 ≤ (n : ℝ) * L ∧ (n : ℝ) * L ≤ L := by
    intro n hn
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le this⟩
  have mono : ∀ n m : ℕ, n ≤ m → (n : ℝ) * L ≤ (m : ℝ) * L := fun n m h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL.le
  have hmax : max (D + (a : ℝ) * L) (D + (b : ℝ) * L) = D + ((max a b : ℕ) : ℝ) * L := by
    rw [max_add_add_left, Nat.cast_max, max_mul_of_nonneg _ _ hL.le]
  have hw1 := hw'
  obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hw1
  have hc : ∀ s, halfChord (walkArc w s false) ∧ (walkArc w s false).Simple := by
    intro s
    cases s
    · exact ⟨s1, s3⟩
    · exact ⟨s2, s4⟩
  have mid : ∀ (i : Fin d.m) (x : ℝ) (u : Curve), halfChord u → u.Simple →
      (d.mid i).fits e x true u → Uses (d.mid i) e (moveHeight (e.sign * x) u) ∧
        (d.mid i).uses e true (moveHeight (e.sign * x) u) := by
    intro i x u h1 h2 h3
    obtain ⟨m1, m2⟩ := moved_chord (e.sign * x) h1 h2
    exact ⟨⟨m1, m2, h3.1, h3.2.1, hnar i _ h3.2.2⟩, h3⟩
  have G1 := Lib.N11_4GeoA.far_of_good hT hu.1.1 hv.1.1 s1 s2 g1
  have G2 := Lib.N11_4GeoA.far_of_good hT hu.1.1 hv.1.1 s1 s2 g2
  have set : ∀ (h : ℝ) (c c' : Curve), halfChord c → halfChord c' →
      Lib.N11_4GeoA.Far T.margin h (40 * L) c c' →
      Lib.N11_4GeoA.Setting ρ (30 * L) h (40 * L) T.margin c c' :=
    fun h c c' h1 h2 h3 => ⟨hρ0.le, hρ1, hρ2, hμ, h3, h1.2.2, h2.2.2⟩
  refine ⟨D, u, v, fun s => walkArc w s false,
    ⟨(cast1 a ha).1, mono _ _ (le_max_left _ _), (cast1 b hb).1, mono _ _ (le_max_right _ _),
      (cast1 _ (max_le ha hb)).2⟩,
    mid i _ u hu.1.1 hu.1.2.1 f1, mid j _ v hv.1.1 hv.1.2.1 f2, fun s hs => ?_,
    ⟨hu.1.1, hu.1.2.1, hc⟩, fun s => central_meet hw' hu s,
    fun s s' hss => walk_meet hw' hss, fun s => ?_, fun s => ?_, fun s s' hss => ?_⟩
  · have f := f3 s hs
    rw [hmax] at f
    obtain ⟨m1, m2⟩ := moved_chord (e.sign * (D + (max a b : ℕ) * L)) (hc s).1 (hc s).2
    exact ⟨m1, m2, f⟩
  · refine set _ _ _ hu.1.1 (hc s).1 ?_
    cases s
    · exact G1.1
    · exact G1.2.1
  · refine set _ _ _ hv.1.1 (hc s).1 ?_
    cases s
    · exact G2.2.2.1
    · exact G2.2.2.2.1
  · refine set _ _ _ (hc s).1 (hc s').1 ?_
    cases s <;> cases s'
    · exact absurd rfl hss
    · exact G1.2.2.2.2
    · exact G1.2.2.2.2.symm
    · exact absurd rfl hss

/-- The distance in levels of two zooms of one configuration. -/
theorem level_near {e : End} {D L o k : ℝ} (h1 : 0 ≤ o) (h2 : o ≤ L) (h3 : 0 ≤ k) (h4 : k ≤ L)
    (hL : 1 ≤ L) : |e.sign * (D + o) - e.sign * (D + k)| + 30 * L + 1 ≤ 40 * L := by
  have s1 : |e.sign| = 1 := by cases e <;> norm_num [End.sign]
  have : |e.sign * (D + o) - e.sign * (D + k)| ≤ L := by
    rw [← mul_sub, abs_mul, s1, one_mul, add_sub_add_left_eq_sub, abs_le]
    constructor <;> linarith
  linarith


end IGBlueprint.Lib.N11_4Geo
