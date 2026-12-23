import IGBlueprint.Lib.N80_3FinGrwRay
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N80_5FinLvl

/-!
# Node 80.5, `LevelStubs`: nested stubs lie on one ray

`stub_on`: a marked cut whose stub is an initial piece of a ray lies on this ray, at its own time.
`geo_eq`: the ray of a marked cut agrees with `geometricRay` up to the time of the cut.
`stubsAt_of`: `StubsAt` from the order of the stubs.
`stub_order`: the growths of one cut to two levels have nested stubs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinStb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open IGBlueprint.Lib.N80_3Fin.Grw (bare bare_gen bare_reg sub_ray join_nest part_nest)

theorem marked_ray {J : AnnularCut} (hJ : J.marked) : ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time := by
  obtain ⟨e, h1, h2, -⟩ := hJ.2.2.2.2.2.2.2.1
  exact ⟨e, h1, h2⟩

/-- **A marked cut whose stub is an initial piece of a ray** lies on this ray. -/
theorem stub_on {J : AnnularCut} (hJ : J.marked) {e : PlaneRay} (he : e.generated) {T : ℝ} (h : J.stub.Prefix (e.prefixTo T)) :
    J.time ≤ T ∧ J.stub = e.prefixTo J.time := by
  obtain ⟨f, hf, hs⟩ := marked_ray hJ
  rw [hs] at h ⊢
  exact sub_ray hf he h

/-- **The ray of a marked cut** agrees with `geometricRay` up to the time of the cut. -/
theorem geo_eq {I : AnnularCut} {e : PlaneRay} (he : e.generated) (hs : I.stub = e.prefixTo I.time) :
    ∀ t ≤ I.time, e.η t = (I.geometricRay).η t := by
  have hsp : (I.geometricRay).geometricTo I.time ∧ I.stub = (I.geometricRay).prefixTo I.time :=
    Classical.epsilon_spec (p := fun g : PlaneRay => g.geometricTo I.time ∧ I.stub = g.prefixTo I.time) ⟨e, he _, hs⟩
  set T := I.time with hT
  set g := I.geometricRay with hg
  obtain ⟨hgeo, hst⟩ := hsp
  set f : PlaneRay := bare (g.absolute T) with hf
  have ha := N30_1PastGeometry.geometricTo_absolute hgeo le_rfl
  have hfg : f.geometricTo T := by
    obtain ⟨h1, h2, h3, h4⟩ := ha
    exact ⟨h1, h2, h3, fun s hs => ⟨⟨le_rfl, Real.two_pi_pos.le⟩, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩
  have cm : ∀ {X : Type} [TopologicalSpace X] {φ : ℝ → X}, ContinuousOn φ (Iic T) → Continuous (φ ∘ min T) := fun {X} _ {φ} hφ =>
    hφ.comp_continuous (continuous_const.min continuous_id) fun x => min_le_left T x
  have hreg : f ∈ N22_1.PrefixRegular :=
    N22_1.prefixRegular_of_cont ⟨⟨cm hgeo.2.1, cm hgeo.2.2.1⟩, continuous_const⟩ ha.1
  have hpre : (bare e).prefixTo T = f.prefixTo T := by
    have h1 : f.prefixTo T = g.prefixTo T := N27_1.StopAgree.prefixTo_absolute (e := g) le_rfl
    rw [h1, ← hst]
    exact hs.symm
  have h2 := (N27_1.StoppedRead.eq_of_prefixTo_to (bare_gen he T) hfg (bare_reg he) hreg hpre).2
  intro t ht
  exact (h2 ht).trans (N27_1.StopAgree.absolute_eta_of_le ht)

/-- **`StubsAt` from the order of the stubs.** -/
theorem stubsAt_of {M : OuterObservation} {s : ℕ → ℝ} {K : LevelIndex s → markedHistory M → AnnularCut} {x : markedHistory M}
    (h0 : ∀ i, (K i x).marked ∧ (K i x).outer = M ∧ (K i x).modulus = (i.1.2 : ℝ)) (hc : (x.1 0).marked)
    (h1 : ∀ i j : LevelIndex s, i.1.2 ≤ j.1.2 → (K j x).stub.Prefix (K i x).stub)
    (h2 : ∀ i : LevelIndex s, (i.1.2 : ℝ) < s 0 → (x.1 0).stub.Prefix (K i x).stub)
    (h3 : ∀ i : LevelIndex s, s 0 ≤ (i.1.2 : ℝ) → (K i x).stub.Prefix (x.1 0).stub) : StubsAt M s K x := by
  refine ⟨h0, fun i => ?_⟩
  rcases lt_or_ge (i.1.2 : ℝ) (s 0) with h | h
  · obtain ⟨e, he, hs⟩ := marked_ray (h0 i).1
    have hx := (stub_on hc he (hs ▸ h2 i h)).2
    exact ⟨e, he, geo_eq he hx, fun j hj => (stub_on (h0 j).1 he (hs ▸ h1 i j hj)).2⟩
  · obtain ⟨e, he, hs⟩ := marked_ray hc
    refine ⟨e, he, geo_eq he hs, fun j hj => (stub_on (h0 j).1 he (hs ▸ h3 j (h.trans ?_))).2⟩
    exact_mod_cast hj

open IGBlueprint.Root79Transport in
/-- **Two levels of one cut**: the growth to the higher level has the shorter stub. -/
theorem stub_order {p : PairParameters} (hN : Root79Transport.Nested p) (hD : Root79Transport.DrivenLines p) {I : AnnularCut}
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p)
    (hG : ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < I.modulus) :
    ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p v h).stub.Prefix (I.unselectedGrowth p u h).stub := by
  rcases huv.eq_or_lt with rfl | huv
  · exact ae_of_all _ fun h => ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩
  filter_upwards [order p hN hD I ⟨hI, hs, hm⟩, (hG u ⟨hu, huv.trans hv⟩).2.1, (hG v ⟨hu.trans huv, hv⟩).2.1] with h h1 h2 h3
  obtain ⟨A, T, T', hA, hT, g, g'⟩ := h1 u v hu huv hv _ _ h3 h2
  rw [g.2.1, g'.2.1]
  have hTT : (A.part 0 T).Prefix (A.part 0 T') := part_nest A g.1.1.le hT.le g'.1.2.le
  have hf := QGrow.line_facts I _ A T' hI ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ g'.1 g'.2.1
  refine join_nest hTT hf.2.2.2.2.2.2.2.2.1 ?_
  rw [N60_4Fin.part_start]
  show _ = I.logPoint (value A.start)
  rw [hA.2.1, ← hI.2.2.2.2.2.1]
  simp [AnnularCut.start]

end IGBlueprint.Lib.N80_5FinStb
