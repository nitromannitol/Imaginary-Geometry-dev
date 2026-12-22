import IGBlueprint.Lib.N30_1FinRule
import IGBlueprint.Lib.N30_1SurveyLevels
import IGBlueprint.Lib.N30_1PhysicalClock

/-!
# Node 30.1: assembly of the deterministic steps

`finiteExceptions_of_family`: the conclusion of 30.1 at one point of the probability space, from the
circular charts of the faces (`GoalFaces`), the contacts of arcs with the pair rule (`GoalContact`)
and the family of whole-plane rays (`FamilyOf`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N30_1SurveyGeometry (CircularFaces ContactGeometry)
open IGBlueprint.Lib.N30_1FinKoebe (GoalFaces)

/-- A closed loop only depends on the past. -/
theorem closes_congr {a b : PlaneRay} {u v : ℝ} (h : ∀ q ≤ v, a.η q = b.η q) (hc : a.closes u v) :
    b.closes u v := by
  obtain ⟨huv, h1, h2, h3, h4, h5⟩ := hc
  have hi : a.η '' Icc u v = b.η '' Icc u v := image_congr fun q hq => h q hq.2
  have ht : a.trace v = b.trace v := by
    have h6 : a.η '' Iic v = b.η '' Iic v := image_congr fun q hq => h q hq
    show insert 0 (a.η '' Iic v) = insert 0 (b.η '' Iic v)
    rw [h6]
  refine ⟨huv, by rw [← h u huv.le, ← h v le_rfl, h1], fun p hp q hq he => h2 hp hq ?_, ?_, ?_, ?_⟩
  · rw [h p hp.2.le, h q hq.2.le, he]
  · rw [← hi]; exact h3
  · rw [← hi]; exact h4
  · rw [← hi]
    show unboundedComp (b.trace v) = _
    rw [← ht]; exact h5

/-- Simple curves in the plane have circular charts on all faces. -/
theorem circularFaces_of (h7 : GoalFaces) {V : Window} (hV : smoothBoundary V)
    (hVc : IsCompact (closure (points V))) {k : ℕ} (c : Fin k → Curve) (hs : ∀ i, (c i).Simple)
    (hf : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ)) : CircularFaces c V := by
  intro S A hA
  let e := S.equivFin.symm
  have hpt : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, pt (value ((c i).run r)) = (c i).run r := fun i r hr => by
    obtain ⟨z, -, hz⟩ := hf i ⟨r, hr, rfl⟩
    rw [← hz]; rfl
  refine h7 V hV hVc S.card (fun j r => value ((c (e j)).run r)) (fun j r hr => ?_)
    (fun j r hr r' hr' he => hs (e j) hr hr' ?_) A ?_
  · obtain ⟨z, -, hz⟩ := hf (e j) ⟨r, hr, rfl⟩
    have h1 : ContinuousAt value ((c (e j)).run r) := by rw [← hz]; exact N1_1.continuousAt_value z
    exact ContinuousAt.comp_continuousWithinAt (f := (c (e j)).run) (g := value) h1
      (N1_2.continuousOn_run _ r hr)
  · rw [← hpt _ r hr, ← hpt _ r' hr']; exact congrArg pt he
  · have h1 : ⋃ i ∈ S, (c i).finiteTrace =
        ⋃ j, (fun r => value ((c (e j)).run r)) '' Icc (0 : ℝ) 1 := by
      have h2 : ∀ i, (c i).finiteTrace = (fun r => value ((c i).run r)) '' Icc (0 : ℝ) 1 := fun i => by
        ext z; constructor
        · rintro ⟨r, hr, hz⟩
          exact ⟨r, hr, by show value _ = z; rw [hz]; rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨r, hr, (hpt i r hr).symm⟩
      ext z
      simp only [mem_iUnion, ← h2]
      constructor
      · rintro ⟨i, hi, hz⟩
        exact ⟨e.symm ⟨i, hi⟩, by rw [e.apply_symm_apply]; exact hz⟩
      · rintro ⟨j, hz⟩; exact ⟨e j, (e j).2, hz⟩
    rw [← h1]; exact hA

section Family

variable {n : ℕ} {d : Survey n} {γ : Fin n → Ray}

/-- The end times of the levels increase. -/
theorem endTime_mono {V : Window} {γ : Ray} (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) :
    Ray.endTime V γ i ≤ Ray.endTime V γ j :=
  (N30_1ClockConsistency.past_of_consistent
    (fun i => subset_closure.trans (h.nestedCl i)) h.cons hij).1

/-- One family for finitely many cuts. -/
theorem FamilyOf.cuts (hf : FamilyOf d γ) {m : ℕ} {s : Schedule n m} (hfit : d.cutsFit γ s)
    {T : Fin m → ℝ} (hT : ∀ j, (s j).atCut = .cut (T j)) :
    ∃ e : Fin n → PlaneRay, (∀ i j, PairRule (pos (e i) (d.z i)) (pos (e j) (d.z j))) ∧
      (∀ i, Nice (e i)) ∧ ∀ j, ∀ q ≤ T j, (e (s j).label).η q =
        N25_6Fin.posAt (around d.b.U (d.z (s j).label)) (γ (s j).label) q := by
  have hl : ∀ j, Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) (T j) := fun j => by
    have h := hfit j
    dsimp at h
    rwa [hT] at h
  choose N hN using hl
  obtain ⟨M, hM⟩ : ∃ M, ∀ j, N j ≤ M := ⟨Finset.univ.sup N, fun j => Finset.le_sup (Finset.mem_univ j)⟩
  obtain ⟨e, h1, h2, h3⟩ := hf.2 (fun i => Ray.endTime (around d.b.U (d.z i)) (γ i) M)
    fun i => ⟨M, le_rfl⟩
  exact ⟨e, h2, fun i => (h1 i).1, fun j q hq => h3 _ q
    (hq.trans ((hN j).trans (endTime_mono (hf.1 _).walks (hM j))))⟩

/-- The geometry of simple parts of the arcs. -/
theorem FamilyOf.geometry (h7 : GoalFaces) (hc : GoalContact) (hf : FamilyOf d γ) {m : ℕ}
    {s : Schedule n m} (hfit : d.cutsFit γ s) (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    {V : Window} (hVc : insideCompactly V d.b.U) (hV : smoothBoundary V) {k : ℕ} (c : Fin k → Curve)
    (label : Fin k → Fin m) (hs : ∀ i, (c i).Simple)
    (hfin : ∀ i, (c i).trace ⊆ pt '' (univ : Set ℂ))
    (hg : ∀ i T, (s (label i)).atCut = .cut T → ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧
      StrictMonoOn g (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, g t < T ∧ value ((c i).run t) =
        N25_6Fin.posAt (around d.b.U (d.z (s (label i)).label)) (γ (s (label i)).label) (g t) +
          d.z (s (label i)).label) :
    CircularFaces c V ∧ ContactGeometry c := by
  refine ⟨circularFaces_of h7 hV hVc.1 c hs hfin, ?_⟩
  choose T hT using hcut
  obtain ⟨e, h1, h2, h3⟩ := hf.cuts hfit hT
  choose g g1 g2 g3 using fun i => hg i _ (hT (label i))
  refine hc k c (fun i => pos (e (s (label i)).label) (d.z (s (label i)).label)) g hs hfin
    (fun i => (h2 _).cont.add continuous_const) g1 g2 (fun i r hr => ?_) fun i j => h1 _ _
  rw [(g3 i r hr).2, ← h3 _ _ (g3 i r hr).1.le]; rfl

/-- **The conclusion of 30.1 from the family.** -/
theorem finiteExceptions_of_family (h7 : GoalFaces) (hc : GoalContact) (hz : ∀ i, d.z i ∈ points d.b.U)
    (hf : FamilyOf d γ) {m : ℕ} (s : Schedule n m) (hfit : d.cutsFit γ s)
    (hcut : ∀ j, ∃ t, (s j).atCut = .cut t) {V : Window} (hVc : insideCompactly V d.b.U)
    (hV : smoothBoundary V) (hK : Schedule.union d.b.U d.z γ s ⊆ points V) {A : Set ℂ}
    (hA : IsComp (points V \ Schedule.union d.b.U d.z γ s) A) :
    finiteExceptions (d.arc γ ∘ s) V A := by
  have hgeo : ∀ i k, (γ i k).geometricTo (Ray.endTime (around d.b.U (d.z i)) (γ i) k) :=
    fun i k => (hf.1 i).walks.geo k
  have hlog : ∀ i k, (γ i k).simpleLiftTo (Ray.endTime (around d.b.U (d.z i)) (γ i) k) :=
    fun i k => ((hf.1 i).ord k).2.1
  have hlive : ∀ (j : Fin m) (T : ℝ), (s j).atCut = .cut T →
      Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) T := fun j T hT => by
    have h := hfit j
    dsimp at h
    rwa [hT] at h
  have hpast : ∀ (j : Fin m) (T : ℝ), (s j).atCut = .cut T → ∀ q ≤ T,
      (Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).η q =
        N25_6Fin.posAt (around d.b.U (d.z (s j).label)) (γ (s j).label) q := fun j T hT q hq =>
    N30_1ClockConsistency.atClock_past_eq
      (fun i => subset_closure.trans ((hf.1 _).walks.nestedCl i)) (hf.1 _).walks.cons hq (hlive j T hT)
  have hfin := N30_1SurveyGeometry.survey_trace_is_finite d γ s hcut fun j T hT =>
    N30_1SelectedCut.atClock_geometricTo (hlive j T hT) (hgeo (s j).label)
  refine N30_1SurveyLevels.finiteExceptions_of_levels d γ hgeo (fun i k => ?_) ?_ s hfit hcut hVc hV hK
    (fun hs => ?_) (fun k label u v hp => ?_) hA
  · rintro _ (rfl | ⟨q, hq, rfl⟩)
    · rw [N30_1SelectedCut.mem_around_iff, zero_add]; exact hz i
    · exact (hf.1 i).walks.inside k q hq
  · -- the two modes
    have key : ∀ i k, ∃ e : PlaneRay, Mode d.p e ∧
        ∀ q ≤ Ray.endTime (around d.b.U (d.z i)) (γ i) k, e.η q = (γ i k).η q := fun i k => by
      obtain ⟨e, h1, -, h3⟩ := hf.2 (fun i => Ray.endTime (around d.b.U (d.z i)) (γ i) k)
        fun i => ⟨k, le_rfl⟩
      exact ⟨e i, (h1 i).2, fun q hq => (h3 i q hq).trans ((hf.1 i).walks.read hq).2⟩
    rcases le_or_gt (avoid d.p.q) d.p.ρ with hav | hav
    · refine Or.inl fun i k => ⟨fun a ha b hb hab => ?_, fun t ht => (((hf.1 i).ord k).2.2 t ht).1⟩
      obtain ⟨e, he, h3⟩ := key i k
      exact he.1 hav (by rw [h3 a ha, h3 b hb, hab])
    · refine Or.inr ⟨hlog, fun i k S => ?_⟩
      obtain ⟨e, he, h3⟩ := key i k
      obtain ⟨u, v, huv, hv, hcl⟩ := he.2 hav (min S (Ray.endTime (around d.b.U (d.z i)) (γ i) k))
      exact ⟨u, v, huv, hv.trans (min_le_left _ _),
        closes_congr (fun q hq => h3 q (hq.trans (hv.trans (min_le_right _ _)))) hcl⟩
  · refine hf.geometry h7 hc hfit hcut hVc hV (d.arc γ ∘ s) id hs hfin fun j T hT => ?_
    obtain ⟨g, g1, g2, g3⟩ := N30_1PhysicalClock.exists_prefix_physical_clock
      (N30_1SelectedCut.atClock_geometricTo (hlive j T hT) (hgeo (s j).label))
      (N30_1SelectedCut.atClock_simpleLiftTo (hlive j T hT) (hlog (s j).label)) (d.z (s j).label)
    refine ⟨g, g1, g2, fun t ht => ⟨(g3 t ht).1, ?_⟩⟩
    have e1 : d.arc γ (s j) = Ray.front d.b.U (d.z (s j).label) (γ (s j).label) T := by
      unfold Survey.arc
      have : (s j).atCut = .cut T := hT
      rw [this]
    show value ((d.arc γ (s j)).run t) = _
    rw [e1]
    exact (g3 t ht).2.trans (congrArg (· + d.z (s j).label) (hpast j T hT _ (g3 t ht).1.le))
  · refine hf.geometry h7 hc hfit hcut hVc hV _ label (fun i => (hp i).2.2.2)
      (fun i => (N30_1Subparts.trace_part_subset (hp i).1 (hp i).2.1.le (hp i).2.2.1).trans (hfin _))
      fun i T hT => ?_
    set j := label i
    obtain ⟨g, g1, g2, g3⟩ := N30_1PhysicalClock.exists_part_physical_clock
      (N30_1SelectedCut.atClock_geometricTo (hlive j T hT) (hgeo (s j).label))
      (N30_1SelectedCut.atClock_simpleLiftTo (hlive j T hT) (hlog (s j).label)) (d.z (s j).label)
      (hp i).1 (hp i).2.1 (hp i).2.2.1
    refine ⟨g, g1, g2, fun t ht => ⟨(g3 t ht).1, ?_⟩⟩
    have e1 : d.arc γ (s j) = Ray.front d.b.U (d.z (s j).label) (γ (s j).label) T := by
      unfold Survey.arc
      rw [hT]
    show value (((d.arc γ (s j)).part (u i) (v i)).run t) = _
    rw [e1]
    exact (g3 t ht).2.trans (congrArg (· + d.z (s j).label) (hpast j T hT _ (g3 t ht).1.le))

end Family

end IGBlueprint.Lib.N30_1Fin
