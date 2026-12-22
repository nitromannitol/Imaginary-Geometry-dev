import IGBlueprint.ContourCells
import IGBlueprint.LensFields
import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_5Defs
import IGBlueprint.Lib.N29_5Chart
import IGBlueprint.Lib.N29_8NameUnique
import Batteries.Tactic.OpenPrivate

/-!
# Node 34.4: the marked lens between two walls is unique

On walls that are whole proper lines, with packed curves simple and meeting in one common order,
a lens is determined by its domain: the frontier of the room meets each wall exactly in that wall's
arc between the two ends. With the marked normalization and the calibration this determines the
chart code.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open private liftMap_diff chart_eq lifts_eq chart_image_half from IGBlueprint.Lib.N29_8NameUnique

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5

/-- The two walls of one side are whole proper logarithmic lines (defined at all times) whose packed
curves are simple and visit their common points in one order. -/
def WallLines (k : ℝ) (d : Walls) (e : Side) : Prop :=
  let b := incidentPair k d e
  b.1.line ∧ b.2.line ∧
    b.1.packedLine.Simple ∧ b.2.packedLine.Simple ∧
    ∀ x ∈ N29_5.Pins b.1 b.2, ∀ y ∈ N29_5.Pins b.1 b.2,
      b.1.packedLine.precedes x y → b.2.packedLine.precedes x y

/-! ### Arcs of a simple curve -/

private lemma first_run {A : Curve} (hA : A.Simple) {s : ℝ} (hs : s ∈ unitInterval) :
    A.firstTime {A.run s} = s := by
  have h := N17_2Step.firstTime_spec (c := A) (z := A.run s) (mem_image_of_mem _ hs)
  exact hA h.1 hs h.2

private lemma precedes_total {A : Curve} {x y : Sph} (hx : x ∈ A.trace) (hy : y ∈ A.trace) :
    A.precedes x y ∨ A.precedes y x := by
  rcases le_total (A.firstTime {x}) (A.firstTime {y}) with h | h
  · exact Or.inl ⟨hx, hy, h⟩
  · exact Or.inr ⟨hy, hx, h⟩

private lemma precedes_antisymm {A : Curve} {x y : Sph} (h : A.precedes x y)
    (h' : A.precedes y x) : x = y := by
  have e : A.firstTime {x} = A.firstTime {y} := le_antisymm h.2.2 h'.2.2
  rw [← (N17_2Step.firstTime_spec h.1).2, ← (N17_2Step.firstTime_spec h.2.1).2, e]

private lemma between_sub {A : Curve} {x y : Sph} (h : A.precedes x y) :
    (A.between x y).trace ⊆ A.trace := by
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (N15_1.trace_between_iff h z).1 hz
  have h0 := (N17_2Step.firstTime_spec h.1).1
  have h1 := (N17_2Step.firstTime_spec h.2.1).1
  exact mem_image_of_mem _ ⟨h0.1.trans hs.1, hs.2.trans h1.2⟩

private lemma mem_between_iff {A : Curve} (hA : A.Simple) {x y z : Sph} (h : A.precedes x y) :
    z ∈ (A.between x y).trace ↔ A.precedes x z ∧ A.precedes z y := by
  have h0 := (N17_2Step.firstTime_spec h.1).1
  have h1 := (N17_2Step.firstTime_spec h.2.1).1
  rw [N15_1.trace_between_iff h]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsI : s ∈ unitInterval := ⟨h0.1.trans hs.1, hs.2.trans h1.2⟩
    have hz : A.run s ∈ A.trace := mem_image_of_mem _ hsI
    have e := first_run hA hsI
    exact ⟨⟨h.1, hz, e.symm ▸ hs.1⟩, ⟨hz, h.2.1, e.symm ▸ hs.2⟩⟩
  · rintro ⟨hxz, hzy⟩
    exact ⟨_, ⟨hxz.2.2, hzy.2.2⟩, (N17_2Step.firstTime_spec hxz.2.1).2⟩

private lemma between_split {A : Curve} {x y z : Sph} (h : A.precedes x y)
    (hz : z ∈ (A.between x y).trace) : z = x ∨ z = y ∨ z ∈ (A.between x y).openTrace := by
  by_cases hx : z = x
  · exact Or.inl hx
  by_cases hy : z = y
  · exact Or.inr (Or.inl hy)
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 : (A.between x y).run 0 = x := by
    have h1 : (A.between x y).start = A.run (A.firstTime {x}) := Lib.N1_1J.part_start _ _ _
    exact h1.trans (N17_2Step.firstTime_spec h.1).2
  have h1 : (A.between x y).run 1 = y := by
    have h2 : (A.between x y).finish = A.run (A.firstTime {y}) := Lib.N1_1J.part_finish _ _ _
    exact h2.trans (N17_2Step.firstTime_spec h.2.1).2
  refine Or.inr (Or.inr ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩)
  · rintro rfl
    exact hx h0
  · rintro rfl
    exact hy h1

private lemma ends_mem {A : Curve} (hA : A.Simple) {x y : Sph} (h : A.precedes x y) :
    x ∈ (A.between x y).trace ∧ y ∈ (A.between x y).trace :=
  ⟨(mem_between_iff hA h).2 ⟨⟨h.1, h.1, le_rfl⟩, h⟩,
    (mem_between_iff hA h).2 ⟨h, ⟨h.2.1, h.2.1, le_rfl⟩⟩⟩

private lemma open_sub {A : Curve} {x y : Sph} :
    (A.between x y).openTrace ⊆ (A.between x y).trace :=
  image_mono Ioo_subset_Icc_self

/-- A simple curve arc determines its ends. -/
private lemma ends_unique {A : Curve} (hA : A.Simple) {x y x' y' : Sph} (h : A.precedes x y)
    (h' : A.precedes x' y') (e : (A.between x y).trace = (A.between x' y').trace) :
    x = x' ∧ y = y' := by
  have m := ends_mem hA h
  have m' := ends_mem hA h'
  exact ⟨precedes_antisymm ((mem_between_iff hA h).1 (e ▸ m'.1)).1
      ((mem_between_iff hA h').1 (e ▸ m.1)).1,
    precedes_antisymm ((mem_between_iff hA h').1 (e ▸ m.2)).2
      ((mem_between_iff hA h).1 (e ▸ m'.2)).2⟩

/-! ### The frontier of the room -/

private lemma room_boundary {l : Lens} (hl : l.valid) :
    closure l.room \ l.room =
      {l.entry, l.exit} ∪ bank l.chart .right ∪ bank l.chart .left := by
  have hb := hl.2.2.2.1
  have hbank : ∀ s : Side, bank l.chart s = (fun t : ℝ => l.chart (pt t)) '' s.ray := by
    intro s
    unfold bank Side.physicalRay
    rw [image_image]
    rfl
  have hreal : ∀ t : ℝ, pt (t : ℂ) ∈ closure half := by
    intro t
    rw [N29_5.closure_half]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  have hnot : ∀ t : ℝ, pt (t : ℂ) ∉ half := by
    rintro t ⟨z, hz, e⟩
    have h : (0 : ℝ) < z.im := hz
    rw [OnePoint.coe_injective e] at h
    simp at h
  have h0 : pt 0 ∈ closure half := by simpa using hreal 0
  have h0n : pt 0 ∉ half := by simpa using hnot 0
  have hp : pole ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert _ _
  have hpn : pole ∉ half := OnePoint.infty_notMem_image_coe
  have key : ∀ q ∈ closure half, q ∉ half → l.chart q ∈ closure l.room \ l.room := by
    intro q hq hqn
    refine ⟨hb.mapsTo hq, fun h => ?_⟩
    rw [← chart_image_half hl] at h
    obtain ⟨z, hz, e⟩ := h
    exact hqn (hb.injOn (subset_closure hz) hq e ▸ hz)
  apply Subset.antisymm
  · rintro z ⟨hz, hzn⟩
    obtain ⟨q, hq, rfl⟩ := hb.surjOn hz
    have hqn : q ∉ half := fun h => hzn (by
      rw [← chart_image_half hl]
      exact mem_image_of_mem _ h)
    have hq' := hq
    rw [N29_5.closure_half] at hq'
    rcases hq' with rfl | ⟨u, hu, rfl⟩
    · exact Or.inl (Or.inl (Or.inr rfl))
    have hu0 : u.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => hqn (mem_image_of_mem _ h)) hu
    have hur : ((u.re : ℝ) : ℂ) = u := Complex.ext (by simp) (by simp [hu0])
    rcases lt_trichotomy u.re 0 with h | h | h
    · refine Or.inr ?_
      rw [hbank]
      refine ⟨u.re, ?_, by simp only [hur]⟩
      show 0 < Side.left.sign * u.re
      simpa [Side.sign] using h
    · refine Or.inl (Or.inl (Or.inl ?_))
      rw [h, Complex.ofReal_zero] at hur
      show l.chart (pt u) = l.chart (pt 0)
      rw [← hur]
    · refine Or.inl (Or.inr ?_)
      rw [hbank]
      refine ⟨u.re, ?_, by simp only [hur]⟩
      show 0 < Side.right.sign * u.re
      simpa [Side.sign] using h
  · have hray : ∀ s : Side, bank l.chart s ⊆ closure l.room \ l.room := by
      intro s
      rw [hbank]
      rintro _ ⟨t, -, rfl⟩
      exact key _ (hreal t) (hnot t)
    rintro z ((h | h) | h)
    · rcases h with rfl | rfl
      · exact key _ h0 h0n
      · exact key _ hp hpn
    · exact hray _ h
    · exact hray _ h

/-- Points of a bank are not the ends. -/
private lemma bank_ne_ends {l : Lens} (hl : l.valid) {s : Side} {z : Sph}
    (hz : z ∈ bank l.chart s) : z ≠ l.entry ∧ z ≠ l.exit := by
  have hb := hl.2.2.2.1
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
  have ht' : 0 < s.sign * t := ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ht'
    exact lt_irrefl _ ht'
  have hreal : realPt t ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  have h0 : pt 0 ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
  have hp : pole ∈ closure half := by
    rw [N29_5.closure_half]
    exact mem_insert _ _
  refine ⟨fun h => ht0 ?_, fun h => ?_⟩
  · have e : pt (t : ℂ) = pt 0 := hb.injOn hreal h0 h
    exact Complex.ofReal_eq_zero.1 (OnePoint.coe_injective e)
  · have e : pt (t : ℂ) = pole := hb.injOn hreal hp h
    exact OnePoint.coe_ne_infty (t : ℂ) e

/-- The frontier of the room meets each wall in that wall's arc. -/
private lemma frontier_walls {l : Lens} {a c : Curve} (ha : a.Simple) (hc : c.Simple)
    (hord : ∀ x ∈ a.trace ∩ c.trace, ∀ y ∈ a.trace ∩ c.trace, a.precedes x y → c.precedes x y)
    (hl : l.valid) (hw : l.walls a c) :
    (closure l.room \ l.room) ∩ a.trace = (a.between l.entry l.exit).trace ∧
      (closure l.room \ l.room) ∩ c.trace = (c.between l.entry l.exit).trace := by
  obtain ⟨hpa, hpc, hoa, hoc⟩ := hw
  have hF := room_boundary hl
  rw [← hoa, ← hoc] at hF
  have pe : l.entry ∈ a.trace ∩ c.trace := ⟨hpa.1, hpc.1⟩
  have px : l.exit ∈ a.trace ∩ c.trace := ⟨hpa.2.1, hpc.2.1⟩
  have hFm : ∀ z, z = l.entry ∨ z = l.exit ∨ z ∈ (a.between l.entry l.exit).openTrace ∨
      z ∈ (c.between l.entry l.exit).openTrace → z ∈ closure l.room \ l.room := by
    intro z hz
    rw [hF]
    rcases hz with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hFc : ∀ z ∈ closure l.room \ l.room, z = l.entry ∨ z = l.exit ∨
      z ∈ (a.between l.entry l.exit).openTrace ∨ z ∈ (c.between l.entry l.exit).openTrace := by
    intro z hz
    rw [hF] at hz
    rcases hz with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  constructor
  · apply Subset.antisymm
    · rintro z ⟨hzF, hza⟩
      rcases hFc z hzF with h | h | h | h
      · exact h ▸ (ends_mem ha hpa).1
      · exact h ▸ (ends_mem ha hpa).2
      · exact open_sub h
      · have hzc := open_sub h
        have pz : z ∈ a.trace ∩ c.trace := ⟨hza, between_sub hpc hzc⟩
        have hz' := (mem_between_iff hc hpc).1 hzc
        have hne := bank_ne_ends hl (s := .left) (hoc ▸ h)
        refine (mem_between_iff ha hpa).2 ⟨?_, ?_⟩
        · rcases precedes_total pe.1 pz.1 with h1 | h1
          · exact h1
          · exact absurd (precedes_antisymm (hord z pz _ pe h1) hz'.1) hne.1
        · rcases precedes_total pz.1 px.1 with h1 | h1
          · exact h1
          · exact absurd (precedes_antisymm hz'.2 (hord _ px z pz h1)) hne.2
    · intro z hz
      refine ⟨hFm z ?_, between_sub hpa hz⟩
      rcases between_split hpa hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · apply Subset.antisymm
    · rintro z ⟨hzF, hzc⟩
      rcases hFc z hzF with h | h | h | h
      · exact h ▸ (ends_mem hc hpc).1
      · exact h ▸ (ends_mem hc hpc).2
      · have hza := open_sub h
        have pz : z ∈ a.trace ∩ c.trace := ⟨between_sub hpa hza, hzc⟩
        have hz' := (mem_between_iff ha hpa).1 hza
        exact (mem_between_iff hc hpc).2 ⟨hord _ pe z pz hz'.1, hord z pz _ px hz'.2⟩
      · exact open_sub h
    · intro z hz
      refine ⟨hFm z ?_, between_sub hpc hz⟩
      rcases between_split hpc hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))

/-! ### A point of the right ray on each side -/

private lemma right_marks {a : Passage} (ha : a.line) {l : Lens} (hl : l.valid)
    (hp : a.packedLine.precedes l.entry l.exit)
    (hbank : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart .right)
    (hsimple : a.packedLine.Simple) :
    ∃ s t : ℝ, s < t ∧ ∃ u ∈ Side.ray .right, ∃ v ∈ Side.ray .right,
      u ≠ v ∧ l.liftMap u = a.pos s ∧ l.liftMap v = a.pos t := by
  have hpr := properLine_of_line ha
  have hxy : l.entry ≠ l.exit := by
    intro h
    have h0 : pt 0 ∈ closure half := by
      rw [N29_5.closure_half]
      exact mem_insert_of_mem _ (mem_image_of_mem _ (by simp))
    have hpo : pole ∈ closure half := by
      rw [N29_5.closure_half]
      exact mem_insert _ _
    exact OnePoint.coe_ne_infty (0 : ℂ) (hl.2.2.2.1.injOn h0 hpo h)
  have hx1 := hp.1
  have hy1 := hp.2.1
  rw [trace_line a hpr] at hx1 hy1
  obtain ⟨_, ⟨v1, hv1, rfl⟩, ex⟩ := hx1
  obtain ⟨_, ⟨v2, hv2, rfl⟩, ey⟩ := hy1
  have h12 : v1 < v2 := by
    have h := hp
    rw [← ex, ← ey] at h
    refine lt_of_le_of_ne ((precedes_line a hpr hv1 hv2).1 h) fun e => hxy ?_
    rw [← ex, ← ey, e]
  have key : ∀ w ∈ Ioo v1 v2, ∃ u ∈ Side.ray .right,
      l.liftMap u = a.pos (Real.log (w / (1 - w))) := by
    intro w hw
    have hw0 : 0 < w := lt_of_le_of_lt hv1.1 hw.1
    have hw1 : w < 1 := lt_of_lt_of_le hw.2 hv2.2
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
    have hmem : pt (phi a.pos w) ∈ (a.packedLine.between l.entry l.exit).trace := by
      have htr : pt (phi a.pos w) ∈ a.packedLine.trace := by
        rw [trace_line a hpr]
        exact mem_image_of_mem _ (mem_image_of_mem _ hwI)
      refine (mem_between_iff hsimple hp).2 ⟨?_, ?_⟩
      · rw [← ex]
        exact (precedes_line a hpr hv1 hwI).2 hw.1.le
      · rw [← ey]
        exact (precedes_line a hpr hwI hv2).2 hw.2.le
    have hne1 : pt (phi a.pos w) ≠ l.entry := fun h => hw.1.ne' <| by
      rw [← ex] at h
      exact injOn_phi hpr hwI hv1 (OnePoint.coe_injective h)
    have hne2 : pt (phi a.pos w) ≠ l.exit := fun h => hw.2.ne <| by
      rw [← ey] at h
      exact injOn_phi hpr hwI hv2 (OnePoint.coe_injective h)
    have hopen : pt (phi a.pos w) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
      rcases between_split hp hmem with h | h | h
      · exact absurd h hne1
      · exact absurd h hne2
      · exact h
    rw [hbank] at hopen
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hopen
    refine ⟨u, hu, ?_⟩
    change unpack (l.chart (pt u)) = _
    rw [show l.chart (pt (u : ℂ)) = pt (phi a.pos w) from e]
    have hphi : pt (phi a.pos w) = packed (a.pos (Real.log (w / (1 - w)))) := by
      rw [phi_of_mem _ ⟨hw0, hw1⟩, packed_eq]
      rfl
    rw [hphi, unpack_packed]
  set w₁ := v1 + (v2 - v1) / 3 with hw₁
  set w₂ := v1 + 2 * (v2 - v1) / 3 with hw₂
  have m1 : w₁ ∈ Ioo v1 v2 := ⟨by rw [hw₁]; linarith, by rw [hw₁]; linarith⟩
  have m2 : w₂ ∈ Ioo v1 v2 := ⟨by rw [hw₂]; linarith, by rw [hw₂]; linarith⟩
  have h12' : w₁ < w₂ := by rw [hw₁, hw₂]; linarith
  have hb : ∀ w ∈ Ioo v1 v2, 0 < w ∧ 0 < 1 - w := fun w hw =>
    ⟨lt_of_le_of_lt hv1.1 hw.1, sub_pos.2 (lt_of_lt_of_le hw.2 hv2.2)⟩
  have hst : Real.log (w₁ / (1 - w₁)) < Real.log (w₂ / (1 - w₂)) := by
    refine Real.log_lt_log (div_pos (hb _ m1).1 (hb _ m1).2) ?_
    rw [div_lt_div_iff₀ (hb _ m1).2 (hb _ m2).2]
    nlinarith
  obtain ⟨u, hu, eu⟩ := key _ m1
  obtain ⟨v, hv, ev⟩ := key _ m2
  refine ⟨_, _, hst, u, hu, v, hv, ?_, eu, ev⟩
  rintro rfl
  exact hst.ne (ha.2.2.1 (eu.symm.trans ev))

/-! ### Uniqueness -/

/-- Two marked lenses of one point between good walls have the same chart code. -/
theorem markedUnique (k : ℝ) (hk : 0 < k) (hu : k < 4) (d : Walls) (e : Side) (v : ℂ) (hw : WallLines k d e)
    (hi : InjOn Complex.exp ((incidentPair k d e).1.gapRegion (incidentPair k d e).2))
    (l j : Lens) (hl : l.atWalls k d e) (hls : l.scaled) (hlv : v ∈ l.physical)
    (hj : j.atWalls k d e) (hjs : j.scaled) (hjv : v ∈ j.physical) :
    l.chartCode = j.chartCode := by
  unfold WallLines at hw
  unfold Lens.atWalls at hl hj
  dsimp only at hw hl hj
  generalize (incidentPair k d e).1 = a at hw hi hl hj
  generalize (incidentPair k d e).2 = c at hw hi hl hj
  obtain ⟨ha, hc, has, hcs, hord⟩ := hw
  obtain ⟨⟨hlv', hlc, hlw⟩, hlcal⟩ := hl
  obtain ⟨⟨hjv', hjc, hjw⟩, hjcal⟩ := hj
  have hsubG : ∀ m : Lens, IsComp (a.gapRegion c) (points m.dom) →
      points m.dom ⊆ a.gapRegion c := by
    rintro m ⟨w, -, e⟩
    rw [e]
    exact connectedComponentIn_subset _ _
  have hdom : points l.dom = points j.dom := by
    obtain ⟨u1, hu1, e1⟩ := hlv
    obtain ⟨u2, hu2, e2⟩ := hjv
    have hu : u1 = u2 := hi (hsubG l hlc hu1) (hsubG j hjc hu2) (e1.trans e2.symm)
    obtain ⟨w1, -, h1⟩ := hlc
    obtain ⟨w2, -, h2⟩ := hjc
    rw [h1] at hu1
    rw [h2] at hu2
    rw [h1, h2, connectedComponentIn_eq hu1, connectedComponentIn_eq hu2, hu]
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hFl := frontier_walls has hcs hord hlv' hlw
  have hFj := frontier_walls has hcs hord hjv' hjw
  rw [hroom] at hFl
  have hends := ends_unique has hlw.1 hjw.1 (hFl.1.symm.trans hFj.1)
  have hR : bank l.chart .right = bank j.chart .right := by
    rw [← hlw.2.2.1, ← hjw.2.2.1, hends.1, hends.2]
  have hL : bank l.chart .left = bank j.chart .left := by
    rw [← hlw.2.2.2, ← hjw.2.2.2, hends.1, hends.2]
  have hphys : l.physical = j.physical := by
    unfold Lens.physical
    rw [hdom]
  unfold Lens.scaled at hls hjs
  dsimp only at hls hjs
  rw [← hphys] at hjs
  obtain ⟨zl, hzl, nl, pl⟩ := hls
  obtain ⟨zj, hzj, nj, pj⟩ := hjs
  have hmark : l.liftMap zl = j.liftMap zj :=
    hi (hsubG l hlc ((liftMap_diff hlv').2.2.1 hzl))
      (hsubG j hjc ((liftMap_diff hjv').2.2.1 hzj)) (pl.trans pj.symm)
  have hch : EqOn l.chart j.chart (closure half) :=
    chart_eq hlv' hjv' hdom hends.1 hends.2 hR hL hzl hzj nl nj hmark
  have hlift : EqOn l.liftMap j.liftMap (closure H) := by
    intro z hz
    have h : pt z ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    change unpack (l.chart (pt z)) = unpack (j.chart (pt z))
    rw [hch h]
  have hM : PairLift (closure H \ {0}) l.liftMap j.turn := by
    refine ⟨hjv'.2.2.2.2.1, fun z hz w hw h => ?_⟩
    rw [hlift hz.1, hlift hw.1]
    exact hjv'.2.2.2.2.2 z hz w hw h
  obtain ⟨s, t, hst, u, hu, w, hw', huw, eu, ew⟩ := right_marks ha hlv' hlw.1 hlw.2.2.1 has
  have hreal : ∀ q ∈ Side.ray .right, ((q : ℝ) : ℂ) ∈ closure H \ {0} := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have h : 0 < 1 * q := hq
      simpa using h
    refine ⟨?_, ?_⟩
    · show (q : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · show (q : ℂ) ≠ 0
      exact_mod_cast hq0.ne'
  have huH := hreal u hu
  have hwH := hreal w hw'
  have hI : ∀ r, r ∈ a.I := fun r => by
    rw [ha.1]
    exact mem_univ _
  have h1 := hlcal.1 s (hI s) t (hI t) hst u hu w hw' eu ew
  have h2 := hjcal.1 s (hI s) t (hI t) hst u hu w hw' (by rw [← hlift huH.1]; exact eu)
    (by rw [← hlift hwH.1]; exact ew)
  have hturn := lifts_eq hlv'.2.2.2.2 hM huH hwH (by exact_mod_cast huw) (by linarith)
  have harg : l.argument Complex.I = j.argument Complex.I := by
    have hI' : Complex.I ∈ closure H \ {0} :=
      ⟨subset_closure (show 0 < Complex.I.im by simp), Complex.I_ne_zero⟩
    have hev : l.turn Complex.I =ᶠ[𝓝[≠] Complex.I] j.turn Complex.I := by
      have hH : H ∈ 𝓝 Complex.I := N1_1.isOpen_H.mem_nhds (show 0 < Complex.I.im by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hH, self_mem_nhdsWithin] with z hz hne
      have hz' : z ∈ closure H \ {0} := by
        refine ⟨subset_closure hz, fun h => ?_⟩
        have h0 : z = 0 := h
        have : (0 : ℝ) < z.im := hz
        rw [h0] at this
        simp at this
      exact hturn _ hI' _ hz' (Ne.symm hne)
    unfold Lens.argument limUnder
    rw [Filter.map_congr hev]
  have hd : l.dom = j.dom := SetLike.coe_injective hdom
  unfold Lens.chartCode
  rw [hd, harg]
  refine congrArg (fun f : SphereMap => (j.dom, f, j.argument Complex.I)) ?_
  funext x
  by_cases hx : x ∈ closure half
  · rw [if_pos hx, if_pos hx, hch hx]
  · rw [if_neg hx, if_neg hx]

end IGBlueprint.Lib.N34_4
