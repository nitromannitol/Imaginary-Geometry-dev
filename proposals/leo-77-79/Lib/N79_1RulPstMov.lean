import IGBlueprint.Lib.N79_1RulPstMovMea
import IGBlueprint.Lib.N79_1RulPstPts
import IGBlueprint.Lib.N79_1RulRsdKno
import IGBlueprint.Lib.N79_1CloEdg
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N79_1PosOpnPts

/-!
# `MoverStep`

The clause `follows` speaks of countably many functions of the field, the local rays and the edge lines with rational data. They are measurable.
So the pairs of a field and a line of this field up to the level `n` are a Borel set, up to a null set of fields. For almost every field there
is exactly one such line, hence it is a measurable function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Mov

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll N79_1RulPst AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeField_meas meas_map)
open IGBlueprint.Lib.N79_1Graphs (GeomF Geom geomF_iff measurableSet_geomF)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable LQGMetric.standardBorelSpace_distOn
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {s : Bool}

/-! ### The rays -/

/-- Rational data of a local ray: the centre, the point, the three radii. -/
abbrev RD : Type := (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ × ℚ

/-- The rational point. -/
def rp (x : ℚ × ℚ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- The conditions on the data. -/
def Rok (I : AnnularCut) (d : RD) : Prop :=
  let c := rp d.1; let z := rp d.2.1; let δ := d.2.2.1; let η := d.2.2.2.1; let ε := d.2.2.2.2
  δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧ z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip

/-- The ray with these data. -/
def ray (p : PairParameters) (I : AnnularCut) (s : Bool) (d : RD) (h : Fld I.window) : Curve :=
  I.localRay p s (win (Metric.ball (rp d.1) d.2.2.1)) (win (Metric.ball (rp d.1) d.2.2.2.1)) (win (Metric.ball (rp d.1) d.2.2.2.2)) (rp d.2.1) h

theorem ray_aem (hp : p.good) (hI : I.marked) {d : RD} (hd : Rok I d) : AEMeasurable (ray p I s d) (I.gaussian p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  rw [N79_1.points_disc] at h4
  refine Rsd.aem_ray hI hp.1 s h4 (Rat.cast_lt.2 h1) (Rat.cast_lt.2 h2) h3 fun z hz => ?_
  have h6 : pt z ∈ I.strip := h5 ⟨z, by rwa [N79_1.points_disc], rfl⟩
  obtain ⟨w, hw, e⟩ := h6
  rw [← OnePoint.coe_injective e]; exact hw

/-! ### The edge lines -/

/-- The conditions on the data of an edge line. -/
def Eok (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε : ℚ) (y : ℝ) : Prop :=
  0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧ ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

/-- Rational data of an edge line: the centre, the radius, and the height. No height means the height of the start. -/
abbrev ED : Type := ℚ × ℚ × Option ℚ

/-- The height. -/
def hgt (I : AnnularCut) (s : Bool) : Option ℚ → ℝ
  | none => if s then I.force else I.driver
  | some x => x

theorem edge_aem (hp : p.good) (hI : I.marked) {c ε : ℚ} {y : ℝ} (hd : Eok p I s c ε y) :
    AEMeasurable (I.edgeLine p s c ε y) (I.gaussian p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have h1' : (0 : ℝ) < ε := Rat.cast_pos.2 h1
  refine ⟨_, (meas_map N79_1Edge.continuous_rot).comp
    ((N79_1Clo.lineIn_spec hp h3 h4).1.comp (edgeField_meas (p := p) (c := (c : ℝ)) hI h1' h2)), ?_⟩
  filter_upwards [N79_1Clo.edge_transfer (c := (c : ℝ)) (P := fun g => N79_1Clo.InHalf c ε y (N79_1Clo.lineIn p I s c ε y g)) hI h1' h2
    (N79_1Clo.ae_lineIn hp h3 h4)] with h hh
  exact N79_1Clo.edgeLine_rot hh

/-! ### The clause with rational times -/

/-- The clause `follows` with rational times, for the families `R` of rays and `Q` of edge lines. -/
def Fol (p : PairParameters) (I : AnnularCut) (s : Bool) (R : RD → Fld I.window → Curve) (Q : ED → Fld I.window → Curve) (x : Fld I.window × Curve) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) 1, x.2.run t ∈ I.strip → ∃ j : RD × ℚ × ℚ,
      x ∈ {x | Rok I j.1 ∧ 0 < j.2.1 ∧ j.2.2 < 1 ∧ (x.2.part j.2.1 j.2.2).subarc (R j.1 x.1)} ∧ t ∈ Ioo (j.2.1 : ℝ) j.2.2) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, x.2.run t ∈ I.base → ∃ j : (ℚ × ℚ × ℚ) × ℚ × ℚ,
      x ∈ {x | Eok p I s j.1.1 j.1.2.1 j.1.2.2 ∧ 0 < j.2.1 ∧ j.2.2 < 1 ∧
        (x.2.part j.2.1 j.2.2).subarc (Q (j.1.1, j.1.2.1, some j.1.2.2) x.1)} ∧ t ∈ Ioo (j.2.1 : ℝ) j.2.2) ∧
  x ∈ ⋃ j : ℚ × ℚ × ℚ, {x : Fld I.window × Curve | Eok p I s j.1 j.2.1 (hgt I s none) ∧ 0 < j.2.2 ∧ j.2.2 < 1 ∧
    (x.2.part 0 j.2.2).subarc (Q (j.1, j.2.1, none) x.1)}

theorem fol_iff {R : RD → Fld I.window → Curve} {Q : ED → Fld I.window → Curve} {h : Fld I.window} (hR : ∀ d, Rok I d → ray p I s d h = R d h)
    (hQ : ∀ d : ED, Eok p I s d.1 d.2.1 (hgt I s d.2.2) → I.edgeLine p s d.1 d.2.1 (hgt I s d.2.2) h = Q d h) {A : Curve}
    (hA : A.start = I.start s) : I.follows p h s A ↔ Fol p I s R Q (h, A) := by
  have cr : ∀ {a b t : ℝ}, a < t → t < b → ∃ a' b' : ℚ, a < a' ∧ (a' : ℝ) < t ∧ t < b' ∧ (b' : ℝ) < b := fun h1 h2 => by
    obtain ⟨a', h3, h4⟩ := exists_rat_btwn h1
    obtain ⟨b', h5, h6⟩ := exists_rat_btwn h2
    exact ⟨a', b', h3, h4, h5, h6⟩
  have h0 : A.run 0 ∈ I.base := by
    rw [show A.run 0 = I.start s from hA]
    exact ⟨_, by simp, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht hr => ?_, fun t ht hr => ?_, ?_⟩
    · obtain ⟨c, z, δ, η, ε, a, b, ⟨x, y, rfl⟩, ⟨x', y', rfl⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1 t ht hr
      obtain ⟨a', b', b1, b2, b3, b4⟩ := cr a7 a8
      have hok : Rok I ((x, y), (x', y'), δ, η, ε) := ⟨a1, a2, a3, a4, a5⟩
      refine ⟨(((x, y), (x', y'), δ, η, ε), a', b'), ⟨hok, Rat.cast_pos.1 (a6.trans b1), by exact_mod_cast b4.trans a9, ?_⟩, b2, b3⟩
      rw [← hR _ hok]
      exact N63_1Fin.subarc_trans (N79_1Pos.part_subarc A b1.le (b2.trans b3).le b4.le (a7.trans a8)) a10
    · obtain ⟨c, ε, y, a, b, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2 t ⟨ht.1.le, ht.2⟩ hr
      rcases a4 with ⟨rfl, -⟩ | ⟨a4, a9, x, rfl⟩
      · exact absurd ht.1 (lt_irrefl _)
      obtain ⟨a', b', b1, b2, b3, b4⟩ := cr a9 a6
      refine ⟨((c, ε, x), a', b'), ⟨⟨a1, a2, a3, a5⟩, Rat.cast_pos.1 (a4.trans b1), by exact_mod_cast b4.trans a7, ?_⟩, b2, b3⟩
      rw [← hQ (c, ε, some x) ⟨a1, a2, a3, a5⟩]
      exact N63_1Fin.subarc_trans (N79_1Pos.part_subarc A b1.le (b2.trans b3).le b4.le (a9.trans a6)) a8
    · obtain ⟨c, ε, y, a, b, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2 0 ⟨le_rfl, zero_lt_one⟩ h0
      rcases a4 with ⟨-, rfl, rfl⟩ | ⟨a4, a9, -⟩
      · obtain ⟨b', b3, b4⟩ := exists_rat_btwn a6
        refine mem_iUnion.2 ⟨(c, ε, b'), ⟨a1, a2, a3, a5⟩, Rat.cast_pos.1 b3, by exact_mod_cast b4.trans a7, ?_⟩
        rw [← hQ (c, ε, none) ⟨a1, a2, a3, a5⟩]
        exact N63_1Fin.subarc_trans (N79_1Pos.part_subarc A le_rfl b3.le b4.le a6) a8
      · exact absurd (a4.trans a9) (lt_irrefl _)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨⟨c, ε, b⟩, ⟨e1, e2, e3, e4⟩, e5, e6, e7⟩ := mem_iUnion.1 h3
    rw [← hQ (c, ε, none) ⟨e1, e2, e3, e4⟩] at e7
    refine ⟨fun t ht hr => ?_, fun t ht hr => ?_⟩
    · obtain ⟨⟨⟨⟨x, y⟩, ⟨x', y'⟩, δ, η, ε⟩, a, b⟩, ⟨hok, a6, a9, a10⟩, a7, a8⟩ := h1 t ht hr
      rw [← hR _ hok] at a10
      obtain ⟨a1, a2, a3, a4, a5⟩ := hok
      exact ⟨rp (x, y), rp (x', y'), δ, η, ε, a, b, ⟨x, y, rfl⟩, ⟨x', y', rfl⟩, a1, a2, a3, a4, a5, Rat.cast_pos.2 a6, a7, a8,
        by exact_mod_cast a9, a10⟩
    · rcases ht.1.eq_or_lt with rfl | ht0
      · exact ⟨c, ε, _, 0, b, e1, e2, e3, Or.inl ⟨rfl, rfl, rfl⟩, e4, Rat.cast_pos.2 e5, by exact_mod_cast e6, e7⟩
      · obtain ⟨⟨⟨c, ε, x⟩, a, b⟩, ⟨⟨a1, a2, a3, a4⟩, a6, a9, a10⟩, a7, a8⟩ := h2 t ⟨ht0, ht.2⟩ hr
        rw [← hQ (c, ε, some x) ⟨a1, a2, a3, a4⟩] at a10
        exact ⟨c, ε, x, a, b, a1, a2, a3, Or.inr ⟨Rat.cast_pos.2 a6, a7, x, rfl⟩, a4, a8, by exact_mod_cast a9, a10⟩

theorem strip_open (I : AnnularCut) : IsOpen I.strip :=
  OnePoint.isOpenMap_coe _ (isOpen_Ioo.preimage Complex.continuous_re)

theorem base_cover (I : AnnularCut) : ∃ K : ℕ → Set Sph, (∀ n, IsClosed (K n)) ∧ ⋃ n, K n = I.base := by
  refine ⟨fun n => pt '' ({z : ℂ | z.re = 0} ∩ Metric.closedBall 0 n), fun n => ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).inter_left (isClosed_eq Complex.continuous_re continuous_const)).image OnePoint.continuous_coe).isClosed
  · rw [← image_iUnion, ← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]; rfl

theorem meas_fol {R : RD → Fld I.window → Curve} (hR : ∀ d, Measurable (R d)) {Q : ED → Fld I.window → Curve} (hQ : ∀ d, Measurable (Q d)) :
    MeasurableSet {x | Fol p I s R Q x} := by
  have sub : ∀ {Q : Fld I.window → Curve} (a b : ℝ), Measurable Q →
      MeasurableSet {x : Fld I.window × Curve | (x.2.part a b).subarc (Q x.1)} := fun {Q} a b hQ =>
    (((CurveMeas.measurable_part.comp (f := fun x : Fld I.window × Curve => (x.2, a, b)) (measurable_snd.prodMk measurable_const))).prodMk
      (hQ.comp measurable_fst)) meas_subarc
  have andc : ∀ {P : Prop} {S : Set (Fld I.window × Curve)}, (P → MeasurableSet S) → MeasurableSet {x | P ∧ x ∈ S} := fun {P S} h => by
    by_cases hP : P
    · simpa [hP] using h hP
    · simp [hP]
  obtain ⟨K, hK, -, hKU, -⟩ := (strip_open I).exists_iUnion_isClosed
  obtain ⟨K', hK', hKB⟩ := base_cover I
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine meas_cover (Y := Fld I.window × Curve) (J := RD × ℚ × ℚ) measurable_snd (O := fun j => Ioo (j.2.1 : ℝ) j.2.2) (fun j => isOpen_Ioo)
      (S := fun j => {x | Rok I j.1 ∧ 0 < j.2.1 ∧ j.2.2 < 1 ∧ (x.2.part j.2.1 j.2.2).subarc (R j.1 x.1)}) (fun j => ?_) hK hKU
      (fun m => isCompact_Icc) unit_cover
    exact andc fun _ => andc fun _ => andc fun _ => sub _ _ (hR _)
  · refine meas_cover (Y := Fld I.window × Curve) (J := (ℚ × ℚ × ℚ) × ℚ × ℚ) measurable_snd (O := fun j => Ioo (j.2.1 : ℝ) j.2.2)
      (fun j => isOpen_Ioo) (S := fun j => {x | Eok p I s j.1.1 j.1.2.1 j.1.2.2 ∧ 0 < j.2.1 ∧ j.2.2 < 1 ∧
        (x.2.part j.2.1 j.2.2).subarc (Q (j.1.1, j.1.2.1, some j.1.2.2) x.1)}) (fun j => ?_) hK' hKB (fun m => isCompact_Icc) unit_cover
    exact andc fun _ => andc fun _ => andc fun _ => sub _ _ (hQ _)
  · exact MeasurableSet.iUnion fun j => andc fun _ => andc fun _ => andc fun _ => sub _ _ (hQ _)

/-! ### The line up to a level -/

/-- The foot of the start. -/
def foot (I : AnnularCut) (s : Bool) : ℂ := ((if s then I.force else I.driver) : ℝ) * Complex.I

theorem ft_one {A : Curve} {U : Set Sph} : A.firstTime U = 1 ↔ ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∉ U := by
  have hb : BddBelow (insert 1 {t ∈ unitInterval | A.run t ∈ U}) := ⟨0, by rintro _ (rfl | ⟨h, -⟩); exacts [zero_le_one, h.1]⟩
  constructor
  · intro h t ht hr
    have h1 : A.firstTime U ≤ t := csInf_le hb (Or.inr ⟨⟨ht.1, ht.2.le⟩, hr⟩)
    rw [h] at h1; exact absurd ht.2 (not_lt.2 h1)
  · intro h
    refine le_antisymm (csInf_le hb (Or.inl rfl)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro t (rfl | ⟨h1, h2⟩)
    · exact le_rfl
    · by_contra hn
      exact h t ⟨h1.1, not_le.1 hn⟩ h2

theorem reach_iff {n : ℕ} (hn : 1 / ((n : ℝ) + 1) < I.modulus) {h : Fld I.window} {A : Curve} :
    Reach p I s n h A ↔ A ∈ GeomF (I.modulus - 1 / ((n : ℝ) + 1)) (foot I s) ∧ I.follows p h s A := by
  set x := I.modulus - 1 / ((n : ℝ) + 1) with hx
  have hx0 : 0 < x := sub_pos.2 hn
  have hxM : x < I.modulus := by rw [hx]; linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
  rw [geomF_iff hx0]
  have hst : pt (foot I s) = I.start s := by unfold foot AnnularCut.start; split_ifs <;> rfl
  constructor
  · rintro ⟨⟨a1, a2, a3, a4, a5⟩, ⟨w, a6, a7⟩, a8⟩
    refine ⟨⟨a1, a2.trans hst.symm, ⟨w, a7, a6.symm⟩, ft_one.2 ?_, ?_⟩, a5⟩
    · rintro t ht ⟨z, hz, e⟩
      have h1 := a8 t ht
      rw [← e] at h1
      exact absurd (show z.re = x from hz) h1.ne
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact Or.inr ⟨w, a7, a6.symm⟩
      · have h2 := a8 t ⟨ht.1, h1⟩
        rcases a4 ⟨t, ht, rfl⟩ with ⟨z, hz, e⟩ | hb
        · rw [← e] at h2 ⊢
          exact Or.inl (Or.inl ⟨z, ⟨hz.1, h2⟩, rfl⟩)
        · exact Or.inl (Or.inr hb)
  · rintro ⟨⟨a1, a2, ⟨w, a3, a3'⟩, a4, a5⟩, a6⟩
    have hw : w.re = x := a3
    refine ⟨⟨a1, a2.trans hst, ⟨w, ⟨by rw [hw]; exact hx0, by rw [hw]; exact hxM⟩, a3'⟩, ?_, a6⟩, ⟨w, a3'.symm, hw⟩, fun t ht => ?_⟩
    · intro q hq
      rcases a5 hq with (⟨z, hz, rfl⟩ | hb) | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨z, ⟨hz.1, hz.2.trans hxM⟩, rfl⟩
      · exact Or.inr hb
      · exact Or.inl ⟨z, ⟨by rw [show z.re = x from hz]; exact hx0, by rw [show z.re = x from hz]; exact hxM⟩, rfl⟩
    · have h1 := ft_one.1 a4 t ht
      rcases a5 ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩ with (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | h2
      · rw [← e]; exact hz.2
      · rw [← e, show value (pt z) = z from rfl, show z.re = 0 from hz]; exact hx0
      · exact absurd h2 h1

/-- Two lines up to the same level, one of which is an initial piece of the other, are equal. -/
theorem reach_eq {n : ℕ} {h : Fld I.window} {A B : Curve} (hA : Reach p I s n h A) (hB : Reach p I s n h B) (hAB : A.Prefix B) : A = B := by
  obtain ⟨t, ht, rfl⟩ := hAB
  obtain ⟨w, e, hw⟩ := hA.2.1
  rcases ht.2.eq_or_lt with rfl | h1
  · exact N1_1.part_zero_one B
  · have h2 := hB.2.2 t ⟨ht.1, h1⟩
    rw [show B.run t = pt w from (N60_4Fin.part_finish B 0 t).symm.trans e] at h2
    exact absurd hw h2.ne

theorem mover_ae (hL : I.linesGiven p) {n : ℕ} (hn : 1 / ((n : ℝ) + 1) < I.modulus) :
    ∀ᵐ h ∂I.gaussian p, ∀ A, Reach p I s n h A ↔ A = mover p I s n h := by
  obtain ⟨-, l2, -, l4, -, -⟩ := hL
  filter_upwards [l2 s n hn, l4] with h ⟨L, h1, ⟨w, h2, h3⟩, h4⟩ h5
  have hst : pt (foot I s) = I.start s := by unfold foot AnnularCut.start; split_ifs <;> rfl
  have hM : 0 < I.modulus := lt_trans (by positivity) hn
  have hex : ∃ L, Reach p I s n h L := by
    refine ⟨L, h1, ⟨w, h2, h3⟩, fun t ht => ?_⟩
    have hcu : ContinuousOn (fun u => (value (L.run u)).re) (Icc 0 t) := by
      intro u hu
      have hp0 : L.run u ≠ pole := by
        have h6 := h1.2.2.2.1 ⟨u, ⟨hu.1, hu.2.trans ht.2.le⟩, rfl⟩
        rcases h6 with ⟨z, -, e⟩ | ⟨z, -, e⟩ <;> rw [← e] <;> exact OnePoint.coe_ne_infty z
      exact (Complex.continuous_re.continuousAt.comp ((N59_2Fin.continuousAt_value' hp0).comp
        (N17_2Window.continuous_run L).continuousAt)).continuousWithinAt
    by_contra hge
    have h7 : (value (L.run 0)).re = 0 := by
      rw [show L.run 0 = I.start s from h1.2.1, ← hst]; simp [foot, value]
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc ht.1 hcu (show I.modulus - 1 / ((n : ℝ) + 1) ∈ _ from
      ⟨by rw [h7]; exact (sub_pos.2 hn).le, not_lt.1 hge⟩)
    refine ft_one.1 h4 u ⟨hu.1, hu.2.trans_lt ht.2⟩ ⟨value (L.run u), e, ?_⟩
    have h6 := h1.2.2.2.1 ⟨u, ⟨hu.1, hu.2.trans ht.2.le⟩, rfl⟩
    rcases h6 with ⟨z, -, e⟩ | ⟨z, -, e⟩ <;> rw [← e] <;> rfl
  have hm : Reach p I s n h (mover p I s n h) := by
    unfold mover; rw [dite_eq_left hex]; exact hex.choose_spec
  refine fun A => ⟨fun hA => ?_, fun e => e ▸ hm⟩
  rcases h5 s A _ hA.1 hm.1 with h6 | h6
  · exact reach_eq hA hm h6
  · exact (reach_eq hm hA h6).symm

end IGBlueprint.Lib.N79_1RulPst.Mov

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul Mov

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **Part 1: the line up to a level is a measurable function of the field.** -/
theorem moverStep : MoverStep := by
  intro p hp hL I hI hs _ second n hn
  have hR : ∀ d : RD, ∃ R : Fld I.window → Curve, Measurable R ∧ ∀ᵐ h ∂I.gaussian p, Rok I d → ray p I second d h = R h := fun d => by
    by_cases hd : Rok I d
    · exact ⟨_, (ray_aem hp hI hd).measurable_mk, (ray_aem hp hI hd).ae_eq_mk.mono fun h e _ => e⟩
    · exact ⟨fun _ => Curve.const (pt 0), measurable_const, .of_forall fun h h1 => absurd h1 hd⟩
  have hQ : ∀ d : ED, ∃ Q : Fld I.window → Curve, Measurable Q ∧ ∀ᵐ h ∂I.gaussian p,
      Eok p I second d.1 d.2.1 (hgt I second d.2.2) → I.edgeLine p second d.1 d.2.1 (hgt I second d.2.2) h = Q h := fun d => by
    by_cases hd : Eok p I second d.1 d.2.1 (hgt I second d.2.2)
    · exact ⟨_, (edge_aem hp hI hd).measurable_mk, (edge_aem hp hI hd).ae_eq_mk.mono fun h e _ => e⟩
    · exact ⟨fun _ => Curve.const (pt 0), measurable_const, .of_forall fun h h1 => absurd h1 hd⟩
  choose R hRm hRe using hR
  choose Q hQm hQe using hQ
  have hG : MeasurableSet {x : Fld I.window × Curve | x.2 ∈ N79_1Graphs.GeomF (I.modulus - 1 / ((n : ℝ) + 1)) (foot I second) ∧ Fol p I second R Q x} :=
    (measurable_snd (N79_1Graphs.measurableSet_geomF _ _)).inter (meas_fol hRm hQm)
  refine aem_of_graph hG ?_
  filter_upwards [ae_all_iff.2 hRe, ae_all_iff.2 hQe, mover_ae (s := second) (hL I hI hs) hn] with h h1 h1' h2 A
  rw [← h2 A, reach_iff hn]
  refine and_congr_right fun h3 => ?_
  have hst : pt (foot I second) = I.start second := by unfold foot AnnularCut.start; split_ifs <;> rfl
  exact (fol_iff h1 h1' (h3.2.1.trans hst)).symm

end IGBlueprint.Lib.N79_1RulPst
