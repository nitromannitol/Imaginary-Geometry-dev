import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Lib.P4K4Fresh
import IGBlueprint.Lib.N27_3_SlitRead

/-! IG IV, P4, statement (2): the interaction rule in the half plane, for an interior ray against a boundary flow
line, and for two boundary flow lines (from any starts).  A consequence of the fresh form in `P4K4Fresh`.

The rule is stated at each contact of `H` which ends an excursion of the arriving line: its stretch just before the
contact misses the other line up to a time after the contact.  Every first contact is of this kind.

Not covered: the start of either line itself; contacts which are limits of earlier contacts of the arriving line
with the other one; points of the real line; and, in the printed form, a ray beyond its first hit of the real
line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K4

open IGBlueprint.Lib.N28_2Fin

/-- `b` arrives at `a` at the times `t` and `s`: the point is new for both (for `a` in its history up to `T > s`),
and some stretch of `b` just before `t` misses `a` up to `T`. -/
def excursionEnd (a b : Passage) (T s t : ℝ) :=
  T ∈ a.I ∧ s < T ∧ a.isolatedIn (a.I ∩ Iic T) s ∧ b.fresh t ∧ a.pos s = b.pos t ∧
    ∃ r ∈ b.I, r < t ∧ Disjoint (b.pos '' (b.I ∩ Ico r t)) (a.pos '' (a.I ∩ Iic T))

theorem excursionEnd_of_firstAt {a b : Passage} {T s t : ℝ} (h : a.firstAt b T s t) :
    excursionEnd a b T s t := by
  obtain ⟨hT, hsT, hs, ht, hpos, hdis⟩ := h
  obtain ⟨d, hd, hI, -⟩ := ht.1
  exact ⟨hT, hsT, hs, ht, hpos, t - d, hI ⟨le_rfl, by linarith⟩, by linarith,
    hdis.mono_left (image_mono (inter_subset_inter_right _ Ico_subset_Iio_self))⟩

/-- The rule at every end of an excursion in `H`, in both orders of arrival; and two lines which have arrived
together at a fresh common point of `H` leave it together.  Every clause is local at a point of `H`: nothing is said
about what happens at a common point on the real line. -/
def RuleInH (k : ℝ) (a b : Passage) : Prop :=
  (∀ T s t, excursionEnd a b T s t → a.pos s ∈ H → a.rule b k s t) ∧
  (∀ T s t, excursionEnd b a T s t → b.pos s ∈ H → b.rule a k s t) ∧
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → a.matchedIn b k s t → a.matchedOut b k s t

/-- In particular the rule holds at every first contact. -/
theorem RuleInH.of_firstAt {k : ℝ} {a b : Passage} (h : RuleInH k a b) :
    (∀ T s t, a.firstAt b T s t → a.pos s ∈ H → a.rule b k s t) ∧
      ∀ T s t, b.firstAt a T s t → b.pos s ∈ H → b.rule a k s t :=
  ⟨fun T s t h' => h.1 T s t (excursionEnd_of_firstAt h'),
    fun T s t h' => h.2.1 T s t (excursionEnd_of_firstAt h')⟩

theorem freshAt_of_excursionEnd {a b : Passage} {T s t : ℝ} (h : excursionEnd a b T s t) :
    a.freshAt b s t := by
  obtain ⟨-, hsT, hs, ht, hpos, -⟩ := h
  refine ⟨⟨hs.1, ⟨hs.2.1.1, self_mem_Iic⟩, fun N hN hc => hs.2.2 N hN
    (closure_mono (image_mono (sdiff_subset_sdiff_left
      (inter_subset_inter_right _ (Iic_subset_Iic.2 hsT.le)))) hc)⟩, ht, hpos⟩

/-- At the end of an excursion the two lines have not arrived together. -/
theorem not_sameIn_of_excursionEnd {a b : Passage} {T s t : ℝ} (pa : IsPath a) (pb : IsPath b)
    (h : excursionEnd a b T s t) : ¬ a.sameIn b s t := by
  obtain ⟨hT, hsT, hs, ht, -, r, hr, hrt, hdis⟩ := h
  rintro ⟨u, hu, v, hv, hus, hvt, hp⟩
  have hsI : s ∈ a.I := hs.2.1.1
  have htI : t ∈ b.I := ht.2.1.1
  have e := (IGBlueprint.Lib.N27_3.datum_data hus.le hvt.le (pa.contIcc hu hsI) (pb.contIcc hv htI) hp).2.2
  have hq : max r v < t := max_lt hrt hvt
  have h1 : b.pos (max r v) ∈ a.pos '' Icc u s := e ▸ mem_image_of_mem _ ⟨le_max_right _ _, hq.le⟩
  have h2 : max r v ∈ b.I := by
    rcases max_cases r v with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> assumption
  have h3 : b.pos (max r v) ∈ b.pos '' (b.I ∩ Ico r t) := mem_image_of_mem _ ⟨h2, le_max_left _ _, hq⟩
  have h4 : a.pos '' Icc u s ⊆ a.pos '' (a.I ∩ Iic T) :=
    image_mono fun w hw => ⟨pa.ord.out hu hsI hw, hw.2.trans hsT.le⟩
  exact disjoint_left.1 hdis h3 (h4 h1)

private theorem of_fresh {k : ℝ} {a b : Passage} (pa : IsPath a) (pb : IsPath b) (h1 : RuleFresh k a b)
    (h2 : RuleFresh k b a) (h3 : MatchedFresh k a b) : RuleInH k a b :=
  ⟨fun _ s t he hH => h1 s t (freshAt_of_excursionEnd he) hH (not_sameIn_of_excursionEnd pa pb he),
    fun _ s t he hH => h2 s t (freshAt_of_excursionEnd he) hH (not_sameIn_of_excursionEnd pb pa he),
    fun s t hf hH hin => (h3 s t hf hH (by
      obtain ⟨u, hu, v, hv, hus, hvt, hag⟩ := hin
      exact ⟨u, hu, v, hv, hus, hvt, hag.1⟩)).2⟩

/-- P4, statement (2), interior ray against boundary line: the ray from `z` at angle `θ` and the line from `x` at
angle `φ`, of one field. -/
theorem rule_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, RuleInH k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1
    (IGBlueprint.Lib.N28_4Fin.good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  filter_upwards [fresh_rule_ray_line P k x θ φ z hk b hb hr h hh hlaw γ hγ X hX,
    fresh_matched_ray_line P k x θ φ z hk b hb hr h hh hlaw γ hγ X hX,
    ae_cover P k x φ hk b hb hr h hh hlaw X hX d hd, hF] with ω h1 h2 cov fa
  exact of_fresh (show Fine (around hWin z) (γ ω) from fa).isPath cov.1 h1.1 h1.2 h2.1

/-- P4, statement (2), boundary line against boundary line: the lines of one field from `x` and `y`, which may be
equal, at any angles. -/
theorem rule_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, RuleInH k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) := by
  obtain ⟨d, hd, -⟩ := IGBlueprint.Lib.N43_2Fin.exists_list (G := H) Subset.rfl subset_closure
  filter_upwards [fresh_rule_line_line P k x y θ φ hk b hb hrx hry h hh hlaw X hX Y hY,
    fresh_matched_line_line P k x y θ φ hk b hb hrx hry h hh hlaw X hX Y hY,
    ae_cover P k x θ hk b hb hrx h hh hlaw X hX d hd,
    ae_cover P k y φ hk b hb hry h hh hlaw Y hY d hd] with ω h1 h2 covX covY
  exact of_fresh covX.1 covY.1 h1.1 h1.2 h2.1

end IGBlueprint.Lib.P4K4
