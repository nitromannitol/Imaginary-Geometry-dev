import IGBlueprint.Lib.N1_1Stop

/-!
# Node 1.1: the path ends on first reaching the target

IG.tex 157-160: "the path ends on first reaching the target: a nonterminal visit would make the
restarted seed and target equal", with the prime-end count of IG.tex 182-186.

* `firstStop`: cut at the first visit to `pole`. It is a valid prefix stop (`firstStop_valid`). The
  representative of the cut is `u ↦ c.rep (τ u)` (`rep_part`), so every extension of the cut first
  visits `pole` where the cut ends.
* `firstAtEnd_of`: from the restart statement at `firstStop` and the chord property, `c.times pole =
  {1}` almost surely, given the geometric input `NoDoubleAccess`: no chord chart onto a component of
  the complement of a first-visit prefix sends both `0` and `∞` to `pole`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The stop at the first visit to `pole`. -/
def firstStop : PrefixStop where
  hits := {c | ∃ t : I, c.rep t = pole}
  cut c := c.through {pole}

theorem run_zero (c : Curve) : c.run 0 = c.rep 0 := by
  have := N1_2.run_eq_rep c 0
  rwa [Set.Icc.coe_zero] at this

theorem run_one (c : Curve) : c.run 1 = c.rep 1 := by
  have := N1_2.run_eq_rep c 1
  rwa [Set.Icc.coe_one] at this

theorem ft_bdd (c : Curve) :
    BddBelow (insert (1 : ℝ) {t ∈ I | c.run t ∈ ({pole} : Set Sph)}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem ft_mem (c : Curve) : c.firstTime {pole} ∈ I := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (ft_bdd c) (mem_insert _ _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem ft_le {c : Curve} {w : I} (h : c.rep w = pole) : c.firstTime {pole} ≤ w := by
  refine csInf_le (ft_bdd c) (mem_insert_of_mem _ ⟨w.2, ?_⟩)
  show c.run w = pole
  rw [N1_2.run_eq_rep]
  exact h

theorem ft_ge {c : Curve} {a : ℝ} (ha : a ≤ 1) (h : ∀ w : I, c.rep w = pole → a ≤ w) :
    a ≤ c.firstTime {pole} := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, hxA⟩)
  · exact ha
  · refine h ⟨x, hx⟩ ?_
    rw [← N1_2.run_eq_rep]
    exact hxA

theorem rep_ft {c : Curve} (h : ∃ t : I, c.rep t = pole) :
    c.rep ⟨c.firstTime {pole}, ft_mem c⟩ = pole := by
  obtain ⟨t0, ht0⟩ := h
  rcases (N37_3.firstTime_le_iff isClosed_singleton c (c.firstTime {pole})).1 le_rfl with
    h1 | ⟨t, htτ, htA⟩
  · have hτ1 : c.firstTime {pole} = 1 := le_antisymm (ft_mem c).2 h1
    have ht01 : (t0 : ℝ) = 1 := le_antisymm t0.2.2 (hτ1 ▸ ft_le ht0)
    have e : (⟨c.firstTime {pole}, ft_mem c⟩ : I) = t0 := Subtype.ext (by
      show c.firstTime {pole} = (t0 : ℝ)
      rw [hτ1, ht01])
    rw [e]
    exact ht0
  · have e : (⟨c.firstTime {pole}, ft_mem c⟩ : I) = t :=
      Subtype.ext (le_antisymm (ft_le htA) htτ)
    rw [e]
    exact htA

theorem rep_ne_before {c : Curve} {w : I} (hw : (w : ℝ) < c.firstTime {pole}) :
    c.rep w ≠ pole := fun h => not_le.2 hw (ft_le h)

theorem scaleI_one (s : I) : scaleI s 1 = s := Subtype.ext (mul_one _)

theorem scaleI_zero (s : I) : scaleI s 0 = 0 := Subtype.ext (mul_zero _)

/-- **The first-visit stop is valid.** -/
theorem firstStop_valid : firstStop.Valid := by
  have hmeas : MeasurableSet {c : Curve | ∃ t : I, c.rep t = pole} := by
    have e : {c : Curve | ∃ t : I, c.rep t = pole} =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : I, (t : ℝ) ≤ 1 ∧ p t ∈ ({pole} : Set Sph)} := by
      ext c
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2.2, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
    rw [e]
    exact measurable_rep (N37_3.isClosed_meets isClosed_singleton 1).measurableSet
  refine ⟨hmeas, N37_3.measurable_through isClosed_singleton, fun c hc => ?_⟩
  have hτI : c.firstTime {pole} ∈ I := ft_mem c
  set τ := c.firstTime {pole} with hτ
  show (c.part 0 τ).Prefix c ∧ ∀ d, (c.part 0 τ).Prefix d →
    (∃ t : I, d.rep t = pole) ∧ d.part 0 (d.firstTime {pole}) = c.part 0 τ
  refine ⟨⟨τ, hτI, rfl⟩, fun d ⟨t, ht, hdt⟩ => ?_⟩
  have hrep : scaleRaw d.rep ⟨t, ht⟩ = scaleRaw c.rep ⟨τ, hτI⟩ := by
    rw [← rep_part d ht, ← rep_part c hτI, hdt]
  have hpt : ∀ u : I, d.rep (scaleI ⟨t, ht⟩ u) = c.rep (scaleI ⟨τ, hτI⟩ u) := fun u =>
    congrArg (fun p : RawCurve => p u) hrep
  have hcτ : c.rep ⟨τ, hτI⟩ = pole := rep_ft hc
  have hdt1 : d.rep ⟨t, ht⟩ = pole := by
    have := hpt 1
    rw [scaleI_one, scaleI_one] at this
    rw [this]
    exact hcτ
  refine ⟨⟨_, hdt1⟩, ?_⟩
  rw [← hdt]
  rcases eq_or_lt_of_le hτI.1 with hτ0 | hτ0
  · have hc0 : c.rep 0 = pole := by
      rw [show (0 : I) = ⟨τ, hτI⟩ from Subtype.ext hτ0]
      exact hcτ
    have hzτ : ∀ u : I, scaleI ⟨τ, hτI⟩ u = 0 := fun u => Subtype.ext (by
      show τ * u = 0
      rw [← hτ0, zero_mul])
    have hd0 : d.rep 0 = pole := by
      have := hpt 0
      rw [scaleI_zero, scaleI_zero] at this
      rw [this, hc0]
    have hft : d.firstTime {pole} = 0 := le_antisymm
      (by have := ft_le hd0; rwa [Set.Icc.coe_zero] at this) (ft_mem d).1
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [hft, part_eq_scale d h0I, part_eq_scale d ht]
    congr 1
    ext u
    show d.rep (scaleI ⟨0, h0I⟩ u) = d.rep (scaleI ⟨t, ht⟩ u)
    rw [hpt u, hzτ u, show scaleI ⟨0, h0I⟩ u = 0 from Subtype.ext (zero_mul _), hd0, hc0]
  · have hft : d.firstTime {pole} = t := by
      refine le_antisymm (ft_le hdt1) (ft_ge ht.2 fun w hw => ?_)
      by_contra hlt
      push_neg at hlt
      have ht0 : 0 < t := lt_of_le_of_lt w.2.1 hlt
      let v : I := ⟨w / t, div_nonneg w.2.1 ht0.le, (div_le_one ht0).2 hlt.le⟩
      have hw' : scaleI ⟨t, ht⟩ v = w := Subtype.ext (by
        show t * (w / t) = w
        field_simp)
      have h2 := hpt v
      rw [hw', hw] at h2
      refine rep_ne_before (c := c) (w := scaleI ⟨τ, hτI⟩ v) ?_ h2.symm
      show τ * (w / t) < τ
      exact mul_lt_of_lt_one_right hτ0 ((div_lt_one ht0).2 hlt)
    rw [hft]

/-- The geometric input of IG.tex 182-186: no chord chart onto a component of the complement of
a first-visit prefix sends both `0` and `∞` to `pole`. -/
def NoDoubleAccess : Prop :=
  ∀ a : Curve, a.start = pt 0 → a.finish = pole → a.trace ⊆ closure half →
    (∀ u : I, (u : ℝ) < 1 → a.rep u ≠ pole) →
    ∀ (U : Region) (f : SphereMap), IsComp (half \ a.trace) U → ¬ ChordChart f U a.finish pole

/-- **The path ends on first reaching the target.** -/
theorem firstAtEnd_of {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hC : Conditional (μ.restrict firstStop.live) firstStop.cut firstStop.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        Q c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν))
    (hchord : ∀ᵐ c ∂μ, IsChord half (pt 0) pole c) (hgeo : NoDoubleAccess) :
    ∀ᵐ c ∂μ, c.times pole = {1} := by
  obtain ⟨K, hG, hK⟩ := hC
  have hcutm : Measurable firstStop.cut := firstStop_valid.2.1
  have hlivem : MeasurableSet firstStop.live :=
    firstStop_valid.1.inter (measurableSet_eq_fun hcutm measurable_id).compl
  have h1 := ae_of_ae_map hG.1 hK
  have h2 : ∀ᵐ c ∂μ.restrict firstStop.live, c ∈ (∅ : Set Curve) := by
    filter_upwards [h1, ae_restrict_mem hlivem, ae_restrict_of_ae hchord] with c hc hlive hch
    obtain ⟨U, f, ν', hU, hf, -⟩ := hc
    have hhit : ∃ t : I, c.rep t = pole := hlive.1
    have hτI := ft_mem c
    set τ := c.firstTime {pole} with hτ
    have hcτ : c.rep ⟨τ, hτI⟩ = pole := rep_ft hhit
    have hc0 : c.rep 0 = pt 0 := by rw [← run_zero]; exact hch.1
    have hτ0 : 0 < τ := by
      rcases eq_or_lt_of_le hτI.1 with h | h
      · exfalso
        have : c.rep 0 = pole := by
          rw [show (0 : I) = ⟨τ, hτI⟩ from Subtype.ext h]
          exact hcτ
        rw [hc0] at this
        exact OnePoint.coe_ne_infty _ this
      · exact h
    have hcut : firstStop.cut c = c.part 0 τ := rfl
    have hrep : (firstStop.cut c).rep = scaleRaw c.rep ⟨τ, hτI⟩ := by
      rw [hcut]
      exact rep_part c hτI
    have hval : ∀ u : I, (firstStop.cut c).rep u = c.rep (scaleI ⟨τ, hτI⟩ u) := fun u => by
      rw [hrep]
      rfl
    refine hgeo (firstStop.cut c) ?_ ?_ ?_ ?_ U f hU hf
    · rw [Curve.start, run_zero, hval, scaleI_zero]
      exact hc0
    · rw [Curve.finish, run_one, hval, scaleI_one]
      exact hcτ
    · rintro _ ⟨u, hu, rfl⟩
      refine hch.2.2 ⟨τ * u, (scaleI ⟨τ, hτI⟩ ⟨u, hu⟩).2, ?_⟩
      show c.run (scaleI ⟨τ, hτI⟩ ⟨u, hu⟩ : ℝ) = (firstStop.cut c).run u
      rw [N1_2.run_eq_rep, ← hval ⟨u, hu⟩, ← N1_2.run_eq_rep]
    · intro u hu
      rw [hval]
      refine rep_ne_before ?_
      show τ * u < τ
      exact mul_lt_of_lt_one_right hτ0 hu
  have hzero : μ firstStop.live = 0 := by
    have := ae_iff.1 h2
    have e : {a : Curve | ¬ a ∈ (∅ : Set Curve)} = univ :=
      Set.eq_univ_of_forall fun c => Set.notMem_empty c
    rwa [e, Measure.restrict_apply_univ] at this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero, hchord] with c hlive hch
  have hc1 : c.rep 1 = pole := by rw [← run_one]; exact hch.2.1
  have hc0 : c.rep 0 = pt 0 := by rw [← run_zero]; exact hch.1
  have hhit : ∃ t : I, c.rep t = pole := ⟨1, hc1⟩
  have hτI := ft_mem c
  have hcut : c.part 0 (c.firstTime {pole}) = c := by
    by_contra hne
    exact hlive ⟨hhit, hne⟩
  have hL : Lc c = c.firstTime {pole} * Lc c := by
    have := Lc_part c hτI
    rwa [hcut] at this
  have hτ1 : c.firstTime {pole} = 1 := by
    by_contra hne
    have hL0 : Lc c = 0 := by
      have : (1 - c.firstTime {pole}) * Lc c = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : c.firstTime {pole} = 1) hne
      · exact h
    have := const_of_cs (rep_mem c) hL0 1
    rw [hc1, hc0] at this
    exact OnePoint.coe_ne_infty _ this.symm
  ext t
  constructor
  · rintro ⟨htI, htp⟩
    have h := ft_le (c := c) (w := ⟨t, htI⟩) (by rw [← N1_2.run_eq_rep]; exact htp)
    rw [hτ1] at h
    exact le_antisymm htI.2 h
  · rintro rfl
    exact ⟨⟨zero_le_one, le_rfl⟩, by rw [run_one]; exact hc1⟩

end IGBlueprint.Lib.N1_1
