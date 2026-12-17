import IGBlueprint.Lib.StrongMarkovWord

/-!
# The restart at the first visit of a point

`visitStop z` cuts a curve at its first visit of `z` (the stop `N1_1.firstStop` with `pole`
replaced by `z`); it is a valid prefix stop (`visitStop_valid`). For an ordered word with
infinite lifetime the chordal law restarts there with the word read off the cut
(`restart_visit`); for the critical adjacent word of `4 < K < 8` this is `restart_critical_visit`,
the restart step of 17.1 at the first visit of the point charted to `pt 0` in the strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

/-- The stop at the first visit of `z`. -/
def visitStop (z : Sph) : PrefixStop where
  hits := {c | ∃ t : I, c.rep t = z}
  cut c := c.through {z}

theorem vt_bdd (z : Sph) (c : Curve) :
    BddBelow (insert (1 : ℝ) {t ∈ I | c.run t ∈ ({z} : Set Sph)}) :=
  ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem vt_mem (z : Sph) (c : Curve) : c.firstTime {z} ∈ I := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (vt_bdd z c) (mem_insert _ _)⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hx.1.1

theorem vt_le {z : Sph} {c : Curve} {w : I} (h : c.rep w = z) : c.firstTime {z} ≤ w := by
  refine csInf_le (vt_bdd z c) (mem_insert_of_mem _ ⟨w.2, ?_⟩)
  show c.run w = z
  rw [N1_2.run_eq_rep]
  exact h

theorem vt_ge {z : Sph} {c : Curve} {a : ℝ} (ha : a ≤ 1) (h : ∀ w : I, c.rep w = z → a ≤ w) :
    a ≤ c.firstTime {z} := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨hx, hxA⟩)
  · exact ha
  · refine h ⟨x, hx⟩ ?_
    rw [← N1_2.run_eq_rep]
    exact hxA

theorem rep_vt {z : Sph} {c : Curve} (h : ∃ t : I, c.rep t = z) :
    c.rep ⟨c.firstTime {z}, vt_mem z c⟩ = z := by
  obtain ⟨t0, ht0⟩ := h
  rcases (N37_3.firstTime_le_iff isClosed_singleton c (c.firstTime {z})).1 le_rfl with
    h1 | ⟨t, htτ, htA⟩
  · have hτ1 : c.firstTime {z} = 1 := le_antisymm (vt_mem z c).2 h1
    have ht01 : (t0 : ℝ) = 1 := le_antisymm t0.2.2 (hτ1 ▸ vt_le ht0)
    have e : (⟨c.firstTime {z}, vt_mem z c⟩ : I) = t0 := Subtype.ext (by
      show c.firstTime {z} = (t0 : ℝ)
      rw [hτ1, ht01])
    rw [e]
    exact ht0
  · have e : (⟨c.firstTime {z}, vt_mem z c⟩ : I) = t :=
      Subtype.ext (le_antisymm (vt_le htA) htτ)
    rw [e]
    exact htA

theorem rep_ne_before_vt {z : Sph} {c : Curve} {w : I} (hw : (w : ℝ) < c.firstTime {z}) :
    c.rep w ≠ z := fun h => not_le.2 hw (vt_le h)

/-- **The stop at the first visit of a point is valid.** -/
theorem visitStop_valid (z : Sph) : (visitStop z).Valid := by
  have hmeas : MeasurableSet {c : Curve | ∃ t : I, c.rep t = z} := by
    have e : {c : Curve | ∃ t : I, c.rep t = z} =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : I, (t : ℝ) ≤ 1 ∧ p t ∈ ({z} : Set Sph)} := by
      ext c
      exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2.2, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
    rw [e]
    exact measurable_rep (N37_3.isClosed_meets isClosed_singleton 1).measurableSet
  refine ⟨hmeas, N37_3.measurable_through isClosed_singleton, fun c hc => ?_⟩
  have hτI : c.firstTime {z} ∈ I := vt_mem z c
  set τ := c.firstTime {z} with hτ
  show (c.part 0 τ).Prefix c ∧ ∀ d, (c.part 0 τ).Prefix d →
    (∃ t : I, d.rep t = z) ∧ d.part 0 (d.firstTime {z}) = c.part 0 τ
  refine ⟨⟨τ, hτI, rfl⟩, fun d ⟨t, ht, hdt⟩ => ?_⟩
  have hrep : scaleRaw d.rep ⟨t, ht⟩ = scaleRaw c.rep ⟨τ, hτI⟩ := by
    rw [← rep_part d ht, ← rep_part c hτI, hdt]
  have hpt : ∀ u : I, d.rep (scaleI ⟨t, ht⟩ u) = c.rep (scaleI ⟨τ, hτI⟩ u) := fun u =>
    congrArg (fun p : RawCurve => p u) hrep
  have hcτ : c.rep ⟨τ, hτI⟩ = z := rep_vt hc
  have hdt1 : d.rep ⟨t, ht⟩ = z := by
    have := hpt 1
    rw [N1_1.scaleI_one, N1_1.scaleI_one] at this
    rw [this]
    exact hcτ
  refine ⟨⟨_, hdt1⟩, ?_⟩
  rw [← hdt]
  rcases eq_or_lt_of_le hτI.1 with hτ0 | hτ0
  · have hc0 : c.rep 0 = z := by
      rw [show (0 : I) = ⟨τ, hτI⟩ from Subtype.ext hτ0]
      exact hcτ
    have hzτ : ∀ u : I, scaleI ⟨τ, hτI⟩ u = 0 := fun u => Subtype.ext (by
      show τ * u = 0
      rw [← hτ0, zero_mul])
    have hd0 : d.rep 0 = z := by
      have := hpt 0
      rw [N1_1.scaleI_zero, N1_1.scaleI_zero] at this
      rw [this, hc0]
    have hft : d.firstTime {z} = 0 := le_antisymm
      (by have := vt_le hd0; rwa [Set.Icc.coe_zero] at this) (vt_mem z d).1
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    rw [hft, part_eq_scale d h0I, part_eq_scale d ht]
    congr 1
    ext u
    show d.rep (scaleI ⟨0, h0I⟩ u) = d.rep (scaleI ⟨t, ht⟩ u)
    rw [hpt u, hzτ u, show scaleI ⟨0, h0I⟩ u = 0 from Subtype.ext (zero_mul _), hd0, hc0]
  · have hft : d.firstTime {z} = t := by
      refine le_antisymm (vt_le hdt1) (vt_ge ht.2 fun w hw => ?_)
      by_contra hlt
      push_neg at hlt
      have ht0 : 0 < t := lt_of_le_of_lt w.2.1 hlt
      let v : I := ⟨w / t, div_nonneg w.2.1 ht0.le, (div_le_one ht0).2 hlt.le⟩
      have hw' : scaleI ⟨t, ht⟩ v = w := Subtype.ext (by
        show t * (w / t) = w
        field_simp)
      have h2 := hpt v
      rw [hw', hw] at h2
      refine rep_ne_before_vt (c := c) (w := scaleI ⟨τ, hτI⟩ v) ?_ h2.symm
      show τ * (w / t) < τ
      exact mul_lt_of_lt_one_right hτ0 ((div_lt_one ht0).2 hlt)
    rw [hft]


/-- **The restart at the first visit of a point** for an ordered word with infinite lifetime. -/
theorem restart_visit {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR' : -2 < ∑ i, min (w.ρR i) 0) (z : Sph)
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ (visitStop z).live →
      R ((visitStop z).cut a.path) (segChart ((visitStop z).cut a.path))
        (chordal K (segWord w ((visitStop z).cut a.path))))
    (hR0 : R c0 id (chordal K w)) :
    IGBlueprint.Conditional ((chordal K w).restrict (visitStop z).live) (visitStop z).cut
      (visitStop z).tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) :=
  restart_word hK hw hL hR' (visitStop_valid z) hR hR0

theorem sum_min_adj_left {d : ℝ} (hd : -2 < d) (e : ℝ) :
    -2 < ∑ i, min ((Word.adjacent d e).ρL i) 0 := by
  have h : ∑ i, min ((Word.adjacent d e).ρL i) 0 = min d 0 := by
    show ∑ i : Fin 1, min (([((0 : ℝ), d)] : List (ℝ × ℝ)).get i).2 0 = min d 0
    rw [Fin.sum_univ_one]
    rfl
  rw [h]
  exact lt_min hd (by norm_num)

theorem sum_min_adj_right (d : ℝ) {e : ℝ} (he : -2 < e) :
    -2 < ∑ i, min ((Word.adjacent d e).ρR i) 0 := by
  have h : ∑ i, min ((Word.adjacent d e).ρR i) 0 = min e 0 := by
    show ∑ i : Fin 1, min (([((0 : ℝ), e)] : List (ℝ × ℝ)).get i).2 0 = min e 0
    rw [Fin.sum_univ_one]
    rfl
  rw [h]
  exact lt_min he (by norm_num)

/-- **The critical law restarts at the first visit of any point**, with the restarted law the
chordal law of the critical word read off the cut, in the chart read off the cut: for
`4 < K < 8`, `d = K/2 - 4 ∈ (-2, 0)`. -/
theorem restart_critical_visit {K : ℝ} (hK : narrow K) (z : Sph) :
    IGBlueprint.Conditional
      ((adjLaw K (crit K) (crit K)).restrict (visitStop z).live) (visitStop z).cut
      (visitStop z).tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        (f = segChart c ∧ ν' = chordal K (segWord (Word.adjacent (crit K) (crit K)) c) ∨
          c = c0 ∧ f = id ∧ ν' = adjLaw K (crit K) (crit K)) ∧
        HasLawOn ν' (fun d => d.map f) ν) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hd : -2 < crit K := by unfold crit; linarith [hK.1]
  exact restart_visit hK0 (N3_2.ordered_adj _ _) (sum_min_adj_left hd _) (sum_min_adj_right _ hd)
    z (R := fun c f ν' => f = segChart c ∧
        ν' = chordal K (segWord (Word.adjacent (crit K) (crit K)) c) ∨
      c = c0 ∧ f = id ∧ ν' = adjLaw K (crit K) (crit K))
    (Eventually.of_forall fun _ _ => Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)

end IGBlueprint.Lib.StrongMarkov
