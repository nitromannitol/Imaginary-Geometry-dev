import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N27_1ChordalStep
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N5_2FinF

/-!
# The cap graph of the bare word reads every word with no weight at the opening

The last sentence of Theorem 1.8 of Imaginary Geometry IV for a start on the boundary reads the future
of a line at its tip with the cap graph of the bare word. At the tip the restarted word has force
points, but none with a weight at the opening, and the graph of the bare word still applies.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint IGBlueprint.Lib

/-- The field on the half disk of radius `2R`, as a patch. -/
abbrev tipPatch (R : ℝ) (h : HField) : Patch := ⟨hCap (2 * R), restrictField (hCap (2 * R)) h⟩

/-- The pairs whose curve up to the circle of radius `R` is the cap graph of the bare word. -/
def capSet (k R : ℝ) : Set (Curve × HField) :=
  {x | x.1.through (outerCircle R) = capGraph k (Word.bare, R, tipPatch R x.2)}

/-- The pairs for which this holds at every small dyadic radius. -/
def germSet (k : ℝ) : Set (Curve × HField) := {x | ∀ᶠ m : ℕ in atTop, x ∈ capSet k ((1 / 2 : ℝ) ^ m)}

attribute [local irreducible] capGraph Curve.through outerCircle restrictField hCap in
theorem measurableSet_capSet {k : ℝ} (hk : 0 < k) (R : ℝ) : MeasurableSet (capSet k R) := by
  have h1 := N30_4FinCap.measurable_throughOuter.comp
    ((measurable_const.prodMk measurable_fst : Measurable fun x : Curve × HField => (R, x.1)))
  have hp : Measurable fun x : Curve × HField => N30_4FinCap.capPatch R x.2 :=
    N30_4FinCap.measurable_capPatch.comp
      (measurable_const.prodMk measurable_snd : Measurable fun x : Curve × HField => (R, x.2))
  have h2 := (N30_4FinCap.capVersion_capGraph hk).1.comp
    (measurable_const.prodMk (measurable_const.prodMk hp) :
      Measurable fun x : Curve × HField => (Word.bare, R, N30_4FinCap.capPatch R x.2))
  exact measurableSet_eq_fun h1 h2

theorem measurableSet_germSet {k : ℝ} (hk : 0 < k) : MeasurableSet (germSet k) := by
  have e : germSet k = ⋃ n : ℕ, ⋂ m ∈ Ici n, capSet k ((1 / 2 : ℝ) ^ m) := by
    ext x
    simp [germSet, eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    MeasurableSet.biInter (to_countable _) fun m _ => measurableSet_capSet hk _

/-- **The cap graph of the bare word reads a word with no weight at the opening.** -/
theorem ae_capSet {k R : ℝ} (hk : 0 < k) (hR : 0 < R) {v : Word} (hv : v.ready)
    (hu : unobstructed (N5_2Fin.nst R (2 * R) (3 * R)) v) (h0 : ∀ s, v.cum s 0 = 0) :
    ∀ᵐ x ∂paired k v, x ∈ capSet k R := by
  set N := N5_2Fin.nst R (2 * R) (3 * R) with hNd
  have hN : N.valid := N5_2Fin.nst_valid hR (by linarith) (by linarith)
  set G : Fld N.middle.inside → Curve := fun y => capGraph k (Word.bare, R, ⟨hCap (2 * R), y⟩)
    with hGd
  have hC := N30_4FinCap.capVersion_capGraph hk
  have hG : atOpening N k .bare G := by
    refine ⟨hC.1.comp (measurable_const.prodMk (measurable_const.prodMk
      (N30_4FinCap.measurable_mkPatch _))), ?_⟩
    have hc : ∀ (s : Side) (r : ℝ), Word.bare.cum s r = 0 := fun s r => by
      cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    have hl : Word.bare.legal := ⟨N4_6.ready_bare.1, fun s r _ => by rw [hc]; norm_num⟩
    filter_upwards [hC.2 Word.bare hl R hR, N37_3.ae_paired_geom hk N4_6.ready_bare.1]
      with x hx hg
    exact hx.trans (N27_4Fin.through_outer hg.1 hg.2 hR).symm
  have hv' := N4_6.atOpening_transfer hk (N27_1.launch41_of hk) hN N4_6.ready_bare hv
    (N4_6.matches_of_flat hN k N4_6.ready_bare.1 hv.1 (N4_6.unobstructed_bare N) hu
      fun s => (N4_6.cum_bare s).trans (h0 s).symm) hG
  filter_upwards [hv'.2, N37_3.ae_paired_geom hk hv.1] with x hx hg
  exact (hx.trans (N27_4Fin.through_outer hg.1 hg.2 hR)).symm

/-- A word has no force point other than the tip in a small enough neighbourhood of the tip. -/
theorem exists_unobstructed (v : Word) : ∃ δ > 0, ∀ R : ℝ, 0 < R → R < δ →
    unobstructed (N5_2Fin.nst R (2 * R) (3 * R)) v := by
  have hfin : ∀ s, (v.sites s).Finite := fun s => by
    refine ((v.atSide s).map Prod.fst).finite_toSet.subset fun x hx => ?_
    obtain ⟨b, hb⟩ := hx
    exact List.mem_map.2 ⟨(x, b), hb, rfl⟩
  have h : ∀ s, ∀ᶠ R in 𝓝 (0 : ℝ), ∀ x ∈ v.sites s, x ≠ 0 → 3 * R < |x| := fun s => by
    refine (hfin s).eventually_all.2 fun x _ => ?_
    by_cases hx : x = 0
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have h3 : Tendsto (fun R : ℝ => 3 * R) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (3 : ℝ)).tendsto 0
    exact (h3.eventually_lt_const (abs_pos.2 hx)).mono fun _ h _ => h
  have hall : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ s, ∀ x ∈ v.sites s, x ≠ 0 → 3 * R < |x| := by
    filter_upwards [h .left, h .right] with R hl hr s
    cases s
    exacts [hl, hr]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ, hδ, fun R hR hRδ s x hx hxf => by_contra fun h0 => ?_⟩
  have h1 := hb (y := R) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hR]) s x hx h0
  have h2 : |x| ≤ 3 * R := abs_le.2 ⟨by
    have := hxf.1
    simpa [N5_2Fin.nst, N6_3Nest.semiCap] using this, by
    have := hxf.2
    simpa [N5_2Fin.nst, N6_3Nest.semiCap] using this⟩
  exact absurd h1 (not_lt.2 h2)

/-- **The germ holds for every word with no weight at the opening.** -/
theorem ae_germSet {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ready) (h0 : ∀ s, v.cum s 0 = 0) :
    ∀ᵐ x ∂paired k v, x ∈ germSet k := by
  obtain ⟨δ, hδ, hu⟩ := exists_unobstructed v
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have h : ∀ᵐ x ∂paired k v, ∀ m : ℕ, n ≤ m → x ∈ capSet k ((1 / 2 : ℝ) ^ m) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hm : n ≤ m
    · have hpos : (0 : ℝ) < (1 / 2) ^ m := by positivity
      exact (ae_capSet hk hpos hv (hu _ hpos
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hn)) h0).mono
        fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hm h).elim
  exact h.mono fun x hx => eventually_atTop.2 ⟨n, hx⟩

end IGBlueprint.PrintedIV.BdryTip
