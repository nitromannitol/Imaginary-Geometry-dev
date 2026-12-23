import IGBlueprint.Lib.N27_5FinHRLaw
import IGBlueprint.Lib.N27_3K7Stop
import IGBlueprint.Lib.N27_3K8

/-!
# Node 27.5, the heights read from the field: the tip statement in every background

`cutG`: the first exit from a rational disc after a rational time, or the exit from the window; it is an exit stop
without a condition on the disc. `TipRel`: the statement `TipVal` at this time, for a field and a stopped ray.
`ae_tipRel`: it holds almost surely for every ray sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N27_3Fin (rb)
open IGBlueprint.Lib.N27_3K7 (offD isClosed_offD)
open IGBlueprint.Lib.N27_3K8 (RefAe Ob seen lower_Q upper)
open IGBlueprint.Lib.N27_5Fin (tmG chartMap)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

/-- The points off the disc `rb b` or off the window, seen from `z`. -/
def offG (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) : Set ℂ := offD z b ∪ (points V)ᶜ

theorem isClosed_offG (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) : IsClosed (offG V z b) :=
  (isClosed_offD z b).union V.isOpen.isClosed_compl

/-- The times after `q` off the disc or off the window. -/
def offS (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) (e : PlaneRay) : Set ℝ := {t | (q : ℝ) ≤ t ∧ e.η t ∈ offG V z b}

/-- The first exit from the disc after `q`, or the exit from the window. -/
def cutG (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) (e : PlaneRay) : ℝ :=
  min (sInf (offS V z b q e)) (e.exitTime V)

variable {U V : Window} {p : Seed} {z : ℂ} {b : ℚ × ℚ × ℚ}

theorem offS_iff {q : ℚ} {e : PlaneRay} (hc : Continuous e.η) (hne : (offS V z b q e).Nonempty) (s : ℝ) :
    sInf (offS V z b q e) ≤ s ↔ e ∈ hits (offG V z b) q s := by
  have hcl : IsClosed (offS V z b q e) := isClosed_Ici.inter ((isClosed_offG V z b).preimage hc)
  have hbd : BddBelow (offS V z b q e) := ⟨q, fun t ht => ht.1⟩
  constructor
  · intro h
    have h1 := hcl.csInf_mem hne hbd
    exact ⟨_, ⟨h1.1, h⟩, h1.2⟩
  · rintro ⟨t, ht, ht'⟩
    exact (csInf_le hbd ⟨ht.1, ht'⟩).trans ht.2

theorem offS_ne {e : PlaneRay} (h : Adm p V e) (q : ℚ) : (offS V z b q e).Nonempty := by
  refine ⟨max q (e.exitTime V), le_max_left _ _, Or.inr fun h1 => h.leaves.1 ?_⟩
  have h2 := (h.eq_min (max q (e.exitTime V))).2.2
  rw [min_eq_left (le_max_right _ _)] at h2
  rw [← h2]; exact h1

theorem meas_offS (V : Window) (z : ℂ) (b : ℚ × ℚ × ℚ) (q : ℚ) : ∃ f : PlaneRay → ℝ, Measurable f ∧
    ∀ e ∈ Good, (offS V z b q e).Nonempty → f e = sInf (offS V z b q e) := by
  classical
  set G : Set PlaneRay := ⋃ n : ℕ, Good ∩ hits (offG V z b) q n with hG
  have hGm : MeasurableSet G := .iUnion fun n => measurableSet_good_hits (isClosed_offG V z b) _ _
  have hGi : ∀ e, e ∈ G ↔ e ∈ Good ∧ (offS V z b q e).Nonempty := fun e => by
    simp only [hG, mem_iUnion, mem_inter_iff, exists_and_left]
    refine and_congr_right fun _ => ⟨fun ⟨n, t, ht, ht'⟩ => ⟨t, ht.1, ht'⟩, fun ⟨t, ht, ht'⟩ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, t, ⟨ht, hn⟩, ht'⟩
  refine ⟨fun e => if e ∈ G then sInf (offS V z b q e) else 0, measurable_of_Iic fun s => ?_, fun e h1 h2 =>
    ite_eq_left ((hGi e).2 ⟨h1, h2⟩)⟩
  have e1 : (fun e => if e ∈ G then sInf (offS V z b q e) else 0) ⁻¹' Iic s =
      (G ∩ (Good ∩ hits (offG V z b) q s)) ∪ (Gᶜ ∩ {_e | (0 : ℝ) ≤ s}) := by
    ext e
    by_cases he : e ∈ G
    · obtain ⟨h1, h2⟩ := (hGi e).1 he
      simp only [mem_preimage, he, ite_true, mem_Iic, mem_union, mem_inter_iff, h1, true_and, mem_compl_iff,
        not_true, false_and, or_false]
      exact offS_iff h1.2.1 h2 s
    · simp [he]
  rw [e1]
  exact (hGm.inter (measurableSet_good_hits (isClosed_offG V z b) _ _)).union (hGm.compl.inter (MeasurableSet.const _))

/-- **The cut is a stop.** -/
theorem cutG_stop {J : Measure (ExitPair U)} [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p V x.1) (q : ℚ) :
    exitStop V J (cutG V z b q) := by
  have hg := N24_3Fin.ae_good hJ
  refine ⟨⟨?_, fun s => known_iff.2 ?_⟩, Eventually.of_forall fun x => min_le_right _ _⟩
  · obtain ⟨f, hf, hfe⟩ := meas_offS V z b q
    refine ⟨fun e => min (f e) (onGood (fun e => e.exitTime V) e),
      hf.min (measurable_onGood (measurable_exitTime V)), ?_⟩
    refine ae_map_fst hg (p := fun e => cutG V z b q e = min (f e) (onGood (fun e => e.exitTime V) e)) ?_
    filter_upwards [hJ] with x hx
    rw [onGood_eq hx.good, hfe _ hx.good (offS_ne hx q)]; rfl
  · refine ⟨N24_3Fin.leftSet V ∪ (Good ∩ hits (offG V z b) q s), (N24_3Fin.leftSet_meas V).union
      (measurableSet_good_hits (isClosed_offG V z b) _ _), ae_map_fst hg (p := fun e =>
        e ∈ {e : PlaneRay | cutG V z b q e ≤ s} ↔ e.absolute s ∈ N24_3Fin.leftSet V ∪ (Good ∩ hits (offG V z b) q s)) ?_⟩
    filter_upwards [hJ] with x hx
    show min (sInf (offS V z b q x.1)) (x.1.exitTime V) ≤ s ↔ _
    rw [min_le_iff, or_comm]
    refine or_congr ?_ ?_
    · rw [N24_3Fin.left_known hx.leaves s]
      exact ⟨fun h => ⟨good_absolute hx.good _, h⟩, fun h => h.2⟩
    · rw [offS_iff hx.continuous_η (offS_ne hx q) s]
      constructor
      · rintro ⟨t, ht, ht'⟩
        refine ⟨good_absolute hx.good _, t, ht, ?_⟩
        show x.1.η (min s t) ∈ _
        rwa [min_eq_right ht.2]
      · rintro ⟨-, t, ht, ht'⟩
        refine ⟨t, ht, ?_⟩
        have h1 : x.1.η (min s t) ∈ offG V z b := ht'
        rwa [min_eq_right ht.2] at h1

/-! ### The tip statement in every background -/

/-- The statement at a tip reads the field in the disc only. -/
theorem TipVal.restrict {O : Window} (hO : O ≤ U) {e : PlaneRay} {h : Fld U} {τ ρ : ℝ} {c w : ℂ}
    (hc : ball c ρ ⊆ points O) (H : TipVal p e h τ c ρ w) : TipVal p e (restrictField O h) τ c ρ w := by
  obtain ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, C, L, ho, hb, hI, ht, hv⟩ := H
  refine ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, C, L, ho, hb, hI, ht, ?_⟩
  have hm : MapsTo (chartMap e τ o G) IGBlueprint.H (points O) := fun u hu =>
    hc (cell_subset _ _ _ _ (hb.mapsTo hu)).1
  have e1 : pullAdd hWin (chartMap e τ o G) (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (restrictField O h) =
      pullAdd hWin (chartMap e τ o G) (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) h := by
    rw [← N27_3Fin.pullAdd_self hO, N4_6FieldCompose.pullAdd_comp (f := fun z => z) (a := fun _ => 0)
      differentiableOn_id (injOn_id _) (fun _ hz => hO hz) continuousOn_const C.phys_diff hb.injOn hm (tmG_contH C L p)]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun _ _ => zero_add _
  rw [e1]; exact hv

/-- **The tip statement at the cut**, for a field and a stopped ray, in the disc `ball c ρ`. -/
def TipRel (p : Seed) (V : Window) (z : ℂ) (q : ℚ) (b : ℚ × ℚ × ℚ) (c : ℂ) (ρ : ℝ) (w : ℂ) {W : Window} (f : Fld W)
    (e : PlaneRay) : Prop :=
  (∀ u < cutG V z b q e, e.η u ≠ e.η (cutG V z b q e)) → e.η (cutG V z b q e) ∈ ball c ρ →
    (∀ s > 0, ((ball (e.η (cutG V z b q e)) s \ e.trace (cutG V z b q e)) ∩
      cell c ρ w (e.trace (cutG V z b q e))).Nonempty) → TipVal p e f (cutG V z b q e) c ρ w

/-- The tip statement holds for almost every plane pair. -/
theorem ref_tip (hp : p.good) (hq : p.q < 4) {O : Window} (hV0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V))
    (hVO : insideCompactly V O) (hO : IsCompact (closure (points O))) (q : ℚ) {c : ℂ} {ρ : ℝ} (w : ℂ)
    (hcl : closure (ball c ρ) ⊆ points V) (h0 : (0 : ℂ) ∉ ball c ρ) : RefAe p V O (TipRel p V z q b c ρ w) := by
  obtain ⟨R, hR⟩ := hO.isBounded.subset_ball (0 : ℂ)
  have hVO' : points V ⊆ points O := subset_closure.trans hVO.2
  have hR0 : 0 < R := pos_of_mem_ball (hR (subset_closure (hVO' hV0)))
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  have hpt : points (ballWin 0 R) = ball 0 R := Metric.isOpen_ball.interior_eq
  have hU : properData (ballWin 0 R) 0 := ⟨g1, g3, by rw [hpt]; exact mem_ball_self hR0, g2, fun _ _ =>
    InnerProductSpace.harmonicAt_const 0⟩
  have hOU : insideCompactly O (ballWin 0 R) := ⟨hO, by rw [hpt]; exact hR⟩
  have hV : exitWindow V (ballWin 0 R) := ⟨hV0, hVc, hVO.1, (hVO.2.trans subset_closure).trans hOU.2⟩
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU hV0 hOU hVO
  have hJ : ExitPrescription p 0 V (exitJoint p 0 V (ballWin 0 R)) :=
    exitJoint_spec ⟨_, S.prescription⟩
  have : IsProbabilityMeasure (exitJoint p 0 V (ballWin 0 R)) := hJ.1.1
  have hlaw := law_tip hp hq hU hV (cutG_stop (z := z) (b := b) (N22_1Fin.ae_adm hJ) q) w hcl h0
  refine lower_Q S (S.of_law (R := fun y => TipRel p V z q b c ρ w (restrictField O y.2) y.1) ?_)
  rw [eq_exitJoint (uniqueExit p hp _ _ hU V hV) S.prescription]
  filter_upwards [hlaw] with x hx h1 h2 h3
  exact (hx h1 h2 h3).restrict (subset_closure.trans hOU.2) ((subset_closure.trans hcl).trans hVO')

/-- **The tip statement for every ray sample.** -/
theorem ae_tipRel (hp : p.good) (hq : p.q < 4) {b₀ : Background} (hb : b₀.fits p) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ} {h : Ω → Fld b₀.U} {γ : Ω → Ray} (hs : RaySample b₀ p P z θ h γ) {O : Window}
    (hO : Ob b₀ z V O) (q : ℚ) {c : ℂ} {ρ : ℝ} (w : ℂ) (hcl : closure (ball c ρ) ⊆ points V)
    (h0 : (0 : ℂ) ∉ ball c ρ) :
    ∀ᵐ x ∂P, TipRel p V z q b c ρ w (seen b₀ p z θ O (h x)) (Ray.stop (around b₀.U z) V (γ x)) :=
  upper hp hb hs hO (ref_tip hp hq hO.zero hO.conn hO.inO (N27_5FinLR.inside_around hO.inU z).1 q w hcl h0)

end IGBlueprint.Lib.N27_5FinHR
