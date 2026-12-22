import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N13_2FinSid
import IGBlueprint.Lib.N6_5FinFine
import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N14_2Null

/-!
# Node 77.3, first clause: domination by the law in a subdomain, for a target with low weights

`stage_low`: let `F` be an inclusion of the half-plane whose missing interval is `[a, b]` on the right, and let the
heights of `v` be those of `w` read through `F`. If the chord of `w` misses `[a, ∞)`, then its image is absolutely
continuous with respect to the chord of `v`. No lower bound is needed for the weights of `v`, and near `0` none for
those of `w`. The proof is the one of `N13_2Fin.stage_ac`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N5_3Fin (Good)

variable {F L : SphereMap} {a b k a₀ q j : ℝ} {c₀ c : Curve}

/-- The first path misses the ray from `j` on: then the second path is its image. -/
theorem det_low (IL : Incl L a₀ q) (IG : Incl (F ∘ L) a₀ q) (I : Incl F a b)
    (hj : realPt j ∉ L '' closure half) (h₀ : Good c₀) (hoff : ∀ x, j ≤ x → realPt x ∉ c₀.trace) (h : Good c)
    (hE : ∀ y ∈ c₀.trace, y ∈ L '' (closure half \ realPt '' Icc a₀ q))
    (hseg : ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
      seg (nest i) L c₀ = seg (nest i) (F ∘ L) c) :
    c₀.map F = c := by
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hr1 : c₀.run 1 = pole := h₀.2.2.1
  have hrt : ∀ u ∈ Icc (0 : ℝ) 1, c₀.run u ∈ c₀.trace := fun u hu => ⟨u, hu, rfl⟩
  have hfar : ∀ u ∈ Ico (0 : ℝ) 1, c₀.run u ∉ far j := by
    rintro u hu (h' | ⟨y, hy, h'⟩)
    · exact absurd (h₀.1 ⟨hu.1, hu.2.le⟩ h1I (h'.trans hr1.symm)) hu.2.ne
    · exact hoff y hy (h' ▸ hrt u ⟨hu.1, hu.2.le⟩)
  have hpt : ∀ u ∈ Ico (0 : ℝ) 1, F (c₀.run u) ∈ c.trace := by
    intro u hu
    obtain ⟨x, hx, he⟩ := hE _ (hrt u ⟨hu.1, hu.2.le⟩)
    have h2 := follow_point (G := F ∘ L) IL IG hj h₀.2.1 h₀.2.2.2 h.2.1 h.2.2.2 hseg
      (t := u) ⟨hu.1, hu.2.le⟩ (fun v hv => hE _ (hrt v ⟨hv.1, hv.2.trans hu.2.le⟩))
      (fun v hv => hfar v ⟨hv.1, hv.2.trans_lt hu.2⟩) hx.1 ⟨u, ⟨hu.1, le_rfl⟩, he.symm⟩
    rw [Function.comp_apply, he] at h2
    exact h2
  have hcomp : ContinuousOn (fun u => F (c₀.run u)) (Icc 0 1) :=
    I.cont.comp (N1_2.continuousOn_run c₀) fun u hu => h₀.2.2.2 (hrt u hu)
  have hctr : IsClosed c.trace := (N4_1.isCompact_trace c).isClosed
  have hpt' : ∀ u ∈ Icc (0 : ℝ) 1, F (c₀.run u) ∈ c.trace := by
    intro u hu
    rcases hu.2.lt_or_eq with h' | rfl
    · exact hpt u ⟨hu.1, h'⟩
    · have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
        rw [closure_Ico one_ne_zero.symm]
        exact ⟨zero_le_one, le_rfl⟩
      have h2 : ContinuousWithinAt (fun u => F (c₀.run u)) (Ico 0 1) 1 :=
        (hcomp 1 hu).mono Ico_subset_Icc_self
      have h3 : (fun u => F (c₀.run u)) '' Ico 0 1 ⊆ c.trace := image_subset_iff.2 hpt
      exact closure_minimal h3 hctr (h2.mem_closure_image h1)
  have hsub : (c₀.map F).trace ⊆ c.trace := by
    rw [trace_map_on cpt_half h₀.2.2.2 I.cont]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hpt' u hu
  refine eq_of_sub h.1 (simple_map_on h₀.1 h₀.2.2.2 I.cont I.inj) hsub ?_ ?_
  · rw [start_map_on h₀.2.2.2 I.cont, show c₀.start = pt 0 from h₀.2.1, I.zero, show c.start = pt 0 from h.2.1]
  · rw [finish_map_on h₀.2.2.2 I.cont, show c₀.finish = pole from h₀.2.2.1, I.top,
      show c.finish = pole from h.2.2.1]

/-- **Domination, for a gap on the right.** -/
theorem stage_low (hk : ordinary k) (I : Incl F a b) {w v : Word} (hw : w.legal) (hv : v.legal)
    (hwv : Same k F a b w v) (hoff : ∀ᵐ c ∂chordal k w, ∀ x, a ≤ x → realPt x ∉ c.trace) :
    (chordal k w).map (fun c => c.map F) ≪ chordal k v := by
  have hwr := N5_2.ready_of_legal hw
  have hvr := N5_2.ready_of_legal hv
  have hcw := N5_3Fin.legal_good hk hw
  have hcv := N5_3Fin.legal_good hk hv
  have hL : LaunchClause k := (N4_1Final.n4_1 k hk.1).1
  have hC : CorrClause k := (N4_1Final.n4_1 k hk.1).2
  refine Measure.AbsolutelyContinuous.mk fun E hE hν => ?_
  rw [Measure.map_apply_of_aemeasurable
    (N17_2Chart.aemeasurable_map cpt_half I.cont (hcw.mono fun c h => h.2.2.2)) hE]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hbE : ∀ᵐ c ∂chordal k v, c ∉ E := measure_eq_zero_iff_ae_notMem.1 hν
  have ha0 := I.apos
  have hab := I.ab
  have hb₁ : b < b + 1 := by linarith
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  have hall : ∀ᵐ c₀ ∂chordal k w, ∀ p r : ℚ, (0 : ℝ) < p → (p : ℝ) < a → (0 : ℝ) < r → (r : ℝ) < 1 →
      (∀ y ∈ c₀.trace, y ∈ lens p (b + 1) r ''
        (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → c₀.map F ∉ E := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro r
    by_cases ha₀ : (0 : ℝ) < p
    swap
    · exact Eventually.of_forall fun c h => absurd h ha₀
    by_cases ha₁ : (p : ℝ) < a
    swap
    · exact Eventually.of_forall fun c _ h => absurd h ha₁
    by_cases h0 : (0 : ℝ) < r
    swap
    · exact Eventually.of_forall fun c _ _ h => absurd h h0
    by_cases h1 : (r : ℝ) < 1
    swap
    · exact Eventually.of_forall fun c _ _ _ h => absurd h h1
    have h₀ : (p : ℝ) < b + 1 := by linarith
    have hj₀ : j ∈ Ioo (p : ℝ) (b + 1) := ⟨ha₁.trans hj.1, hj.2.trans hb₁⟩
    obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := couple_gen hL hC hk.1 I hwr hvr hwv ha₀ ha₁ hb₁ h0 h1
    have IL : Incl (lens p (b + 1) r) p (lensQ p (b + 1) r) := lens_incl ha₀ h₀ h0 h1
    have IG : Incl (F ∘ lens p (b + 1) r) p (lensQ p (b + 1) r) :=
      I.comp IL fun x hx => by
        obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ h0 hx
        exact ⟨y, fun h => hy ⟨ha₁.le.trans h.1, h.2.trans hb₁.le⟩, he⟩
    have hgap := lens_gap h₀ h0 h1 ha₀ hj₀
    have e1 : J.map (fun x => x.1.1) = chordal k w := by
      rw [← N15_6.paired_fst hk.1 hwr.1, ← hJ1, Measure.map_map measurable_fst measurable_fst]
      rfl
    have t1 : ∀ᵐ x ∂J, Good x.1.1 ∧ ∀ y, a ≤ y → realPt y ∉ x.1.1.trace := by
      have h2 := hcw.and hoff
      rw [← e1] at h2
      exact ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable h2
    have t2 : ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k v, p c) → ∀ᵐ x ∂J, p x.2.1 := by
      intro p h
      rw [← N15_6.paired_fst hk.1 hvr.1] at h
      exact ae_of_ae_map measurable_snd.aemeasurable
        (hJ2.ae_le (ae_of_ae_map measurable_fst.aemeasurable h))
    have key : ∀ᵐ x ∂J, (∀ y ∈ x.1.1.trace, y ∈ lens p (b + 1) r ''
        (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → x.1.1.map F ∉ E := by
      filter_upwards [hJe, t1, t2 hcv, t2 hbE] with x hx h1 h2 h3 hE'
      have h4 : x.1.1.map F = x.2.1 :=
        det_low IL IG I hgap h1.1 (fun y hy => h1.2 y (hj.1.le.trans hy)) h2 hE' hx
      rw [h4]
      exact h3
    have := AeFactor.ae_map_of_ae (measurable_fst.comp measurable_fst)
      (p := fun c₀ : Curve => (∀ y ∈ c₀.trace, y ∈ lens p (b + 1) r ''
        (closure half \ realPt '' Icc (p : ℝ) (lensQ p (b + 1) r))) → c₀.map F ∉ E) key
    rw [show J.map (Prod.fst ∘ Prod.fst) = chordal k w from e1] at this
    exact this.mono fun c hc _ _ _ _ => hc
  filter_upwards [hall, hcw, hoff] with c h1 h2 h3
  have hct := N4_1.isCompact_trace c
  -- the path misses a slightly larger interval
  obtain ⟨p, hp0, hpa, hp⟩ : ∃ p : ℚ, (0 : ℝ) < p ∧ (p : ℝ) < a ∧
      Disjoint c.trace (realPt '' Icc (p : ℝ) (b + 1)) := by
    have hop : IsOpen {x : ℝ | realPt x ∉ c.trace} :=
      hct.isClosed.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hop a (h3 a le_rfl)
    obtain ⟨p, h4, h5⟩ := exists_rat_btwn (max_lt ha0 (show a - δ < a by linarith))
    refine ⟨p, (le_max_left _ _).trans_lt h4, h5, disjoint_left.2 ?_⟩
    rintro _ hy ⟨x, hx, rfl⟩
    rcases le_or_gt a x with h6 | h6
    · exact h3 x h6 hy
    · refine hball (?_ : dist x a < δ) hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith [(le_max_right _ _).trans_lt h4, hx.1]
  have h₀ : (p : ℝ) < b + 1 := by linarith
  obtain ⟨s₀, hs₀, hcov⟩ := lens_cover hp0 h₀ hct h2.2.2.2 hp
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hs₀ zero_lt_one)
  have hr0 : (0 : ℝ) < r := (le_max_right _ _).trans_lt hr1
  refine h1 p r hp0 hpa hr0 hr2 fun y hy => ?_
  obtain ⟨x, hx, hn, he⟩ := hcov r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩ hr0 y hy
  exact ⟨x, ⟨hx, hn⟩, he⟩

end IGBlueprint.Lib.N77_3Fin.Sup
