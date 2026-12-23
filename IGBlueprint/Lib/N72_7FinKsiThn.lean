import IGBlueprint.Lib.N72_7FinFsiMis
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.N47_3FinOne

/-!
# Node 72.7, `SideP`: a walk from a tip contains no segment of a line on which it is alive

`run_thin`: a program of one turn, started at the tip of a slit, does not contain a segment of the open set `J` of the original line, if the reading of the turn on `J` is above `-2`.
A strand is not on the line in a whole interval of time (`N38_3Fin.off_real`), and a walk along the line has a reading at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N72_7Fin.Fot.Mis (cum_read real_tendsto fin_over)

variable {k l : ℝ} {b : Steps} {i : BoundaryTurn} {u : BoundaryPlan} {c : Outward} {f : SphereMap} {q : Curve} {w : Word} {s : Side} {x y : ℝ} {J : Set ℝ}

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- `A` contains no segment of `J`. -/
def Thin (J : Set ℝ) (A : Set Sph) : Prop := ∀ p r : ℝ, p < r → Icc p r ⊆ J → ¬ realPt '' Icc p r ⊆ A

/-- A segment in a closed set and another set: a smaller segment is off the first one. -/
theorem shrink {A : Set Sph} (hA : IsClosed A) {p r : ℝ} (hpr : p < r) (h : ¬ realPt '' Icc p r ⊆ A) : ∃ p' r', p < p' ∧ p' < r' ∧ r' < r ∧ ∀ y ∈ Icc p' r', realPt y ∉ A := by
  have h1 : IsOpen {y : ℝ | realPt y ∉ A} := hA.isOpen_compl.preimage realPt_cont
  have h2 : ∃ y ∈ Icc p r, realPt y ∉ A := by
    by_contra! hn
    exact h (by rintro _ ⟨y, hy, rfl⟩; exact hn y hy)
  obtain ⟨y, hy, hyA⟩ := h2
  have h3 : y ∈ closure (Ioo p r) := by rw [closure_Ioo hpr.ne]; exact hy
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h3 _ h1 hyA
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (h1.inter isOpen_Ioo) z ⟨hz, hz'⟩
  have h4 : ∀ t ∈ Icc (z - ε / 2) (z + ε / 2), t ∈ {y : ℝ | realPt y ∉ A} ∩ Ioo p r := fun t ht => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  exact ⟨z - ε / 2, z + ε / 2, (h4 _ ⟨le_rfl, by linarith⟩).2.1, by linarith, (h4 _ ⟨by linarith, le_rfl⟩).2.2, fun t ht => (h4 t ht).1⟩

theorem thin_sub {A B : Set Sph} (h : Thin J B) (hAB : A ⊆ B) : Thin J A := fun p r hpr hJ hs => h p r hpr hJ (hs.trans hAB)

/-- A set which is a finite union with a closed set. -/
theorem thin_union {A B : Set Sph} (hA : IsClosed A) (h : Thin J A) (h' : ∀ p r : ℝ, p < r → Icc p r ⊆ J → (∀ y ∈ Icc p r, realPt y ∉ A) → ¬ realPt '' Icc p r ⊆ B) :
    Thin J (A ∪ B) := fun p r hpr hJ hs => by
  obtain ⟨p', r', h1, h2, h3, h4⟩ := shrink hA hpr (h p r hpr hJ)
  have h5 : Icc p' r' ⊆ Icc p r := Icc_subset_Icc h1.le h3.le
  exact h' p' r' h2 (h5.trans hJ) h4 (by rintro _ ⟨y, hy, rfl⟩; exact (hs ⟨y, h5 hy, rfl⟩).resolve_left (h4 y hy))

/-- A compact set of times which is carried one-to-one onto a segment contains an interval. -/
theorem times {φ : ℝ → Sph} {S : Set ℝ} (hS : IsCompact S) (hφ : ContinuousOn φ S) (hi : InjOn φ S) {p r : ℝ} (hpr : p < r) (h : φ '' S = realPt '' Icc p r) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have h1 : Continuous fun t : S => φ t := continuousOn_iff_continuous_domRestrict.1 hφ
  have h2 := (h1.isClosedEmbedding fun a b e => Subtype.ext (hi a.2 b.2 e)).isInducing
  have h3 : IsPreconnected (univ : Set S) := by
    rw [← h2.isPreconnected_image, image_univ]
    have : range (fun t : S => φ t) = φ '' S := by rw [image_eq_range]
    rw [this, h]
    exact isPreconnected_Icc.image _ realPt_cont.continuousOn
  have h4 : IsPreconnected S := by
    have := h3.image _ (continuous_subtype_val (p := (· ∈ S))).continuousOn
    rwa [image_univ, Subtype.range_coe] at this
  obtain ⟨a, ha, ea⟩ : realPt p ∈ φ '' S := h ▸ ⟨p, ⟨le_rfl, hpr.le⟩, rfl⟩
  obtain ⟨b, hb, eb⟩ : realPt r ∈ φ '' S := h ▸ ⟨r, ⟨hpr.le, le_rfl⟩, rfl⟩
  have hab : a ≠ b := fun e => hpr.ne (realPt_inj (ea.symm.trans (e ▸ eb)))
  rcases lt_or_gt_of_ne hab with h5 | h5
  · exact ⟨a, b, h5, h4.ordConnected.out ha hb⟩
  · exact ⟨b, a, h5, h4.ordConnected.out hb ha⟩

/-- Two exposed real points with the same image are equal. -/
theorem vis_inj (h : Geo f q) {x x' y : ℝ} (hx : x ≠ 0) (hx' : x' ≠ 0) (e : f (realPt x) = realPt y) (e' : f (realPt x') = realPt y) (hq : realPt y ∉ q.trace) : x = x' := by
  obtain ⟨s, hs⟩ := exists_side hx
  obtain ⟨s', hs'⟩ := exists_side hx'
  have h1 : y ∈ s.ray := by
    rcases h.bd s x hs with h1 | ⟨z, hz, h1⟩
    · exact absurd (e ▸ h1) hq
    · rwa [realPt_inj (e.symm.trans h1)]
  have h2 : y ∈ s'.ray := by
    rcases h.bd s' x' hs' with h1 | ⟨z, hz, h1⟩
    · exact absurd (e' ▸ h1) hq
    · rwa [realPt_inj (e'.symm.trans h1)]
  obtain rfl := side_unique h1 h2
  have key : ∀ {a b : ℝ}, a ∈ s.ray → f (realPt a) = realPt y → f (realPt b) = realPt y → ¬ s.sign * a < s.sign * b := fun ha ea eb hlt => by
    obtain ⟨y', h3, -, h4⟩ := h.mono s _ ha _ hlt y ea hq
    rw [realPt_inj (eb.symm.trans h3)] at h4
    exact lt_irrefl _ h4
  have h3 : s.sign * x = s.sign * x' := le_antisymm (not_lt.1 (key hs' e' e)) (not_lt.1 (key hs e e'))
  exact mul_left_cancel₀ (sign_ne s) h3

/-- **A strand up to a finite time contains no exposed segment.** -/
theorem strand_thin (hk : 0 < k) (h : Fit k b u f q w l) (hi : i ∈ u) {a : Stage} (hg : StrandOK k (turnW k w (i.θ - l)) a) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) :
    Thin univ (f '' ((fun r : ℝ≥0 => pt (a.η r)) '' Icc 0 T)) := by
  intro p r hpr _ hs
  have hsub : ∀ t : ℝ≥0, t ≤ T → pt (a.η t) ∈ closure half := fun t ht => (N47_3Fin.seg_sub hg.reg hT) (mem_segment hg.reg T ht)
  -- without the image of the tip
  obtain ⟨p', r', h1, h2, h3, h4⟩ := shrink (isClosed_singleton (x := f (pt 0))) hpr fun h => by
    have e1 : realPt p = f (pt 0) := h ⟨p, ⟨le_rfl, hpr.le⟩, rfl⟩
    have e2 : realPt r = f (pt 0) := h ⟨r, ⟨hpr.le, le_rfl⟩, rfl⟩
    exact hpr.ne (realPt_inj (e1.trans e2.symm))
  set φ : ℝ → Sph := fun t => f (pt (a.η t.toNNReal)) with hφd
  have hηc : Continuous fun t : ℝ => pt (a.η t.toNNReal) := OnePoint.continuous_coe.comp (hg.reg.cont.comp continuous_real_toNNReal)
  have hm : ∀ t ∈ Icc (0 : ℝ) T, t.toNNReal ≤ T := fun t ht => Real.toNNReal_le_iff_le_coe.2 ht.2
  have hφ : ContinuousOn φ (Icc 0 T) := h.geo.cont.comp hηc.continuousOn fun t ht => hsub _ (hm t ht)
  have hcl : IsClosed (realPt '' Icc p' r') := (isCompact_Icc.image realPt_cont).isClosed
  set S : Set ℝ := Icc (0 : ℝ) T ∩ φ ⁻¹' (realPt '' Icc p' r') with hSd
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc hcl) inter_subset_left
  -- the points of these times
  have hpt : ∀ t ∈ S, ∃ x y : ℝ, x ≠ 0 ∧ y ∈ Icc p' r' ∧ a.η t.toNNReal = (x : ℂ) ∧ f (realPt x) = realPt y ∧ φ t = realPt y ∧ realPt y ∉ q.trace := by
    rintro t ⟨ht, y, hy, e⟩
    have h5 : pt (a.η t.toNNReal) ∉ half := fun h5 => realPt_not_half y (e ▸ (h.geo.up h5).1)
    rcases closed_cases (hsub _ (hm t ht)) with h6 | h6 | ⟨x, h6⟩
    · exact absurd h6 h5
    · exact absurd h6 (OnePoint.coe_ne_infty _)
    · have h7 : a.η t.toNNReal = (x : ℂ) := OnePoint.coe_injective h6
      have h8 : f (realPt x) = realPt y := by rw [e]; show f (realPt x) = f (pt (a.η t.toNNReal)); rw [h7]; rfl
      have hx : x ≠ 0 := by
        rintro rfl
        rw [realPt_zero] at h8
        exact h4 y hy h8.symm
      obtain ⟨s, hxs⟩ := exists_side hx
      have h9 := h.exp_strand hk hi hg ((ENNReal.coe_le_coe.2 (hm t ht)).trans hT) hxs h7
      exact ⟨x, y, hx, hy, h7, h8, e.symm, h8 ▸ h9⟩
  have hinj : InjOn φ S := fun t ht t' ht' e => by
    obtain ⟨x, y, x0, -, e1, e2, e3, hv⟩ := hpt t ht
    obtain ⟨x', y', x0', -, e1', e2', e3', -⟩ := hpt t' ht'
    have hy : y = y' := realPt_inj (e3.symm.trans (e.trans e3'))
    subst hy
    have h5 := vis_inj h.geo x0 x0' e2 e2' hv
    have h6 := hg.reg.inj (show ((t.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 (hm t ht.1)).trans hT)
      (show ((t'.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 (hm t' ht'.1)).trans hT) (by rw [e1, e1', h5])
    have h7 := congrArg NNReal.toReal h6
    rwa [Real.coe_toNNReal _ ht.1.1, Real.coe_toNNReal _ ht'.1.1] at h7
  have himg : φ '' S = realPt '' Icc p' r' := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hs ⟨y, ⟨h1.le.trans hy.1, hy.2.trans h3.le⟩, rfl⟩
    have e' : φ (t : ℝ) = realPt y := by show f (pt (a.η (t : ℝ).toNNReal)) = _; rw [Real.toNNReal_coe]; exact e
    exact ⟨t, ⟨⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht.2⟩, by rw [mem_preimage, e']; exact ⟨y, hy, rfl⟩⟩, e'⟩
  obtain ⟨t₁, t₂, h5, h6⟩ := times hS (hφ.mono inter_subset_left) hinj h2 himg
  have h7 := (h6 ⟨le_rfl, h5.le⟩).1
  have h8 := (h6 ⟨h5.le, le_rfl⟩).1
  have h9 : (t₂.toNNReal : ℝ) = t₂ := Real.coe_toNNReal _ h8.1
  obtain ⟨a', ha', -, hη', -⟩ := hg.reg.exists_fine (t := t₂.toNNReal) (Real.toNNReal_pos.2 (h7.1.trans_lt h5)) ((ENNReal.coe_le_coe.2 (hm _ h8)).trans hT)
  obtain ⟨hgg, hl, hW, hW0⟩ := ha'.good
  have hgen := hgg.1
  rw [hl] at hgen
  obtain ⟨v, hv, h10⟩ := N38_3Fin.off_real hW.1 hW0 hgen ((Real.toNNReal_lt_toNNReal_iff (h7.1.trans_lt h5)).2 h5)
  have hv1 : t₁ ≤ v := Real.toNNReal_le_iff_le_coe.1 hv.1.le
  have hv2 : (v : ℝ) ≤ t₂ := by rw [← h9]; exact NNReal.coe_le_coe.2 hv.2.le
  obtain ⟨x, y, -, -, e1, -⟩ := hpt v (h6 ⟨hv1, hv2⟩)
  rw [Real.toNNReal_coe] at e1
  rw [hη' v hv.2.le, e1, Complex.ofReal_im] at h10
  exact lt_irrefl _ h10

/-- **A strand contains no exposed segment**, also if it has no end. -/
theorem path_thin (hk : 0 < k) (h : Fit k b u f q w l) (hi : i ∈ u) {a : Stage} (hg : StrandOK k (turnW k w (i.θ - l)) a) (hl : a.life = ⊤) :
    Thin univ (f '' a.path.trace) := by
  intro p r hpr _ hs
  set A : ℕ → Set Sph := fun N => f '' ((fun r : ℝ≥0 => pt (a.η r)) '' Icc 0 (N : ℝ≥0)) with hA
  have hT : ∀ N : ℕ, (((N : ℝ≥0)) : ℝ≥0∞) ≤ a.life := fun N => by rw [hl]; exact le_top
  have hAc : ∀ N, IsClosed (A N) := fun N => by
    refine IsCompact.isClosed ?_
    rw [hA]
    show IsCompact (f '' _)
    refine (isCompact_Icc.image (OnePoint.continuous_coe.comp hg.reg.cont)).image_of_continuousOn (h.geo.cont.mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact (N47_3Fin.seg_sub hg.reg (hT N)) (mem_segment hg.reg _ ht.2)
  set B : ℕ → Set ℝ := fun N => {y | realPt y ∈ A N} ∪ (Iic p ∪ Ici r) with hB
  have h1 : ∀ N, IsClosed (B N) := fun N => ((hAc N).preimage realPt_cont).union (isClosed_Iic.union isClosed_Ici)
  have h2 : ⋃ N, B N = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ Ioo p r
    · obtain ⟨z, hz, e⟩ := hs ⟨y, Ioo_subset_Icc_self hy, rfl⟩
      rcases path_pt hg.reg.gen hl hz with h3 | ⟨t, h3⟩
      · rw [h3, h.geo.inf] at e; exact absurd e.symm (realPt_ne_pole y)
      · obtain ⟨N, hN⟩ := exists_nat_ge t
        exact mem_iUnion.2 ⟨N, Or.inl ⟨z, ⟨t, ⟨zero_le, hN⟩, h3.symm⟩, e⟩⟩
    · refine mem_iUnion.2 ⟨0, Or.inr ?_⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
      exact hy
  obtain ⟨y, hy, hy'⟩ := (dense_iUnion_interior_of_closed h1 h2).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hpr)
  obtain ⟨N, hN⟩ := mem_iUnion.1 hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) y ⟨hN, hy'⟩
  refine strand_thin hk h hi hg (hT N) (y - ε / 2) (y + ε / 2) (by linarith) (subset_univ _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h3, h4⟩ := hb (show z ∈ Metric.ball y ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  exact (interior_subset h3).resolve_right fun h5 => h5.elim (fun h6 => absurd h4.1 (not_lt.2 h6)) fun h6 => absurd h4.2 (not_lt.2 h6)

/-- The turn `θ` has a reading above `-2` on `J`. -/
def Low (k : ℝ) (b : Steps) (θ : ℝ) (J : Set ℝ) : Prop := ∀ s : Side, ∀ y ∈ s.ray, y ∈ J → y ∉ b.changes → -2 < b.reading k θ s y

/-- A point of a dead side, up to the first site, is off `J`. -/
theorem dead_off (hk : 0 < k) (hb : b.valid) (hJ : IsOpen J) (hB : Low k b i.θ J) (h : Fit k b u f q w l) (hi : i ∈ u)
    (hcum : (turnW k w (i.θ - l)).cum s 0 ≤ -2) (hx : x ∈ s.ray) (hfree : ∀ z ∈ (turnW k w (i.θ - l)).sites s, z ∈ s.ray → s.sign * x ≤ s.sign * z)
    (e : f (realPt x) = realPt y) : y ∉ J := by
  intro hyJ
  have hv := turnW_ordered (k := k) h.ord (i.θ - l)
  obtain ⟨⟨x', hx', hlt, hn, h4⟩, -⟩ := exists_near hx ((fin_over h.geo b).union (N7_1H.finite_marks w)) ((real_tendsto h.geo e).eventually (hJ.mem_nhds hyJ))
  rw [mem_union, not_or] at hn
  have hq' := h.exp_walk hk hi hcum hx' fun z hz hz' => hlt.le.trans (hfree z hz hz')
  rcases h.geo.bd s x' hx' with h5 | ⟨y', hy', h5⟩
  · exact hq' h5
  rw [h5] at hq' h4
  have h9 : y' ∉ b.changes := fun hc => hn.1 ⟨⟨s, hx'⟩, y', hc, h5, hq'⟩
  have h10 := hB s y' hy' h4 h9
  rw [← cum_read hk hb h hx' hn.2 h5 hq' h9, cum_first hv hx' fun z hz hz' => hlt.trans_le (hfree z hz hz')] at h10
  linarith

end IGBlueprint.Lib.N72_7Fin.Ksi
