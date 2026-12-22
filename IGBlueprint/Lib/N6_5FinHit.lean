import IGBlueprint.Lib.N6_5FinShare

/-!
# Node 6.5: contacts of the resampled curve with the near shore

Beside the holder `c` on the side `τ` the resampled curve can meet the opposite shore only at
points of `c`.
* `far_contact`: such a point is a point of the holder;
* `hit_pos`, `hit_le`: visits of a compact set `J` of the opposite shore through one disk;
* `late_disk`: if the holder has late contacts with its shore and the resampled curve has late
  contacts with the opposite shore, then one late disk already gives a visit of a compact interval
  `J` with positive probability, the visits of `J` by the holder being on the arc of that disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {τ : Side} {c : Curve} (hc : Good c) {Y : Disks τ c → Curve}
  (hY : ∀ i, Piece c i (Y i)) {J : Set Sph}

/-- A compact interval of the shore. -/
def bar (σ : Side) (x y : ℝ) : Set Sph := (fun r : ℝ => realPt (σ.sign * r)) '' Icc x y

theorem continuous_real : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_bar (σ : Side) (x y : ℝ) : IsClosed (bar σ x y) :=
  (isCompact_Icc.image (continuous_real.comp (continuous_const.mul continuous_id))).isClosed

theorem pole_bar (σ : Side) (x y : ℝ) : pole ∉ bar σ x y := by
  rintro ⟨r, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem bar_shore {σ : Side} {x y : ℝ} (hx : 0 < x) : bar σ x y ⊆ shore σ := by
  rintro _ ⟨r, hr, rfl⟩
  refine subset_closure ⟨σ.sign * r, ?_, rfl⟩
  show 0 < σ.sign * (σ.sign * r)
  rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
  exact hx.trans_le hr.1

include hY in
/-- A visit of the opposite shore inside a disk is on the arc of the holder. -/
theorem opp_visit {i : Disks τ c} {t : ℝ}
    (ht : t ∈ Icc (representative i).first (representative i).last)
    (h : pasteRun hc Y t ∈ shore τ.opp) (h0 : 0 < (representative i).first)
    (h1 : (representative i).last < 1) :
    ∃ s ∈ Ioo (representative i).first (representative i).last, c.run s = pasteRun hc Y t := by
  have hcl : pasteRun hc Y t ∈ closure (onSphere i.val) :=
    (hY i).2.2.2 ((trace_piece hc hY i) ▸ mem_image_of_mem _ ht)
  obtain ⟨hp, hs, hd⟩ := rep_info i
  rw [← hd] at hcl
  have hends := left_contacts hp hs
  rcases N6_6Region.closed_cases hp hcl with h2 | h2 | ⟨s, hs', he⟩
  · exact absurd ((N6_6Region.dom_in hp h2).1) (disjoint_left.1 shore_half h)
  · exfalso
    obtain ⟨x, hx, hxe⟩ := hp.2.2.2.2.2.1 h2
    rw [hs] at hx
    have hsg : τ.opp.sign = -τ.sign := by cases τ <;> simp [Side.opp, Side.sign]
    have hx' : 0 < τ.sign * x := hx
    rcases shore_cases h with e | ⟨y, hy, e⟩
    · exact OnePoint.coe_ne_infty _ (hxe.trans e)
    · have : x = y := Complex.ofReal_injective (OnePoint.coe_injective (hxe.trans e))
      subst this
      rw [hsg] at hy
      linarith
  · refine ⟨s, ⟨lt_of_le_of_ne hs'.1 fun hse => ?_, lt_of_le_of_ne hs'.2 fun hse => ?_⟩, he⟩
    · subst hse
      exact contact_far hc hends.1 h0 (hp.2.1.trans h1) (he ▸ h)
    · subst hse
      exact contact_far hc hends.2 (h0.trans hp.2.1) h1 (he ▸ h)

/-- **The resampled curve meets the opposite shore on the holder only.** -/
theorem opp_trace {z : Sph} (hz : z ∈ (pastedPath hc hY).trace) (h : z ∈ shore τ.opp) :
    z ∈ c.trace := by
  rw [pasted_trace] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rcases time_cases (σ := τ) hc ht with hct | ⟨i, hi⟩
  · rw [paste_contact hc hct]; exact mem_trace_of ht
  · have hcl : pasteRun hc Y t ∈ closure (onSphere i.val) :=
      (hY i).2.2.2 ((trace_piece hc hY i) ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hi))
    obtain ⟨hp, hs, hd⟩ := rep_info i
    rw [← hd] at hcl
    rcases N6_6Region.closed_cases hp hcl with h2 | h2 | ⟨s, hs', he⟩
    · exact absurd ((N6_6Region.dom_in hp h2).1) (disjoint_left.1 shore_half h)
    · exfalso
      obtain ⟨x, hx, hxe⟩ := hp.2.2.2.2.2.1 h2
      rw [hs] at hx
      have hsg : τ.opp.sign = -τ.sign := by cases τ <;> simp [Side.opp, Side.sign]
      have hx' : 0 < τ.sign * x := hx
      rcases shore_cases h with e | ⟨y, hy, e⟩
      · exact OnePoint.coe_ne_infty _ (hxe.trans e)
      · have : x = y := Complex.ofReal_injective (OnePoint.coe_injective (hxe.trans e))
        subst this
        rw [hsg] at hy
        linarith
    · rw [← he]
      exact mem_trace_of ⟨hp.1.trans hs'.1, hs'.2.trans hp.2.2.1⟩

theorem hits_iff {X : Curve} (hX : X.finish = pole) (hJ : IsClosed J) (hp : pole ∉ J) :
    X.firstTime J < 1 ↔ ¬Disjoint X.trace J := by
  constructor
  · intro h
    exact not_disjoint_iff.2 ⟨_, mem_trace_of (ft_mem J X), first_spec hJ h⟩
  · intro h
    obtain ⟨_, ⟨t, ht, rfl⟩, hJt⟩ := not_disjoint_iff.1 h
    refine (first_le ht hJt).trans_lt (lt_of_le_of_ne ht.2 fun he => hp ?_)
    rw [he] at hJt
    rwa [show X.run 1 = pole from hX] at hJt

theorem pasted_finish : (pastedPath hc hY).finish = pole := (pasted_chord hc hY).2.1

/-- A visit by the piece is a visit. -/
theorem piece_hits (hJ : IsClosed J) (hp : pole ∉ J) {i : Disks τ c}
    (h : ¬Disjoint (Y i).trace J) : (pastedPath hc hY).firstTime J < 1 := by
  rw [hits_iff (pasted_finish hc hY) hJ hp]
  refine fun hd => h (hd.mono_left ?_)
  rw [pasted_trace, trace_piece hc hY i]
  exact image_mono (Icc_subset_Icc (rep_mem i).1.1 (rep_mem i).2.1.2)

/-- A visit is made by the piece, if the holder visits `J` on its arc only. -/
theorem hits_piece (hJ : IsClosed J) (hp : pole ∉ J) (hJs : J ⊆ shore τ.opp) {i : Disks τ c}
    (hi : ∀ t ∈ I, c.run t ∈ J → t ∈ Ioo (representative i).first (representative i).last)
    (h : (pastedPath hc hY).firstTime J < 1) : ¬Disjoint (Y i).trace J := by
  obtain ⟨z, hz, hzJ⟩ := not_disjoint_iff.1 ((hits_iff (pasted_finish hc hY) hJ hp).1 h)
  have hzc := opp_trace hc hY hz (hJs hzJ)
  obtain ⟨s, hs, rfl⟩ := hzc
  have hsi := hi s hs hzJ
  rw [pasted_trace] at hz
  obtain ⟨t, ht, he⟩ := hz
  refine not_disjoint_iff.2 ⟨c.run s, ?_, hzJ⟩
  rw [trace_piece hc hY i, ← he]
  refine mem_image_of_mem _ ?_
  obtain ⟨hpi, hsi', hd⟩ := rep_info i
  rcases time_cases (σ := τ) hc ht with hct | ⟨j, hj⟩
  · rw [paste_contact hc hct] at he
    rw [hc.1 ht hs he]
    exact Ioo_subset_Icc_self hsi
  · have hcl : pasteRun hc Y t ∈ closure (onSphere j.val) :=
      (hY j).2.2.2 ((trace_piece hc hY j) ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hj))
    rw [he, ← (rep_info j).2.2] at hcl
    have hsj := (N6_6Region.run_mem (rep_info j).1 hc.1 hs).1 hcl
    have hij : j = i := by
      -- the arcs overlap
      have hne : ∃ r, r ∈ Ioo (representative j).first (representative j).last ∧
          r ∈ Ioo (representative i).first (representative i).last := by
        have hj3 := (rep_mem j).2.2
        rcases eq_or_lt_of_le hsj.1 with e | e
        · obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min hsi.2 (e ▸ hj3))
          exact ⟨r, ⟨e ▸ hr1, hr2.trans_le (min_le_right _ _)⟩, hsi.1.trans hr1,
            hr2.trans_le (min_le_left _ _)⟩
        · obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hsi.1 e)
          exact ⟨r, ⟨(le_max_right _ _).trans_lt hr1, hr2.trans_le hsj.2⟩,
            (le_max_left _ _).trans_lt hr1, hr2.trans hsi.2⟩
      obtain ⟨r, hr1, hr2⟩ := hne
      exact disk_eq hc hr1 hr2
    rw [← hij]
    exact Ioo_subset_Icc_self hj

variable {k b : ℝ} {w : Word}

theorem measurableSet_hits (hJ : IsClosed J) : MeasurableSet {x : Curve | x.firstTime J < 1} :=
  measurableSet_lt (N2_9.measurable_firstTime hJ) measurable_const

theorem measurableSet_meets (hJ : IsClosed J) :
    MeasurableSet {ζ : Curve | ¬Disjoint ζ.trace J} := (N6_3Fin.measurableSet_miss hJ).compl

theorem hit_pos (hk : ordinary k) (hw : w.legal) (hb : -2 < b) (hJ : IsClosed J) (hp : pole ∉ J)
    {i : Disks τ c} (h : 0 < armLaw k w b i {ζ | ¬Disjoint ζ.trace J}) :
    0 < N5_3Fin.resample k w b τ hc {x | x.firstTime J < 1} := by
  have := countable_disks (σ := τ) hc
  have : ∀ i : Disks τ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  rw [N5_3Fin.resample, Measure.map_apply (measurable_glue hc) (measurableSet_hits hJ)]
  have hev : armProd k w b τ c {Y | ¬Disjoint (Y i).trace J} =
      armLaw k w b i {ζ | ¬Disjoint ζ.trace J} := by
    rw [← Measure.infinitePi_map_eval (armLaw (c := c) (σ := τ) k w b) i,
      Measure.map_apply (measurable_pi_apply i) (measurableSet_meets hJ)]
    rfl
  rw [← hev] at h
  refine h.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_pieces hk hc hw hb] with Y hY h1
  show (glue hc Y).firstTime J < 1
  rw [glue_eq hc hY]
  exact piece_hits hc hY hJ hp h1

theorem hit_le (hk : ordinary k) (hw : w.legal) (hb : -2 < b) (hJ : IsClosed J) (hp : pole ∉ J)
    (hJs : J ⊆ shore τ.opp) {i : Disks τ c}
    (hi : ∀ t ∈ I, c.run t ∈ J → t ∈ Ioo (representative i).first (representative i).last)
    (h : 0 < N5_3Fin.resample k w b τ hc {x | x.firstTime J < 1}) :
    0 < armLaw k w b i {ζ | ¬Disjoint ζ.trace J} := by
  have := countable_disks (σ := τ) hc
  have : ∀ i : Disks τ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  rw [N5_3Fin.resample, Measure.map_apply (measurable_glue hc) (measurableSet_hits hJ)] at h
  have hev : armProd k w b τ c {Y | ¬Disjoint (Y i).trace J} =
      armLaw k w b i {ζ | ¬Disjoint ζ.trace J} := by
    rw [← Measure.infinitePi_map_eval (armLaw (c := c) (σ := τ) k w b) i,
      Measure.map_apply (measurable_pi_apply i) (measurableSet_meets hJ)]
    rfl
  rw [← hev]
  refine h.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_pieces hk hc hw hb] with Y hY h1
  have h1' : (glue hc Y).firstTime J < 1 := h1
  rw [glue_eq hc hY] at h1'
  exact hits_piece hc hY hJ hp hJs hi h1'

end IGBlueprint.Lib.N6_5Fin
