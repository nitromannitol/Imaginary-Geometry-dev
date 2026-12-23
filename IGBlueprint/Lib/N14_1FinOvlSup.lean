import IGBlueprint.Lib.N14_1FinOvlDiv
import IGBlueprint.Lib.N14_1FinOvlCmp
import IGBlueprint.S11Tube
import IGBlueprint.Lib.N69_4FinUseWrd

/-!
# Node 14.1, the overlap: the support of a chord, and the right curve near a graph

`supp_all`: a chord of a legal word is close to each path in the open half-plane with positive probability (node 11.2 for a list of
small disks along the path, and `supp_step` for the marks at the origin). `near`: the same for the right curve given a graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N77_3Fin.Sup (Supp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {v w : Word}

theorem cum_bound (v : Word) (s : Side) (r : ℝ) : |v.cum s r| ≤ ∑ i : Fin (v.atSide s).length, |((v.atSide s).get i).2| := by
  show |∑ i : Fin (v.atSide s).length, if |((v.atSide s).get i).1| ≤ r then ((v.atSide s).get i).2 else 0| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem id_map (c : Curve) : c.map id = c := N1_1.map_id c

/-- **The support, no force at the origin.** -/
theorem supp_zero (hk : ordinary k) (hv : v.legal) (h0 : ∀ s, v.cum s 0 = 0) : Supp k v := by
  intro a ha ε hε
  set e₁ := ε / 2 with he₁
  have h1 : 0 < e₁ := by positivity
  set r₀ := e₁ / π / 4 with hr₀
  have h2 : 0 < e₁ / π := by positivity
  have hr : 0 < r₀ := by positivity
  obtain ⟨n, hn, hp⟩ := exists_disks a hr
  set p : ℕ → Sph := fun i => a.run ((i : ℝ) / n)
  set T : Tube := ⟨n, fun i => ball (p i) (2 * r₀)⟩ with hT
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set a₀ : ℕ → ℝ := fun i => (i : ℝ) / n with ha₀
  have hdiv : T.division a₀ := by
    refine ⟨by simp [ha₀], by show (n : ℝ) / n = 1; exact div_self hn'.ne', fun i _ => ?_⟩
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hn'.le
  -- the sums near the origin and far away
  have near0 : ∃ x₀ > 0, ∀ (s : Side) x, 0 ≤ x → x < x₀ → v.cum s x = 0 := by
    have h3 := (N5_3.eventually_cum v .left 0).and (N5_3.eventually_cum v .right 0)
    obtain ⟨x₀, hx₀, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h3
    refine ⟨x₀, hx₀, fun s x hx hx' => ?_⟩
    rcases hx.eq_or_lt with rfl | hx
    · exact h0 s
    · have h5 := h4 ⟨hx, hx'⟩
      cases s
      · exact h5.1.trans (h0 _)
      · exact h5.2.trans (h0 _)
  have far : ∃ X₀ > 0, ∀ (s : Side) x, X₀ ≤ x → v.cum s x = v.cum s X₀ := by
    obtain ⟨R₁, hR₁, h3⟩ := N69_4Use.cum_far v .left
    obtain ⟨R₂, hR₂, h4⟩ := N69_4Use.cum_far v .right
    refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, fun s x hx => ?_⟩
    cases s
    · exact h3 _ _ ((le_max_left _ _).trans hx) (le_max_left _ _)
    · exact h4 _ _ ((le_max_right _ _).trans hx) (le_max_right _ _)
  obtain ⟨x₀, hx₀, c0⟩ := near0
  obtain ⟨X₀, hX₀, c1⟩ := far
  set δ := min r₀ (min x₀ (1 / X₀)) with hδ
  have hδ0 : 0 < δ := lt_min hr (lt_min hx₀ (by positivity))
  set d : ChordData := ⟨v, id⟩ with hd
  set N := max n (max (v.atSide .left).length (v.atSide .right).length) with hN
  set B := max 1 (max (∑ i : Fin (v.atSide .left).length, |((v.atSide .left).get i).2|)
    (∑ i : Fin (v.atSide .right).length, |((v.atSide .right).get i).2|)) with hB
  obtain ⟨q, hq, H⟩ := IGBlueprint.n11_2 k δ B hk hδ0 (lt_max_of_lt_left one_pos) N (fun s => v.cum s X₀)
    fun s => hv.2 s _ hX₀.le
  have hgood : d.good := by
    refine ⟨N5_2.ready_of_legal hv, ?_, ?_⟩
    · show Extended id half (id '' half)
      rw [image_id]; exact N17_2Close.stripChart_id.1.1
    · show id '' half ⊆ half
      rw [image_id]
  have hbd : d.bounded N B := by
    intro s
    cases s
    · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        fun r _ => (cum_bound v .left r).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · exact ⟨(le_max_right _ _).trans (le_max_right _ _),
        fun r _ => (cum_bound v .right r).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hroom : T.room d (fun s => v.cum s X₀) δ := by
    refine ⟨1, one_pos, fun s x hx => ⟨fun h3 => c0 s x hx ?_, fun h3 => c1 s x ?_⟩, a, a₀, ha, hdiv, fun i hi z hz => ?_⟩
    · rw [mul_one] at h3; exact h3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · have h4 : δ ≤ 1 / X₀ := (min_le_right _ _).trans (min_le_right _ _)
      have h5 : 1 < 1 / X₀ * x := h3.trans_le (mul_le_mul_of_nonneg_right h4 hx)
      rw [one_div, inv_mul_eq_div, one_lt_div hX₀] at h5
      exact h5.le
    · rintro y ⟨hy, -⟩
      show dilation 1 y ∈ ball (p i) (2 * r₀)
      rw [N8_1Fin.dilation_one]
      have hI := N11_2FinSca.div_mem hdiv
      rw [N15_1.trace_part a (hI i (le_of_lt hi)).1 (hdiv.2.2 i hi) (hI (i + 1) hi).2] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have h4 := mem_ball.1 (hp i hi t ht)
      have h5 : sdist (a.run t) y < δ := hy
      have h6 := CurveBorel.dist_le_sdist (a.run t) y
      have h7 : δ ≤ r₀ := min_le_left _ _
      rw [dist_comm] at h6
      exact mem_ball.2 (by linarith [dist_triangle y (a.run t) (p i)])
  have key := H d T hgood hbd ⟨hn, fun i _ => isOpen_ball⟩ (le_max_left _ _) hroom
  intro hz
  refine absurd key (not_le.2 ?_)
  have hall : (chordal k v).restrict {c | c.finish = pole ∧ T.follows (c.map id)} = 0 := by
    refine Measure.restrict_eq_zero.2 (measure_mono_null (fun c hc => ?_) hz)
    obtain ⟨-, b, hb, h3⟩ := hc
    rw [id_map] at h3
    have hI := N11_2FinSca.div_mem hdiv
    have hI' := N11_2FinSca.div_mem hb
    refine lt_of_le_of_lt (fd_follow (n := n) (p := p) (r := 2 * r₀) hn h1 (by rw [hr₀]; linarith) hdiv.1 hdiv.2.1 hI hdiv.2.2
      hb.1 hb.2.1 hI' hb.2.2 (fun i hi t ht => ball_subset_ball (by linarith) (hp i hi t ht)) fun i hi t ht => ?_) (by rw [he₁]; linarith)
    refine h3 i hi ?_
    rw [N15_1.trace_part c (hI' i (le_of_lt hi)).1 (hb.2.2 i hi) (hI' (i + 1) hi).2]
    exact ⟨t, ht, rfl⟩
  show (inChart id ((chordal k v).restrict {c | c.finish = pole ∧ T.follows (c.map id)})).real univ < q
  rw [hall]
  simpa [inChart, Measure.real] using hq

/-- **The support of the chords of legal words.** -/
theorem supp_all : SuppAll := fun _ _ hk hv =>
  N77_3Fin.Sup.supp_step hk hv fun _ hu h0 _ => supp_zero hk hu h0

/-- **The right curve given a graph follows a graph below it.** -/
theorem near : Near := by
  intro k w hk hw h p hh hp hlt ε hε h0
  rw [lawR_eq] at h0
  have C := cfg_right (gph_lft hh)
  set Φ := betweenChart (gph h) (alongRay .right)
  obtain ⟨U, hU⟩ := C.strip
  have hl := (sw_spec hU C.wall hw).1
  have t := N3_2.ae_trace hk.1 hl.1
  have hE : N7_3Fin.Emb Φ := ⟨C.cont, C.inj, C.pole, C.up, C.cht.diff⟩
  have hm := gph_mid hp
  obtain ⟨b1, b2⟩ := (N13_1Fin.Fine.of_emb hE C.zero).lift_mid hm.2.1 (hm.1.1.trans C.zero.symm) (hm.1.2.1.trans C.pole.symm) (by
    rw [img_open hh C, gph_open hp.cont]
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨s, p s⟩, ⟨hp.pos s, hlt s⟩, rfl⟩)
  set b := (gph p).map (InverseOn Φ (closure half))
  obtain ⟨δ, hδ, h1⟩ := N77_3Fin.Sup.map_near C.cont b1.1.2.2 hε
  have hO : MeasurableSet {y : Curve | (gph p).fd y < ε} := by
    have e : {y : Curve | (gph p).fd y < ε} = ball (gph p) ε := by
      ext y; rw [mem_ball, dist_comm, CurveBorel.dist_eq_fd]; rfl
    rw [e]; exact isOpen_ball.measurableSet
  have h2 := (inChart_null C.cont t hO).1 h0
  refine supp_all k _ hk hl b b1 δ hδ (measure_mono_null (fun X hX => ?_) (measure_union_null (ae_iff.1 h2) (ae_iff.1 t)))
  by_cases hX' : X.trace ⊆ closure half
  · refine Or.inl (not_not.2 ?_)
    have h3 := h1 X hX' hX
    rw [b2] at h3; exact h3
  · exact Or.inr hX'

end IGBlueprint.Lib.N14_1FinOvl
