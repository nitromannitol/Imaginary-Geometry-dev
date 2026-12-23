import IGBlueprint.Lib.N79_1RulEdmInn

/-!
# `EdgeMeanStep`: almost every field has `Fit`

`ae_fit`: the facts of `Fit` hold for the field of the strip read in a half disc. Each is shown for the half-plane field and moved by `edge_transfer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Edm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Cov (Good line_facts)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn line_geom edge_transfer CoverAt)
open IGBlueprint.Lib.N79_1Pos (discRay time_in subarc_eq)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool} {c ε y : ℝ}

/-- The end of the line inside the half disc is at a point where the line can not go on; the other contacts are at good points. -/
theorem ae_ends (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
    ((lineIn p I j c ε y (restrictField (halfDisc c ε) g)).run 1 ∈ halfD c ε → ∃ Y : ℝ,
      (lineIn p I j c ε y (restrictField (halfDisc c ε) g)).run 1 = pt (Y : ℂ) ∧ ¬ Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y) ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (lineIn p I j c ε y (restrictField (halfDisc c ε) g)).run τ = pt (Y : ℂ) →
      Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y := by
  have hb := (edgeSteps_spec p I c ε).1
  obtain ⟨_, _, _, h1⟩ := line_facts hp.1 hb hW
  filter_upwards [(lineIn_spec hp hy hW).2, h1, line_geom hp.1 hb hW, N79_1Fed.contact_good hp.1 hb hW] with g g3 g5 g6 g8
  set L := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p j) g with hL
  have hT := N37_3.firstTime_mem L (halfD c ε)ᶜ
  rw [g3]
  refine ⟨fun hm => ?_, fun τ hτ Y e => ?_⟩
  · obtain ⟨-, -, -, h2, -⟩ := g5
    have h3 := N79_1Fed.exit_end g6.2.2 hm
    have h4 : (L.through (halfD c ε)ᶜ).run 1 = L.run 1 :=
      (N1_1.part_run L hT (s := 1) ⟨zero_le_one, le_rfl⟩).trans (by rw [h3, mul_one])
    rw [h4] at hm ⊢
    rcases h2 with h2 | h2
    · obtain ⟨z, -, e⟩ := hm
      exact absurd (e.trans h2) (OnePoint.coe_ne_infty _)
    · exact h2
  · have h4 := N1_1.part_run L hT (s := τ) ⟨hτ.1.le, hτ.2.le⟩
    have hpos : 0 < L.firstTime (halfD c ε)ᶜ := N79Edges.firstTime_pos g6.2.1 g6.2.2 (N79_1Clo.neg_near hy)
    exact g8 _ ⟨mul_pos hpos hτ.1, (mul_lt_of_lt_one_right hpos hτ.2).trans_le hT.2⟩ Y (h4.symm.trans e)

/-- The pieces of the line in the open half-plane. -/
def Inner (p : PairParameters) (j : Bool) (c ε : ℝ) (L : Curve) (K : Fld (halfDisc c ε)) : Prop :=
  ∀ τ ∈ Ioo (0:ℝ) 1, ∀ (v : ℂ) (r : ℝ), 0 < r → 0 < v.im → L.run τ = pt v →
    ∃ (d : ℂ × ℂ × ℚ × ℚ × ℚ) (u u' a b : ℝ), 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ OkRay c ε d ∧ 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
      closedBall d.1 (d.2.2.2.2 : ℝ) ⊆ ball v r ∧ (rayAt p j d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 K).part u u' = L.part a b

theorem ae_innerIn (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I j c ε y).ready) : ∀ᵐ g ∂(I.edgeSteps p c ε).law,
    Inner p j c ε (lineIn p I j c ε y (restrictField (halfDisc c ε) g)) (restrictField (halfDisc c ε) g) := by
  have hb := (edgeSteps_spec p I c ε).1
  obtain ⟨z, hz, hzr⟩ := N79_1Clo.exists_rat_dense hWin N43_1Fin.half_greenian.1.1
  filter_upwards [(lineIn_spec hp hy hW).2, line_geom hp.1 hb hW, ae_lineIn hp hy hW, ae_inner hp.1 hb hW hz] with g g1 g2 g3 g4
  intro τ hτ v r hr hv e
  set M := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p j) g with hM
  set L := lineIn p I j c ε y (restrictField (halfDisc c ε) g) with hL
  have hLM : (L.part 0 1).subarc M := by
    rw [N1_1.part_zero_one, g1]
    exact N63_1Fin.subarc_of_prefix ⟨_, N37_3.firstTime_mem M _, rfl⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := time_in g3.simple g2.1 le_rfl hτ.1 hτ.2 le_rfl hLM
  have hvm : v ∈ points (halfDisc c ε) := by
    obtain ⟨w, hw, e'⟩ := g3.live τ ⟨hτ.1.le, hτ.2⟩
    obtain rfl : w = v := OnePoint.coe_injective (e'.trans e)
    rw [N79_1Clo.points_half]; exact ⟨hv, hw.2⟩
  obtain ⟨i, a, δ, η, e₁, h1, h2, h3, h4, h5, x, x', k1, k2, k3, k4, k5⟩ := g4 g2.1 σ hσ (points (halfDisc c ε) ∩ ball v r)
    ((halfDisc c ε).isOpen.inter isOpen_ball) (inter_subset_left.trans (N79_1Clo.halfDisc_le c ε)) v ⟨hvm, mem_ball_self hr⟩ (hrun.trans e)
  obtain ⟨a₁, b₁, l1, l2, l3, l4, l5⟩ := hback x x' k1 k2 k3 k4
  have h6 := N63_1Fin.subarc_trans l5 k5
  have h7 : ball a (η:ℝ) ⊆ points (halfDisc c ε) :=
    ((ball_subset_ball h4.le).trans ball_subset_closedBall).trans (h5.trans inter_subset_left)
  rw [← rayAt_restrict h7] at h6
  obtain ⟨u, u', m1, m2, m3, m4⟩ := subarc_eq g3.simple l1 (l2.trans l3) l4 h6
  exact ⟨(a, z i, δ, η, e₁), u, u', a₁, b₁, l1, l2, l3, l4, ⟨h1, hzr i, h2, h3, h4, h5.trans inter_subset_left⟩, m1, m2, m3,
    h5.trans inter_subset_right, m4⟩

/-- Two disc rays of the half disc do not branch. -/
def RaysApart (p : PairParameters) (j : Bool) (c ε : ℝ) (K : Fld (halfDisc c ε)) : Prop :=
  ∀ d d' : ℂ × ℂ × ℚ × ℚ × ℚ, OkRay c ε d → OkRay c ε d' → ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
    ((rayAt p j d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 K).part u v).Simple →
      ((rayAt p j d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 K).part u' v').Simple →
        NoBranch ((rayAt p j d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 K).part u v)
          ((rayAt p j d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 K).part u' v')

theorem ae_raysApart (hp : p.good) : ∀ᵐ g ∂(I.edgeSteps p c ε).law, RaysApart p j c ε (restrictField (halfDisc c ε) g) := by
  have hb := (edgeSteps_spec p I c ε).1
  have hc : {d : ℂ × ℂ × ℚ × ℚ × ℚ | OkRay c ε d}.Countable := by
    refine (countable_range fun q : ((ℚ × ℚ) × (ℚ × ℚ)) × ℚ × ℚ × ℚ =>
      (((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I, (q.1.2.1 : ℂ) + (q.1.2.2 : ℂ) * Complex.I, q.2) : ℂ × ℂ × ℚ × ℚ × ℚ)).mono ?_
    rintro ⟨a, z, d⟩ ⟨⟨u, v, h⟩, ⟨u', v', h'⟩, -⟩
    exact ⟨(((u, v), (u', v')), d), by rw [show a = _ from h, show z = _ from h']⟩
  have h1 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ d ∈ {d | OkRay c ε d}, ∀ d' ∈ {d | OkRay c ε d}, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
    ((rayAt p j d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (restrictField (halfDisc c ε) g)).part u v).Simple →
      ((rayAt p j d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 (restrictField (halfDisc c ε) g)).part u' v').Simple →
        NoBranch ((rayAt p j d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (restrictField (halfDisc c ε) g)).part u v)
          ((rayAt p j d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 (restrictField (halfDisc c ε) g)).part u' v') := by
    refine (ae_ball_iff hc).2 fun d hd => (ae_ball_iff hc).2 fun d' hd' => ?_
    have s : ∀ {d : ℂ × ℂ × ℚ × ℚ × ℚ}, OkRay c ε d → ball d.1 (d.2.2.2.2 : ℝ) ⊆ points (halfDisc c ε) := fun h => ball_subset_closedBall.trans h.2.2.2.2.2
    have hH := N79_1Clo.halfDisc_le c ε
    filter_upwards [ae_rays hp.1 hb (pathAngle p j * chi p.q) hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 ((s hd).trans hH) hd'.2.2.1 hd'.2.2.2.1 hd'.2.2.2.2.1
      ((s hd').trans hH)] with g hg
    rw [rayAt_restrict ((ball_subset_ball hd.2.2.2.2.1.le).trans (s hd)), rayAt_restrict ((ball_subset_ball hd'.2.2.2.2.1.le).trans (s hd'))]
    exact hg
  exact h1.mono fun g hg d d' hd hd' => hg d hd d' hd'

/-- Two lines with rational starts do not branch, up to their exits from smaller half discs. -/
theorem ae_linesApart (hp : p.good) : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ d d' : ℚ × ℚ, OkLine p I j c ε d → OkLine p I j c ε d' →
    ((lineIn p I j c ε d.1 (restrictField (halfDisc c ε) g)).through (halfD d.1 d.2)ᶜ).Simple →
      ((lineIn p I j c ε d'.1 (restrictField (halfDisc c ε) g)).through (halfD d'.1 d'.2)ᶜ).Simple →
        NoBranch ((lineIn p I j c ε d.1 (restrictField (halfDisc c ε) g)).through (halfD d.1 d.2)ᶜ)
          ((lineIn p I j c ε d'.1 (restrictField (halfDisc c ε) g)).through (halfD d'.1 d'.2)ᶜ) := by
  have hb := (edgeSteps_spec p I c ε).1
  simp only [ae_all_iff]
  intro d d' hd hd'
  have hn : ∀ {d : ℚ × ℚ}, OkLine p I j c ε d → |(d.1:ℝ) - c| < ε := fun h => by linarith [h.1, h.2.1]
  filter_upwards [(lineIn_spec hp (hn hd) hd.2.2).2, (lineIn_spec hp (hn hd') hd'.2.2).2,
    N79Edges.noBranch_lines hp.1 hb (-(d.1:ℝ)) (-(d'.1:ℝ)) (pathAngle p j)] with g g1 g2 g3
  rw [g1, g2, N77_3Fin.Sup.through_through (compl_subset_compl.2 (N79_1Clo.halfD_sub hd.2.1)),
    N77_3Fin.Sup.through_through (compl_subset_compl.2 (N79_1Clo.halfD_sub hd'.2.1))]
  exact g3 _ _

/-- **Almost every field has `Fit`.** -/
theorem ae_fit (hp : p.good) (hI : I.marked) (h0 : 0 < ε) (hε : 2 * ε < min π I.modulus) (hy : |y - c| < ε)
    (hW : (edgeWord p I j c ε y).ready) : ∀ᵐ h ∂I.gaussian p, Fit p I j c ε y (I.edgeField p h c ε) := by
  have hn : ∀ {d : ℚ × ℚ}, OkLine p I j c ε d → |(d.1:ℝ) - c| < ε := fun h => by linarith [h.1, h.2.1]
  have hself : ∀ {d : ℚ × ℚ}, OkLine p I j c ε d → |(d.1:ℝ) - (d.1:ℝ)| < d.2 := fun h => by rw [sub_self, abs_zero]; exact h.1
  have c1 : ∀ᵐ h ∂I.gaussian p, ∀ c' ε' : ℚ, (0:ℝ) < ε' → |(c':ℝ) - c| + ε' ≤ ε → |y - c'| < ε' →
      lineAt p I j c' ε' y (I.edgeField p h c ε) = (lineIn p I j c ε y (I.edgeField p h c ε)).through (halfD c' ε')ᶜ := by
    simp only [ae_all_iff]
    intro c' ε' a1 a2 a3
    filter_upwards [N79_1Clo.lineIn_change hp hI h0 hε a1 a2 a3 hW] with h h1
    unfold lineAt
    rw [N79_1Clo.edgeField_restrict hI hε h0 a2, h1]
  have c2 : ∀ᵐ h ∂I.gaussian p, ∀ d : ℚ × ℚ, OkLine p I j c ε d → (lineAt p I j d.1 d.2 d.1 (I.edgeField p h c ε)).Simple ∧
      lineAt p I j d.1 d.2 d.1 (I.edgeField p h c ε) = (lineIn p I j c ε d.1 (I.edgeField p h c ε)).through (halfD d.1 d.2)ᶜ := by
    simp only [ae_all_iff]
    intro d hd
    have hε' : 2 * (d.2:ℝ) < min π I.modulus := by linarith [abs_nonneg ((d.1:ℝ) - c), hd.2.1]
    filter_upwards [N79_1Clo.lineIn_change hp hI h0 hε hd.1 hd.2.1 (hself hd) hd.2.2, edge_transfer hI hd.1 hε'
      (P := fun k => InHalf d.1 d.2 d.1 (lineIn p I j d.1 d.2 d.1 k)) (ae_lineIn hp (hself hd) ((N79_1Clo.ready_change hp hd.1 hd.2.1 (hself hd)).1 hd.2.2))] with h h1 h2
    unfold lineAt
    rw [N79_1Clo.edgeField_restrict hI hε h0 hd.2.1]
    exact ⟨h2.simple, h1⟩
  filter_upwards [c1, c2, edge_transfer hI h0 hε (P := fun k => InHalf c ε y (lineIn p I j c ε y k)) (ae_lineIn hp hy hW),
    edge_transfer hI h0 hε (P := fun k => ((lineIn p I j c ε y k).run 1 ∈ halfD c ε → ∃ Y : ℝ,
      (lineIn p I j c ε y k).run 1 = pt (Y : ℂ) ∧ ¬ Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y) ∧
      ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (lineIn p I j c ε y k).run τ = pt (Y : ℂ) → Good (I.edgeSteps p c ε) p.q (pathAngle p j) Y) (ae_ends hp hy hW),
    edge_transfer hI h0 hε (P := fun k => Inner p j c ε (lineIn p I j c ε y k) k) (ae_innerIn hp hy hW),
    edge_transfer hI h0 hε (P := RaysApart p j c ε) (ae_raysApart (I := I) hp),
    edge_transfer hI h0 hε (P := fun k => ∀ d d' : ℚ × ℚ, OkLine p I j c ε d → OkLine p I j c ε d' →
      ((lineIn p I j c ε d.1 k).through (halfD d.1 d.2)ᶜ).Simple → ((lineIn p I j c ε d'.1 k).through (halfD d'.1 d'.2)ᶜ).Simple →
        NoBranch ((lineIn p I j c ε d.1 k).through (halfD d.1 d.2)ᶜ) ((lineIn p I j c ε d'.1 k).through (halfD d'.1 d'.2)ᶜ)) (ae_linesApart hp),
    edge_transfer hI h0 hε (P := fun k => CoverAt c ε (fun y' => (edgeWord p I j c ε y').ready) (fun y' => lineIn p I j c ε y' k)
      (lineIn p I j c ε y k)) (N79_1Clo.cover_half N79_1Cov.coverHalf N79_1Clo.markHalf hp hy hW)] with h g1 g2 g3 g4 g5 g6 g7 g8
  refine ⟨g3, g4.1, g4.2, fun τ hτ v r hr e => ?_, g1, ?_⟩
  · obtain ⟨w, hw, e'⟩ := g3.live τ ⟨hτ.1.le, hτ.2⟩
    obtain rfl : w = v := OnePoint.coe_injective (e'.trans e)
    rcases hw.1.lt_or_eq with hv | hv
    · obtain ⟨d, u, u', a, b, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := g5 τ hτ w r hr hv e
      refine ⟨.inr (d, u, u'), a, b, k1, k2, k3, k4, ⟨⟨k5, k6, k7, k8⟩, w, hv, rfl⟩, ?_, ball_subset_closedBall.trans k9, ?_⟩
      · show (Curve.part _ u u').Simple
        rw [k10]; exact N4_5B.simple_part g3.simple k1 (k2.trans k3) k4
      · show Curve.subarc _ (Curve.part _ u u')
        rw [k10]; exact N79_1Clo.subarc_refl _
    · have hw' : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← hv])
      obtain ⟨m1, m2⟩ := g8 τ hτ w.re (by rw [e, hw']; rfl)
      obtain ⟨s, hs0, hs⟩ := exists_rat_btwn (show 0 < min (r / 2) ((ε - |w.re + c|) / 2) from lt_min (by linarith) (by linarith))
      have hs1 := hs.trans_le (min_le_left _ _)
      have hs2 := hs.trans_le (min_le_right _ _)
      obtain ⟨y', k1, k2, k3, a, b, k4, k5, k6, k7, k8⟩ := m2 s hs0
      have hd : OkLine p I j c ε (y', s) := by
        refine ⟨hs0, ?_, k3⟩
        have := abs_sub_le (y':ℝ) (-w.re) c
        rw [show (y':ℝ) - -w.re = y' + w.re by ring, show -w.re - c = -(w.re + c) by ring, abs_neg] at this
        show |(y':ℝ) - c| + s ≤ ε
        linarith
      refine ⟨.inl (y', s), a, b, k4, k5, k6, k7, ⟨hd, w.re, congrArg pt hw'⟩, (g2 _ hd).1, fun z hz => ?_, ?_⟩
      · have hz2 : z ∈ points (halfDisc y' s) := hz
        rw [N79_1Clo.points_half] at hz2
        rw [mem_ball_iff_norm, hw']
        have h6 := norm_sub_le (z + ((y':ℝ):ℂ)) ((y' + w.re : ℝ) : ℂ)
        rw [show z + ((y':ℝ):ℂ) - ((y' + w.re : ℝ) : ℂ) = z - ((w.re : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h6
        linarith [hz2.2]
      · show Curve.subarc _ (lineAt p I j y' s y' _)
        rw [(g2 _ hd).2]; exact k8
  · rintro x (d | d) (d' | d') ⟨a1, a2⟩ ⟨b1, b2⟩ s1 s2
    · show NoBranch (lineAt p I j d.1 d.2 d.1 _) (lineAt p I j d'.1 d'.2 d'.1 _)
      have e1 := g2 d a1
      have e2 := g2 d' b1
      rw [e1.2, e2.2]
      exact g7 d d' a1 b1 (e1.2 ▸ e1.1) (e2.2 ▸ e2.1)
    · obtain ⟨Y, rfl⟩ := a2
      obtain ⟨w, hw, e⟩ := b2
      rw [← OnePoint.coe_injective e, Complex.ofReal_im] at hw
      exact absurd hw (lt_irrefl _)
    · obtain ⟨Y, rfl⟩ := b2
      obtain ⟨w, hw, e⟩ := a2
      rw [← OnePoint.coe_injective e, Complex.ofReal_im] at hw
      exact absurd hw (lt_irrefl _)
    · exact g6 d.1 d'.1 a1.1 b1.1 _ _ _ _ a1.2.1 a1.2.2.1 a1.2.2.2 b1.2.1 b1.2.2.1 b1.2.2.2 s1 s2

end IGBlueprint.Lib.N79_1Edm

#print axioms IGBlueprint.Lib.N79_1Edm.ae_fit
