import IGBlueprint.Lib.N14_1FinTrcLfiRch
import IGBlueprint.Lib.N14_1FinTrcLfiArc
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N72_3FinKnd

/-!
# Completions of a left record, part 5: candidates

`rect ε s`: a small rectangle of the box to the left of the line `v`. `Cand K Q`: a simple curve from the standard end to a rectangle `K`.
**`exists_cand`**: there is a candidate off the record, for a rational rectangle at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {G : EndBox} {U : Region} {R : Curve} {f : ℝ → Sph} {S : ℝ}

/-- A rectangle to the left of the line `v`. -/
def rect (ε s : ℝ) : Set ℂ := {z | -ε ≤ z.re ∧ z.re ≤ 0 ∧ |z.im - s| ≤ ε}

theorem rect_frame {ε s : ℝ} (h1 : ε ≤ 1 / 4) (hs : |s| ≤ 1) {z : ℂ} (hz : z ∈ rect ε s) :
    z ∈ EndBox.frame ∧ |z.im| ≤ 2 := by
  obtain ⟨h2, h3, h4⟩ := hz
  rw [abs_le] at h4 hs
  have : |z.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith [h4.1, h4.2, hs.1, hs.2]
  exact ⟨⟨⟨by linarith, by linarith⟩, this.trans (by norm_num)⟩, this⟩

theorem rect_closed (ε s : ℝ) : IsClosed (rect ε s) :=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const))

theorem rect_compact {ε s : ℝ} (h1 : ε ≤ 1 / 4) (hs : |s| ≤ 1) : IsCompact (rect ε s) :=
  frame_compact.of_isClosed_subset (rect_closed ε s) fun _ hz => (rect_frame h1 hs hz).1

/-- A curve from the standard end to `K`. -/
structure Cand (a θ : ℝ) (G : EndBox) (U K : Region) (Q : Curve) : Prop where
  simple : Q.Simple
  start : Q.start = pt 0
  fin : Q.finish ∈ K
  bef : ∀ p ∈ Q.trace, p ∈ K → p = Q.finish
  out : Q.trace ⊆ U
  w : Disjoint Q.trace G.w
  ext : Disjoint Q.trace (core G)
  ang : ∀ p ∈ Q.trace, p = pt 0 ∨ (p ∈ half ∧ p ∈ Sec θ)
  stub : Q.through (atLevel (-(5 * a))) = ray (logPoint ⟨-(5 * a), Real.pi / 2⟩)
  hit : ¬ Disjoint Q.trace (atLevel (-(5 * a)))

/-- **There is a candidate off the record.** -/
theorem exists_cand (hB : Bx a θ G) (hU : Room a θ U) (hR : Wall a G R) (hf : Pth G U R f S) :
    ∃ ε s : ℚ, 0 < (ε : ℝ) ∧ (ε : ℝ) ≤ 1 / 4 ∧ |(s : ℝ)| ≤ 1 ∧ G.F '' rect ε s ⊆ U ∧
      (∃ z ∈ EndBox.frame, z.re = 0 ∧ |z.im - s| ≤ ε ∧ R.start = G.F z) ∧
      ∃ Q, Cand a θ G U (G.F '' rect ε s) Q ∧ Disjoint Q.trace R.trace := by
  have ha := hB.a1
  have hp := Real.pi_pos
  have hθ := hB.th
  have hθ' := hB.th'
  obtain ⟨⟨zr, t⟩, hz, hz0, ht, hs⟩ := hR.tip.start
  have hz0 : zr = 0 := hz0
  subst hz0
  have ht : |t| ≤ 1 / 2 := ht
  obtain ⟨ε₀, e0, -, hrch⟩ := reach_tip hB hU hR hf ht hs
  -- the rectangle
  have hUt : G.F ⟨0, t⟩ ∈ U := by rw [← hs]; exact (tip_opn hB hR hf).1.1
  obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.1 ((hB.valid.1 _ hz).eventually (hU.op.mem_nhds hUt))
  obtain ⟨ε, eε0, eε1⟩ := exists_rat_btwn (show (0 : ℝ) < min ε₀ (min (η / 3) (1 / 4)) by positivity)
  have b1 : (ε : ℝ) < ε₀ := eε1.trans_le (min_le_left _ _)
  have b2 : (ε : ℝ) < η / 3 := eε1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : (ε : ℝ) < 1 / 4 := eε1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have eε0 : (0 : ℝ) < ε := by exact_mod_cast eε0
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have ht2 := abs_le.1 ht
  have hs1 : |(s : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht2.1, ht2.2]
  have rU : G.F '' rect ε s ⊆ U := by
    rintro _ ⟨z, h1, rfl⟩
    refine hnear ⟨?_, (rect_frame b3.le hs1 h1).1⟩
    obtain ⟨h2, h3, h4⟩ := h1
    rw [abs_le] at h4
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h5 : |(z - ⟨0, t⟩).re| ≤ ε := by
      rw [abs_le]; constructor <;> simp only [Complex.sub_re] <;> linarith
    have h6 : |(z - ⟨0, t⟩).im| ≤ 2 * ε := by
      rw [abs_le]; constructor <;> simp only [Complex.sub_im] <;> linarith [h4.1, h4.2]
    linarith
  set K := G.F '' rect ε s with hK
  have Kar : K ⊆ G.area := image_mono fun _ h1 => (rect_frame b3.le hs1 h1).1
  have Kc : IsClosed K := ((rect_compact b3.le hs1).image_of_continuousOn
    (hB.valid.1.mono fun _ h1 => (rect_frame b3.le hs1 h1).1)).isClosed
  refine ⟨ε, s, eε0, b3.le, hs1, rU, ⟨⟨0, t⟩, hz, rfl, by show |t - s| ≤ ε; rw [abs_le]; constructor <;> linarith, hs⟩, ?_⟩
  -- the arc
  set b : ℂ := Complex.exp ⟨-(4 * a), Real.pi / 2⟩ with hb
  have hz1 := hrch (ε / 2) ⟨by linarith, by linarith⟩
  set z₁ := value (G.F ⟨-(ε / 2), t⟩) with hz₁
  have hz1K : pt z₁ ∈ K := by
    have hr : (⟨-(ε / 2), t⟩ : ℂ) ∈ rect ε s :=
      ⟨by show -(ε : ℝ) ≤ -(ε / 2); linarith, by show -((ε : ℝ) / 2) ≤ 0; linarith, by show |t - s| ≤ ε; rw [abs_le]; constructor <;> linarith⟩
    have h1 : G.F ⟨-(ε / 2), t⟩ ∈ K := ⟨_, hr, rfl⟩
    rw [hz₁, N17_2Chart.pt_value]
    · exact h1
    · intro h
      obtain ⟨ζ, -, -, h2⟩ := half_log.1 (hB.valid.2.2 (Kar h1))
      exact log_ne.2 (h2.symm.trans h)
  -- low points
  have lowA : ∀ (c : ℝ) {p : Sph}, c ≤ -(a / 2) → low c p → p ∉ G.area := fun c p hc h1 h2 => N14_1FinTrc.low_high hc h1 (hB.high h2)
  set L : Set ℂ := pt ⁻¹' (ray (logPoint ⟨-(4 * a), Real.pi / 2⟩)).trace with hL
  have Lc : IsClosed L := (trace_closed _).preimage pt_cont
  have rayl : ∀ c ≤ -(4 * a), ∀ p ∈ (ray (logPoint ⟨c, Real.pi / 2⟩)).trace, low (-(3 * a)) p := fun c hc p h1 => by
    rcases ray_mem.1 h1 with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · rw [low_log]; show y < _; linarith
  have LK : ∀ z ∈ L, pt z ∉ K := fun z h1 h2 => lowA _ (by linarith) (rayl _ le_rfl _ h1) (Kar h2)
  have hbL : b ∈ L := ray_mem.2 (Or.inr ⟨_, le_rfl, rfl⟩)
  obtain ⟨w, ⟨wc, wi, w0, w1⟩, wO⟩ := arc_open (dom_open hB hU) hz1 fun h => LK b hbL (h ▸ hz1K)
  have wO : ∀ t ∈ I, w t ∈ Dom a θ G U R := fun t h1 => wO ⟨t, h1, rfl⟩
  have wc : ContinuousOn w I := wc
  set A₁ : Set ℝ := I ∩ w ⁻¹' L
  have A₁c : IsClosed A₁ := wc.preimage_isClosed_of_isClosed isClosed_Icc Lc
  have m1 := A₁c.csSup_mem ⟨0, I0, by show w 0 ∈ L; rw [w0]; exact hbL⟩ ⟨1, fun t h1 => h1.1.2⟩
  set t₁ := sSup A₁
  have aft : ∀ t ∈ I, t₁ < t → w t ∉ L := fun t h1 h2 h3 =>
    absurd (le_csSup (⟨1, fun t h1 => h1.1.2⟩ : BddAbove A₁) ⟨h1, h3⟩) (not_le.2 h2)
  set A₂ : Set ℝ := I ∩ w ⁻¹' (pt ⁻¹' K) ∩ Ici t₁
  have A₂c : IsClosed A₂ := (wc.preimage_isClosed_of_isClosed isClosed_Icc (Kc.preimage pt_cont)).inter isClosed_Ici
  have m2 := A₂c.csInf_mem ⟨1, ⟨I1, by show pt (w 1) ∈ K; rw [w1]; exact hz1K⟩, m1.1.2⟩ ⟨t₁, fun t h1 => h1.2⟩
  set t₂ := sInf A₂
  have bfr : ∀ t ∈ I, t₁ ≤ t → t < t₂ → pt (w t) ∉ K := fun t h1 h2 h3 h4 =>
    absurd (csInf_le (⟨t₁, fun t h1 => h1.2⟩ : BddBelow A₂) ⟨⟨h1, h4⟩, h2⟩) (not_le.2 h3)
  have h12 : t₁ < t₂ := lt_of_le_of_ne m2.2 fun h => LK _ m1.2 (h ▸ m2.1.2)
  obtain ⟨ℓ, l1, l2, l3⟩ : ∃ ℓ : ℝ, -(5 * a) < ℓ ∧ ℓ ≤ -(4 * a) ∧ pt (w t₁) = logPoint ⟨ℓ, Real.pi / 2⟩ := by
    obtain ⟨⟨-, h2, -⟩, h3, -⟩ := wO t₁ m1.1
    rcases ray_mem.1 (show pt (w t₁) ∈ _ from m1.2) with h | ⟨y, hy, h⟩
    · rw [h] at h2; exact absurd h2 (not_high_zero _)
    · rw [h, high_log] at h2; exact ⟨y, h2, hy, h⟩
  -- the two pieces
  have pc : ContinuousOn (fun t => pt (w t)) I := pt_cont.comp_continuousOn wc
  set Q₁ := ray (logPoint ⟨ℓ, Real.pi / 2⟩) with hQ₁
  set Q₂ := seg (fun t => pt (w t)) t₁ t₂ with hQ₂
  have tr2 : Q₂.trace = (fun t => pt (w t)) '' Icc t₁ t₂ := by rw [hQ₂, seg_trace pc m1.1 m2.1.1, uIcc_of_le h12.le]
  have st2 : Q₂.start = pt (w t₁) := (seg_ends pc m1.1 m2.1.1).1
  have fi2 : Q₂.finish = pt (w t₂) := (seg_ends pc m1.1 m2.1.1).2
  have hab : Q₁.finish = Q₂.start := by rw [st2, l3]; exact ray_finish log_ne.2
  have sI : Icc t₁ t₂ ⊆ I := Icc_subset_Icc m1.1.1 m2.1.1.2
  have dq : ∀ p ∈ Q₂.trace, ∃ t ∈ Icc t₁ t₂, p = pt (w t) ∧ w t ∈ Dom a θ G U R := fun p h1 => by
    rw [tr2] at h1
    obtain ⟨t, h2, rfl⟩ := h1
    exact ⟨t, h2, rfl, wO t (sI h2)⟩
  have hd : ∀ p ∈ Q₁.trace, p ∈ Q₂.trace → p = Q₂.start := fun p h1 h2 => by
    obtain ⟨t, h3, rfl, -⟩ := dq p h2
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [st2, h4]
    · refine absurd ?_ (aft t (sI h3) h4)
      rcases ray_mem.1 h1 with h5 | ⟨y, hy, h5⟩
      · exact ray_mem.2 (Or.inl h5)
      · exact ray_mem.2 (Or.inr ⟨y, hy.trans l2, h5⟩)
  have low1 := rayl ℓ l2
  have Qt : (Q₁.join Q₂).trace = Q₁.trace ∪ Q₂.trace := N7_3Fin.trace_join hab
  have hit1 : logPoint ⟨-(5 * a), Real.pi / 2⟩ ∈ Q₁.trace := ray_mem.2 (Or.inr ⟨_, l1.le, rfl⟩)
  have nd1 : ¬ Disjoint Q₁.trace (atLevel (-(5 * a))) := fun h => disjoint_left.1 h hit1 (level_log.2 rfl)
  have Qf : (Q₁.join Q₂).finish = pt (w t₂) := (N72_3Fin.finish_join hab).trans fi2
  refine ⟨Q₁.join Q₂, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine N7_3Fin.simple_join hab ray_simple ?_ hd
    refine simple_ofFun (seg_cont pc m1.1 m2.1.1) fun u hu v hv e => ?_
    have h1 := wi (mid_mem m1.1 m2.1.1 hu) (mid_mem m1.1 m2.1.1 hv) (OnePoint.coe_injective e)
    exact mul_left_cancel₀ (sub_pos.2 h12).ne' (by linarith)
  · rw [N42_1Fin.start_join hab]; exact ray_start _
  · rw [Qf]; exact m2.1.2
  · intro p h1 h2
    rw [Qt] at h1
    rcases h1 with h1 | h1
    · exact absurd (Kar h2) (lowA _ (by linarith) (low1 p h1))
    · obtain ⟨t, h3, rfl, -⟩ := dq p h1
      rcases h3.2.eq_or_lt with h4 | h4
      · rw [Qf, h4]
      · exact absurd h2 (bfr t (sI h3) h3.1 h4)
  · rw [Qt]
    rintro p (h1 | h1)
    · refine hU.low p ?_
      rcases ray_mem.1 h1 with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl rfl
      · rw [low_log]; show y < _; linarith
    · obtain ⟨t, -, rfl, h3⟩ := dq p h1; exact h3.1.1
  · rw [Qt, disjoint_left]
    rintro p (h1 | h1) h2
    · exact lowA _ (by linarith) (low1 p h1) (area_of_w p (Or.inl h2))
    · obtain ⟨t, -, rfl, h3⟩ := dq p h1; exact h3.1.2.2.2.1 h2
  · rw [Qt, disjoint_left]
    rintro p (h1 | h1) h2
    · exact lowA _ (by linarith) (low1 p h1) (area_of_w p (Or.inr h2))
    · obtain ⟨t, -, rfl, h3⟩ := dq p h1; exact h3.1.2.2.2.2 h2
  · rw [Qt]
    rintro p (h1 | h1)
    · rcases ray_mem.1 h1 with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨half_log.2 ⟨_, by show 0 < Real.pi / 2; linarith, by show Real.pi / 2 < _; linarith, rfl⟩,
          sec_of (by show _ < Real.pi / 2; linarith) (by show Real.pi / 2 < _; linarith)⟩
    · obtain ⟨t, -, rfl, h3⟩ := dq p h1; exact Or.inr ⟨h3.2.1, h3.1.2.2.1⟩
  · rw [N63_6Fin.join_through_out hab (level_closed _) nd1]; exact ray_through l1.le
  · rw [Qt]; exact fun h => nd1 (h.mono_left subset_union_left)
  · rw [Qt, disjoint_left]
    rintro p (h1 | h1) h2
    · refine hR.lev p h2 ?_
      rcases ray_mem.1 h1 with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl rfl
      · rw [low_log]; show y < _; linarith
    · obtain ⟨t, -, rfl, h3⟩ := dq p h1; exact h3.2.2 h2

end IGBlueprint.Lib.N14_1FinTrcLfi
