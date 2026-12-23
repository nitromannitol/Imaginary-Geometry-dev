import IGBlueprint.Lib.N14_1FinTrcLfiCan

/-!
# Completions of a left record, part 6: a measurable choice

`slant`: the straight way in the box from the end of a candidate to the tip. `Good`: what is asked of the new exterior part.
**`exists_sel`**: a measurable choice of a good exterior part, the first success in a countable dense list of candidates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint.Lib.N1_1J (joinC measurable_joinC joinC_eq_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ} {G : EndBox} {U : Region} {R : Curve} {f : ℝ → Sph} {S : ℝ}

/-- The coordinate in the box. -/
def coord (G : EndBox) (p : Sph) : ℂ := Function.invFunOn G.F EndBox.frame p

theorem coord_F (hG : G.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : coord G (G.F z) = z :=
  hG.2.1 (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)

theorem coord_cont (hG : G.valid) : ContinuousOn (coord G) G.area := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨G.F '' (EndBox.frame ∩ C), ?_, ?_⟩
  · exact ((frame_compact.inter_right hC).image_of_continuousOn (hG.1.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, ⟨z, hz, rfl⟩⟩
      have h1 : coord G (G.F z) ∈ C := h1
      rw [coord_F hG hz] at h1
      exact ⟨⟨z, ⟨hz, h1⟩, rfl⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨⟨z, ⟨hz, h1⟩, rfl⟩, h2⟩
      exact ⟨by show coord G (G.F z) ∈ C; rwa [coord_F hG hz], h2⟩

/-- The straight way in the box from `p` to `q`. -/
def slant (G : EndBox) (p q : Sph) : Curve := Curve.ofFun fun u => G.F (coord G p + (u : ℂ) * (coord G q - coord G p))

theorem rect_conv (ε s : ℝ) {A B : ℂ} (hA : A ∈ rect ε s) (hB : B ∈ rect ε s) {u : ℝ} (hu : u ∈ I) :
    A + (u : ℂ) * (B - A) ∈ rect ε s := by
  obtain ⟨a1, a2, a3⟩ := hA
  obtain ⟨b1, b2, b3⟩ := hB
  rw [abs_le] at a3 b3
  have e1 : (A + (u : ℂ) * (B - A)).re = (1 - u) * A.re + u * B.re := by simp; ring
  have e2 : (A + (u : ℂ) * (B - A)).im = (1 - u) * A.im + u * B.im := by simp; ring
  have h0 := hu.1
  have h1 := sub_nonneg.2 hu.2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · rw [e2, abs_le]; constructor <;> nlinarith

/-- The data of a rectangle. -/
structure Rct (U : Region) (G : EndBox) (j : ℚ × ℚ) : Prop where
  pos : 0 < (j.1 : ℝ)
  sml : (j.1 : ℝ) ≤ 1 / 4
  mid : |(j.2 : ℝ)| ≤ 1
  sub : G.F '' rect j.1 j.2 ⊆ U

/-- The rectangle in the box. -/
def bx (G : EndBox) (j : ℚ × ℚ) : Region := G.F '' rect j.1 j.2

theorem Rct.closed {j : ℚ × ℚ} (h : Rct U G j) (hG : G.valid) : IsClosed (bx G j) :=
  ((rect_compact h.sml h.mid).image_of_continuousOn (hG.1.mono fun _ h1 => (rect_frame h.sml h.mid h1).1)).isClosed

theorem Rct.area {j : ℚ × ℚ} (h : Rct U G j) : bx G j ⊆ G.area := image_mono fun _ h1 => (rect_frame h.sml h.mid h1).1

theorem Rct.coord {j : ℚ × ℚ} (h : Rct U G j) (hG : G.valid) {p : Sph} (hp : p ∈ bx G j) :
    N14_1FinTrcLfi.coord G p ∈ rect j.1 j.2 ∧ G.F (N14_1FinTrcLfi.coord G p) = p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [coord_F hG (rect_frame h.sml h.mid hz).1]; exact ⟨hz, rfl⟩

theorem slant_path {j : ℚ × ℚ} (h : Rct U G j) (hG : G.valid) {p q : Sph} (hp : p ∈ bx G j) (hq : q ∈ bx G j) :
    ContinuousOn (fun u : ℝ => G.F (coord G p + (u : ℂ) * (coord G q - coord G p))) I ∧ (slant G p q).start = p ∧ (slant G p q).finish = q ∧
      (slant G p q).trace ⊆ bx G j ∧ (p ≠ q → (slant G p q).Simple) := by
  obtain ⟨p1, p2⟩ := h.coord hG hp
  obtain ⟨q1, q2⟩ := h.coord hG hq
  have m : ∀ u ∈ I, coord G p + (u : ℂ) * (coord G q - coord G p) ∈ rect j.1 j.2 := fun u hu => rect_conv _ _ p1 q1 hu
  have m' : ∀ u ∈ I, coord G p + (u : ℂ) * (coord G q - coord G p) ∈ EndBox.frame := fun u hu => (rect_frame h.sml h.mid (m u hu)).1
  have c : ContinuousOn (fun u : ℝ => G.F (coord G p + (u : ℂ) * (coord G q - coord G p))) I :=
    hG.1.comp (by fun_prop : Continuous fun u : ℝ => coord G p + (u : ℂ) * (coord G q - coord G p)).continuousOn m'
  refine ⟨c, ?_, ?_, ?_, fun hne => ?_⟩
  · rw [slant, (ends_ofFun c).1]; simp [p2]
  · rw [slant, (ends_ofFun c).2]; simp [q2]
  · rw [slant, N5_2.trace_ofFun c]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, m u hu, rfl⟩
  · refine simple_ofFun c fun u hu v hv e => ?_
    have h1 := hG.2.1 (m' u hu) (m' v hv) e
    have h2 : coord G q - coord G p ≠ 0 := fun h3 => hne (by rw [← p2, ← q2, sub_eq_zero.1 h3])
    exact Complex.ofReal_injective (mul_right_cancel₀ h2 (add_left_cancel h1))

/-- A candidate with the straight way to the tip of the record. -/
def step (G : EndBox) (j : ℚ × ℚ) (Q R : Curve) : Curve := by
  classical exact joinC (Q, if R.start ∈ bx G j then slant G Q.finish R.start else default)

theorem measurable_step {j : ℚ × ℚ} (h : Rct U G j) (hG : G.valid) {Q : Curve} (hQ : Q.finish ∈ bx G j) : Measurable (step G j Q) := by
  classical
  obtain ⟨p1, -⟩ := h.coord hG hQ
  have h1 : ContinuousOn (slant G Q.finish) (bx G j) := by
    refine cont_ofFun (Φ := fun q u => G.F (coord G Q.finish + (u : ℂ) * (coord G q - coord G Q.finish))) ?_
    refine hG.1.comp ?_ fun q hq => (rect_frame h.sml h.mid (rect_conv _ _ p1 (h.coord hG hq.1).1 hq.2)).1
    exact continuousOn_const.add ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
      (((coord_cont hG).comp continuous_fst.continuousOn fun q hq => h.area hq.1).sub continuousOn_const))
  have h2 : Measurable fun p : Sph => if p ∈ bx G j then slant G Q.finish p else default :=
    ContinuousOn.measurable_piecewise h1 continuousOn_const (h.closed hG).measurableSet
  exact measurable_joinC.comp (measurable_const.prodMk (h2.comp N1_1.measurable_start))

/-- What is asked of the new exterior part. -/
structure Good (a θ : ℝ) (G : EndBox) (U : Region) (R E : Curve) : Prop where
  ext : Ext G U R E
  ang : ∀ p ∈ E.trace, p = pt 0 ∨ p ∈ Sec θ
  stub : E.through (atLevel (-(5 * a))) = ray (logPoint ⟨-(5 * a), Real.pi / 2⟩)
  hit : ¬ Disjoint E.trace (atLevel (-(5 * a)))

/-- **A candidate off the record gives a good exterior part.** -/
theorem step_good (hB : Bx a θ G) (hR : Wall a G R) {j : ℚ × ℚ} (h : Rct U G j) {Q : Curve} (hQ : Cand a θ G U (bx G j) Q)
    (hd : Disjoint Q.trace R.trace) (ht : R.start ∈ bx G j) : Good a θ G U R (step G j Q R) := by
  classical
  obtain ⟨-, s1, s2, s3, s4⟩ := slant_path h hB.valid hQ.fin ht
  have hab : Q.finish = (slant G Q.finish R.start).start := s1.symm
  have e : step G j Q R = Q.join (slant G Q.finish R.start) := by
    unfold step
    rw [ite_eq_left ht, joinC_eq_join hab]
  have Rs : R.start ∈ R.trace := ⟨0, I0, rfl⟩
  have Qf : Q.finish ∈ Q.trace := ⟨1, I1, rfl⟩
  have tr : (step G j Q R).trace = Q.trace ∪ (slant G Q.finish R.start).trace := by rw [e]; exact N7_3Fin.trace_join hab
  have Kre : ∀ p ∈ bx G j, ∀ z ∈ EndBox.frame, p = G.F z → z.re ≤ 0 := by
    rintro _ ⟨z, hz, rfl⟩ z' hz' e
    rw [← hB.valid.2.1 (rect_frame h.sml h.mid hz).1 hz' e]; exact hz.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e]
    refine N7_3Fin.simple_join hab hQ.simple (s4 fun h1 => disjoint_left.1 hd Qf (h1 ▸ Rs)) fun p h1 h2 => ?_
    rw [s1]; exact hQ.bef p h1 (s3 h2)
  · rw [e, N42_1Fin.start_join hab]; exact hQ.start
  · rw [e, N72_3Fin.finish_join hab]; exact s2
  · rw [tr, disjoint_left]
    rintro p (h1 | h1) h2
    · exact disjoint_left.1 hQ.ext h1 h2
    · obtain ⟨z, ⟨hz, h3, -⟩, rfl⟩ := h2
      linarith [Kre _ (s3 h1) z hz rfl]
  · rw [tr]; exact union_subset hQ.out (s3.trans h.sub)
  · rw [tr, disjoint_left]
    rintro p (h1 | h1) h2
    · exact disjoint_left.1 hQ.w h1 h2
    · obtain ⟨z, ⟨hz, h3⟩, rfl⟩ := h2
      linarith [Kre _ (s3 h1) z hz rfl]
  · rw [tr]
    rintro p (h1 | h1) h2
    · exact absurd h2 (disjoint_left.1 hd h1)
    · obtain ⟨z, hz, rfl⟩ := s3 h1
      obtain ⟨h3, h4⟩ := rect_frame h.sml h.mid hz
      exact box_off hB hR h3 hz.2.1 h4 h2
  · rw [tr]
    rintro p (h1 | h1)
    · rcases hQ.ang p h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2.1
    · exact Or.inr (hB.valid.2.2 (h.area (s3 h1)))
  · rw [tr]
    rintro p (h1 | h1)
    · rcases hQ.ang p h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2.2
    · exact Or.inr (hB.sec (h.area (s3 h1)))
  · rw [e, N63_6Fin.join_through_out hab (level_closed _) hQ.hit]; exact hQ.stub
  · rw [tr]; exact fun h1 => hQ.hit (h1.mono_left subset_union_left)

/-- A countable list of candidates which is dense for every rectangle. -/
theorem exists_list (a θ : ℝ) (G : EndBox) (U : Region) : ∃ D : Set ((ℚ × ℚ) × Curve), D.Countable ∧
    (∀ q ∈ D, Rct U G q.1 ∧ Cand a θ G U (bx G q.1) q.2) ∧
    ∀ j, Rct U G j → ∀ Q, Cand a θ G U (bx G j) Q → ∀ O : Set Curve, IsOpen O → Q ∈ O → ∃ Q', (j, Q') ∈ D ∧ Q' ∈ O := by
  have h1 : ∀ j, ∃ t ⊆ {Q | Rct U G j ∧ Cand a θ G U (bx G j) Q}, t.Countable ∧ {Q | Rct U G j ∧ Cand a θ G U (bx G j) Q} ⊆ closure t :=
    fun j => (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose t t1 t2 t3 using h1
  refine ⟨⋃ j, (fun Q => (j, Q)) '' t j, countable_iUnion fun j => (t2 j).image _, fun q hq => ?_, fun j hj Q hQ O hO hQO => ?_⟩
  · obtain ⟨j, Q, hQ, rfl⟩ := mem_iUnion.1 hq
    exact t1 j hQ
  · obtain ⟨Q', h2, h3⟩ := mem_closure_iff.1 (t3 j ⟨hj, hQ⟩) O hO hQO
    exact ⟨Q', mem_iUnion.2 ⟨j, Q', h3, rfl⟩, h2⟩

/-- **A measurable choice of the exterior part.** -/
theorem exists_sel (hB : Bx a θ G) (hU : Room a θ U) : ∃ sel : Curve → Curve, Measurable sel ∧
    ∀ R f S, Wall a G R → Pth G U R f S → Good a θ G U R (sel R) := by
  classical
  obtain ⟨D, D1, D2, D3⟩ := exists_list a θ G U
  have ex : ∀ R f S, Wall a G R → Pth G U R f S → ∃ q ∈ D, Disjoint q.2.trace R.trace ∧ R.start ∈ bx G q.1 := fun R f S hR hf => by
    obtain ⟨ε, s, h1, h2, h3, h4, ⟨z, hz, z0, z1, z2⟩, Q, h5, h6⟩ := exists_cand hB hU hR hf
    obtain ⟨Q', h7, h8⟩ := D3 (ε, s) ⟨h1, h2, h3, h4⟩ Q h5 _ (N10_3Fin.isOpen_miss (trace_closed R)) h6
    exact ⟨_, h7, h8, z, ⟨by rw [z0]; show -(ε : ℝ) ≤ 0; linarith, z0.le, z1⟩, z2.symm⟩
  rcases D.eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ => default, measurable_const, fun R f S hR hf => ?_⟩
    obtain ⟨q, hq, -⟩ := ex R f S hR hf
    rw [he] at hq; exact absurd hq (notMem_empty _)
  obtain ⟨g, rfl⟩ := D1.exists_eq_range hne
  let P : ℕ → Curve → Prop := fun k R => Disjoint (g k).2.trace R.trace ∧ R.start ∈ bx G (g k).1
  have hP : ∀ k, MeasurableSet {R | P k R} := fun k => by
    have e : {R | P k R} = {R : Curve | Disjoint R.trace (g k).2.trace} ∩ Curve.start ⁻¹' bx G (g k).1 := by
      ext R; exact and_congr_left fun _ => disjoint_comm
    rw [e]
    exact (N10_3Fin.isOpen_miss (trace_closed _)).measurableSet.inter
      (N1_1.measurable_start ((D2 _ ⟨k, rfl⟩).1.closed hB.valid).measurableSet)
  let P' : ℕ → Curve → Prop := fun k R => P k R ∨ ∀ i, ¬ P i R
  have hP' : ∀ k, MeasurableSet {R | P' k R} := fun k => by
    have e : {R | P' k R} = {R | P k R} ∪ ⋂ i, {R | P i R}ᶜ := by
      ext R; simp only [P', mem_union, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [e]
    exact (hP k).union (MeasurableSet.iInter fun i => (hP i).compl)
  have hex : ∀ R, ∃ k, P' k R := fun R => by
    by_cases h : ∃ k, P k R
    · obtain ⟨k, hk⟩ := h; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  refine ⟨fun R => step G (g (Nat.find (hex R))).1 (g (Nat.find (hex R))).2 R,
    Measurable.find (f := fun k R => step G (g k).1 (g k).2 R) (fun k => measurable_step (D2 _ ⟨k, rfl⟩).1 hB.valid (D2 _ ⟨k, rfl⟩).2.fin) hP' hex,
    fun R f S hR hf => ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, h1, h2⟩ := ex R f S hR hf
  have h3 : P (Nat.find (hex R)) R := (Nat.find_spec (hex R)).resolve_right fun h => h k ⟨h1, h2⟩
  exact step_good hB hR (D2 _ ⟨_, rfl⟩).1 (D2 _ ⟨_, rfl⟩).2 h3.1 h3.2

end IGBlueprint.Lib.N14_1FinTrcLfi
