import IGBlueprint.Lib.N44_1FinFilWlk

/-!
# Node 44.1: FillStep

The curve of `walk` crosses the half-plane, visits each seed once, and its past at a seed is the side of the opening of the two arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_4Fin (cont)

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve} {σ : ℕ → ℝ}

namespace Walk

variable (W : Walk z a c σ)
include W

theorem dense_times : Icc (0 : ℝ) 1 ⊆ closure (range σ) := by
  intro t ht
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨l, u, htl, hO'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  rcases ht.1.eq_or_lt with h | h
  · obtain ⟨i, hi⟩ := W.dense 0 ⟨le_rfl, zero_le_one⟩ (min u 1) ⟨le_min (by linarith [htl.2]) zero_le_one, min_le_right _ _⟩
      (lt_min (by linarith [htl.2]) one_pos)
    exact ⟨σ i, hO' ⟨by linarith [hi.1, htl.1], hi.2.trans_le (min_le_left _ _)⟩, i, rfl⟩
  · obtain ⟨i, hi⟩ := W.dense (max l 0) ⟨le_max_right _ _, max_le (htl.1.le.trans ht.2) zero_le_one⟩ t ht (max_lt htl.1 h)
    exact ⟨σ i, hO' ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans htl.2⟩, i, rfl⟩

/-- A closed condition for the seeds with times in an open set holds for the curve at these times. -/
theorem close {U : Set ℝ} (hU : IsOpen U) {F : Set Sph} (hF : IsClosed F) (h : ∀ i, σ i ∈ U → pt (z i) ∈ F) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (htU : t ∈ U) : c.run t ∈ F := by
  have h1 : t ∈ closure (U ∩ range σ) := hU.inter_closure ⟨htU, W.dense_times ht⟩
  refine closure_minimal ?_ (hF.preimage (cont c)) h1
  rintro _ ⟨hi, i, rfl⟩
  show c.run (σ i) ∈ F
  rw [W.val]; exact h i hi

variable (L : Legs z a)
include L

theorem run_cl {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.run t ∈ closure half :=
  W.close isOpen_univ isClosed_closure (fun i _ => subset_closure (L.seed_half i)) ht trivial

/-- **One visit.** -/
theorem once {i : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : c.run t = pt (z i)) : t = σ i := by
  have key : ∀ {T T' : Set ℂ} {j : ℕ} {U : Set ℝ}, IsOpen T' → Disjoint T T' → IsOpen U → t ∈ U → (∀ l, σ l ∈ U → seed z l ∈ T) →
      seed z i ∈ T' → False := by
    intro T T' j U hT' hTT hU htU h1 h2
    have h3 : c.run t ∈ closure (half ∩ cayley ⁻¹' T) :=
      W.close hU isClosed_closure (fun l hl => subset_closure (s := half ∩ cayley ⁻¹' T) ⟨L.seed_half l, h1 l hl⟩) ht htU
    have h4 : c.run t ∈ half := h ▸ L.seed_half i
    have h5 : IsOpen (half ∩ cayley ⁻¹' T') :=
      (N5_3Fin.continuousOn_toRound.mono subset_closure).isOpen_inter_preimage N17_2Far.isOpen_half hT'
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h3 _ h5 ⟨h4, by rw [mem_preimage, h]; exact h2⟩
    exact disjoint_left.1 hTT hx'.2 hx.2
  have hi := Ioo_subset_Icc_self (W.time i)
  rcases lt_trichotomy t (σ i) with h1 | h1 | h1
  · obtain ⟨j, hj⟩ := W.dense t ht _ hi h1
    exact (key (j := j) (L.split j).openC (L.split j).disj isOpen_Iio (mem_Iio.2 hj.1)
      (fun l hl => L.before_iff.1 ((W.lt l j).2 hl)) (L.before_aft.1 ((W.lt j i).2 hj.2))).elim
  · exact h1
  · obtain ⟨j, hj⟩ := W.dense _ hi t ht h1
    exact (key (j := j) (L.split j).openB (L.split j).disj.symm isOpen_Ioi (mem_Ioi.2 hj.2)
      (fun l hl => L.before_aft.1 ((W.lt j l).2 hl)) (L.before_iff.1 ((W.lt i j).2 hj.1))).elim

theorem times_eq (i : ℕ) : c.times (pt (z i)) = {σ i} := by
  ext t
  constructor
  · rintro ⟨ht, h⟩; exact W.once L ht h
  · rintro rfl; exact ⟨Ioo_subset_Icc_self (W.time i), W.val i⟩

theorem first_eq (i : ℕ) : c.firstTime {pt (z i)} = σ i := by
  have h : {t ∈ unitInterval | c.run t ∈ ({pt (z i)} : Set Sph)} = {σ i} := W.times_eq L i
  unfold Curve.firstTime
  rw [h, csInf_pair]
  exact min_eq_right (W.time i).2.le

end Walk

namespace Legs

variable (L : Legs z a)
include L

/-- The seeds are dense in each open part of the half-plane. -/
theorem seeds_dense {O : Set Sph} (hO : IsOpen O) (h : O ⊆ half) : O ⊆ closure (O ∩ range fun i => pt (z i)) := by
  intro x hx
  refine hO.inter_closure ⟨hx, ?_⟩
  obtain ⟨v, hv, rfl⟩ := h hx
  have h1 : pt v ∈ closure (pt '' range z) := image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, L.seeds.1.2 hv, rfl⟩
  rwa [← range_comp] at h1

omit L in
theorem pull {T : Set ℂ} {x : Sph} (hx : x ∈ half) (h : cayley x ∈ closure T) : x ∈ closure (half ∩ cayley ⁻¹' T) := by
  have hb : cayley x ∈ ball (0 : ℂ) 1 := N5_3Fin.toRound_mem_ball hx
  have h1 : cayley x ∈ closure (ball 0 1 ∩ T) := isOpen_ball.inter_closure ⟨hb, h⟩
  have h2 : ContinuousAt N5_3Fin.ofRound (cayley x) :=
    (N5_3Fin.continuousOn_ofRound.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds hb)
  have h3 := mem_closure_image h2 h1
  rw [show N5_3Fin.ofRound (cayley x) = x from N5_3Fin.ofRound_toRound (subset_closure hx)] at h3
  refine closure_mono ?_ h3
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨N5_3Fin.ofRound_mem_half hy.1, ?_⟩
  show N5_3Fin.toRound _ ∈ T
  rw [N5_3Fin.toRound_ofRound]; exact hy.2

theorem cut_trace {i : ℕ} {x : Sph} (hx : x ∈ half) : cayley x ∈ cutX a i ↔ x ∈ (a .left i).trace ∪ (a .right i).trace := by
  have key : ∀ s : Side, cayley x ∈ ext (a s i) ↔ x ∈ (a s i).trace := fun s => by
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨r, hr, h⟩)
      · exact cayley_inj (L.trace_cl s i hy) (subset_closure hx) h ▸ hy
      · have h1 := norm_half hx
        have h : (r : ℂ) * cayley (a s i).finish = cayley x := h
        rw [← h, norm_mul, norm_shore (L.finish s i), Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])] at h1
        linarith [hr.1]
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  exact or_congr (key _) (key _)

theorem fills (W : Walk z a c σ) : Fills z a c := by
  have hcl : IsClosed c.trace := (isCompact_Icc.image (cont c)).isClosed
  have htr : c.trace = closure half := by
    refine Subset.antisymm ?_ (closure_minimal ?_ hcl)
    · rintro _ ⟨t, ht, rfl⟩; exact W.run_cl L ht
    · refine (L.seeds_dense N17_2Far.isOpen_half Subset.rfl).trans (closure_minimal ?_ hcl)
      rintro _ ⟨-, i, rfl⟩
      exact ⟨σ i, Ioo_subset_Icc_self (W.time i), W.val i⟩
  refine ⟨⟨W.start, W.finish, htr⟩, L.strictDense_before, ⟨fun i => ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [W.times_eq L i]
    exact ⟨σ i, rfl, fun _ h => h⟩
  · have : (fun i => c.firstTime {pt (z i)}) = σ := funext fun i => W.first_eq L i
    rw [this]; exact W.dense_times
  · funext i j
    show (c.firstTime {pt (z i)} < c.firstTime {pt (z j)}) = _
    rw [W.first_eq L, W.first_eq L]
    exact propext (W.lt i j).symm
  · have S := L.split i
    have hT := W.time i
    set A : Set Sph := opening (a .left i) (a .right i)
    set A' : Set Sph := half ∩ cayley ⁻¹' aft a i
    have hc := N5_3Fin.continuousOn_toRound.mono (subset_closure (s := half))
    have oA : IsOpen A := hc.isOpen_inter_preimage N17_2Far.isOpen_half S.openB
    have oA' : IsOpen A' := hc.isOpen_inter_preimage N17_2Far.isOpen_half S.openC
    have dA : Disjoint (closure A) A' :=
      (disjoint_left.2 fun x hx hx' => disjoint_left.1 S.disj hx.2 hx'.2 : Disjoint A A').closure_left oA'
    have past : (c.part 0 (σ i)).trace = closure A := by
      rw [N15_1.trace_part c le_rfl hT.1.le hT.2.le]
      refine Subset.antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image (cont c)).isClosed)
      · have h1 : ∀ t ∈ Ioo 0 (σ i), c.run t ∈ closure A := fun t ht =>
          W.close isOpen_Iio isClosed_closure (fun l hl => subset_closure ((W.lt l i).2 hl)) ⟨ht.1.le, (ht.2.trans hT.2).le⟩ ht.2
        rintro _ ⟨t, ht, rfl⟩
        rw [← closure_Ioo hT.1.ne] at ht
        exact closure_minimal h1 (isClosed_closure.preimage (cont c)) ht
      · refine (L.seeds_dense oA inter_subset_left).trans (closure_minimal ?_ (isCompact_Icc.image (cont c)).isClosed)
        rintro _ ⟨h1, l, rfl⟩
        exact ⟨σ l, ⟨(W.time l).1.le, ((W.lt l i).1 h1).le⟩, W.val l⟩
    unfold PastAt
    simp only
    rw [W.first_eq L, W.times_eq L, past]
    refine ⟨rfl, rfl, ?_⟩
    ext x
    refine and_congr_right fun hx => ?_
    rw [← L.cut_trace hx]
    have hb : cayley x ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 ((norm_half hx).trans one_lt_two)
    constructor
    · intro hf
      by_contra h
      have h1 : cayley x ∈ bef a i ∪ aft a i := by rw [S.cover]; exact ⟨hb, h⟩
      rcases h1 with h1 | h1
      · have hxA : x ∈ A := ⟨hx, h1⟩
        exact hf.2 (interior_maximal subset_closure oA hxA)
      · have h2 : x ∈ closure A := by simpa using hf.1
        exact disjoint_left.1 dA h2 ⟨hx, h1⟩
    · intro h
      refine ⟨subset_closure (pull hx (S.clB h)), fun h1 => ?_⟩
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (pull hx (S.clC h)) _ isOpen_interior h1
      exact disjoint_left.1 dA (interior_subset hy) hy'

end Legs

/-- **FillStep.** -/
theorem fillStep : FillStep := fun z a L => by
  obtain ⟨τ, η, E⟩ := L.line
  obtain ⟨c, σ, W⟩ := L.walk E
  exact ⟨c, L.fills W⟩

end IGBlueprint.Lib.N44_1Fin
