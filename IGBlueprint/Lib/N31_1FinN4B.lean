import IGBlueprint.Lib.N31_1FinN4BHub
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 31.1, pieces N4b and N4c: finite nets and finite exits

* `branchDistance_le`: two paths which are joined in a closed disc of radius `R` have joining diameter at most `2 R`.
* `netsOfHub`, `exitsOfHub`: the two pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

variable {x y : ℝ → ℂ} {z w c : ℂ} {R r : ℝ}

theorem crv_part_trace (hx : Ridge x z) {s : ℝ} (hz : z ∈ closedBall c R) (h : ∀ r ≤ s, x r ∈ closedBall c R) :
    ((crv x z).part 0 (ck hx s)).trace ⊆ pt '' closedBall c R := by
  rw [N15_1.trace_part _ le_rfl (ck_mem hx s).1.le (ck_mem hx s).2.le]
  rintro _ ⟨q, hq, rfl⟩
  rcases hq.1.eq_or_lt with rfl | h0
  · exact ⟨z, hz, (run_zero hx).symm⟩
  · obtain ⟨u, rfl⟩ := exists_ck hx ⟨h0, hq.2.trans_lt (ck_mem hx s).2⟩
    exact ⟨x u, h u ((ck_strictMono hx).le_iff_le.1 hq.2), (run_ck hx u).symm⟩

/-- The joining path of two paths which are joined in a disc is in the disc. -/
theorem branchDistance_le (hx : Ridge x z) (hy : Ridge y w) (hxw : z ≠ w → ∀ s, x s ≠ w)
    (hyz : z ≠ w → ∀ t, y t ≠ z) (h : Joined x y (closedBall c R)) (hR : 0 ≤ R) :
    branchDistance (crv x z) (crv y w) ≤ 2 * R := by
  have hz : z ∈ closedBall c R := h.start_mem isClosed_closedBall hx.bot
  have hw : w ∈ closedBall c R := h.symm.start_mem isClosed_closedBall hy.bot
  have hinj : ∀ {a b : ℂ}, pt a = pt b → a = b := fun h => OnePoint.coe_injective h
  have key : ((crv x z).joinPath (crv y w)).trace ⊆ pt '' closedBall c R := by
    unfold Curve.joinPath
    split_ifs with he
    · rw [DefectA06.trace_const]
      rintro _ rfl
      exact ⟨z, hz, (run_zero hx).symm⟩
    · have hzw : z ≠ w := by
        rintro rfl
        exact he ((run_zero hx).trans (run_zero hy).symm)
      obtain ⟨s₀, t₀, h₀, h1, h2⟩ := h
      obtain ⟨s, t, hm, hl⟩ := exists_least hx hy hzw (hxw hzw) (hyz hzw) ⟨s₀, t₀, h₀⟩
      obtain ⟨h3, h4⟩ := hl s₀ t₀ h₀
      have hmg := (isLeast_merger hx hy hm hl).2
      rw [hmg]
      show (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).trace ⊆ _
      rw [N7_3Fin.trace_join, N14_1.trace_rev_eq]
      · exact union_subset (crv_part_trace hx hz fun r hr => h1 r (hr.trans h3))
          (crv_part_trace hy hw fun r hr => h2 r (hr.trans h4))
      · rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, run_ck, run_ck, hm.pos]
  refine (diam_mono (t := closedBall c R) ?_ isBounded_closedBall).trans (diam_closedBall hR)
  intro p hp
  obtain ⟨q, hq, he⟩ := key hp
  exact hinj he ▸ hq

theorem square_bounded (o : ℂ) (s θ : ℝ) {p : ℂ} (hp : p ∈ compactSquare o s θ) :
    ‖p‖ ≤ ‖o‖ + 2 * s := by
  have h1 : ‖(p - o) * cis θ‖ ≤ s + s := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hp.1 hp.2)
  have h2 : ‖cis θ‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I θ
  rw [norm_mul, h2, mul_one] at h1
  have h3 := norm_add_le o (p - o)
  rw [add_sub_cancel] at h3
  linarith

/-- **Piece N4b: finite nets.** -/
theorem netsOfHub : NetsOfHub := by
  intro L hT hH z γ hz hγ
  have hmem : ∀ i, ∃ m, z i ∈ mesh m := fun i => by
    obtain ⟨-, m, a, b, h⟩ : z i ∈ dyadicSeeds ⊤ := hz ▸ mem_range_self i
    exact ⟨m, a, b, h⟩
  intro o s θ hs ε hε I
  obtain ⟨l, hl⟩ := exists_hub hT hH (‖o‖ + 2 * s) (show 0 < ε / 8 by positivity)
  have h1 : ∀ i ∈ I, ∃ y ∈ mesh l, Joined (L (z i)) (L y) (closedBall (z i) (ε / 8)) := fun i hi => by
    obtain ⟨m, hm⟩ := hmem i
    exact hl m _ hm (square_bounded o s θ hi)
  choose! Y hY hJ using h1
  have hfin : (Y '' I).Finite := by
    refine (finite_mesh l (‖o‖ + 2 * s + ε / 8)).subset ?_
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨hY i hi, mem_closedBall_zero_iff.2 ?_⟩
    have h2 : Y i ∈ closedBall (z i) (ε / 8) :=
      (hJ i hi).symm.start_mem isClosed_closedBall (hT.ridge l _ (hY i hi)).bot
    have h3 : ‖Y i - z i‖ ≤ ε / 8 := by rw [← dist_eq_norm]; exact h2
    have h4 := norm_add_le (z i) (Y i - z i)
    rw [add_sub_cancel] at h4
    have := square_bounded o s θ hi
    linarith
  obtain ⟨J, hJI, hJb⟩ := exists_subset_bijOn I Y
  have hJf : J.Finite := Finite.of_finite_image (hJb.image_eq ▸ hfin) hJb.injOn
  have hJe := hJb.image_eq
  refine ⟨J, hJI, hJf, fun i hi => ?_⟩
  obtain ⟨j, hj, hij⟩ : Y i ∈ Y '' J := hJe ▸ mem_image_of_mem Y hi
  refine ⟨j, hj, ?_⟩
  have hji := hJI hj
  have big : ∀ i ∈ I, closedBall (z i) (ε / 8) ⊆ closedBall (Y i) (ε / 4) := fun i hi => by
    have h2 : Y i ∈ closedBall (z i) (ε / 8) :=
      (hJ i hi).symm.start_mem isClosed_closedBall (hT.ridge l _ (hY i hi)).bot
    refine closedBall_subset_closedBall' ?_
    have h3 : dist (z i) (Y i) ≤ ε / 8 := mem_closedBall'.1 h2
    linarith
  have hjoin : Joined (L (z i)) (L (z j)) (closedBall (Y i) (ε / 4)) := by
    have e1 := (hJ i hi).widen (big i hi)
    have e2 := (hJ j hji).widen (big j hji)
    rw [hij] at e2
    exact (e1.trans e2.symm).widen (union_subset Subset.rfl Subset.rfl)
  obtain ⟨m, hm⟩ := hmem i
  obtain ⟨n, hn⟩ := hmem j
  have hm' := mesh_mono (le_max_left m n) hm
  have hn' := mesh_mono (le_max_right m n) hn
  show branchDistance (planeBranch (z i) (γ i)) (planeBranch (z j) (γ j)) < ε
  rw [hγ i, hγ j]
  have := branchDistance_le (hT.ridge _ _ hm') (hT.ridge _ _ hn') (fun hne => hT.avoid _ _ hm' _ hn' hne)
    (fun hne => hT.avoid _ _ hn' _ hm' hne.symm) hjoin (by positivity)
  linarith

/-! ### Exits -/

theorem ExitOf.unique {o p q : ℂ} (hp : ExitOf x o r p) (hq : ExitOf x o r q) : p = q := by
  obtain ⟨s, hs, hs', hs''⟩ := hp
  obtain ⟨t, ht, ht', ht''⟩ := hq
  rcases lt_trichotomy s t with h | h | h
  · have := ht'' s h
    rw [hs, mem_ball, hs'] at this
    exact absurd this (lt_irrefl _)
  · rw [← hs, ← ht, h]
  · have := hs'' t h
    rw [ht, mem_ball, ht'] at this
    exact absurd this (lt_irrefl _)

/-- Paths which are joined in the disc have the same exit. -/
theorem ExitOf.joined {o p : ℂ} (h : Joined x y (ball o r)) (hp : ExitOf x o r p) : ExitOf y o r p := by
  obtain ⟨s, t, ⟨e, he⟩, h1, h2⟩ := h
  obtain ⟨u, hu, hu', hu''⟩ := hp
  have hsu : s ≤ u := by
    by_contra hcon
    have := h1 u (not_le.1 hcon).le
    rw [hu, mem_ball, hu'] at this
    exact lt_irrefl _ this
  refine ⟨e ⟨u, hsu⟩, (he _).trans hu, hu', fun q hq => ?_⟩
  rcases le_total q t with h3 | h3
  · exact h2 q h3
  have h4 : e.symm ⟨q, h3⟩ < ⟨u, hsu⟩ := by
    rw [e.symm_apply_lt]; exact hq
  have h5 := he (e.symm ⟨q, h3⟩)
  rw [e.apply_symm_apply] at h5
  exact (show y q = _ from h5) ▸ hu'' _ h4

/-- **Piece N4c: finite exits in the plane.** -/
theorem exitsOfHub : ExitsOfHub := by
  intro L hT hH o s hs
  obtain ⟨l, hl⟩ := exists_hub hT hH (‖o‖ + 2 * s) hs
  have hf := finite_mesh l (‖o‖ + 3 * s)
  have hb : (⋃ y ∈ mesh l ∩ closedBall 0 (‖o‖ + 3 * s), {p | ExitOf (L y) o (4 * s) p}).Finite :=
    hf.biUnion fun y _ => Set.Subsingleton.finite fun p hp q hq => ExitOf.unique hp hq
  refine hb.subset ?_
  rintro p ⟨m, z, hz, hzo, hp⟩
  have h1 : ‖z - o‖ < 2 * s := by rw [← dist_eq_norm]; exact hzo
  have h2 := norm_add_le o (z - o)
  rw [add_sub_cancel] at h2
  obtain ⟨y, hy, hj⟩ := hl m z hz (by linarith)
  have h3 : y ∈ closedBall z s := hj.symm.start_mem isClosed_closedBall (hT.ridge l y hy).bot
  have h4 : ‖y - z‖ ≤ s := by rw [← dist_eq_norm]; exact h3
  have h5 := norm_add_le z (y - z)
  rw [add_sub_cancel] at h5
  refine mem_biUnion (x := y) ⟨hy, mem_closedBall_zero_iff.2 (by linarith)⟩ ?_
  refine ExitOf.joined (hj.widen (closedBall_subset_ball' ?_)) hp
  have : dist z o < 2 * s := hzo
  linarith

end IGBlueprint.Lib.N31_1Fin
