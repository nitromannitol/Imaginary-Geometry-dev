import IGBlueprint.Lib.N68_3FinCol
import IGBlueprint.Lib.N68_3FinFlp
import IGBlueprint.Lib.N68_3FinEas
import IGBlueprint.Lib.N68_2FinIdx
import IGBlueprint.Lib.N31_7FinWind

/-!
# Node 68.3: an earlier seed in a face with a collar (`collarStep`)

`foot_pos`: at a point `q` close to a real point `v` between the start and the stop, off the rim, the rest of the bank makes one turn more than the shore. So the
index of `q` is positive. The face `V` of the seed does not meet the loop, and `v` is at `V`; so the index of the seed is that of a point `q` of `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N49_3Fin (toH trace_prefix)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj strict_part atPoint_sub atPoint_open mem_atPoint)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft path path_cont path_pt run_rim)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {A : Curve} {u p : ℂ} {X : Curve} {τ α x : Side → ℝ}

/-- The closed half-plane without `v`, turned. -/
theorem half_slit {y : ℂ} {v : ℝ} (hy : 0 ≤ y.im) (hne : y ≠ v) : (y - v) * (-Complex.I) ∈ Complex.slitPlane := by
  have h1 : ((y - v) * (-Complex.I)).re = y.im := by simp
  have h2 : ((y - v) * (-Complex.I)).im = -(y.re - v) := by simp
  rcases hy.lt_or_eq with h | h
  · exact Or.inl (by rw [h1]; exact h)
  · refine Or.inr ?_
    rw [h2]
    exact neg_ne_zero.2 (sub_ne_zero.2 fun h' => hne (Complex.ext (by simpa using h') (by simpa using h.symm)))

/-- The argument at a real end. -/
theorem end_real {v y : ℝ} {q : ℂ} (h : ‖q - v‖ < |y - v|) : (y < v → 0 < endArg v (-Complex.I) q y) ∧ (v < y → endArg v (-Complex.I) q y < 0) := by
  have h1 : (((y : ℂ) - q) / ((y : ℂ) - v)).arg ∈ Ioo (-(π / 2)) (π / 2) := by
    have h2 : 0 < (((y : ℂ) - q) / ((y : ℂ) - v)).re := by
      have h0 : 0 < ‖(y : ℂ) - v‖ := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact (norm_nonneg _).trans_lt h
      have h3 : ((y : ℂ) - q) / ((y : ℂ) - v) = 1 - (q - v) / ((y : ℂ) - v) := by
        have : (y : ℂ) - v ≠ 0 := norm_pos_iff.1 h0
        field_simp; ring
      rw [h3, Complex.sub_re, Complex.one_re]
      have h4 := Complex.re_le_norm ((q - v) / ((y : ℂ) - v))
      rw [norm_div] at h4
      have h5 : ‖q - v‖ / ‖(y : ℂ) - v‖ < 1 := (div_lt_one h0).2 (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact h)
      linarith
    exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
  have e1 : ((y : ℂ) - v) * (-Complex.I) = ((v - y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold endArg
  rw [e1]
  constructor
  · intro h2
    rw [Complex.arg_real_mul _ (sub_pos.2 h2), Complex.arg_I]; linarith [h1.1]
  · intro h2
    have e2 : ((v - y : ℝ) : ℂ) * Complex.I = ((y - v : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    rw [e2, Complex.arg_real_mul _ (sub_pos.2 h2), Complex.arg_neg_I]; linarith [h1.2]

/-- The argument below a point near `v` at a real point. -/
theorem low_real {v y : ℝ} {q : ℂ} (hq : q ∈ H) (h : ‖q - v‖ < |y - v|) :
    (y < v → low q (realPt y) ∈ Ioo (-π) (-(π / 2))) ∧ (v < y → low q (realPt y) ∈ Ioo (-(π / 2)) 0) := by
  have hq' : 0 < q.im := hq
  have e1 : low q (realPt y) = ((y : ℂ) - q).arg := rfl
  have him : ((y : ℂ) - q).im < 0 := by rw [Complex.sub_im, Complex.ofReal_im]; linarith
  have h0 : ((y : ℂ) - q).arg < 0 := Complex.arg_neg_iff.2 him
  have h1 := (abs_le.1 (Complex.abs_re_le_norm (q - v)))
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [e1]
  constructor
  · intro h2
    rw [abs_of_neg (sub_neg.2 h2)] at h
    have hre : ((y : ℂ) - q).re < 0 := by rw [Complex.sub_re, Complex.ofReal_re]; linarith [h1.1]
    refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
    by_contra! h3
    have h4 := (Complex.neg_pi_div_two_le_arg_iff).1 h3
    rcases h4 with h4 | h4
    · linarith
    · linarith
  · intro h2
    rw [abs_of_pos (sub_pos.2 h2)] at h
    have hre : 0 < ((y : ℂ) - q).re := by rw [Complex.sub_re, Complex.ofReal_re]; linarith [h1.2]
    exact ⟨(abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).1, h0⟩

/-- **The rest of the bank turns once more than the shore.** -/
theorem foot_pos (hB : Bks u (geometricBanks K w u g) X) {s : Side} {τ α x : ℝ} (hF : Foot K w u g s τ α x)
    (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim) {v : ℝ} (hv : 0 < s.opp.sign * v) (hvx : s.opp.sign * v < s.opp.sign * x)
    (hoff : realPt v ∉ coverIn u '' (geometricBanks K w u g).rim) : ∀ᶠ q in 𝓝 (v : ℂ), q ∈ H → ∀ a, Lft (path (geometricBanks K w u g) u s) q τ 1 a →
      0 < s.sign * ((low q (pt 0) - low q (realPt x)) - (a 1 - a τ)) := by
  have hu := hB.mem
  set γ := path (geometricBanks K w u g) u s with hγ
  have hτ1 : τ ≤ 1 := hF.time.2.le
  have hsubI : Icc τ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hF.time.1.le le_rfl
  have hc : ContinuousOn γ (Icc τ 1) := (path_cont hu hB.occ hpo s).2.mono hsubI
  have hpt : ∀ t ∈ Icc τ 1, pt (γ t) = coverIn u ((geometricBanks K w u g s).run t) := fun t ht => path_pt hpo s (hsubI ht)
  have hne : ∀ t ∈ Icc τ 1, γ t ≠ v := fun t ht e => hoff ⟨_, run_rim _ s (hsubI ht), by rw [← hpt t ht, e]; rfl⟩
  have him : ∀ t ∈ Icc τ 1, 0 ≤ (γ t).im := fun t ht => by
    refine N1_1.mem_closure_half ?_
    rw [hpt t ht]
    exact cover_closed hu (hB.sub s (run_mem _ (hsubI ht)))
  have hcomp : IsCompact (γ '' Icc τ 1) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl (v : ℂ) (by rintro ⟨t, ht, e⟩; exact hne t ht e)
  have e1 : γ 1 = ((0 : ℝ) : ℂ) := by
    refine OnePoint.coe_injective ?_
    show pt (γ 1) = pt _
    rw [hpt 1 ⟨hτ1, le_rfl⟩, show (geometricBanks K w u g s).run 1 = pole from hB.run1 s, N56_9Fin.coverIn_pole hu, Complex.ofReal_zero]
  have eτ : γ τ = (x : ℂ) := by
    refine OnePoint.coe_injective ?_
    show pt (γ τ) = pt _
    rw [hpt τ ⟨le_rfl, hτ1⟩, hF.run, hF.val]; rfl
  filter_upwards [Metric.ball_mem_nhds (v : ℂ) hρ] with q hq hqH a ha
  rw [mem_ball_iff_norm] at hq
  have hfar : ∀ t ∈ Icc τ 1, ‖q - v‖ < ‖γ t - v‖ := fun t ht => hq.trans_le (by
    by_contra! h3
    exact hball (mem_ball_iff_norm.2 h3) ⟨t, ht, rfl⟩)
  have h1 := near_turn (ζ := v) (κ := -Complex.I) hτ1 hc ha (neg_ne_zero.2 Complex.I_ne_zero) (fun t ht => half_slit (him t ht) (hne t ht))
    fun t ht => quot_slit (hfar t ht)
  have f1 := hfar 1 ⟨hτ1, le_rfl⟩
  have f2 := hfar τ ⟨le_rfl, hτ1⟩
  rw [e1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at f1
  rw [eτ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at f2
  rw [h1, e1, eτ, ← N7_3Fin.realPt_zero]
  obtain ⟨a1, a2⟩ := end_real f1
  obtain ⟨b1, b2⟩ := end_real f2
  obtain ⟨c1, c2⟩ := low_real hqH f1
  obtain ⟨d1, d2⟩ := low_real hqH f2
  cases s <;> simp only [Side.opp, Side.sign, one_mul] at hv hvx ⊢
  · have := a1 hv; have := b2 hvx; have := c1 hv; have := d2 hvx
    linarith [this.1, this.2, (c1 hv).1, (c1 hv).2]
  · have hv' : v < 0 := by linarith
    have hx' : x < v := by linarith
    have := a2 hv'; have := b1 hx'
    linarith [(c2 hv').1, (c2 hv').2, (d1 hx').1, (d1 hx').2]

/-- The loop of the two arms is in the image of the rim and off the half-plane. -/
theorem loop_sub (hB : Bks u (geometricBanks K w u g) X) (hF : ∀ s, Foot K w u g s (τ s) (α s) (x s)) (hpo : pole ∉ coverIn u '' (geometricBanks K w u g).rim)
    {E : Curve} (hE : exteriorClose K w u g E) : (stoppedLoop K w u g E).trace ⊆ coverIn u '' (geometricBanks K w u g).rim ∪ halfᶜ := by
  have hpic := feet_pic hB hF hpo
  have hend := feet_ends hB hF hpo
  have harm : ∀ s, (stoppedArm K w u g s).trace ⊆ coverIn u '' (geometricBanks K w u g).rim := fun s => by
    obtain ⟨φ, hφ, h1⟩ := hpic.clock s
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, er⟩ := hφ.surj ht
    have h2 := h1 r hr
    rw [er] at h2
    have hrt : τ s * r ∈ Icc (0 : ℝ) 1 := unitInterval.mul_mem ⟨(hF s).time.1.le, (hF s).time.2.le⟩ hr
    rw [h2, path_pt hpo s hrt]
    exact ⟨_, run_rim _ s hrt, rfl⟩
  obtain ⟨E1, E2, E3, -, E5⟩ := hE
  have hEs : E.trace ⊆ halfᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, show E.run 0 = _ from E1, (hend _).2]; exact N7_3Fin.realPt_not_half _
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, show E.run 1 = _ from E2, (hend _).2]; exact N7_3Fin.realPt_not_half _
    · exact E3 ⟨t, ⟨h1, h2⟩, rfl⟩
  have hext : N68_2Fin.Ext (stoppedArm K w u g) E := ⟨fun s => by rw [(hend s).1, (hend s.opp).1], E1, E2, E5⟩
  intro y hy
  rcases hext.trace hy with (h1 | h1) | h1
  · exact Or.inl (harm _ h1)
  · exact Or.inr (hEs h1)
  · exact Or.inl (harm _ h1)

/-- **The image of the rim is in the past and the closed cell.** -/
theorem Sit.rim_sub (h : Sit R K w g e z A) (j : ℕ) :
    coverIn (z j) '' (geometricBanks K w (z j) g).rim ⊆ (Fusion.past (fusedAt K w g (z j))).trace ∪ closure ((Fusion.past (fusedAt K w g (z j))).atPoint (z j)) := by
  have hu : z j ∈ H := (h.good j).pos
  have hw := (h.good j).run.whole
  have hA := (h.good j).run.gen
  set r := Fusion.r (fusedAt K w g (z j)) with hr
  set T := Fusion.time (fusedAt K w g (z j)) with hT
  have hB := bks_of hu (h.shape j)
  have hP : (Fusion.past (fusedAt K w g (z j))).trace = toH (z j) '' r.trace T := N49_3Fin.cut_trace hw hu _
  have hc : toH (z j) '' r.dom T = (Fusion.past (fusedAt K w g (z j))).atPoint (z j) := by
    show N64_8Fin.Dm (z j) r T = connectedComponentIn (half \ (Fusion.past (fusedAt K w g (z j))).trace) (pt (z j))
    rw [N64_8Fin.dom_eq hw hu, hP]
  rintro _ ⟨y, hy, rfl⟩
  have h1 : y ∈ (N57_2Fin.liftC r).trace := by
    rw [← lift_eq (h.good j)]; exact N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hB.occ.1.1) hy
  rcases N67_2Fin.lift_points hw hA h1 with rfl | ⟨t, rfl⟩
  · rw [N56_9Fin.coverIn_zero]
    exact Or.inr (subset_closure (h.cel.cut j).mem)
  · have h2 : coverIn (z j) (N57_2Fin.wp (N57_2Fin.lc r t)) = toH (z j) (r.tip t) := by
      show diskToHalf (z j) (coverDisk (z j) _) = diskToHalf (z j) (pt _)
      rw [N67_2Fin.cover_prj _ (N57_2Fin.wp_ne _), N67_2Fin.prj_lift (u := z j) hA (h.good j).start]
    rw [h2]
    rcases le_total t T with h3 | h3
    · exact Or.inl (by rw [hP]; exact ⟨_, ⟨t, ⟨zero_le, h3⟩, rfl⟩, rfl⟩)
    · refine Or.inr ?_
      rw [← hc]
      exact image_closure_subset_closure_image (N49_3Fin.continuous_toH hu) ⟨_, N67_2Fin.tip_cl hw hA h3, rfl⟩

/-- **The step `CollarStep`.** -/
theorem collarStep : CollarStep := by
  intro R K w g e z A _ h i j hij hcol hlt
  have hu : z j ∈ H := (h.good j).pos
  have hp : z i ∈ H := (h.good i).pos
  have hB := bks_of hu (h.shape j)
  have hpo := h.away j
  have hcut := h.cel.cut j
  have hoffp : pt (z i) ∉ (Fusion.past (fusedAt K w g (z j))).trace := h.off_past hij
  choose τ α x hF using foot_of hu (h.shape j) (h.stop j)
  obtain ⟨s, v, v1, v2, v3, v4⟩ := h.far hij hcol hlt
  set V := (Fusion.past (fusedAt K w g (z j))).atPoint (z i) with hV
  have hrs := h.rim_sub j
  -- the label and the face are off the image of the rim
  have hvf : realPt v ∈ frontier half := N47_2Fin.realPt_front v
  have hvr : realPt v ∉ coverIn (z j) '' (geometricBanks K w (z j) g).rim := fun h' => (hrs h').elim v1 fun h2 => hcut.no ⟨_, ⟨hvf, v1⟩, h2⟩
  have hVd : Disjoint V (coverIn (z j) '' (geometricBanks K w (z j) g).rim) := disjoint_left.2 fun y hy h' => by
    rcases hrs h' with h2 | h2
    · exact (atPoint_sub hy).2 h2
    · obtain ⟨y', h3, h4⟩ := mem_closure_iff.1 h2 _ atPoint_open hy
      have h5 : V = (Fusion.past (fusedAt K w g (z j))).atPoint (z j) := (connectedComponentIn_eq h3).trans (connectedComponentIn_eq h4).symm
      exact hcut.no (h5 ▸ hcol)
  -- a point of the face near the label
  have hnear := foot_pos hB (hF s) hpo v3 (v4 _ _ _ (hF s)) hvr
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℂ, pt q ∈ V ∧ (q ∈ H → ∀ a, Lft (path (geometricBanks K w (z j) g) (z j) s) q (τ s) 1 a →
      0 < s.sign * ((low q (pt 0) - low q (realPt (x s))) - (a 1 - a (τ s)))) := by
    obtain ⟨O, hO, hO1, hO2⟩ := _root_.eventually_nhds_iff.1 hnear
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 v2 (pt '' O) (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO1) ⟨_, hO2, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hy1
    exact ⟨q, hy2, hO q hq⟩
  have hqH : q ∈ H := by
    obtain ⟨q', hq', e'⟩ := (atPoint_sub hq1).1
    rwa [OnePoint.coe_injective e'] at hq'
  obtain ⟨n, n1, n2⟩ := index_sum hB hF hqH hpo (disjoint_left.1 hVd hq1)
  -- the index near the label is positive
  have hns : 1 ≤ n s := by
    have hc := (path_cont hu hB.occ hpo s).2
    obtain ⟨a, ha⟩ := exists_lft hc fun t ht e' => disjoint_left.1 hVd hq1 ⟨_, run_rim _ s ht, by rw [← path_pt hpo s ht, e']⟩
    have ha' := ha.mono (hF s).time.1.le le_rfl
    have h1 := hq2 hqH a ha'
    rw [n2 s a ha'] at h1
    by_contra! h2
    have h3 : n s = 0 := by omega
    rw [h3, Nat.cast_zero, zero_mul] at h1; exact lt_irrefl _ h1
  -- the index of the seed is the same
  obtain ⟨m, m1, -⟩ := index_sum hB hF hp hpo (h.off i j hij).1
  refine ⟨_, ?_, m1⟩
  obtain ⟨E, hE⟩ := closeStep K w (z j) g (h.stop j)
  have hloop := loop_sub hB hF hpo hE
  have hVp : IsPreconnected (pt ⁻¹' V) := N67_2Fin.pre_conn isPreconnected_connectedComponentIn fun h' => N17_2Comp.pole_not_mem_half (atPoint_sub h').1
  have key := N31_7Fin.winds_const hVp (disjoint_left.2 fun y hy h' => by
      rcases hloop h' with h2 | h2
      · exact disjoint_left.1 hVd hy h2
      · exact h2 (atPoint_sub hy).1) (z := z i) (w := q) (mem_atPoint hp hoffp) hq1 (m1 E hE) (n1 E hE)
  rw [key]
  have h5 : (0 : ℤ) ≤ if Occ K w g q (z j) then 1 else 0 := by split_ifs <;> simp
  cases s <;> omega

end IGBlueprint.Lib.N68_3Fin
