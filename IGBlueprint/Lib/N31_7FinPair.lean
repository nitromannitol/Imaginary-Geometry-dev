import IGBlueprint.Lib.N31_7FinPort
import IGBlueprint.Lib.N31_2FinNet

/-!
# Node 31.7: rays from both sides of a third ray

`opp_ports`: about the seed of a ray `e`, rays which start on the two sides of a flat piece of `e` and merge with it in this
neighbourhood have the ports `0` and `1` of one strip. `joined_of_fork`: they are joined in the neighbourhood. `path_trace`: the
trace of the joined path of two rays.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {e : PlaneRay} {v u u' z w : ℂ} {x₀ x x' y : ℝ → ℂ} {N : Set ℂ} {f : Flattening} {φ : ℂ → ℂ} {s : ℝ}

/-- Another lift of `e` does not pass through a point which is visited once. -/
theorem other_line (H : Hub e v) (hN : Nb (pos e v) s f N) {m : ℤ} (hm : m ≠ 0) : line e 0 s ∉ range (line e m) := by
  rintro ⟨r, hr⟩
  have h1 : pos e v r = pos e v s := by rw [← exp_line H.nice m r, ← exp_line H.nice 0 s, hr]
  rw [hN.once r h1, ← zero_add m, line_turn, add_eq_left] at hr
  exact hm (turn_eq_zero hr)

/-- The strips on the two sides. -/
theorem side_gap (H : Hub e v) (hN : Nb (pos e v) s f N) (hφ : Br v N φ) (h0 : φ (pos e v s) = line e 0 s) :
    (∀ w ∈ sd2 f N .right, φ w ∈ Gap e 0) ∧ ∀ w ∈ sd2 f N .left, φ w ∈ Gap e (-1) := by
  have hl := properLine H.nice
  obtain ⟨W, hW, hsd⟩ := N29_1.oriented_projected_sides (a := (⟨univ, line e 0, fun _ _ => 0, 0⟩ : Passage)) (z := v)
    (F := f) (s := s) (hl 0) (by
      have h1 := hN.str
      rw [← prj_line H.nice 0 v] at h1
      exact h1)
  change ∀ w ∈ W, (0 < (f.F (Complex.exp w + v)).im ↔ w ∈ upSet (line e 0)) ∧
    ((f.F (Complex.exp w + v)).im < 0 ↔ w ∈ downSet (line e 0)) at hsd
  change W ∈ 𝓝 (line e 0 s) at hW
  have hcl := (hl 0).subset_closure_sides (mem_range_self s)
  have h1 : line e 0 s ∈ downSet (line e (0 + 1)) := by
    obtain ⟨-, -, -, hcov, -⟩ := (hl (0 + 1)).sides
    have h2 : line e 0 s ∈ upSet (line e (0 + 1)) ∪ downSet (line e (0 + 1)) := by
      rw [hcov]; exact other_line H hN (by norm_num)
    exact h2.resolve_left fun h => not_up_down H.nice h (closure_mono (H.mono 0) hcl.2)
  have h2 : line e 0 s ∈ upSet (line e (-1)) := by
    obtain ⟨-, -, -, hcov, -⟩ := (hl (-1)).sides
    have h2 : line e 0 s ∈ upSet (line e (-1)) ∪ downSet (line e (-1)) := by
      rw [hcov]; exact other_line H hN (by norm_num)
    exact h2.resolve_right fun h => not_down_up H.nice h (closure_mono (H.up_le (by norm_num)) hcl.1)
  have hoff : ∀ d m, Disjoint (φ '' sd2 f N d) (range (line e m)) := fun d m => disjoint_left.2 (by
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr⟩
    have h3 := exp_line (v := v) H.nice m r
    rw [hr, hφ.val w hw.1] at h3
    exact hN.notMem (h3 ▸ hw))
  have hc : ContinuousAt φ (pos e v s) := hφ.cont.continuousAt (hN.opn.mem_nhds hN.mem)
  have key : ∀ d (c : ℤ) (O : Set ℂ), IsOpen O → line e 0 s ∈ O → (∀ w ∈ sd2 f N d, φ w ∈ W → φ w ∈ O → φ w ∈ Gap e c) →
      ∀ w ∈ sd2 f N d, φ w ∈ Gap e c := fun d c O hO hs h => by
    have hV : φ ⁻¹' (W ∩ O) ∈ 𝓝 (pos e v s) := hc.preimage_mem_nhds (by rw [h0]; exact inter_mem hW (hO.mem_nhds hs))
    obtain ⟨q, hq, hqd⟩ := hN.near d _ hV
    have h3 := gap_of_conn H.nice ((hN.side d).image φ (hφ.cont.mono inter_subset_left)) (hoff d) ⟨q, hqd, rfl⟩
      (h q hqd hq.1 hq.2)
    exact fun w hw => h3 ⟨w, hw, rfl⟩
  refine ⟨key .right 0 _ (hl (0 + 1)).sides.2.1 h1 fun w hw h3 h4 => ⟨?_, h4⟩,
    key .left (-1) _ (hl (-1)).sides.1 h2 fun w hw h3 h4 => ⟨h4, ?_⟩⟩
  · refine (hsd _ h3).1.1 ?_
    rw [hφ.val w hw.1]
    have h5 : 0 < Side.right.sign * (f.F w).im := hw.2
    simpa [Side.sign] using h5
  · show φ w ∈ downSet (line e (-1 + 1))
    rw [show (-1 + 1 : ℤ) = 0 by norm_num]
    refine (hsd _ h3).2.1 ?_
    rw [hφ.val w hw.1]
    have h5 : 0 < Side.left.sign * (f.F w).im := hw.2
    simpa [Side.sign] using h5

/-- The branch along the ray itself. -/
theorem branch_line (H : Hub e v) (hN : Nb (pos e v) s f N) (hφ : Br v N φ) (h0 : φ (pos e v s) = line e 0 s) {r : ℝ}
    (hr : pos e v r ∈ N) : φ (pos e v r) = line e 0 r := by
  have hin : ∀ t ∈ uIcc s r, pos e v t ∈ N := fun t ht => by
    rcases le_total s r with h | h
    · rw [uIcc_of_le h] at ht; exact hN.conv s r hN.mem hr t ht
    · rw [uIcc_of_ge h] at ht; exact hN.conv r s hr hN.mem t ht
  have : PreconnectedSpace (uIcc s r) := Subtype.preconnectedSpace isPreconnected_uIcc
  exact eq_of_lift (X := uIcc s r) (f := fun t => φ (pos e v t)) (g := fun t => line e 0 t)
    (hφ.cont.comp_continuous ((H.nice.ridge v).cont.comp continuous_subtype_val) fun t => hin t.1 t.2)
    ((properLine H.nice 0).cont.comp continuous_subtype_val)
    (fun t => add_right_cancel (b := v) ((hφ.val _ (hin t.1 t.2)).trans (exp_line H.nice 0 t).symm))
    ⟨s, left_mem_uIcc⟩ h0 ⟨r, right_mem_uIcc⟩

/-- **Opposite ports.** -/
theorem opp_ports (H : Hub e v) (hN : Nb (pos e v) s f N) (hb : N ⊆ ball (pos e v s) (dist (pos e v s) v))
    (hA : Arm e v x u) (hA' : Arm e v x' u') (hu : u ∈ sd2 f N .right) (hu' : u' ∈ sd2 f N .left)
    (hm : ∃ s' t', Mat (pos e v) x s' t' ∧ ∀ r ≤ t', x r ∈ N) (hm' : ∃ s' t', Mat (pos e v) x' s' t' ∧ ∀ r ≤ t', x' r ∈ N) :
    Attached e v 0 (crv x u) 0 ∧ Attached e v 0 (crv x' u') 1 := by
  obtain ⟨φ, hφ, h0⟩ := exists_branch (w₀ := line e 0 s) (exp_line H.nice 0 s) hb
  obtain ⟨g1, g2⟩ := side_gap H hN hφ h0
  obtain ⟨s₁, t₁, m1, n1⟩ := hm
  obtain ⟨s₂, t₂, m2, n2⟩ := hm'
  have e1 : φ (x t₁) = line e 0 s₁ := by
    have h1 := n1 t₁ le_rfl
    rw [← m1.pos] at h1 ⊢
    exact branch_line H hN hφ h0 h1
  have e2 : φ (x' t₂) = line e 0 s₂ := by
    have h1 := n2 t₂ le_rfl
    rw [← m2.pos] at h1 ⊢
    exact branch_line H hN hφ h0 h1
  refine ⟨attached_of (n := 0) H hA hN.opn hφ hu.1 ?_ m1 n1 e1 (by simp), attached_of (n := 1) H hA' hN.opn hφ hu'.1 ?_ m2 n2 e2 (by simp)⟩
  · rw [turn_zero, add_zero]; exact g1 u hu
  · have h1 := g2 u' hu'
    have h2 := (shift_sides H.nice (-1) 1 (φ u')).1.2 h1.1
    have h3 := (shift_sides H.nice (-1 + 1) 1 (φ u')).2.2 h1.2
    exact ⟨h2, h3⟩

/-! ### Joining in the neighbourhood -/

theorem joined_symm {S : Set ℂ} (h : Joined x y S) : Joined y x S := by
  obtain ⟨a, b, hm, h1, h2⟩ := h
  exact ⟨b, a, hm.symm, h2, h1⟩

theorem joined_of_fork (hN : Nb x₀ s f N) (hx : Ridge x u) (hm : ∃ s' t', Mat x₀ x s' t' ∧ ∀ r ≤ t', x r ∈ N)
    (hm' : ∃ s' t', Mat x₀ x' s' t' ∧ ∀ r ≤ t', x' r ∈ N) (hx' : Ridge x' u') : Joined x x' N := by
  have key : ∀ {y y' : ℝ → ℂ} {w : ℂ} {s₁ t₁ s₂ t₂ : ℝ}, Ridge y w → s₁ ≤ s₂ → Mat x₀ y s₁ t₁ → (∀ r ≤ t₁, y r ∈ N) →
      Mat x₀ y' s₂ t₂ → (∀ r ≤ t₂, y' r ∈ N) → Joined y y' N := by
    intro y y' w s₁ t₁ s₂ t₂ hy hs m1 n1 m2 n2
    obtain ⟨τ, hτ, m3, -⟩ := m1.later hs
    refine ⟨τ, t₂, m3.symm.trans m2, fun q hq => ?_, n2⟩
    rcases le_total q t₁ with h | h
    · exact n1 q h
    obtain ⟨r, hr, m4, -⟩ := m1.symm.later h
    have hrs : r ≤ s₂ := by
      by_contra hcon
      exact absurd (mat_lt hy m3 m4.symm (not_le.1 hcon)) (not_lt.2 hq)
    rw [m4.pos]
    exact hN.conv s₁ s₂ (by rw [m1.pos]; exact n1 _ le_rfl) (by rw [m2.pos]; exact n2 _ le_rfl) r ⟨hr, hrs⟩
  obtain ⟨s₁, t₁, m1, n1⟩ := hm
  obtain ⟨s₂, t₂, m2, n2⟩ := hm'
  rcases le_total s₁ s₂ with h | h
  · exact key hx h m1 n1 m2 n2
  · exact joined_symm (key hx' h m2 n2 m1 n1)

/-! ### The joined path -/

theorem path_ends (hx : Ridge x z) (hy : Ridge y w) (hzw : z ≠ w) (hxw : ∀ s, x s ≠ w) (hyz : ∀ t, y t ≠ z) (hm : Mrg x y) :
    IsLeast ((crv x z).tailPairs (crv y w)) ((crv x z).merger (crv y w)) ∧
      ((crv x z).joinPath (crv y w)).start = pt z ∧ ((crv x z).joinPath (crv y w)).finish = pt w ∧
      ((crv x z).joinPath (crv y w)).finiteTrace ⊆ tr x z ∪ tr y w ∧
      ∀ S, z ∈ S → w ∈ S → Joined x y S → ((crv x z).joinPath (crv y w)).finiteTrace ⊆ S := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  obtain ⟨s, t, hst, hl⟩ := exists_least hx hy hzw hxw hyz hm
  have hne : ¬ (crv x z).start = (crv y w).start := fun he =>
    hzw (hinj ((run_zero hx).symm.trans (he.trans (run_zero hy))))
  obtain ⟨g1, g2⟩ := isLeast_merger hx hy hst hl
  have hj : (crv x z).joinPath (crv y w) = ((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev := by
    unfold Curve.joinPath
    rw [ite_eq_right hne, g2]
  have hab : ((crv x z).part 0 (ck hx s)).finish = ((crv y w).part 0 (ck hy t)).rev.start := by
    rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, run_ck, run_ck, hst.pos]
  have key : ((crv x z).joinPath (crv y w)).finiteTrace = insert z (x '' Iic s) ∪ insert w (y '' Iic t) := by
    rw [hj]
    show pt ⁻¹' (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).trace = _
    rw [N7_3Fin.trace_join hab, N14_1.trace_rev_eq, N31_2Fin.crv_part_eq, N31_2Fin.crv_part_eq, ← image_union,
      preimage_image_eq _ hinj]
  refine ⟨g2 ▸ g1, ?_, ?_, ?_, fun S hz hw ⟨s', t', hm', h1, h2⟩ => ?_⟩
  · rw [hj, N31_6.start_join hab, N31_6.start_part]; exact run_zero hx
  · rw [hj, N31_6.finish_join hab, N31_6.finish_rev, N31_6.start_part]; exact run_zero hy
  · rw [key]
    exact union_subset_union (insert_subset_insert (image_subset_range _ _)) (insert_subset_insert (image_subset_range _ _))
  · rw [key]
    obtain ⟨h3, h4⟩ := hl s' t' hm'
    refine union_subset (insert_subset hz ?_) (insert_subset hw ?_)
    · rintro _ ⟨r, hr, rfl⟩; exact h1 r ((mem_Iic.1 hr).trans h3)
    · rintro _ ⟨r, hr, rfl⟩; exact h2 r ((mem_Iic.1 hr).trans h4)

end IGBlueprint.Lib.N31_7Fin
