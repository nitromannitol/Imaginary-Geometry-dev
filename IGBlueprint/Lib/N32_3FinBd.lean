import IGBlueprint.Lib.N32_1FinDen

/-!
# Node 32.3: the band between the two rays from a seed

`Bnd`: the open region of the logarithmic chart between a line of the first angle and the next line of the opposite angle. Its
image is the left region `Lf` (`lf_eq`), and the band of the swapped pair gives the right region (`rt_eq`). Both walls are in the
closure of the band (`lower_wall`, `upper_wall`), so both rays are in the closure of both regions (`ray_closure`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d c : ℤ}

/-- The open band above the line `c` of the first angle and below the next line of the opposite angle. -/
def Bnd (e e' : ℂ → PlaneRay) (d c : ℤ) (v : ℂ) : Set ℂ :=
  upSet (line (e v) c) ∩ downSet (line (e' v) (c + 1 - d))

theorem lf_eq : Lf e e' d v = (fun a => Complex.exp a + v) '' Bnd e e' d 0 v := rfl

theorem rt_eq : Rt e e' d v = (fun a => Complex.exp a + v) '' Bnd e' e (1 - d) (0 + 1 - d) v := by
  unfold Rt Bnd
  rw [show (0 : ℤ) + 1 - d + 1 - (1 - d) = 0 + 1 by ring]

theorem open_bnd (W : World k e e' S) (hv : v ∈ S) : IsOpen (Bnd e e' d c v) :=
  (properLine (W.nL v hv) _).sides.1.inter (properLine (W.nR v hv) _).sides.2.1

/-- A closed set which contains the values of a continuous path off a set in which the path does not run contains the path. -/
theorem path_closure {b : ℝ → ℂ} (hb : Continuous b) {A K : Set ℂ} (hK : IsClosed K)
    (h1 : ∀ p q, p < q → ¬ b '' Icc p q ⊆ A) (h2 : ∀ r, b r ∉ A → b r ∈ K) (r : ℝ) : b r ∈ K := by
  by_contra h
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hb) r h
  obtain ⟨_, ⟨s, hs, rfl⟩, h4⟩ := not_subset.1 (h1 r (r + ε / 2) (by linarith))
  refine h3 ?_ (h2 s h4)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  linarith [hs.2]

/-- The lower wall is in the closure of the band. -/
theorem lower_wall (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (r : ℝ) :
    line (e v) c r ∈ closure (Bnd e e' d c v) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  refine path_closure (properLine nL c).cont isClosed_closure
    (fun p q => W.sw.noRun hv hv _ (properLine nL c).cont (prj_line nL _ v) (c + 1 - d) p q) (fun r hr => ?_) r
  have h0 := (properLine nL c).subset_closure_sides (mem_range_self r)
  have h1 : line (e v) c r ∈ downSet (line (e' v) (c + 1 - d)) := by
    have h2 : line (e v) c r ∈ upSet (line (e' v) (c + 1 - d)) ∪ downSet (line (e' v) (c + 1 - d)) := by
      rw [(properLine nR _).sides.2.2.2.1]; exact hr
    exact h2.resolve_left fun h3 => not_up_down nR h3 (closure_mono (sand hd c).1 h0.2)
  rw [Bnd, inter_comm]
  exact (properLine nR (c + 1 - d)).sides.2.1.inter_closure ⟨h1, h0.1⟩

/-- The upper wall is in the closure of the band. -/
theorem upper_wall (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (r : ℝ) :
    line (e' v) (c + 1 - d) r ∈ closure (Bnd e e' d c v) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  refine path_closure (properLine nR (c + 1 - d)).cont isClosed_closure
    (fun p q => W.noRun hv hv _ (properLine nR (c + 1 - d)).cont (prj_line nR _ v) c p q) (fun r hr => ?_) r
  have h0 := (properLine nR (c + 1 - d)).subset_closure_sides (mem_range_self r)
  have h1 : line (e' v) (c + 1 - d) r ∈ upSet (line (e v) c) := by
    have h2 : line (e' v) (c + 1 - d) r ∈ upSet (line (e v) c) ∪ downSet (line (e v) c) := by
      rw [(properLine nL _).sides.2.2.2.1]; exact hr
    exact h2.resolve_right fun h3 => not_down_up nL h3
      (closure_mono (up_sub (properLine nL _) (properLine nR _) (sand hd c).1) h0.1)
  exact (properLine nL c).sides.1.inter_closure ⟨h1, h0.2⟩

/-- The closed band is the band with its two walls. -/
theorem compl_closure_bnd (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    (closure (Bnd e e' d c v))ᶜ = downSet (line (e v) c) ∪ upSet (line (e' v) (c + 1 - d)) := by
  have nR := W.nR v hv
  have nL := W.nL v hv
  refine Subset.antisymm (fun p hp => ?_) ?_
  · by_contra h
    have h1 : p ∈ range (line (e v) c) ∨ p ∈ upSet (line (e v) c) := by
      by_contra h'
      have : p ∈ upSet (line (e v) c) ∪ downSet (line (e v) c) := by
        rw [(properLine nL _).sides.2.2.2.1]; exact fun h2 => h' (Or.inl h2)
      exact this.elim (fun h2 => h' (Or.inr h2)) fun h2 => h (Or.inl h2)
    have h2 : p ∈ range (line (e' v) (c + 1 - d)) ∨ p ∈ downSet (line (e' v) (c + 1 - d)) := by
      by_contra h'
      have : p ∈ upSet (line (e' v) (c + 1 - d)) ∪ downSet (line (e' v) (c + 1 - d)) := by
        rw [(properLine nR _).sides.2.2.2.1]; exact fun h2 => h' (Or.inl h2)
      exact this.elim (fun h2 => h (Or.inr h2)) fun h2 => h' (Or.inr h2)
    refine hp ?_
    rcases h1 with ⟨r, rfl⟩ | h1
    · exact lower_wall W hv hd r
    rcases h2 with ⟨r, rfl⟩ | h2
    · exact upper_wall W hv hd r
    · exact subset_closure ⟨h1, h2⟩
  · rintro p (h | h) h'
    · exact not_down_up nL h (closure_mono inter_subset_left h')
    · exact not_up_down nR h (closure_mono inter_subset_right h')

/-- **Both rays are in the closure of both regions.** -/
theorem ray_closure (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (r : ℝ) :
    (pth e v r ∈ closure (Lf e e' d v) ∧ pth e' v r ∈ closure (Lf e e' d v)) ∧
      pth e v r ∈ closure (Rt e e' d v) ∧ pth e' v r ∈ closure (Rt e e' d v) := by
  have key : ∀ {E : ℂ → PlaneRay} {m : ℤ} {B : Set ℂ}, Nice (E v) → line (E v) m r ∈ closure B →
      pth E v r ∈ closure ((fun a => Complex.exp a + v) '' B) := fun {E m B} hE h => by
    rw [show pth E v r = Complex.exp (line (E v) m r) + v from (exp_line hE m r).symm]
    exact map_mem_closure (f := fun a => Complex.exp a + v) (by fun_prop) h (mapsTo_image _ _)
  have nR := W.nR v hv
  have nL := W.nL v hv
  rw [rt_eq, lf_eq]
  refine ⟨⟨key nL (lower_wall W hv hd r), key nR (upper_wall W hv hd r)⟩, key nL (m := 0 + 1 - d + 1 - (1 - d)) ?_,
    key nR (lower_wall W.sw hv (alt_symm hd) r)⟩
  exact upper_wall W.sw hv (alt_symm hd) r

end IGBlueprint.Lib.N32_3Fin
