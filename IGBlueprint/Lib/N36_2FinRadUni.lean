import IGBlueprint.Lib.N36_2FinReaUni
import IGBlueprint.Lib.N36_2FinWidSht
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 36.2, `RadStep`: a scaled disk is determined by its window, with its argument

`lens_same` of `N36_2FinReaUni` gives the argument of the derivative up to a multiple of the full turn. Here the multiple is zero:
the exponential is injective on the gap of the walls (`gap_inj`), so the lifted maps agree (`lift_eq`), and the calibration on the right
wall fixes the turn (`turn_eq`). `lens_full`: the charts, the lifted maps and the arguments of the two disks agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Gp Bd gap_eq rel_index wls_eq bd_shift bd_disj)
open IGBlueprint.Lib.N31_6Fin (turn)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls Diag exists_walls turn_diag argument_eq)

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l l' : Lens} {F : ℂ → ℂ} {T T' : ℂ → ℂ → ℝ}

/-- The two walls of a disk of the future: the exponential is injective between them, and the right one is a proper line without end. -/
theorem gap_inj (hq : dyadicSeeds ⊤ ⊆ range q) (G : Geo k q L R c) (h : Fit k (L i) (R i) l) :
    let b := incidentPair k (wls (L i) (R i)) .right
    InjOn Complex.exp (b.1.gapRegion b.2) ∧ N29_1.ProperLine b.1.pos ∧ N29_1.ProperLine b.2.pos ∧ b.1.I = univ := by
  obtain ⟨e, e', W, F, hL, hR⟩ := G.world
  have hv : q i ∈ range q := mem_range_self i
  obtain ⟨d, hd⟩ := W.alt _ hv
  obtain ⟨a, ha⟩ := hL i
  obtain ⟨b, hb⟩ := hR i
  have e1 : wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex (b - a)).sequence) := by rw [ha, hb]; exact wls_eq (W.nL _ hv) a b
  have n1 := rel_index W hq F hv hd e1 (fun hk => G.one hk i) (fun hk => G.many hk i .right) h.1
  rw [e1]
  have p1 := N34_5Fin.sheet_pos (W.nR _ hv) (Seed.flow k 0 0) (-π / 2) (b - a) 0
  have p2 := N34_5Fin.sheet_pos (W.nL _ hv) (Seed.flow k 0 0) (π / 2) 0 0
  rw [N26_1Fin.addIndex_zero] at p2
  refine ⟨?_, ?_, ?_, N36_2Fin.sheet_I (W.nR _ hv) (Seed.flow k 0 0) (-π / 2) (b - a) 0⟩
  · rw [gap_eq (W.nL _ hv) (W.nR _ hv) (b - a), n1]
    have hB : Gp e e' (q i) (-d) = Bd e e' d (q i) (-d) := by unfold Gp Bd; rw [neg_add_cancel]
    rw [hB]
    intro x hx y hy hxy
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
    have hj' : x = y + turn j := by rw [hj]; unfold turn fullTurn; push_cast; ring
    have h1 := (bd_shift W hv (d := d) j).2 hy
    rw [← hj'] at h1
    have h2 := bd_disj W hv hd hx h1
    have h3 : j = 0 := by omega
    rw [hj, h3]; simp
  · show N29_1.ProperLine (sheets _ _ _ 0).pos
    rw [p1]; exact N29_11Fin.properLine (W.nR _ hv) _
  · show N29_1.ProperLine (sheets _ _ _ 0).pos
    rw [p2]; exact N29_11Fin.properLine (W.nL _ hv) _

/-- Two lifts of one map agree up to a multiple of the full turn, on the closed half-plane without the origin. -/
theorem turn_int (hd : DifferentiableOn ℂ F H) (hi : InjOn F (closure H \ {0})) (h : PairLift (closure H \ {0}) F T)
    (h' : PairLift (closure H \ {0}) F T') : ∃ j : ℤ, ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w → T z w = T' z w + j * (2 * π) := by
  have hs := N29_7Fin.H_sub
  have m : ∀ {T}, PairLift (closure H \ {0}) F T → PairLift H F T := fun h =>
    ⟨h.1.mono fun z hz => ⟨hs hz.1, hs hz.2.1, hz.2.2⟩, fun z hz w hw => h.2 z (hs hz) w (hs hw)⟩
  obtain ⟨Θ, a1, a2, a3⟩ := turn_diag hd (hi.mono hs) (m h)
  obtain ⟨Θ', b1, b2, b3⟩ := turn_diag hd (hi.mono hs) (m h')
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected a1 b1 a2 b2
  refine ⟨j, fun z hz w hw hzw => ?_⟩
  have key : EqOn (Function.uncurry T) (fun p => Function.uncurry T' p + j * (2 * π)) {p : ℂ × ℂ | p.1 ∈ closure H \ {0} ∧ p.2 ∈ closure H \ {0} ∧ p.1 ≠ p.2} := by
    refine EqOn.of_subset_closure (s := {p : ℂ × ℂ | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2}) (fun p hp => ?_) h.1 (h'.1.add continuousOn_const)
      (fun p hp => ⟨hs hp.1, hs hp.2.1, hp.2.2⟩) fun p hp => ?_
    · show T p.1 p.2 = T' p.1 p.2 + _
      rw [a3 p ⟨hp.1, hp.2.1⟩ hp.2.2, b3 p ⟨hp.1, hp.2.1⟩ hp.2.2]
      exact hj p ⟨hp.1, hp.2.1⟩
    · have h1 : Tendsto (fun t : ℝ => (p.1 + t * Complex.I, p.2 + t * Complex.I)) (𝓝[>] 0) (𝓝 p) := by
        have h2 : Continuous fun t : ℝ => (p.1 + t * Complex.I, p.2 + t * Complex.I) := by fun_prop
        have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h3
      refine mem_closure_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      have hm : ∀ z ∈ closure H \ {0}, z + t * Complex.I ∈ H := fun z hz => by
        have h4 := N29_7Fin.mem_clH.1 hz.1
        show 0 < (z + t * Complex.I).im
        simp; linarith
      exact ⟨hm _ hp.1, hm _ hp.2.1, fun h => hp.2.2 (add_right_cancel h)⟩
  exact key (x := (z, w)) ⟨hz, hw, hzw⟩

/-- **The lifted maps and the arguments of two disks with the same projection agree.** -/
theorem lift_eq (hq : dyadicSeeds ⊤ ⊆ range q) (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l')
    (he : EqOn l.project l'.project H) : EqOn l.liftMap l'.liftMap H ∧ EqOn l.argument l'.argument H := by
  obtain ⟨g1, g2, g3, g4⟩ := gap_inj hq G h
  have hv := fit_valid h
  have hv' := fit_valid h'
  obtain ⟨O, τ, σ, w⟩ := exists_walls g2 g3 hv h.1.1.2.2
  obtain ⟨O', τ', σ', w'⟩ := exists_walls g2 g3 hv' h'.1.1.2.2
  have hsub : ∀ {l : Lens}, Fit k (L i) (R i) l → points l.dom ⊆ (incidentPair k (wls (L i) (R i)) .right).1.gapRegion (incidentPair k (wls (L i) (R i)) .right).2 :=
    fun h => by
      obtain ⟨z, -, hz⟩ := h.1.1.2.1
      exact hz.subset.trans (connectedComponentIn_subset _ _)
  have a1 : EqOn l.liftMap l'.liftMap H := fun z hz => g1 (hsub h (O.maps hz)) (hsub h' (O'.maps hz)) (he hz)
  have a2 : EqOn l.liftMap l'.liftMap (closure H \ {0}) :=
    a1.of_subset_closure O.cont O'.cont N29_7Fin.H_sub sdiff_subset
  have p' : PairLift (closure H \ {0}) l.liftMap l'.turn := by
    refine ⟨hv'.2.2.2.2.1, fun z hz w hw hzw => ?_⟩
    rw [a2 hz, a2 hw]; exact hv'.2.2.2.2.2 z hz w hw hzw
  obtain ⟨j, hj⟩ := turn_int O.diff O.inj hv.2.2.2.2 p'
  -- the calibration on the right wall
  have m1 : ((1 : ℝ) : ℂ) ∈ closure H \ {0} := ⟨N29_7Fin.ofReal_clH _, by simp⟩
  have m2 : ((2 : ℝ) : ℂ) ∈ closure H \ {0} := ⟨N29_7Fin.ofReal_clH _, by simp⟩
  have hlt : τ 1 < τ 2 := w.rm (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  have r1 : (1 : ℝ) ∈ Side.right.ray := N29_7Fin.mem_ray.1.2 (by norm_num)
  have r2 : (2 : ℝ) ∈ Side.right.ray := N29_7Fin.mem_ray.1.2 (by norm_num)
  have c1 := h.1.2.1 (τ 1) (by rw [g4]; trivial) (τ 2) (by rw [g4]; trivial) hlt 1 r1 2 r2 (w.right 1 (by norm_num)) (w.right 2 (by norm_num))
  have c2 := h'.1.2.1 (τ 1) (by rw [g4]; trivial) (τ 2) (by rw [g4]; trivial) hlt 1 r1 2 r2
    ((a2 m1).symm.trans (w.right 1 (by norm_num))) ((a2 m2).symm.trans (w.right 2 (by norm_num)))
  have c3 := hj _ m1 _ m2 (by norm_num)
  have hj0 : (j : ℝ) * (2 * π) = 0 := by linarith
  -- the limits on the diagonal
  refine ⟨a1, fun z hz => ?_⟩
  unfold Lens.argument limUnder
  refine congrArg lim (Filter.map_congr ?_)
  have h1 : ∀ᶠ y in 𝓝[≠] z, y ∈ H := nhdsWithin_le_nhds (openH.mem_nhds hz)
  filter_upwards [h1, self_mem_nhdsWithin] with y hy hyz
  rw [hj z (N29_7Fin.H_sub hz) y (N29_7Fin.H_sub hy) (fun h => hyz h.symm), hj0, add_zero]

/-- **The fields of two disks with the same window agree.** -/
theorem uns_same (hk : flowing k) (hq : dyadicSeeds ⊤ ⊆ range q) (G : Geo k q L R c) (h : Fit k (L i) (R i) l) (h' : Fit k (L i) (R i) l')
    (hw : l.window (q i) = l'.window (q i)) (s : PlaneField) : l.unsigned k (q i) s = l'.unsigned k (q i) s := by
  obtain ⟨h1, -, -⟩ := lens_same G h h' hw
  obtain ⟨h2, h3⟩ := lift_eq hq G h h' h1
  rw [uns_eq hk.1 (fit_valid h) (prj_bij G h).injOn, uns_eq hk.1 (fit_valid h') (prj_bij G h').injOn]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun ζ hζ => ?_) (fun ζ hζ => ?_) s
  · show l.project ζ + q i = l'.project ζ + q i
    rw [h1 hζ]
  · show -chi k * arl l ζ = -chi k * arl l' ζ
    unfold arl; rw [h2 hζ, h3 hζ]

end IGBlueprint.Lib.N36_2Fin.Rad
