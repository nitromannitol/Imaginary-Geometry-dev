import IGBlueprint.Lib.N69_3FinJlc
import IGBlueprint.Lib.N69_3FinJru
import IGBlueprint.Lib.N69_3FinJft
import IGBlueprint.Lib.N69_3FinJcw
import IGBlueprint.Lib.N69_3FinJto
import IGBlueprint.Lib.N69_3FinJla
import IGBlueprint.Lib.N69_3FinJhe

/-!
# Node 69.3, `JunctStep`: the junction for one field

**`junct_of`**: two successive copies whose last and first angles agree are joined by a piece of the line (when the turned weight on the side of the joints is at most `-2`: both walk)
or by the witness of 62.6 (when it is above `-2`: both flow).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path Geo wside wside_dead ready_iff Good)
open IGBlueprint.Lib.N69_2Fin (clsV gapV gap_ne imR ofV)
open IGBlueprint.Lib.N62_6Fin (fitsJoint localWitness)

variable {D : HitBook} {K : ℝ} {u : ℂ} {a : Arrival} {i : ℕ} {q q' : HitProgram}

/-- **The weight at the joint is positive.** -/
theorem jB_pos {ψ : ℝ} (hk : flowing a.k) (hi : i < a.index.natAbs) (hψ : |ψ| ≤ π/2) (h : ¬ (ψ = -(π/2) ∧ 0 < a.index ∧ i = 0)) : 0 < jB a i ψ := by
  have hc : 0 < chi a.k := N47_3Fin.chi_pos' hk
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hψ
  have hp : period a.k = 2 * π * chi a.k := by unfold period; ring
  have hiN : (0:ℝ) ≤ i := Nat.cast_nonneg i
  unfold jB
  split_ifs with hs
  · rw [hp]; push_cast
    have h3 : 0 < ((i + 1 : ℝ) * (2 * π) - (ψ + π/2)) * chi a.k := mul_pos (by nlinarith) hc
    linarith
  · have h0 : 0 < a.index := by
      by_contra h0
      have h5 : a.index ≠ 0 := fun e => by rw [e] at hi; exact absurd hi (by simp)
      exact hs (jS_neg (by omega))
    rw [hp]
    have h3 : 0 < ((i : ℝ) * (2 * π) + (ψ + π/2)) * chi a.k := mul_pos (by
      by_cases h4 : i = 0
      · have h5 : ψ ≠ -(π/2) := fun e => h ⟨e, h0, h4⟩
        have h6 := lt_of_le_of_ne h1 (Ne.symm h5)
        rw [h4]; push_cast; linarith
      · have : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h4
        nlinarith) hc
    linarith

/-- The strand of a good stage is simple. -/
theorem good_simple {k : ℝ} {v : Word} {A : Stage} (h : Good k v A) : A.path.Simple ∧ A.path.start = pt 0 ∧ A.path.trace ⊆ closure half := by
  have hR := h.ok.reg
  have hs : N2_8.SimpleStage A := N2_8.simpleStage_of hR.gen.1 hR.fr.1 hR.zero hR.inj
  refine ⟨N7_3Fin.path_simple hR.gen hs h.ok.pos fun hl' t ht e => ?_, (N5_2Fin.path_tame hR.gen hs h.ok.pos).1, N4_1.trace_path_subset hR.gen⟩
  have hT : ((A.life.toNNReal : ℝ≥0) : ℝ≥0∞) = A.life := ENNReal.coe_toNNReal hl'
  exact ht.ne (hR.inj (show (t : ℝ≥0∞) ≤ A.life by rw [← hT]; exact ENNReal.coe_le_coe.2 ht.le) (show _ ≤ A.life from hT.le) e)

theorem side_eq {s e : Side} (h : e ≠ s.opp) : e = s := by cases s <;> cases e <;> first | rfl | exact absurd rfl h

/-- The first turn of a program. -/
theorem pln_first (hq : Able q) : (pln D u a i q)[0]? = some (N47_3Fin.hitTurn (toD u a i) (q.aim D 0) (q.first - π)) := by
  have h1 : 0 < q.letters.length := List.length_pos_iff.2 hq.ne
  have h2 := N47_3Fin.planOf_get (D := D) (F := toD u a i) h1
  have h3 : q.letters[0]?.getD 0 = q.first := by
    unfold HitProgram.first; cases q.letters <;> rfl
  rw [h3] at h2; exact h2

/-- **The junction for one field.** -/
theorem junct_of (hK : narrow K) (hu : u ∈ H) (hk : a.k = dual K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hreg : a.regularHit) (hlaw : a.jumpLaw)
    (hθ : a.θ = Side.right.θ) (hi : i < a.index.natAbs) (hq : Able q) (hq' : Able q') (G : CopyGood D K u a i q) (G' : CopyGood D K u a (i+1) q')
    (hlast : (rn D K u a i q).state.last = q'.first - π) (hne : ¬ (q'.first = Side.right.θ + π ∧ 0 < a.index ∧ i = 0)) (h0 : toD u a (i+1) (pt 0) ∉ q'.aim D 0)
    {v : ℕ → ℝ} (hv : ∀ x : ℚ, ∃ m, v m = x)
    (hP : ∀ m j, PairOk a (dual K) (jB a i (q'.first - π)) (jS a) (hst (dual K) (q'.first - π) (fun C m => prb (jS a) (v m) C) (sta D K u a i q m))
      (hst (dual K) (q'.first - π) (fun C m => prb (jS a) (v m) C) (sta D K u a (i+1) q' 0)) (mk (fun m => (jS a).sign * v m) i a)
      (Rdy (dual K) (q'.first - π) j (sta D K u a i q m)) (Rdy (dual K) (q'.first - π) 0 (sta D K u a (i+1) q' 0))) :
    Junct D K u a i q q' := by
  have hK4 : 4 < K := hK.1
  have hfl : flowing (dual K) := N56_9Fin.flowing_dual hK4
  have hfa : flowing a.k := hk ▸ hfl
  have hx : a.x ∉ a.b.changes := hreg.2
  set ψ := q'.first - π with hψ
  set s := jS a with hs
  have hi' : i ≠ a.index.natAbs := hi.ne
  have hang : |ψ| ≤ π/2 := by
    have h1 : 0 < q'.letters.length := List.length_pos_iff.2 hq'.ne
    have h2 := hq'.letter h1
    have h3 : q'.letters[0]?.getD 0 = q'.first := by unfold HitProgram.first; cases q'.letters <;> rfl
    rwa [h3] at h2
  have hB : 0 < jB a i ψ := jB_pos hfa hi hang fun ⟨h1, h2, h3⟩ => hne ⟨by
    have : Side.right.θ = -(π/2) := by simp [Side.θ, Side.sign]; ring
    rw [this]; linarith, h2, h3⟩
  have hBl : 0 < jB a i ψ / lam a.k := div_pos hB (N62_7Fin.lam_pos hfa)
  have hcon : ContinuousOn (toD u a i) (closure half) := toD_cont hu hz (gap_ne hz.mid)
  have hcon' : ContinuousOn (toD u a (i+1)) (closure half) := toD_cont hu hz (gap_ne hz.mid)
  have hv1 := planOf_valid' (D := D) (hcon.mono subset_closure) hq
  have hv2 := planOf_valid' (D := D) (hcon'.mono subset_closure) hq'
  -- the last step of the copy `i`
  obtain ⟨m, x, j, S, L, hS⟩ := last_step hfl hv1.2.2 G.path G.done
  have hjθ : j.θ = ψ := L.last.symm.trans hlast
  have hxs : x = sta D K u a i q m := L.stage
  have hlive : (Outward.atStage (dual K) (dat K a i) (pln D u a i q) (fldO K a i) m).state.done = false := by have := L.live; rwa [L.stage] at this
  obtain ⟨t1, t2⟩ := end_tot hK4 hk hz hb hx hθ hi' G.path hlive ψ
  have t1' : (x.state.turn (dual K) ψ).total s = jG a i ψ := by rw [L.stage]; exact t1
  have t2' : (x.state.turn (dual K) ψ).total s.opp = jB a i ψ / lam a.k - 2 := by rw [L.stage]; exact t2
  -- the first step of the copy `i+1`
  set y := Outward.initial (dual K) (dat K a (i+1)) (fldO K a (i+1)) with hy
  have hys : y = sta D K u a (i+1) q' 0 := rfl
  obtain ⟨c1, c2⟩ := start_cum hK4 hk hz hb hx hθ i ψ (fldO K a (i+1))
  have hyo : (y.state.turn (dual K) ψ).ordered := N42_1Fin.turnW_ordered (((G'.path.st 0).live rfl).1.ord) _
  have hidx := pln_first (D := D) (u := u) (a := a) (i := i+1) hq'
  have hgood : (y.state.turn (dual K) ψ).ready → Good (dual K) (y.state.turn (dual K) ψ) (y.state.strand (dual K) ψ) := fun h => G'.path.launch 0 _ hidx ⟨rfl, h⟩
  obtain ⟨S', ⟨p, hp, r, hr, he⟩, hS'⟩ := first_head hfl hv2.2.2 G'.path hidx (fun h => by
      have h1 := (hgood h).ok.reg
      exact first_pos hcon' G'.path h0 h1.cont (N4_1.im_nonneg h1.gen) h1.gen.1.1)
    fun e => first_pos hcon' G'.path h0 (Complex.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe)) (fun t => by rw [Complex.ofReal_im]) (by simp)
  have hW : way D K u a i q = x.state.past.join (S.map x.state.chart) := L.past
  have hgeo : Geo x.state.chart x.state.past := by rw [L.stage]; exact ((G.path.st m).live hlive).1.geo
  rw [hjθ] at hS
  by_cases hG : -2 < jG a i ψ
  · -- both flow
    right
    refine ⟨?_, ?_⟩
    · have := hB; unfold jB at this; rw [hk] at this; exact this
    obtain ⟨hr1, hl, rfl⟩ | ⟨-, -, h3⟩ := hS
    swap
    · by_cases h4 : wside x (dual K) j = s.opp
      · rw [h4, t2'] at h3; linarith
      · rw [side_eq h4, t1'] at h3; linarith
    have hr2 : (y.state.turn (dual K) ψ).ready := ready_iff.2 ⟨hyo, fun e => by
      by_cases h4 : e = s.opp
      · rw [h4, c2]; linarith
      · rw [side_eq h4, c1]; exact hG⟩
    obtain ⟨-, rfl⟩ | ⟨h3, -⟩ := hS'
    swap
    · exact absurd hr2 h3
    have hx1 : Good (dual K) (x.state.turn (dual K) ψ) (x.state.strand (dual K) ψ) := by
      have h4 : Good (dual K) (x.state.turn (dual K) j.θ) (x.state.strand (dual K) j.θ) := by
        have h5 := G.path.launch m j
        have h6 : Outward.atStage (dual K) (dat K a i) (pln D u a i q) (fldO K a i) m = x := L.stage.symm
        rw [h6] at h5
        exact h5 L.turn ⟨L.live, hjθ ▸ hr1⟩
      rwa [hjθ] at h4
    have hP1 := hP m x.index
    rw [← hxs, ← hys] at hP1
    have hR1 : Rdy (dual K) ψ x.index x := ⟨L.live, rfl, hr1⟩
    have hR2 : Rdy (dual K) ψ 0 y := ⟨rfl, rfl, hr2⟩
    obtain ⟨f1, f2⟩ := hP1.pathA hR1
    obtain ⟨f3, f4⟩ := hP1.pathB hR2
    have hof : ∀ n, fldO K a n = ofV a n := fun n => fldO_eq hk
    have hsA := miS_seen (k := dual K) s ψ (fun C m => prb s (v m) C) x
    have hsB := miS_seen (k := dual K) s ψ (fun C m => prb s (v m) C) y
    have hyh : y.state.h = ofV a (i+1) := (N42_1Fin.pullAdd_zero _).trans (hof _)
    rw [hyh] at hsB
    have hstg : x = Outward.atStage a.k (dat K a i) (pln D u a i q) (ofV a i) m := by rw [L.stage, hk, hof]; rfl
    have hpath : Path a.k (dat K a i) (pln D u a i q) (ofV a i) := by have := G.path; rwa [← hk, hof] at this
    have hlx := L.live
    rw [hstg] at hlx
    rw [← hk] at hsA hsB
    obtain ⟨r₀, F, g1, g2⟩ := fits_joint hz hreg hlaw hθ hi hpath hlx (v := v) (A := miS s (hst a.k ψ (fun C m => prb s (v m) C) x)) (B := miS s (hst a.k ψ (fun C m => prb s (v m) C) y))
      (by rw [← hstg]; exact hsA) hsB hv (by rw [← hstg, miS_probes]; rfl) (by rw [hk, f2]; exact hl) hB hG (by rw [← hstg, hk]; exact t1') (by rw [← hstg]; have h := t2'; rwa [← hk] at h)
      (by rw [hk]; exact c1) (by have h : (y.state.turn (dual K) ψ).cum s.opp 0 = jB a i ψ / lam a.k := c2; rwa [← hk] at h)
    rw [← hstg] at g2
    have hx2 := good_simple hx1
    have hx3 := hx1.ok.reg.path_facts hx1.ok.pos hl
    have hy2 := good_simple (hgood hr2)
    rw [hk] at g1
    have hfin := carry_witness hz hi' hgeo hx2.2.1 hx2.2.2 hx3.2.1 hx2.1 hW G.simple G.half G.finish hy2.2.1 hy2.2.2 hy2.1 G'.simple G'.half G'.start hp hr he f1 f3 g2
      (hP1.rule hR1 hR2 _ _ _ g1)
    unfold jB at hfin; rw [hk] at hfin; exact hfin
  · -- both walk
    left
    have hG := not_lt.1 hG
    obtain ⟨hr1, hl, -⟩ | ⟨-, rfl, h3⟩ := hS
    · have hP1 := hP m x.index
      rw [← hxs] at hP1
      exact absurd hl (hP1.die ⟨L.live, rfl, hr1⟩ s (t1'.trans_le hG) (by show -2 < (x.state.turn (dual K) ψ).total s.opp; rw [t2']; linarith))
    have e1 : wside x (dual K) j = s := side_eq fun h4 => by rw [h4, t2'] at h3; linarith
    obtain ⟨h4, -⟩ | ⟨h4, rfl⟩ := hS'
    · have h5 : -2 < (y.state.turn (dual K) ψ).cum s 0 := (ready_iff.1 h4).2 s
      rw [c1] at h5; exact absurd h5 (not_lt.2 hG)
    have e2 : wside y (dual K) (N47_3Fin.hitTurn (toD u a (i+1)) (q'.aim D 0) ψ) = s := side_eq fun h5 => by
      have h6 := wside_dead (c := y) (k := dual K) (i := N47_3Fin.hitTurn (toD u a (i+1)) (q'.aim D 0) ψ) hyo h4
      rw [h5] at h6
      have h7 : -2 < (y.state.turn (dual K) ψ).cum s.opp 0 := by rw [c2]; linarith
      exact absurd h6 (not_le.2 h7)
    rw [e1] at hW
    rw [e2] at he
    obtain ⟨f, θ, hvw⟩ := view_run G.path m
    rw [show Outward.atStage (dual K) (dat K a i) (pln D u a i q) (fldO K a i) m = x from L.stage.symm] at hvw
    have hC := farC_of hgeo (fun z hz => (hvw.eq z hz).symm) hvw.plate hvw.tame
    obtain ⟨r1, hr1, v1, g1, g2⟩ := line_end hz hi' hgeo hC hW G.simple G.half
    obtain ⟨r2, hr2, z1, g3, g4⟩ := line_start hz i G'.simple G'.half hp hr he
    refine ⟨r1, hr1, r2, hr2, v1, z1, ?_, ?_⟩
    · show 0 < s.sign * (z1 - v1); rw [mul_sub]; linarith
    · rw [show (wayO D K u a i q).part r1 1 = _ from g2, show (wayO D K u a (i+1) q').part 0 r2 = _ from g4]
      exact lines_join g1 g3

end IGBlueprint.Lib.N69_3Fin
