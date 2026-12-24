import IGBlueprint.Lib.N69_3FinJst

/-!
# Node 69.2, `PortGerm`: the junctions with the reading at the joint

`Jnr`: the junction of 69.3 (`N69_3Fin.Junct`), with the reading at the joint in the case of the line. **`jnrStep`**: the proof of `N69_3Fin.junctStep` gives this stronger form.
Nothing here uses `BankStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N69_3Fin
open IGBlueprint.Lib.N42_1Fin (Path Geo wside wside_dead ready_iff Good)
open IGBlueprint.Lib.N62_6Fin (fitsJoint localWitness)
open IGBlueprint.Lib.N47_2Fin (Open42_2)

variable {D : HitBook} {K : ℝ} {u : ℂ} {a : Arrival} {i : ℕ} {q q' : HitProgram}

/-- The junction, with the reading at the joint in the case of the line. -/
def Jnr (D : HitBook) (K : ℝ) (u : ℂ) (a : Arrival) (i : ℕ) (q q' : HitProgram) : Prop :=
  (jG a i (q'.first - π) ≤ -2 ∧ ∃ r ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, ∃ v z : ℝ, 0 < (jS a).sign*(z-v) ∧
      ((wayO D K u a i q).part r 1).join ((wayO D K u a (i+1) q').part 0 t) = linePiece v z) ∨
    (-2 < jG a i (q'.first - π) ∧ 0 < jB a i (q'.first - π) ∧ witness a (jS a) (jB a i (q'.first - π)) (wayO D K u a i q) (wayO D K u a (i+1) q'))

/-- **The junctions**, except the first one of the lower extreme when the copies go to the west. -/
def JnrStep (A : Set ℝ) : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ l, StemGood u (low K w u g) (stm K w u g) l →
    ∀ i < (low K w u g).index.natAbs, ∀ q ∈ Progs A, ∀ q' ∈ Progs A, (rn D K u (low K w u g) i q).state.last = q'.first - π →
      ¬ (q'.first = Side.right.θ + π ∧ 0 < (low K w u g).index ∧ i = 0) → Jnr D K u (low K w u g) i q q'

/-- **The junction for one field**, with the reading at the joint in the case of the line. -/
theorem jnr_of (hK : narrow K) (hu : u ∈ H) (hk : a.k = dual K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hreg : a.regularHit) (hlaw : a.jumpLaw)
    (hθ : a.θ = Side.right.θ) (hi : i < a.index.natAbs) (hq : Able q) (hq' : Able q') (G : CopyGood D K u a i q) (G' : CopyGood D K u a (i+1) q')
    (hlast : (rn D K u a i q).state.last = q'.first - π) (hne : ¬ (q'.first = Side.right.θ + π ∧ 0 < a.index ∧ i = 0)) (h0 : toD u a (i+1) (pt 0) ∉ q'.aim D 0)
    {v : ℕ → ℝ} (hv : ∀ x : ℚ, ∃ m, v m = x)
    (hP : ∀ m j, PairOk a (dual K) (jB a i (q'.first - π)) (jS a) (hst (dual K) (q'.first - π) (fun C m => prb (jS a) (v m) C) (sta D K u a i q m))
      (hst (dual K) (q'.first - π) (fun C m => prb (jS a) (v m) C) (sta D K u a (i+1) q' 0)) (mk (fun m => (jS a).sign * v m) i a)
      (Rdy (dual K) (q'.first - π) j (sta D K u a i q m)) (Rdy (dual K) (q'.first - π) 0 (sta D K u a (i+1) q' 0))) :
    Jnr D K u a i q q' := by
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
    refine ⟨hG, hB, ?_⟩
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
    exact hfin
  · -- both walk
    have hG := not_lt.1 hG
    refine Or.inl ⟨hG, ?_⟩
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

variable {A : Set ℝ}

/-- **The junctions.** -/
theorem jnrStep (h62 : Rule62_6) (h42 : Open42_2) (hA : Alphabet A) : JnrStep A := by
  intro D K w u hK hw hu hD
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ x : ℚ, ∃ m, v m = x := by
    obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    exact ⟨fun m => (e m : ℝ), fun x => (he x).imp fun m h => by show ((e m : ℚ) : ℝ) = x; rw [h]⟩
  have hct := progs_countable hA.count
  have h1 := (ae_ball_iff hct).2 fun q hq => (ae_ball_iff hct).2 fun q' hq' => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun j : ℕ =>
    ((ae_all_iff (ι := Side)).2 fun s => pair_rule (w := w) (h62 K hK) hK hw hu D (progs_able hA hq) (progs_able hA hq') i m j (q'.first - π) (bS (dual K) s i (q'.first - π)) s
      (fun m => s.sign * v m) (pr := fun C m => prb s (v m) C) (measurable_pi_iff.2 fun m => meas_prb s (v m)))
  filter_upwards [h1, copyStep h42 hA D K w u hK hw hu hD, land_off (w := w) hK hu D] with g a1 a2 a3 l hS i hi q hq q' hq' hlast hne
  have hc : cpyN (low K w u g) i = i := min_eq_left hi.le
  have hc' : cpyN (low K w u g) (i+1) = i+1 := min_eq_left hi
  refine jnr_of hK hu rfl hS.slit (N47_2Fin.outerSteps_valid K w) hS.hit hS.jump (by show Side.right.θ + π - π = _; ring) hi (progs_able hA hq) (progs_able hA hq')
    (a2 l hS i hi.le q hq) (a2 l hS (i+1) hi q' hq') hlast hne ?_ hv fun m j => ?_
  · intro h
    have e : toD u (low K w u g) (i+1) (pt 0) = roundOut u (realPt (low K w u g).x) := congrArg (roundOut u) (toO_zero hS.slit (Nat.succ_ne_zero i))
    rw [e] at h
    unfold HitProgram.aim at h
    split at h
    · exact h
    · exact a3 hS.hit ⟨_, h⟩
  · have h2 := a1 q hq q' hq' i m j (jS (low K w u g)) hS.hit
    simp only [hc, hc'] at h2
    exact h2

end IGBlueprint.Lib.N69_2Fin
