import IGBlueprint.Lib.N47_4FinWst

/-!
# Node 47.4, `StopStep`

`flow_pts`, `walk_pts`: the new points of a step. `hit_half`: the points of the run of a program which go to a test ball are interior points of the
half-plane of the slit. `stop_run`: the program with the test follows the program without a test until it stops in the ball. **`stopStep : StopStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N7_3Fin (map_facts)
open IGBlueprint.Lib.N47_3Fin (Fine ae_fine after after_valid PV PV_valid)

/-! ### The new points of a step -/

section Points

variable {k : ℝ} {x : Outward} {i : BoundaryTurn} {b : Steps} {v : BoundaryPlan} {p : Sph}

theorem flow_pts (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π)
    (hfit : Fit k b v x.state.chart x.state.past x.state.w x.state.last) {j : BoundaryTurn} (hj : j ∈ v) (hθ : j.θ = i.θ)
    (hg : N42_1Fin.Good k (x.state.turn k i.θ) (x.state.strand k i.θ)) :
    p ∈ (x.flow k i).state.past.trace → p ∈ x.state.past.trace ∨ p = pole ∨
      ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ ftime x k i ∧ p = x.state.chart (pt ((x.state.strand k i.θ).η r)) := by
  have hle : ftime x k i ≤ (x.state.strand k i.θ).life := min_le_right _ _
  have hok : StrandOK k (turnW k x.state.w (j.θ - x.state.last)) (x.state.strand k i.θ) := by rw [hθ]; exact hg.ok
  rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
  · have hT : ((ftime x k i).toNNReal : ℝ≥0∞) = ftime x k i := ENNReal.coe_toNNReal ht.ne
    rw [flow_fin ht]
    show p ∈ (x.state.past.join (((x.state.strand k i.θ).segment (ftime x k i).toNNReal).map x.state.chart)).trace → _
    rw [(flow_fit hk hu hfit hj hok (hT.trans_le hle)).2]
    refine Or.imp_right ?_
    rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := segment_pt hg.ok.reg _ hy
    exact Or.inr ⟨r, by rw [← hT]; exact ENNReal.coe_le_coe.2 hr, rfl⟩
  · have hl : (x.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
    rw [flow_top ht]
    show p ∈ (x.state.past.join ((x.state.strand k i.θ).path.map x.state.chart)).trace → _
    rw [(flow_path hk hfit hj hok hl).2.2]
    refine Or.imp_right ?_
    rintro ⟨y, hy, rfl⟩
    rcases path_pt hg.ok.reg.gen hl hy with rfl | ⟨r, rfl⟩
    · exact Or.inl hfit.geo.inf
    · exact Or.inr ⟨r, by rw [ht]; exact le_top, rfl⟩

theorem walk_pts (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π)
    (hfit : Fit k b v x.state.chart x.state.past x.state.w x.state.last) {j : BoundaryTurn} (hj : j ∈ v) (hθ : j.θ = i.θ)
    (hn : ¬ (x.state.turn k i.θ).ready) (hp : p ∈ (x.goAlong k i).state.past.trace) :
    p ∈ x.state.past.trace ∨ p = pole ∨
      ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ wtime x k i ∧ p = x.state.chart (realPt ((wside x k i).sign * r)) := by
  have hcum := wside_dead (turnW_ordered (k := k) hfit.ord _) hn
  rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
  · rw [walk_fin ht] at hp
    have h1 := (walk_fit hk hu hfit hj (s := wside x k i) (by rw [hθ]; exact hcum) wend_nonneg (fun z hz hz' => wend_free (by rw [hθ] at hz; exact hz) hz')).2
    have hp' : p ∈ (x.state.past.join ((linePiece 0 (wend x k i)).map x.state.chart)).trace := hp
    rw [h1] at hp'
    refine hp'.imp_right ?_
    rintro ⟨y, hy, rfl⟩
    rw [linePiece_trace wend_nonneg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine Or.inr ⟨((wside x k i).sign * z).toNNReal, ?_, ?_⟩
    · rw [← ENNReal.coe_toNNReal ht.ne, ENNReal.coe_le_coe]
      refine Real.toNNReal_le_iff_le_coe.2 (hz.2.trans_eq ?_)
      unfold wend; rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; rfl
    · rw [Real.coe_toNNReal _ hz.1, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  · rw [walk_top ht] at hp
    have hp' : p ∈ (x.state.past.join ((alongRay (wside x k i)).map x.state.chart)).trace := hp
    rw [(walk_ray hk hfit hj (s := wside x k i) (by rw [hθ]; exact hcum) (fun z hz hz' => by
      rw [hθ] at hz
      exact absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top))).2.2] at hp'
    refine hp'.imp_right ?_
    rintro ⟨y, hy, rfl⟩
    rw [N7_3Fin.alongRay_trace] at hy
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · exact Or.inl hfit.geo.inf
    · refine Or.inr ⟨((wside x k i).sign * z).toNNReal, by rw [ht]; exact le_top, ?_⟩
      rw [Real.coe_toNNReal _ hz, ← mul_assoc, N7_3Fin.sign_sq, one_mul]

end Points

section Run

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {d : Candidate} {q : HitProgram} {A : Region}

/-- The points of the closed half-plane which are placed in the open disc are interior. -/
theorem place_in (hu : u ∈ H) (hd : d.valid K w) {z : Sph} (hz : z ∈ closure half) (h : d.place u z ∈ disc) : z ∈ half := by
  obtain ⟨-, hPi, hPb, -⟩ := placeStep d u hu hd.1 hd.2.1
  obtain ⟨y, hy, e⟩ := hPb.surjOn h
  exact hPi (subset_closure hy) hz e ▸ hy

/-- **The points of the run which are placed in the open disc, the tip excepted, are interior.** -/
theorem hit_half (hF : Fine K w u q D d g) (hc : Case D K w u q) (hd : d.valid K w) (n : ℕ) {p : Sph}
    (hp : p ∈ (q.atStep D (d.chart K w u g) (dual K) (d.slit K w g) n).state.past.trace) (h : d.chart K w u g p ∈ disc)
    (h0 : d.chart K w u g p ≠ d.tip K w u g) : p ∈ half := by
  have hK : 4 < K := by linarith [hc.hK]
  rw [hF.eq hc.hu hd] at hp
  have hpc := (hF.path.st n).tame.sub hp
  by_contra hn
  have h1 : (d.slit K w g).state.chart p ∈ half := place_in hc.hu hd (hF.geo.maps hpc) h
  rcases N48_4Fin.bdry_cases hpc hn with rfl | ⟨r, rfl⟩
  · rw [hF.geo.inf] at h1; exact pole_not_half h1
  · by_cases hr : r = 0
    · refine h0 ?_
      show d.place u ((d.slit K w g).state.chart (realPt r)) = d.place u _
      rw [hr, N7_3Fin.realPt_zero, hF.geo.tip]
    · obtain ⟨s, hs⟩ : ∃ s : Side, r ∈ s.ray := by
        rcases lt_or_gt_of_ne hr with h2 | h2
        · exact ⟨.left, by show 0 < Side.sign .left * r; simp [Side.sign]; exact h2⟩
        · exact ⟨.right, by show 0 < Side.sign .right * r; simp [Side.sign]; exact h2⟩
      exact Pie.real_off hF.geo hs ((hF.off hK hc hd n).1 r hr hp) h1

/-- The program stops at the stage `m` inside the test. -/
def StopAt (q : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (d : Candidate) (g : HField) (A : Region) (m : ℕ) : Prop :=
  let y := q.atStep D (d.chart K w u g) (dual K) (d.slit K w g) m
  q.ended y ∧ y.insideTip ∧ (∃ e, y.log.getLast? = some e ∧ e.used = true) ∧ d.chart K w u g y.state.past.finish ∈ A

theorem stop_run {θ : ℝ} {i : HitName} (hcq : Case D K w u (headProg θ i)) (hd : d.valid K w)
    (hFq : Fine K w u (headProg θ i) D d g) (hA : pt '' D.tests i ⊆ disc)
    (h0 : d.tip K w u g ∉ pt '' D.tests i) (n : ℕ) :
    ((headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n =
        (⟨[],some θ⟩ : HitProgram).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n ∧
      ∀ p ∈ ((headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n).state.past.trace, d.chart K w u g p ∉ pt '' D.tests i) ∨
    ∃ m, StopAt (headProg θ i) D K w u d g (pt '' D.tests i) m := by
  have hK : 4 < K := by linarith [hcq.hK]
  have hk := dual_flowing hK
  have hAc : IsClosed (pt '' D.tests i) := ((N47_3Fin.tests_compact D i).image OnePoint.continuous_coe).isClosed
  have hne : ∀ {p}, d.chart K w u g p ∈ pt '' D.tests i → d.chart K w u g p ≠ d.tip K w u g := fun h e => h0 (e ▸ h)
  have hGc : ContinuousOn (d.chart K w u g) (closure half) :=
    (placeStep d u hcq.hu hd.1 hd.2.1).1.comp hFq.geo.cont hFq.geo.maps
  have hGp : d.chart K w u g pole ∉ pt '' D.tests i := fun h => by
    have := place_in hcq.hu hd (hFq.geo.maps N1_1.pole_mem_closure_half) (hA h)
    rw [hFq.geo.inf] at this; exact pole_not_half this
  induction n with
  | zero =>
    refine Or.inl ⟨rfl, fun p hp h => ?_⟩
    have h1 : p = pt 0 := Pie.const_eq hp
    refine hne h ?_
    show d.place u ((d.slit K w g).state.chart p) = d.place u _
    rw [h1, hFq.geo.tip]
  | succ n ih =>
    rcases ih with ⟨ih, hoff⟩ | ih
    swap
    · exact Or.inr ih
    set q := headProg θ i with hq
    set r : HitProgram := ⟨[],some θ⟩ with hr
    set G := d.chart K w u g with hG
    have hS := fun p => hit_half hFq hcq hd (n + 1) (p := p)
    have hSt := hFq.path.st n
    have hLa := hFq.path.launch n
    have hEq := hFq.eq hcq.hu hd n
    unfold runOf at hEq
    rw [← hEq] at hSt hLa
    rw [atStep_succ, atStep_succ, ← ih]
    rw [atStep_succ] at hS
    set x := q.atStep D G (dual K) (d.slit K w g) n with hx
    by_cases he : q.ended x
    · rw [prog_step_ended he, prog_step_ended (show r.ended x from he)]
      exact Or.inl ⟨rfl, hoff⟩
    have he' : ¬ r.ended x := he
    have hd0 : x.state.done = false := by unfold HitProgram.ended at he; push Not at he; simpa using he.1
    have hidx : x.index = 0 := by
      unfold HitProgram.ended at he; push Not at he
      have := he.2; rw [headProg_letters] at this; simpa using this
    -- the turn of the plan
    set v := after (PV q D d u) (d.slit K w g).log with hv
    have hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π := (after_valid (PV_valid hcq hd) _).2.2
    set j := N47_3Fin.shiftT (d.slit K w g).log (N47_3Fin.hitTurn (d.place u) (q.aim D 0) (θ - π)) with hj
    have hjv : v[x.index]? = some j := by
      rw [hidx, hv, N47_3Fin.after_get, N47_3Fin.planOf_get (by simp [hq, headProg_letters])]; rfl
    have hjm : j ∈ v := List.mem_of_getElem? hjv
    obtain ⟨hfit, -⟩ := hSt.live hd0
    have hgeo := hfit.geo
    have hiθ : (q.instruction D G x).θ = θ - π := by unfold HitProgram.instruction; rw [hidx]; rfl
    have hrθ : (r.instruction D G x).θ = θ - π := by unfold HitProgram.instruction; rw [hidx]; rfl
    have haq : q.aim D x.index = pt '' D.tests i := by rw [hidx]; rfl
    have har : r.aim D x.index = ∅ := by rw [hidx]; rfl
    have hjθ : j.θ = (q.instruction D G x).θ := hiθ.symm
    have hqr : (q.instruction D G x).θ = (r.instruction D G x).θ := hiθ.trans hrθ.symm
    have hiT : ∀ a, (q.instruction D G x).test x.log a = HitProgram.firstHit (pt '' D.tests i) ((G ∘ x.state.chart) ∘ pt ∘ a.η) := fun a => by
      rw [← haq]; rfl
    have hiW : ∀ s : Side, (q.instruction D G x).walk x.log s = HitProgram.firstHit (pt '' D.tests i) fun t : ℝ≥0 => G (x.state.chart (realPt (s.sign * t))) := fun s => by
      rw [← haq]; rfl
    have hrT : ∀ a, (r.instruction D G x).test x.log a = ⊤ := fun a => by
      show HitProgram.firstHit (r.aim D x.index) _ = ⊤; rw [har, firstHit_empty]
    have hrW : ∀ s, (r.instruction D G x).walk x.log s = ⊤ := fun a => by
      show HitProgram.firstHit (r.aim D x.index) _ = ⊤; rw [har, firstHit_empty]
    have hta : (q.instruction D G x).atTie = (r.instruction D G x).atTie := by
      show (if (q.instruction D G x).θ ≤ 0 then Side.right else .left) = if (r.instruction D G x).θ ≤ 0 then Side.right else .left
      rw [hqr]
    have hqs : q.step D G (dual K) x = if x.state.runs (dual K) (q.instruction D G x).θ then x.flow (dual K) (q.instruction D G x)
        else x.goAlong (dual K) (q.instruction D G x) := ite_eq_right he
    have hrs : r.step D G (dual K) x = if x.state.runs (dual K) (r.instruction D G x).θ then x.flow (dual K) (r.instruction D G x)
        else x.goAlong (dual K) (r.instruction D G x) := ite_eq_right he'
    have hstop : ∀ y : Outward, q.step D G (dual K) x = y → y.index = 1 → y.insideTip → (∃ e, y.log.getLast? = some e ∧ e.used = true) →
        G y.state.past.finish ∈ pt '' D.tests i → ∃ m, StopAt q D K w u d g (pt '' D.tests i) m := by
      intro y e h1 h2 h3 h4
      have e' : q.atStep D G (dual K) (d.slit K w g) (n + 1) = y := (atStep_succ q D G (dual K) (d.slit K w g) n).trans e
      refine ⟨n + 1, ?_⟩
      unfold StopAt
      rw [← hG, e']
      exact ⟨Or.inr (by rw [h1]; exact le_rfl), h2, h3, h4⟩
    generalize q.instruction D G x = iq at *
    generalize r.instruction D G x = ir at *
    have hin : ∀ p ∈ (q.step D G (dual K) x).state.past.trace, G p ∈ pt '' D.tests i → p ∈ half := fun p hp h => hS p hp (hA h) (hne h)
    have hGx : ContinuousOn (G ∘ x.state.chart) (closure half) := hGc.comp hgeo.cont hgeo.maps
    rw [hqs] at hin hstop ⊢
    rw [hrs, ← hqr]
    by_cases hrun : x.state.runs (dual K) iq.θ
    · rw [ite_eq_left hrun] at hin hstop
      rw [ite_eq_left hrun, ite_eq_left hrun]
      have hg := hLa j hjv (hjθ ▸ hrun)
      rw [hjθ] at hg
      set a := x.state.strand (dual K) iq.θ with ha
      by_cases hτ : a.life < iq.test x.log a ∨ iq.test x.log a = ⊤
      · refine Or.inl ⟨flow_same hqr (hrT _) hτ, fun p hp h => ?_⟩
        rcases flow_pts hk hu hfit hjm hjθ hg hp with h1 | rfl | ⟨s, hs, rfl⟩
        · exact hoff p h1 h
        · exact hGp h
        · have h1 : iq.test x.log a ≤ s := by rw [hiT]; exact firstHit_le h
          rcases hτ with h2 | h2
          · exact absurd (h1.trans (hs.trans (min_le_right _ _))) (not_le.2 h2)
          · rw [h2] at h1; exact ENNReal.coe_ne_top (top_le_iff.1 h1)
      · push Not at hτ
        obtain ⟨h1, h2⟩ := hτ
        right
        have ht : ftime x (dual K) iq = iq.test x.log a := min_eq_left h1
        have htt : ftime x (dual K) iq < ⊤ := ht ▸ lt_top_iff_ne_top.2 h2
        have hT : ((ftime x (dual K) iq).toNNReal : ℝ≥0∞) ≤ a.life := by rw [ENNReal.coe_toNNReal htt.ne, ht]; exact h1
        have hX : Continuous ((G ∘ x.state.chart) ∘ pt ∘ a.η) :=
          hGx.comp_continuous (OnePoint.continuous_coe.comp hg.ok.reg.cont) fun t => N47_3Fin.mem_cl (N47_3Fin.eta_im hg.ok.reg t)
        have hhit : G (x.state.chart (pt (a.η (ftime x (dual K) iq).toNNReal))) ∈ pt '' D.tests i := by
          rw [ht, hiT]; exact firstHit_mem hAc hX (by rw [← hiT]; exact lt_top_iff_ne_top.2 h2)
        have hok : StrandOK (dual K) (turnW (dual K) x.state.w (j.θ - x.state.last)) a := by rw [hjθ]; exact hg.ok
        have hff := (flow_fit hk hu hfit hjm hok hT).1
        have hpc := hok.reg.pieceAll hk (turnW_ordered hfit.ord _) hok.pos hT
        have hfin : (x.flow (dual K) iq).state.past.finish = x.state.chart (pt (a.η (ftime x (dual K) iq).toNNReal)) := by
          rw [flow_fin htt]
          exact hff.geo.tip.symm.trans (congrArg x.state.chart (hpc.geo.tip.trans (seg_end hok.reg _)))
        have hhalf : (x.flow (dual K) iq).state.past.finish ∈ half := hin _ (N7_3Fin.finish_mem _) (hfin ▸ hhit)
        have hpos : 0 < ftime x (dual K) iq := by
          refine bot_lt_iff_ne_bot.2 fun h => ?_
          rw [h] at hhit
          refine hoff _ (N7_3Fin.finish_mem x.state.past) ?_
          rw [← hgeo.tip]
          have h3 : a.η (⊥ : ℝ≥0∞).toNNReal = 0 := hg.ok.reg.gen.1.1
          rw [h3] at hhit; exact hhit
        have hearly : iq.test x.log a < a.life := by
          refine lt_of_le_of_ne h1 fun h => ?_
          rw [hfin, ht, h] at hhalf
          have h4 : a.life < ⊤ := h ▸ lt_top_iff_ne_top.2 h2
          have e1 : x.state.strand (dual K) j.θ = a := by rw [hjθ]
          have e2 : N42_1Fin.Good (dual K) (x.state.turn (dual K) j.θ) (x.state.strand (dual K) j.θ) := by rw [hjθ]; exact hg
          exact flow_early hk hu hfit hjm e2 (by rw [e1]; exact h4) (by rw [e1]; exact hhalf)
        refine hstop _ rfl ?_ ⟨hhalf, ?_⟩ ?_ (hfin ▸ hhit)
        · rw [flow_fin htt]
          show (if iq.test x.log a ≤ a.life then x.index + 1 else x.index) = 1
          rw [ite_eq_left h1, hidx]
        · rw [flow_fin htt]
          refine ⟨_, List.getLast?_concat .., hpos, rfl, ?_⟩
          exact decide_eq_false (not_le.2 hearly)
        · rw [flow_fin htt]
          exact ⟨_, List.getLast?_concat .., decide_eq_true h1⟩
    · rw [ite_eq_right hrun] at hin
      rw [ite_eq_right hrun, ite_eq_right hrun]
      have hn : ¬ (x.state.turn (dual K) iq.θ).ready := fun h => hrun ⟨hd0, h⟩
      set s := wside x (dual K) iq with hs
      set L := Outward.lengthToVertex (x.state.turn (dual K) iq.θ) s with hL
      left
      by_cases hτ : L < iq.walk x.log s ∨ iq.walk x.log s = ⊤
      · refine ⟨walk_same hqr hta (hrW _) hτ, fun p hp h => ?_⟩
        rcases walk_pts hk hu hfit hjm hjθ hn hp with h1 | rfl | ⟨t, ht, rfl⟩
        · exact hoff p h1 h
        · exact hGp h
        · have h1 : iq.walk x.log s ≤ t := by rw [hiW]; exact firstHit_le h
          rcases hτ with h2 | h2
          · exact absurd (h1.trans (ht.trans (min_le_right _ _))) (not_le.2 h2)
          · rw [h2] at h1; exact ENNReal.coe_ne_top (top_le_iff.1 h1)
      · exfalso
        push Not at hτ
        obtain ⟨h1, h2⟩ := hτ
        have ht : wtime x (dual K) iq = iq.walk x.log s := min_eq_left h1
        have htt : wtime x (dual K) iq < ⊤ := ht ▸ lt_top_iff_ne_top.2 h2
        have hX : Continuous fun t : ℝ≥0 => G (x.state.chart (realPt (s.sign * t))) :=
          hGx.comp_continuous (f := fun t : ℝ≥0 => realPt (s.sign * t)) (OnePoint.continuous_coe.comp (by fun_prop)) fun t => N6_4Fin.realPt_mem _
        have hhit : G (x.state.chart (realPt (wend x (dual K) iq))) ∈ pt '' D.tests i := by
          unfold wend
          rw [ht, hiW]; exact firstHit_mem hAc hX (by rw [← hiW]; exact lt_top_iff_ne_top.2 h2)
        have hcum := wside_dead (turnW_ordered (k := dual K) hfit.ord _) hn
        have hff := (walk_fit hk hu hfit hjm (s := s) (by rw [hjθ]; exact hcum) wend_nonneg
          (fun z hz hz' => wend_free (by rw [hjθ] at hz; exact hz) hz')).1
        have hfin : (x.goAlong (dual K) iq).state.past.finish = x.state.chart (realPt (wend x (dual K) iq)) := by
          rw [walk_fin htt]
          refine hff.geo.tip.symm.trans (congrArg x.state.chart ?_)
          show pt (0 + ((wend x (dual K) iq : ℝ) : ℂ)) = _
          rw [zero_add]; rfl
        have hhalf := hin _ (N7_3Fin.finish_mem _) (hfin ▸ hhit)
        rw [hfin] at hhalf
        by_cases h0' : wend x (dual K) iq = 0
        · rw [h0', N7_3Fin.realPt_zero, hgeo.tip] at hhit
          exact hoff _ (N7_3Fin.finish_mem _) hhit
        · have hray : wend x (dual K) iq ∈ s.ray := lt_of_le_of_ne wend_nonneg fun h =>
            h0' ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
          exact Pie.real_off hgeo hray (hfit.exp_walk hk.1 hjm (s := s) (by rw [hjθ]; exact hcum) hray
            fun z hz hz' => wend_free (by rw [hjθ] at hz; exact hz) hz') hhalf

/-- **`StopStep`**: the first hit of a test ball by one angle is seen by the program with this test. -/
theorem stopStep : StopStep := by
  intro D K w u θ q d hc hθ hd
  have hK : 4 < K := by linarith [hc.hK]
  have hr : Case D K w u ⟨[],some θ⟩ := ⟨hc.hK, hc.hw, hc.hu, hc.hd, fun j l h => absurd h (by simp),
    Or.inl ⟨by simp [HitProgram.letters], fun x hx => by simp [HitProgram.letters] at hx; exact hx ▸ hθ⟩⟩
  have hA : pt '' D.tests (.inl q) ⊆ disc := by
    refine image_mono fun z hz => ?_
    unfold HitBook.tests at hz
    dsimp only at hz
    split_ifs at hz with h
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_le_norm_add_norm_sub' z ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I)
      show z ∈ IGBlueprint.D
      simp only [IGBlueprint.D, Metric.mem_ball, dist_zero_right]
      linarith [h.2]
    · exact absurd hz (notMem_empty z)
  filter_upwards [ae_fine hc hd, ae_fine hr hd] with g h1 h2 ha h0 hne
  obtain ⟨M, hM⟩ := fine_ends (h2 ha) hK hr hd
  rcases stop_run hc hd (h1 ha) hA h0 M with ⟨e, hoff⟩ | ⟨m, hm⟩
  · exfalso
    obtain ⟨z, hz, hzA⟩ := hne
    unfold HitProgram.path at hz
    rw [outcome_at hM, ← e] at hz
    have hGc : ContinuousOn (d.chart K w u g) (closure half) :=
      (placeStep d u hc.hu hd.1 hd.2.1).1.comp (h1 ha).geo.cont (h1 ha).geo.maps
    have hsub : ((headProg θ (.inl q)).atStep D (d.chart K w u g) (dual K) (d.slit K w g) M).state.past.trace ⊆ closure half := by
      rw [(h1 ha).eq hc.hu hd]; exact ((h1 ha).path.st M).tame.sub
    rw [(map_facts hsub hGc).2.2] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact hoff p hp hzA
  · have e : (⟨[(θ,.inl q)],none⟩ : HitProgram).outcome D K w u g d = _ := outcome_at hm.1
    dsimp only
    rw [e]
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩

end Run

end IGBlueprint.Lib.N47_4Fin
