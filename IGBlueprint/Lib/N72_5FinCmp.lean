import IGBlueprint.Lib.N72_5FinRun
import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 72.5, one program and its restart: the comparison of the two runs

`Jn C x y`: the state `x` of the long run is the state `y` of the run from the tip of `C`, seen through the chart of `C`. `same_end`: if at such pairs the
sampled strands agree, then the two runs have the same end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq)
open IGBlueprint.Lib.N8_3Fin (Same)

variable {k θ : ℝ} {s₀ s : Side} {u u' : BoundaryPlan} {C x y : Outward} {a b : Stage} {t : ℝ≥0}

theorem same_driver (h : Same a b) : a.toDrive.realDriver = b.toDrive.realDriver := by
  funext r; show a.W _ = b.W _; rw [h.2.2]

theorem same_unzip (h : Same a b) (t : ℝ≥0) : a.unzip t = b.unzip t := by unfold Stage.unzip; rw [same_driver h]

theorem same_zip (h : Same a b) (t : ℝ≥0) : a.zipChart t = b.zipChart t := by unfold Stage.zipChart; rw [same_unzip h]

theorem same_active (h : Same a b) (t : ℝ≥0) (g : HField) : a.active k g t = b.active k g t := by
  unfold Stage.active; rw [same_unzip h, same_driver h]

theorem same_segment (h : Same a b) (t : ℝ≥0) : a.segment t = b.segment t := by unfold Stage.segment; rw [h.2.1]

theorem same_path (h : Same a b) : a.path = b.path := by
  unfold Stage.path Stage.fromTime Stage.endPoint; rw [h.2.1, h.1]

/-- The state `x` is the state `y`, seen through the chart of `C`. -/
structure Jn (k θ : ℝ) (s₀ : Side) (u u' : BoundaryPlan) (C x y : Outward) : Prop where
  lx : Lv k θ s₀ u x
  ly : Lv k θ s₀ u' y
  mp : MapsTo y.state.chart (closure half) (closure half)
  st : y.state.past.start = pt 0
  sb : y.state.past.trace ⊆ closure half
  ch : x.state.chart = C.state.chart ∘ y.state.chart
  fl : x.state.h = y.state.h
  wd : Aeq ((x.state.turn k θ).heights k) ((y.state.turn k θ).heights k)
  ps : x.state.past = C.state.past.join (y.state.past.map C.state.chart)

/-- A new piece keeps the relation of the curves. -/
theorem Jn.glue (h : Jn k θ s₀ u u' C x y) (hC : ContinuousOn C.state.chart (closure half)) (hr : C.state.past.finish = C.state.chart (pt 0))
    {P : Curve} (hP : P.trace ⊆ closure half) (h0 : P.start = pt 0) : x.state.past.join (P.map x.state.chart) =
      C.state.past.join ((y.state.past.join (P.map y.state.chart)).map C.state.chart) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hj : y.state.past.finish = (P.map y.state.chart).start := by rw [(N7_3Fin.map_facts hP h.ly.ct).1, h0, h.ly.rt]
  have ht : (P.map y.state.chart).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hP h.ly.ct).2.2]; rintro _ ⟨p, hp, rfl⟩; exact h.mp (hP hp)
  rw [h.ps, h.ch, ← N17_2Chart.map_map hK hK hP h.ly.ct h.mp hC, N8_2Fin.join_assoc', ← N8_2Fin.map_join' hj h.sb ht hC]
  · rw [(N7_3Fin.map_facts h.sb hC).1, h.st, hr]
  · rw [(N7_3Fin.map_facts h.sb hC).2.1, (N7_3Fin.map_facts ht hC).1, hj]

theorem lv_of_st {b : Steps} (h : St k b u x) (hd : x.state.done = false) (ht : u[x.index]? = some (foreverTurn θ s₀)) : Lv k θ s₀ u x := by
  obtain ⟨hf, -⟩ := h.live hd
  exact ⟨hd, ht, hf.ord, hf.geo.cont, hf.geo.tip.symm⟩

/-- **The end of a strand which lives for ever.** -/
theorem flow_far (hd : Lv k θ s₀ u x) (hr : x.state.runs k θ) (hl : (x.state.strand k θ).life = ⊤) : (x.step k u).state.done = true ∧
    (x.step k u).state.past = x.state.past.join ((x.state.strand k θ).path.map x.state.chart) := by
  have h1 : ftime x k (foreverTurn θ s₀) = ⊤ := by unfold ftime; exact (min_eq_right le_top).trans hl
  rw [step_flow (not_ended hd) hd.tu hr, flow_top h1]
  exact ⟨rfl, rfl⟩

/-- **The end of a strand which dies.** -/
theorem flow_near (hd : Lv k θ s₀ u x) (hr : x.state.runs k θ) (hl : (x.state.strand k θ).life < ⊤) :
    let z := x.step k u
    let T := (x.state.strand k θ).life.toNNReal
    z.state.done = false ∧ z.index = x.index ∧ z.state.last = θ ∧ z.state.w = (x.state.strand k θ).reword (x.state.turn k θ) T ∧
      z.state.chart = x.state.chart ∘ (x.state.strand k θ).zipChart T ∧ z.state.h = (x.state.strand k θ).active k x.state.h T ∧
      z.state.past = x.state.past.join (((x.state.strand k θ).segment T).map x.state.chart) := by
  have h1 : ftime x k (foreverTurn θ s₀) = (x.state.strand k θ).life := by unfold ftime; exact min_eq_right le_top
  have h2 := step_flow (not_ended hd) hd.tu hr
  rw [flow_fin (h1 ▸ hl)] at h2
  simp only
  rw [h2, h1]
  exact ⟨rfl, ite_eq_right (not_le.2 hl), rfl, rfl, rfl, rfl, rfl⟩

theorem reword_aeq {v v' : Word} (hv : v.ordered) (hv' : v'.ordered) (ha : Reg v a) (hb : Reg v' b) (h : Same a b) {T : ℝ≥0} (hT : 0 < T)
    (hTl : (T : ℝ≥0∞) ≤ a.life) (he : Aeq (v.heights k) (v'.heights k)) : Aeq ((a.reword v T).heights k) ((b.reword v' T).heights k) := by
  have hTl' : (T : ℝ≥0∞) ≤ b.life := h.1 ▸ hTl
  have key : ∀ {v : Word} {a : Stage}, Reg v a → (T : ℝ≥0∞) ≤ a.life → a.reword v T = N7_3Fin.pushed v a.toDrive.realDriver T := fun {v a} ha hl => by
    obtain ⟨a', f1, f2, -, -, -, f5⟩ := ha.exists_fine hT hl
    rw [← f5, reword_pushed f1]
    unfold Drive.realDriver; rw [f2]
  rw [key ha hTl, key hb hTl', ← same_driver h]
  refine N7_4Fin.pushed_aeq ⟨ha.fr.1.comp continuous_real_toNNReal, ?_, by exact_mod_cast hT⟩ hv hv' he
  show a.W _ = 0
  rw [Real.toNNReal_zero]; exact ha.zero

/-- **The two runs have the same end.** -/
theorem same_end {b b' : Steps} {X Y : ℕ → Outward} (hk : 0 < k) (hC : ContinuousOn C.state.chart (closure half))
    (hr : C.state.past.finish = C.state.chart (pt 0)) (hX : ∀ n, X (n + 1) = (X n).step k u) (hY : ∀ n, Y (n + 1) = (Y n).step k u')
    (sX : ∀ n, St k b u (X n)) (sY : ∀ n, St k b' u' (Y n)) (lX : ∀ n, N42_1Fin.Launch k u (X n)) (lY : ∀ n, N42_1Fin.Launch k u' (Y n))
    (hS : ∀ m n, Jn k θ s₀ u u' C (X m) (Y n) → (X m).state.runs k θ → (Y n).state.runs k θ → Same ((X m).state.strand k θ) ((Y n).state.strand k θ))
    {M : ℕ} (hM : (X M).ended u) : ∀ N m n, Jn k θ s₀ u u' C (X m) (Y n) → M - m ≤ N → ∃ p q, (X p).state.done = true ∧ (Y q).state.done = true ∧
      (X p).state.past = C.state.past.join ((Y q).state.past.map C.state.chart) := by
  have hend : ∀ n, (X n).ended u → X (n + 1) = X n := fun n h => by rw [hX, step_ended h]
  have hlt : ∀ m, Lv k θ s₀ u (X m) → m < M := fun m h => by
    by_contra hn
    have h1 : ∀ n, M ≤ n → X n = X M := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih => rw [hend n (by rw [ih]; exact hM), ih]
    exact not_ended h (by rw [h1 m (not_lt.1 hn)]; exact hM)
  have hXi : ∀ m j, (Outward.step k u)^[j] (X m) = X (m + j) := fun m j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, ← hX]; rfl
  have hYi : ∀ m j, (Outward.step k u')^[j] (Y m) = Y (m + j) := fun m j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, ← hY]; rfl
  intro N
  induction N with
  | zero => exact fun m n h hN => absurd (hlt m h.lx) (by omega)
  | succ N ih =>
    intro m n h hN
    have hm := hlt m h.lx
    have ox : ((X m).state.turn k θ).ordered := turnW_ordered h.lx.od _
    have oy : ((Y n).state.turn k θ).ordered := turnW_ordered h.ly.od _
    have hcum : ∀ σ r, 0 ≤ r → ((X m).state.turn k θ).cum σ r = ((Y n).state.turn k θ).cum σ r := fun σ r h0 => cum_aeq hk ox oy h.wd σ h0
    have mkJ : ∀ {m' n'}, Lv k θ s₀ u (X m') → Lv k θ s₀ u' (Y n') → (X m').state.chart = C.state.chart ∘ (Y n').state.chart →
        (X m').state.h = (Y n').state.h → Aeq (((X m').state.turn k θ).heights k) (((Y n').state.turn k θ).heights k) →
        (X m').state.past = C.state.past.join ((Y n').state.past.map C.state.chart) → Jn k θ s₀ u u' C (X m') (Y n') := fun {m' n'} a1 a2 a3 a4 a5 a6 => by
      obtain ⟨hf, -⟩ := (sY n').live a2.dn
      refine ⟨a1, a2, ?_, hf.geo.start, hf.geo.sub, a3, a4, a5, a6⟩
      exact ((hf.geo.up.mono_right sdiff_subset).closure_of_continuousOn hf.geo.cont)
    by_cases hrx : (X m).state.runs k θ
    · have hry : (Y n).state.runs k θ := ⟨h.ly.dn, N42_1Fin.ready_iff.2 ⟨oy, fun σ => by rw [← hcum σ 0 le_rfl]; exact (N42_1Fin.ready_iff.1 hrx.2).2 σ⟩⟩
      have hs := hS m n h hrx hry
      have gx := (lX m _ h.lx.tu hrx).ok
      have gy := (lY n _ h.ly.tu hry).ok
      by_cases hl : ((X m).state.strand k θ).life = ⊤
      · obtain ⟨p1, p2⟩ := flow_far h.lx hrx hl
        obtain ⟨q1, q2⟩ := flow_far h.ly hry (hs.1 ▸ hl)
        rw [← hX] at p1 p2; rw [← hY] at q1 q2
        refine ⟨m + 1, n + 1, p1, q1, ?_⟩
        obtain ⟨f1, -, f2, -⟩ := gx.reg.path_facts gx.pos hl
        rw [p2, q2, ← same_path hs]
        exact h.glue hC hr f2 f1
      · have hl' : ((X m).state.strand k θ).life < ⊤ := lt_top_iff_ne_top.2 hl
        have hly : ((Y n).state.strand k θ).life < ⊤ := hs.1 ▸ hl'
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := flow_near h.lx hrx hl'
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := flow_near h.ly hry hly
        rw [← hX] at p1 p2 p3 p4 p5 p6 p7; rw [← hY] at q1 q2 q3 q4 q5 q6 q7
        refine ih (m + 1) (n + 1) (mkJ (lv_of_st (sX _) p1 (by rw [p2]; exact h.lx.tu)) (lv_of_st (sY _) q1 (by rw [q2]; exact h.ly.tu)) ?_ ?_ ?_ ?_) (by omega)
        · rw [p5, q5, h.ch, same_zip hs, hs.1]; rfl
        · rw [p6, q6, h.fl, same_active hs, hs.1]
        · have ht : ∀ {z : Outward}, z.state.last = θ → Aeq ((z.state.turn k θ).heights k) (z.state.w.heights k) := fun {z} hz => by
            refine (turn_aeq hk _ _).trans ⟨∅, finite_empty, fun v _ => ?_⟩
            show _ + (θ - z.state.last) * chi k = _
            rw [hz, sub_self, zero_mul, add_zero]
          refine (ht p3).trans (Aeq.trans ?_ (ht q3).symm)
          rw [p4, q4, ← hs.1]
          exact reword_aeq ox oy gx.reg gy.reg hs (ENNReal.toNNReal_pos gx.pos.ne' hl) (ENNReal.coe_toNNReal hl).le h.wd
        · rw [p7, q7, same_segment hs, hs.1]
          have hg := gy.reg.geo (ENNReal.toNNReal_pos gy.pos.ne' hly.ne) (ENNReal.coe_toNNReal hly.ne).le
          exact h.glue hC hr hg.sub hg.start
    · obtain ⟨σ, hσ⟩ : ∃ σ, ((X m).state.turn k θ).cum σ 0 ≤ -2 := by
        by_contra hn
        push Not at hn
        exact hrx ⟨h.lx.dn, N42_1Fin.ready_iff.2 ⟨ox, hn⟩⟩
      have hσ' : ((X m).state.turn k θ).cum (Outward.forward ((X m).state.turn k θ) s₀) 0 ≤ -2 := by
        unfold Outward.forward
        split_ifs with h1
        · exact h1
        · rcases N8_1Fin.side_cases s₀ σ with e | e
          · rw [← e] at h1; exact absurd hσ h1
          · rw [← e]; exact hσ
      set τ := Outward.forward ((X m).state.turn k θ) s₀ with hτ
      have hτ' : τ = Outward.forward ((Y n).state.turn k θ) s₀ := by
        rw [hτ]; unfold Outward.forward; rw [hcum s₀ 0 le_rfl]
      obtain ⟨j, hj⟩ := walk_far hk _ (X m) h.lx hτ hσ' le_rfl
      obtain ⟨j', hj'⟩ := walk_far hk _ (Y n) h.ly hτ' (by rw [← hcum τ 0 le_rfl]; exact hσ') le_rfl
      rw [hXi] at hj
      rw [hYi] at hj'
      rcases hj with ⟨a1, a2, a3⟩ | ⟨A, b1, b2, b3, b4, b5, b6, b7, b8⟩ <;> rcases hj' with ⟨c1, c2, c3⟩ | ⟨B, d1, d2, d3, d4, d5, d6, d7, d8⟩
      · refine ⟨_, _, a1, c1, ?_⟩
        rw [a2, c2]
        exact h.glue hC hr (N8_1Fin.along_sub τ) (N7_4Fin.alongRay_start τ)
      · exact absurd (a3 _ d1.le) (not_le.2 (by rw [hcum τ _ d1.le]; exact d8))
      · exact absurd (c3 _ b1.le) (not_le.2 (by rw [← hcum τ _ b1.le]; exact b8))
      · have hAB : A = B := by
          refine mul_left_cancel₀ (show τ.sign ≠ 0 by cases τ <;> simp [Side.sign]) (le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_))
          · exact absurd (b7 _ d1.le hc) (not_le.2 (by rw [hcum τ _ d1.le]; exact d8))
          · exact absurd (d7 _ b1.le hc) (not_le.2 (by rw [← hcum τ _ b1.le]; exact b8))
        subst hAB
        refine ih _ _ (mkJ b2 d2 ?_ ?_ ?_ ?_) (by omega)
        · rw [b3, d3, h.ch]; rfl
        · rw [b4, d4, h.fl]
        · refine b5.trans (Aeq.trans ?_ d5.symm)
          obtain ⟨S, hS, h8⟩ := h.wd
          exact ⟨(fun v => v + A) ⁻¹' S, hS.preimage (add_left_injective A).injOn, fun v hv => h8 _ hv⟩
        · rw [b6, d6]
          exact h.glue hC hr (line_mem A) (N47_3Fin.line_beg A)

end IGBlueprint.Lib.N72_5Fin
