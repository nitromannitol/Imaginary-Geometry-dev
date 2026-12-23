import IGBlueprint.Lib.N47_3FinPrg
import IGBlueprint.Lib.N59_1FinTrkWlk
import IGBlueprint.Lib.N40_3FinPerSlf

/-!
# Node 47.3, `ContStep`: the stages of the last letter

`Run`: a plan whose last letter is held for ever. `Run.flow_stage`, `Run.walk_stage`: the stages of the last letter are flow stages and line stages of the
path in the sense of `N59_1Fin.Flow` and `N59_1Fin.Along`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (View Tested Pos Flow Along part_of_map reg_simple path_one exists_clk exists_lin inj_path)

local notation "𝕀" => unitInterval

theorem arc_step {A : Curve} (hA : A.Simple) {τ τ' : ℝ} (hτ : τ ∈ 𝕀) (hτ' : τ' ∈ 𝕀) {e ch : SphereMap} {P₀ P₁ W : Set Sph}
    (h0 : A.run '' Icc 0 τ = e '' P₀) (h1 : A.run '' Icc 0 τ' = e '' P₁) (hP : P₁ = P₀ ∪ ch '' W) (hr : A.run τ = e (ch (pt 0)))
    (hsep : ∀ x ∈ W, e (ch x) ∈ e '' P₀ → x = pt 0) (h0W : pt 0 ∈ W) (hne : ∃ x ∈ W, x ≠ pt 0) :
    τ < τ' ∧ (e ∘ ch) '' W = A.run '' Icc τ τ' := by
  have key : ∀ x ∈ W, ∃ t ∈ Icc 0 τ', A.run t = e (ch x) := fun x hx => by
    have : e (ch x) ∈ A.run '' Icc 0 τ' := by rw [h1, hP]; exact mem_image_of_mem _ (Or.inr (mem_image_of_mem _ hx))
    exact this
  have hlt : ∀ x ∈ W, x ≠ pt 0 → ∀ t ∈ Icc 0 τ', A.run t = e (ch x) → τ < t := fun x hx hx0 t ht het => by
    by_contra hc
    exact hx0 (hsep x hx (by rw [← h0, ← het]; exact mem_image_of_mem _ ⟨ht.1, not_lt.1 hc⟩))
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨t, ht, het⟩ := key x hx
    exact (hlt x hx hx0 t ht het).trans_le ht.2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, het⟩ := key x hx
    by_cases hx0 : x = pt 0
    · have h2 : t = τ := hA ⟨ht.1, ht.2.trans hτ'.2⟩ hτ (by rw [het, hr, hx0])
      exact ⟨t, ⟨h2.ge, ht.2⟩, het⟩
    · exact ⟨t, ⟨(hlt x hx hx0 t ht het).le, ht.2⟩, het⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h2 : A.run t ∈ e '' P₁ := by rw [← h1]; exact mem_image_of_mem _ ⟨hτ.1.trans ht.1, ht.2⟩
    rw [hP, image_union] at h2
    rcases h2 with h2 | ⟨_, ⟨x, hx, rfl⟩, h3⟩
    · rw [← h0] at h2
      obtain ⟨s, hs, h3⟩ := h2
      have h4 : s = t := hA ⟨hs.1, hs.2.trans hτ.2⟩ ⟨hτ.1.trans ht.1, ht.2.trans hτ'.2⟩ h3
      have h5 : t = τ := le_antisymm (h4 ▸ hs.2) ht.1
      exact ⟨pt 0, h0W, by rw [h5, hr]; rfl⟩
    · exact ⟨x, hx, h3⟩

theorem seg_side {s : Side} {x y : ℝ} (h : 0 ≤ s.sign * y) (hx : x ∈ uIcc 0 y) : 0 ≤ s.sign * x ∧ s.sign * x ≤ s.sign * y := by
  rw [mem_uIcc] at hx
  cases s <;> simp only [Side.sign] at h ⊢ <;> rcases hx with h' | h' <;> constructor <;> linarith

/-- The path of a stage with a finite life is its segment. -/
theorem life_trace {X : Stage} {w : Word} (hX : Reg w X) (hl : 0 < X.life) (hf : X.life < ⊤) :
    (X.segment X.life.toNNReal).trace = X.path.trace := by
  have hL : ((X.life.toNNReal : ℝ≥0) : ℝ≥0∞) = X.life := ENNReal.coe_toNNReal hf.ne
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨t, -, rfl⟩ := segment_pt hX _ hp
    exact mem_path hX.gen t
  · rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with e | e
    · rw [e, path_one hX.gen]
      unfold Stage.endPoint
      rw [ite_eq_right hf.ne]
      exact mem_segment hX _ le_rfl
    · obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
      rw [hrun u ⟨hu.1, e⟩]
      refine mem_segment hX _ (ENNReal.coe_le_coe.1 ?_)
      rw [hL]; exact (R.lt u ⟨hu.1, e⟩).le

/-- A plan from the tip of a slit whose last letter is held for ever, with its last stage. -/
structure Run (k : ℝ) (C : Set Sample) (b : Steps) (r : ℝ) (v : BoundaryPlan) (c : Outward) (ω : HField) (N m : ℕ) (i : BoundaryTurn) : Prop where
  prg : Prg k C b r v c ω
  turn : v[m]? = some i
  test : ∀ l a, i.test l a = ⊤
  walk : ∀ l s, i.walk l s = ⊤
  done : (runOf k v c N).state.done = true

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}
  {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} {τ τ' : ℝ}

/-- The chart of a stage of the path. -/
abbrev cha (k : ℝ) (v : BoundaryPlan) (c : Outward) (n : ℕ) : SphereMap := c.state.chart ∘ (runOf k v c n).state.chart

namespace Run

variable (H : Run k C b r v c ω N m i)
include H

theorem mem : i ∈ v := List.mem_of_getElem? H.turn

theorem fin : (runOf k v c N).state.past.finish = pole := (H.prg.st N).dead H.done

theorem simple : (way k r v c N).Simple := H.prg.way_simple ⟨_, N7_3Fin.start_mem _, _, N7_3Fin.finish_mem _, by
  rw [H.fin, (H.prg.st N).tame.start]; exact OnePoint.coe_ne_infty _⟩

theorem finish : (way k r v c N).finish = pole := by
  rw [(H.prg.way_facts N).2.1, H.fin, H.prg.emb_pole]

theorem not_ended (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m) : ¬ (runOf k v c n).ended v := by
  rintro (h | h)
  · rw [hd] at h; exact Bool.noConfusion h
  · have h1 := H.turn
    rw [List.getElem?_eq_none (hidx ▸ h)] at h1
    exact absurd h1 (by simp)

theorem idx (hidx : (runOf k v c n).index = m) : v[(runOf k v c n).index]? = some i := hidx ▸ H.turn

omit H in
theorem succ_eq (n : ℕ) : runOf k v c (n + 1) = (runOf k v c n).step k v := atStage_succ n

omit H in
/-- The points of the slit are not seen again. -/
theorem sep (ha : At k b r v c ω n q f θ) {W : Set Sph} (hW : W ⊆ closure half)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ W → cha k v c n (realPt x) ∉ q.trace) :
    W ⊆ N42_1Fin.Seen (cha k v c n) q ∧
      ∀ x ∈ W, emb r c ((runOf k v c n).state.chart x) ∈ emb r c '' (runOf k v c n).state.past.trace → x = pt 0 := by
  have hs : W ⊆ N42_1Fin.Seen (cha k v c n) q := fun p hp => by
    rcases N7_3Fin.closed_cases (hW hp) with h | h | ⟨x, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h0 : x = 0
      · exact Or.inr (Or.inr (Or.inl (by rw [h, h0]; rfl)))
      · obtain ⟨s, hx⟩ := N19_2.exists_side h0
        exact Or.inr (Or.inr (Or.inr ⟨s, x, hx, h, h ▸ hexp s x hx (h ▸ hp)⟩))
  refine ⟨hs, fun x hx he => N47_2Fin.seen_tip ha.fit.geo (hs hx) ?_⟩
  obtain ⟨p, hp, e⟩ := he
  rw [ha.trace]
  exact Or.inr ⟨p, hp, N47_2Fin.Pie.tr_inj r e⟩

omit H in
theorem field (ha : At k b r v c ω n q f θ) (a : ℝ) :
    shift (runOf k v c n).state.h a = coordField hWin f θ (chi k) (shift ω a) := by
  rw [ha.view.fld]
  exact (N40_3Fin.coord_shift (U := hWin) (V := hWin) ha.view.plate.hol ha.view.plate.inj ha.view.plate.up ha.view.plate.lift.1 _ _ _).symm

/-- **A flow stage of the last letter.** -/
theorem flow_stage (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m)
    (hr : (runOf k v c n).state.runs k i.θ) (ha : At k b r v c ω n q f θ) (h0 : Time k r v c N n τ) (h1 : Time k r v c N (n + 1) τ') :
    ∃ κ, Flow k C b i r (shift ω (i.θ * chi k)) (stem r c) (way k r v c N) τ τ' (cha k v c n) q (runOf k v c n).state.w (runOf k v c n).state.last f θ
      ((runOf k v c n).state.strand k i.θ) κ ∧
      ((runOf k v c n).state.strand k i.θ).path.map (translate (r : ℂ) ∘ cha k v c n) = (way k r v c N).part τ τ' := by
  have hpos := ha.pos H.prg hd H.mem h0.eq
  have hok := (H.prg.launch n i (H.idx hidx) hr).ok
  have hfit := ((H.prg.st n).live hd).1
  set x := runOf k v c n with hx
  set X := x.state.strand k i.θ with hXd
  have hT : ftime x k i = X.life := by unfold ftime; rw [H.test]; exact min_eq_right le_top
  have hw : (X.path).trace ⊆ closure half := N4_1.trace_path_subset hok.reg.gen
  have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ X.path.trace → cha k v c n (realPt x) ∉ q.trace := fun s x hx hm => by
    obtain ⟨u, hu, he⟩ := N62_8Fin.trace_time hok.reg.gen hm
    exact hpos.fit.exp_strand H.prg.hk.1 (List.mem_singleton_self i) hok hu hx he
  have htr : (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' X.path.trace := by
    rw [succ_eq, step_flow (H.not_ended hd hidx) (H.idx hidx) hr]
    rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      have ht' : ((ftime x k i).toNNReal : ℝ≥0∞) ≤ X.life := by rw [ENNReal.coe_toNNReal ht.ne, hT]
      refine ((flow_fit H.prg.hk H.prg.ang hfit H.mem hok ht').2).trans ?_
      rw [hT, life_trace hok.reg hok.pos (hT ▸ ht)]
    · rw [flow_top ht]
      exact (flow_path H.prg.hk hfit H.mem hok (hT ▸ ht)).2.2
  obtain ⟨hs1, hs2⟩ := sep ha hw hexp
  have hst : X.path.start = pt 0 := by have := N4_3Start.path_start hok.reg.gen; rw [this]; rfl
  have hXs := reg_simple hok.reg hok.pos
  have hrun : (way k r v c N).run τ = emb r c (x.state.chart (pt 0)) := by rw [h0.run H.prg, ← hfit.geo.tip]
  obtain ⟨h2, h3⟩ := arc_step H.simple h0.mem h1.mem (h0.image H.prg) (h1.image H.prg) htr hrun hs2 (hst ▸ N7_3Fin.start_mem _) (by
    by_contra hc
    push Not at hc
    have h4 := hXs (N43_4Fin.mem0) (N43_4Fin.mem1) ((hc _ ⟨0, N43_4Fin.mem0, rfl⟩).trans (hc _ ⟨1, N43_4Fin.mem1, rfl⟩).symm)
    exact zero_ne_one h4)
  have hcont : ContinuousOn (translate (r : ℂ) ∘ cha k v c n) (closure half) := (N5_2.continuous_translate _).comp_continuousOn ha.fit.geo.cont
  have hinj := inj_path H.prg.hk hpos hok
  have h5 := part_of_map H.simple h0.mem.1 h2 h1.mem.2 hXs hw hcont hinj (by rw [hst]; exact hrun.symm) h3
  obtain ⟨κ, hκ⟩ := exists_clk H.simple H.finish h0.mem.1 h2 h1.mem.2 hok.reg hok.pos hcont hinj (by
    exact congrArg (translate (r : ℂ)) ha.fit.geo.inf) h5
  refine ⟨κ, ⟨H.prg.hk, hpos, hok, ?_, hκ, H.simple⟩, h5⟩
  rw [← field ha]
  exact H.prg.test n i (H.idx hidx) hr

/-- **A line stage of the last letter.** -/
theorem walk_stage (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m)
    (hr : ¬ (runOf k v c n).state.runs k i.θ) (ha : At k b r v c ω n q f θ) (h0 : Time k r v c N n τ) (h1 : Time k r v c N (n + 1) τ') :
    ∃ s ξ, Along k b i r (stem r c) (way k r v c N) τ τ' (cha k v c n) q (runOf k v c n).state.w (runOf k v c n).state.last f θ s ξ := by
  have hpos := ha.pos H.prg hd H.mem h0.eq
  have hfit := ((H.prg.st n).live hd).1
  set x := runOf k v c n with hx
  have hn : ¬ (x.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
  have hcum := wside_dead (turnW_ordered hfit.ord _) hn
  set s := wside x k i with hs
  have hT : wtime x k i = Outward.lengthToVertex (x.state.turn k i.θ) s := by unfold wtime; rw [H.walk]; exact min_eq_right le_top
  -- the piece of the line
  obtain ⟨W, hWs, hW0, hWp, hW1, htr⟩ : ∃ W : Curve, W.Simple ∧ W.start = realPt 0 ∧
      (∀ p ∈ W.trace, p = pole ∨ ∃ x', p = realPt x' ∧ 0 ≤ s.sign * x' ∧ ∀ z ∈ (x.state.turn k i.θ).sites s, z ∈ s.ray → s.sign * x' ≤ s.sign * z) ∧
      (∃ p ∈ W.trace, p ≠ pt 0) ∧
      (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' W.trace := by
    rw [succ_eq, step_walk (H.not_ended hd hidx) (H.idx hidx) hr]
    rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
    · have hne : wend x k i ≠ 0 := ray_ne (wend_site ht (by rw [H.walk, not_le, ← hs, ← hT]; exact ht)).2
      obtain ⟨a1, a2⟩ := N59_1Fin.line_simple (Ne.symm hne)
      refine ⟨linePiece 0 (wend x k i), a1, a2, fun p hp => Or.inr ?_, ⟨realPt (wend x k i), ?_, fun e => ?_⟩, ?_⟩
      · rw [N62_7Fin.Slit.line_trace] at hp
        obtain ⟨x', hx', rfl⟩ := hp
        have h2 := wend_nonneg (c := x) (k := k) (i := i)
        have h3 : 0 ≤ s.sign * x' ∧ s.sign * x' ≤ s.sign * wend x k i := seg_side h2 hx'
        exact ⟨x', rfl, h3.1, fun z hz hz' => h3.2.trans (wend_free hz hz')⟩
      · rw [N62_7Fin.Slit.line_trace]; exact mem_image_of_mem _ right_mem_uIcc
      · exact hne (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective e))
      · rw [walk_fin ht]
        exact (walk_fit H.prg.hk H.prg.ang hfit H.mem hcum wend_nonneg fun x hx hx' => wend_free hx hx').2
    · have hfree : ∀ z ∈ (x.state.turn k i.θ).sites s, z ∉ s.ray := fun z hz hz' =>
        absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)
      refine ⟨alongRay s, N7_3Fin.alongRay_simple s, ?_, fun p hp => ?_, ⟨pole, ?_, (OnePoint.coe_ne_infty _).symm⟩, ?_⟩
      · exact (N7_3Fin.last_alongRay s).walk.start
      · rw [N7_3Fin.alongRay_trace] at hp
        rcases hp with rfl | ⟨x', hx', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x', rfl, hx', fun z hz hz' => absurd hz' (hfree z hz)⟩
      · rw [N7_3Fin.alongRay_trace]; exact Or.inl rfl
      · rw [walk_top ht]
        exact (walk_ray H.prg.hk hfit H.mem hcum hfree).2.2
  have hWc : W.trace ⊆ closure half := fun p hp => by
    rcases hWp p hp with rfl | ⟨x', rfl, -⟩
    exacts [N17_2Chart.pole_mem, N6_4Fin.realPt_mem x']
  have hexp : ∀ e : Side, ∀ x' ∈ e.ray, realPt x' ∈ W.trace → cha k v c n (realPt x') ∉ q.trace := fun e x' hx' hm => by
    obtain ⟨y, h2, h3, h4⟩ := (hWp _ hm).resolve_left (OnePoint.coe_ne_infty _)
    obtain rfl := N7_3Fin.realPt_inj h2
    exact hpos.fit.exp_walk H.prg.hk.1 (List.mem_singleton_self i) hcum (lt_of_le_of_ne h3 fun h => ray_ne hx'
      ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne s))) h4
  obtain ⟨hs1, hs2⟩ := sep ha hWc hexp
  have hrun : (way k r v c N).run τ = emb r c (x.state.chart (pt 0)) := by rw [h0.run H.prg, ← hfit.geo.tip]
  obtain ⟨h2, h3⟩ := arc_step H.simple h0.mem h1.mem (h0.image H.prg) (h1.image H.prg) htr hrun hs2
    (show realPt 0 ∈ W.trace from hW0 ▸ N7_3Fin.start_mem _) hW1
  have hcont : ContinuousOn (translate (r : ℂ) ∘ cha k v c n) (closure half) := (N5_2.continuous_translate _).comp_continuousOn ha.fit.geo.cont
  have hinj : InjOn (translate (r : ℂ) ∘ cha k v c n) W.trace := (N47_2Fin.Pie.tr_inj r).comp_injOn (ha.fit.geo.inj_seen.mono hs1)
  have h5 := part_of_map H.simple h0.mem.1 h2 h1.mem.2 hWs hWc hcont hinj (by rw [hW0]; exact hrun.symm) h3
  obtain ⟨ξ, hξ⟩ := exists_lin (s := s) (v := x.state.turn k i.θ) H.simple H.finish h0.mem.1 h2 h1.mem.2 hWs hW0 hWp (hcont.mono hWc) hinj (by
    exact congrArg (translate (r : ℂ)) ha.fit.geo.inf) h5
  exact ⟨s, ξ, H.prg.hk, hpos, hcum, hξ, H.simple⟩

end Run

end IGBlueprint.Lib.N47_3Fin
