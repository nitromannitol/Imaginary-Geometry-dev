import IGBlueprint.Lib.N47_3FinStp

/-!
# Node 47.3, `ContStep`: the tips on the real line

`ready_of`: at an interior tip every angle can be launched. `Prg.free`: at a real tip the side ahead is free. `Run.after_flow`: a flow stage of the last
letter ends on the real line, and the next stage goes along the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (record_free free_comp)

local notation "𝕀" => unitInterval

variable {k : ℝ} {C : Set Sample} {b : Steps} {r : ℝ} {v : BoundaryPlan} {c : Outward} {ω : HField} {m n N : ℕ} {i : BoundaryTurn}
  {q : Curve} {f : ℂ → ℂ} {θ : ℂ → ℝ} {τ τ' : ℝ}

/-- **At an interior tip every angle can be launched.** -/
theorem ready_of (c₀ : Outward) {F : SphereMap} {w : Word} {l : ℝ} (hk : flowing k) (hf : Fit k b v F q w l) (ht : q.finish ∈ half) (hi : i ∈ v) :
    (turnW k w (i.θ - l)).ready := by
  let c' : Outward := ⟨⟨⟨F, w, (Outward.initial k ⟨fun _ => 0, ∅⟩ c₀.state.h).state.h, q, false⟩, l, []⟩, [], 0⟩
  have near : ∀ᶠ y in 𝓝 (0 : ℝ), F (realPt y) ∈ half := by
    have h1 : Tendsto realPt (𝓝 0) (𝓝[closure half] (realPt 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0, Eventually.of_forall fun y => N6_4Fin.realPt_mem y⟩
    have h2 := (hf.geo.cont (realPt 0) (N6_4Fin.realPt_mem 0)).tendsto.comp h1
    have h3 : F (realPt 0) = q.finish := hf.geo.tip
    rw [h3] at h2
    exact h2.eventually (N17_2Far.isOpen_half.mem_nhds ht)
  refine ready_iff.2 ⟨turnW_ordered hf.ord _, fun e => ?_⟩
  refine N47_2Fin.Wal.back_read (c := c') hk hf hi (e := e) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with y hy hy'
  have h1 : y ∈ e.ray := by
    have : e.sign * 0 < e.sign * y := hy'
    rwa [mul_zero] at this
  by_contra hcon
  exact N47_2Fin.Pie.real_off hf.geo h1 hcon hy

theorem side_eq_of {s σ : Side} {x : ℝ} (h1 : x ∈ s.ray) (h2 : x ∈ σ.ray) : s = σ := N59_1Fin.side_unique h1 h2

/-- The side ahead is free, for the chart `F` after the curve with the points `Q`. -/
def Ahd (F : SphereMap) (Q : Set Sph) : Prop := ∀ σ : Side, ∀ y ∈ σ.ray, F (pt 0) = realPt y → ∀ x ∈ σ.ray, F (realPt x) ∉ Q

/-- One more piece. -/
theorem Ahd.comp {F ζ : SphereMap} {q c' : Curve} {Q : Set Sph} (hF : Geo F q) (hζ : Geo ζ c') (hQ : Q = q.trace ∪ F '' c'.trace)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c'.trace → F (realPt x) ∉ q.trace)
    (h1 : ∀ s : Side, ∀ x ∈ s.ray, ζ (pt 0) = realPt x → ∀ x' ∈ s.ray, ζ (realPt x') ∉ c'.trace)
    (h2 : ζ (pt 0) ∈ half ∨ ∃ s : Side, ∃ x ∈ s.ray, ζ (pt 0) = realPt x) : Ahd (F ∘ ζ) Q := by
  intro σ y hy he x hx
  rcases h2 with h2 | ⟨s, x₁, hx₁, h2⟩
  · have h3 := (hF.up h2).1
    rw [show F (ζ (pt 0)) = realPt y from he] at h3
    exact absurd h3 (N59_1Fin.real_not_half y)
  have hm : realPt x₁ ∈ c'.trace := by rw [← h2, hζ.tip]; exact N7_3Fin.finish_mem _
  have h3 := hexp s x₁ hx₁ hm
  obtain ⟨y', hy', h4⟩ := (hF.bd s x₁ hx₁).resolve_left h3
  have h5 : y' = y := N7_3Fin.realPt_inj (by rw [← h4, ← h2]; exact he)
  subst h5
  obtain rfl := side_eq_of hy' hy
  have h6 := free_comp hF hζ hexp hx₁ h2 (h1 _ x₁ hx₁ h2) x hx
  intro h7
  refine h6 ?_
  rw [(hF.append hζ.start hζ.sub hζ.simple hζ.inc hexp).2.2.1, ← hQ]
  exact h7

theorem Prg.trace_succ (h : Prg k C b r v c ω) (ha : At k b r v c ω n q f θ) {W : Set Sph} {q' : Curve}
    (hq' : q'.trace = c.state.past.trace ∪ c.state.chart '' (runOf k v c (n + 1)).state.past.trace)
    (htr : (runOf k v c (n + 1)).state.past.trace = (runOf k v c n).state.past.trace ∪ (runOf k v c n).state.chart '' W) :
    q'.trace = q.trace ∪ cha k v c n '' W := by
  have := h.hk
  rw [hq', ha.trace, htr, image_union, union_assoc, cha, image_comp]

theorem At.tip_mem (ha : At k b r v c ω n q f θ) : cha k v c n (pt 0) ∈ q.trace := by
  have h1 : cha k v c n (pt 0) = q.finish := ha.fit.geo.tip
  rw [h1]; exact N7_3Fin.finish_mem _

/-- **At a real tip the side ahead is free.** -/
theorem Prg.free (h : Prg k C b r v c ω) (h0 : c.state.past.finish ∈ half) : ∀ n, (runOf k v c n).state.done = false →
    ∀ q f θ, At k b r v c ω n q f θ → Ahd (cha k v c n) q.trace := by
  intro n
  induction n with
  | zero =>
    intro _ q f θ _ σ y _ he
    exfalso
    have h1 : cha k v c 0 (pt 0) = c.state.past.finish := by
      show c.state.chart (pt ((0 : ℂ) + ((0 : ℝ) : ℂ))) = _
      rw [Complex.ofReal_zero, add_zero, h.fit.geo.tip]
    rw [h1] at he
    exact N59_1Fin.real_not_half y (he ▸ h0)
  | succ n ih =>
    intro hd q' f' θ' ha'
    by_cases he : (runOf k v c n).ended v
    · have e : runOf k v c (n + 1) = runOf k v c n := by rw [Run.succ_eq, step_ended he]
      rw [e] at hd
      have hc : cha k v c (n + 1) = cha k v c n := by show c.state.chart ∘ _ = _; rw [e]
      rw [hc]
      exact ih hd q' f' θ' ⟨by rw [ha'.trace, e], by have := ha'.fit; rwa [e] at this, by have := ha'.view; rwa [e] at this⟩
    obtain ⟨hdn, j, hj, hidx⟩ := exists_turn he
    obtain ⟨q, f, θ, ha⟩ := h.exists_at hdn
    have hfit := ((h.st n).live hdn).1
    have hq' := ha'.trace
    have ihn := ih hdn q f θ ha
    set x := runOf k v c n with hx
    by_cases hr : x.state.runs k j.θ
    · have hok := (h.launch n j hidx hr).ok
      have hs : runOf k v c (n + 1) = x.flow k j := by rw [Run.succ_eq, ← hx, step_flow he hidx hr]
      rcases lt_or_eq_of_le (le_top : ftime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs, flow_top ht] at hd; exact Bool.noConfusion hd
      have ht' : ((ftime x k j).toNNReal : ℝ≥0∞) ≤ (x.state.strand k j.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      set s := (ftime x k j).toNNReal with hsd
      set X := x.state.strand k j.θ with hXd
      have hc : cha k v c (n + 1) = cha k v c n ∘ X.zipChart s := by
        show c.state.chart ∘ _ = _
        rw [hs, flow_fin ht]; rfl
      have htr : (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' (X.segment s).trace := by
        rw [hs, flow_fin ht]
        exact (flow_fit h.hk h.ang hfit hj hok ht').2
      have hQ := h.trace_succ ha hq' htr
      have hexp : ∀ e : Side, ∀ x ∈ e.ray, realPt x ∈ (X.segment s).trace → cha k v c n (realPt x) ∉ q.trace := fun e x hx hm => by
        obtain ⟨t, ht, h1⟩ := segment_pt hok.reg s hm
        exact ha.fit.exp_strand h.hk.1 hj hok ((ENNReal.coe_le_coe.2 ht).trans ht') hx (OnePoint.coe_injective h1).symm
      by_cases hs0 : s = 0
      · -- nothing has moved
        have hz : ∀ p ∈ closure half, cha k v c (n + 1) p = cha k v c n p := fun p hp => by
          rw [hc, hs0]; exact congrArg (cha k v c n) (zipChart_zero hok.reg hp)
        intro σ y hy hey x' hx'
        rw [show pt 0 = realPt 0 from rfl, hz _ (N6_4Fin.realPt_mem 0)] at hey
        rw [hz _ (N6_4Fin.realPt_mem x')]
        have h1 := ihn σ y hy hey x' hx'
        rw [hQ]
        rintro (h2 | ⟨p, hp, h2⟩)
        · exact h1 h2
        · obtain ⟨t, ht, rfl⟩ := segment_pt hok.reg s hp
          rw [hs0] at ht
          rw [le_antisymm ht bot_le, hok.reg.gen.1.1] at h2
          exact h1 (h2 ▸ ha.tip_mem)
      · have hs0' : 0 < s := pos_iff_ne_zero.2 hs0
        have hg := hok.reg.geo hs0' ht'
        have htip : X.zipChart s (pt 0) = pt (X.η s) := by rw [hg.tip, N40_1Fin.seg_finish hok.reg]
        rw [hc]
        have hreal : ∀ e : Side, ∀ x ∈ e.ray, X.zipChart s (pt 0) = realPt x → X.η s = (x : ℂ) := fun e x _ h1 =>
          OnePoint.coe_injective (htip.symm.trans h1)
        refine Ahd.comp ha.fit.geo hg hQ hexp (fun e x hx h1 x' hx' => record_free hok.reg hs0' ht' hx (hreal e x hx h1) x' hx') ?_
        rcases (N62_8Fin.reg_im hok.reg ht').lt_or_eq with h1 | h1
        · exact Or.inl (htip ▸ ⟨_, h1, rfl⟩)
        · have h2 := N59_1Fin.real_of h1.symm
          have h3 : (X.η s).re ≠ 0 := fun e => by
            rw [e, Complex.ofReal_zero, ← hok.reg.gen.1.1] at h2
            exact hs0 (hok.reg.inj ht' (by simp) h2)
          obtain ⟨e, he⟩ := N19_2.exists_side h3
          exact Or.inr ⟨e, _, he, by rw [htip, h2]; rfl⟩
    · have hn : ¬ (x.state.turn k j.θ).ready := fun h => hr ⟨hdn, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      have hs : runOf k v c (n + 1) = x.goAlong k j := by rw [Run.succ_eq, ← hx, step_walk he hidx hr]
      rcases lt_or_eq_of_le (le_top : wtime x k j ≤ ⊤) with ht | ht
      swap
      · rw [hs, walk_top ht] at hd; exact Bool.noConfusion hd
      have hc : cha k v c (n + 1) = cha k v c n ∘ translate (wend x k j : ℂ) := by
        show c.state.chart ∘ _ = _
        rw [hs, walk_fin ht]; rfl
      have htr : (runOf k v c (n + 1)).state.past.trace = x.state.past.trace ∪ x.state.chart '' (linePiece 0 (wend x k j)).trace := by
        rw [hs, walk_fin ht]
        exact (walk_fit h.hk h.ang hfit hj hcum wend_nonneg fun x hx hx' => wend_free hx hx').2
      have hQ := h.trace_succ ha hq' htr
      have hl : (linePiece 0 (wend x k j)).trace = realPt '' uIcc 0 (wend x k j) := N62_7Fin.Slit.line_trace ..
      have hexp : ∀ e : Side, ∀ x' ∈ e.ray, realPt x' ∈ (linePiece 0 (wend x k j)).trace → cha k v c n (realPt x') ∉ q.trace := fun e x' hx' hm => by
        rw [hl] at hm
        obtain ⟨z, hz, h1⟩ := hm
        obtain rfl := N7_3Fin.realPt_inj h1
        obtain ⟨h2, h3⟩ := seg_side (s := wside x k j) wend_nonneg hz
        have h4 : z ∈ (wside x k j).ray := lt_of_le_of_ne h2 fun h => ray_ne hx' ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        exact ha.fit.exp_walk h.hk.1 hj hcum h4 fun y hy hy' => h3.trans (wend_free hy hy')
      by_cases hw0 : wend x k j = 0
      · have hz : cha k v c (n + 1) = cha k v c n := by
          rw [hc, hw0, N42_1Fin.translate_zero, Function.comp_id]
        rw [hz]
        intro σ y hy hey x' hx'
        have h1 := ihn σ y hy hey x' hx'
        rw [hQ, hl, hw0, uIcc_self, image_singleton]
        rintro (h2 | ⟨p, hp, h2⟩)
        · exact h1 h2
        · rw [mem_singleton_iff.1 hp] at h2
          exact h1 (h2 ▸ ha.tip_mem)
      · have hw : wend x k j ∈ (wside x k j).ray := lt_of_le_of_ne wend_nonneg fun h =>
          hw0 ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        have htip : translate (wend x k j : ℂ) (pt 0) = realPt (wend x k j) := by
          show pt (0 + _) = _; rw [zero_add]; rfl
        rw [hc]
        refine Ahd.comp ha.fit.geo (geo_translate wend_nonneg) hQ hexp (fun e x₁ hx₁ h1 x' hx' hm => ?_) (Or.inr ⟨_, _, hw, htip⟩)
        have h2 : wend x k j = x₁ := N7_3Fin.realPt_inj (htip.symm.trans h1)
        rw [N59_1Fin.translate_real, hl] at hm
        obtain ⟨z, hz, h3⟩ := hm
        have h4 := N7_3Fin.realPt_inj h3
        rw [← h2] at hx₁
        obtain ⟨h5, h6⟩ := seg_side (s := e) (le_of_lt hx₁) hz
        have h7 : 0 < e.sign * x' := hx'
        rw [h4, mul_add] at h6
        linarith

/-- **After a flow stage of the last letter**: the tip is on the real line and the next stage is not a flow stage. -/
theorem Run.after_flow (H : Run k C b r v c ω N m i) (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m)
    (hr : (runOf k v c n).state.runs k i.θ) (hd' : (runOf k v c (n + 1)).state.done = false) :
    ¬ (runOf k v c (n + 1)).state.runs k i.θ ∧ (∀ q f θ, At k b r v c ω (n + 1) q f θ → cha k v c (n + 1) (pt 0) ∉ half) := by
  have hok := (H.prg.launch n i (H.idx hidx) hr)
  have he := H.not_ended hd hidx
  have hs : runOf k v c (n + 1) = (runOf k v c n).flow k i := by rw [Run.succ_eq, step_flow he (H.idx hidx) hr]
  have hT : ftime (runOf k v c n) k i = ((runOf k v c n).state.strand k i.θ).life := by unfold ftime; rw [H.test]; exact min_eq_right le_top
  rcases lt_or_eq_of_le (le_top : ftime (runOf k v c n) k i ≤ ⊤) with ht | ht
  swap
  · rw [hs, flow_top ht] at hd'; exact Bool.noConfusion hd'
  have hw : (runOf k v c (n + 1)).state.w = ((runOf k v c n).state.strand k i.θ).reword ((runOf k v c n).state.turn k i.θ)
      ((runOf k v c n).state.strand k i.θ).life.toNNReal := by rw [hs, flow_fin ht, hT]
  have hl : (runOf k v c (n + 1)).state.last = i.θ := by rw [hs, flow_fin ht]
  have hn : ¬ (turnW k (runOf k v c (n + 1)).state.w (i.θ - (runOf k v c (n + 1)).state.last)).ready := fun h => by
    rw [hl, sub_self] at h
    exact hok.thr (hT ▸ ht) (hw ▸ ready_same h)
  refine ⟨fun h => hn h.2, fun q f θ ha hh => hn (ready_of c H.prg.hk ha.fit ?_ H.mem)⟩
  rw [← show cha k v c (n + 1) (pt 0) = q.finish from ha.fit.geo.tip]; exact hh

end IGBlueprint.Lib.N47_3Fin
