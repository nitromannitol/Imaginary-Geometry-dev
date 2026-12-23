import IGBlueprint.Lib.N72_8FinDckWrd
import IGBlueprint.Lib.N72_8FinDckLow
import IGBlueprint.Lib.N27_4FinFacts
import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 72.8, the deck lemma: a program with all angles moved by one constant

`raise ψ u`: the plan `u` with every angle moved by `ψ`; the tests read the log with the old angles. `low b k ψ`: the heights lowered by `ψ χ`. `Sh k ψ c c'`: the state `c'` of
the moved plan in the field `h - ψ χ` is the state `c` of the plan `u` in the field `h`. `Sh.step`: a step keeps this, when the strands agree. `ae_sh`: almost surely all
states agree. (The library has the case `ψ = -π` without walks along the line: `N42_4Fin.ae_rb`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N42_4Fin (mv mv_mv measurable_mv measurable_lmap)
open IGBlueprint.Lib.N7_4Fin (Aeq)

/-! ### The moved plan -/

def raT (ψ : ℝ) (i : BoundaryTurn) : BoundaryTurn := ⟨i.θ + ψ, i.atTie, fun r a => i.test (r.map (mv (-ψ))) a, fun r s => i.walk (r.map (mv (-ψ))) s⟩

def raise (ψ : ℝ) (u : BoundaryPlan) : BoundaryPlan := u.map (raT ψ)

/-- The heights lowered by the constant of the angle `ψ`. -/
def low (k ψ : ℝ) (b : Steps) : Steps := b.withHeight (-(ψ * chi k))

variable {k ψ : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {c c' : Outward} {i : BoundaryTurn}

theorem raT_valid (h : i.valid) : (raT ψ i).valid :=
  ⟨h.1.comp (((measurable_lmap (measurable_mv (-ψ))).comp measurable_fst).prodMk measurable_snd),
    h.2.1.comp (((measurable_lmap (measurable_mv (-ψ))).comp measurable_fst).prodMk measurable_snd), fun _ a b t hab => h.2.2 _ a b t hab⟩

theorem raise_valid (h : u.valid) : (raise ψ u).valid := by
  refine ⟨fun e => h.1 (List.map_eq_nil_iff.1 e), fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact raT_valid (h.2.1 j hj)
  · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    show |i'.θ + ψ - (j'.θ + ψ)| ≤ π
    rw [add_sub_add_right_eq_sub]
    exact h.2.2 i' hi' j' hj'

theorem raise_len : (raise ψ u).length = u.length := List.length_map _

theorem raise_get (n : ℕ) : (raise ψ u)[n]? = u[n]?.map (raT ψ) := List.getElem?_map

theorem raise_take (n : ℕ) : raise ψ (u.take n) = (raise ψ u).take n := List.map_take

theorem low_valid (hb : b.valid) : (low k ψ b).valid := N42_4Fin.height_valid hb _

theorem raise_permits (h : b.permits k u) : (low k ψ b).permits k (raise ψ u) := by
  intro i hi s x hx hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  refine (h m hm s x hx hb).trans_eq ?_
  show -1 + s.sign * (b.value x + m.θ * chi k) / lam k = -1 + s.sign * (b.value x + -(ψ * chi k) + (m.θ + ψ) * chi k) / lam k
  congr 3; ring

/-! ### The relation of two states -/

structure Sh (k ψ : ℝ) (c c' : Outward) : Prop where
  past : c'.state.past = c.state.past
  done : c'.state.done = c.state.done
  idx : c'.index = c.index
  log : c'.log = c.log.map (mv ψ)
  live : c.state.done = false → c'.state.chart = c.state.chart ∧ c'.state.h = shift c.state.h (-(ψ * chi k)) ∧ ∀ θ, SimW (c.state.turn k θ) (c'.state.turn k (θ + ψ))

/-- A translation commutes with a constant. -/
theorem pull_shift_line (x e : ℝ) (h : HField) :
    pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) (shift h e) = shift (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) e := by
  have hf : Conf fun z : ℂ => z + (x : ℂ) := N42_1Fin.conf_shift x
  exact hf.pull_shift continuousOn_const h e

namespace Sh

theorem unlog (h : Sh k ψ c c') : c'.log.map (mv (-ψ)) = c.log := by
  rw [h.log]
  have := mv_mv (-ψ) c.log
  rwa [neg_neg] at this

theorem runs (h : Sh k ψ c c') (θ : ℝ) : c'.state.runs k (θ + ψ) ↔ c.state.runs k θ := by
  unfold SwitchState.runs
  rw [h.done]
  exact and_congr_right fun hd => ((h.live hd).2.2 θ).ready

theorem ended (h : Sh k ψ c c') : c'.ended (raise ψ u) ↔ c.ended u := by
  unfold Outward.ended
  rw [h.done, h.idx, raise_len]

/-- **An active step.** -/
theorem flow (h : Sh k ψ c c') (hd : c.state.done = false) (g : StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ))
    (hS : c'.state.strand k (i.θ + ψ) = c.state.strand k i.θ) : Sh k ψ (c.flow k i) (c'.flow k (raT ψ i)) := by
  set a := c.state.strand k i.θ with ha
  have hs : c'.state.strand k (raT ψ i).θ = a := hS
  have ht : (raT ψ i).test c'.log a = i.test c.log a := by
    show i.test (c'.log.map (mv (-ψ))) a = _
    rw [h.unlog]
  have e1 : ftime c' k (raT ψ i) = ftime c k i := by unfold ftime; rw [hs, ht]
  obtain ⟨l1, l2, l3⟩ := h.live hd
  rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with hf | hf
  · have hle : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal hf.ne).trans_le (min_le_right _ _)
    have hw := (l3 i.θ).reword g.reg g.pos hle
    rw [flow_fin hf, flow_fin (e1 ▸ hf), e1]
    simp only [hs, ht, ← ha]
    refine ⟨?_, rfl, ?_, ?_, fun _ => ⟨?_, ?_, fun θ => ?_⟩⟩
    · show c'.state.past.join _ = c.state.past.join _
      rw [h.past, l1]
    · show (if _ then _ else _) = if _ then _ else _
      rw [h.idx]
    · rw [List.map_append, h.log]; rfl
    · show c'.state.chart ∘ _ = c.state.chart ∘ _
      rw [l1]
    · show a.active k c'.state.h _ = shift (a.active k c.state.h _) _
      rw [l2]; exact N42_1Fin.active_shift g.reg hle _ _
    · show SimW (turnW k (a.reword _ _) (θ - i.θ)) (turnW k (a.reword (c'.state.turn k (i.θ + ψ)) _) (θ + ψ - (i.θ + ψ)))
      rw [add_sub_add_right_eq_sub]
      exact hw.turn _ _
  · rw [flow_top hf, flow_top (e1 ▸ hf), e1]
    simp only [hs, ht, ← ha]
    refine ⟨?_, rfl, ?_, ?_, fun h => Bool.noConfusion h⟩
    · show c'.state.past.join _ = c.state.past.join _
      rw [h.past, l1]
    · show (if _ then _ else _) = if _ then _ else _
      rw [h.idx]
    · rw [List.map_append, h.log]; rfl

/-- **A step along the line.** -/
theorem goAlong (h : Sh k ψ c c') (hd : c.state.done = false) : Sh k ψ (c.goAlong k i) (c'.goAlong k (raT ψ i)) := by
  obtain ⟨l1, l2, l3⟩ := h.live hd
  have e0 : wside c' k (raT ψ i) = wside c k i := (l3 i.θ).forward _
  have ew : (raT ψ i).walk c'.log (wside c k i) = i.walk c.log (wside c k i) := by
    show i.walk (c'.log.map (mv (-ψ))) _ = _
    rw [h.unlog]
  have el : Outward.lengthToVertex (c'.state.turn k (raT ψ i).θ) (wside c k i) = Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) := (l3 i.θ).vertex _
  have e1 : wtime c' k (raT ψ i) = wtime c k i := by unfold wtime; rw [e0, ew, el]
  have e2 : wend c' k (raT ψ i) = wend c k i := by unfold wend; rw [e0, e1]
  rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with hf | hf
  · rw [walk_fin hf, walk_fin (e1 ▸ hf), e1, e2, e0, ew, el]
    refine ⟨?_, rfl, ?_, ?_, fun _ => ⟨?_, ?_, fun θ => ?_⟩⟩
    · show c'.state.past.join _ = c.state.past.join _
      rw [h.past, l1]
    · show (if _ then _ else _) = if _ then _ else _
      rw [h.idx]
    · rw [List.map_append, h.log]; rfl
    · show c'.state.chart ∘ _ = c.state.chart ∘ _
      rw [l1]
    · show pullAdd hWin _ _ c'.state.h = shift (pullAdd hWin _ _ c.state.h) _
      rw [l2]; exact pull_shift_line _ _ _
    · show SimW (turnW k ((c.state.turn k i.θ).atNewRoot k _) (θ - i.θ)) (turnW k ((c'.state.turn k (i.θ + ψ)).atNewRoot k _) (θ + ψ - (i.θ + ψ)))
      rw [add_sub_add_right_eq_sub, (l3 i.θ).root]
      exact .refl _
  · rw [walk_top hf, walk_top (e1 ▸ hf), e1, e0, ew, el]
    refine ⟨?_, rfl, ?_, ?_, fun h => Bool.noConfusion h⟩
    · show c'.state.past.join _ = c.state.past.join _
      rw [h.past, l1]
    · show (if _ then _ else _) = if _ then _ else _
      rw [h.idx]
    · rw [List.map_append, h.log]; rfl

/-- **The strands agree.** -/
theorem strand (hk : 0 < k) (h : Sh k ψ c c') (hx : Low k u c) (hy : Low k (raise ψ u) c') (gx : N42_1Fin.Launch k u c) (gy : N42_1Fin.Launch k (raise ψ u) c')
    (hi : u[c.index]? = some i) (hr : c.state.runs k i.θ) : c'.state.strand k (i.θ + ψ) = c.state.strand k i.θ := by
  obtain ⟨-, l2, l3⟩ := h.live hr.1
  have hi' : (raise ψ u)[c'.index]? = some (raT ψ i) := by rw [h.idx, raise_get, hi]; rfl
  have hr' : c'.state.runs k (raT ψ i).θ := (h.runs i.θ).2 hr
  have g1 := gx i hi hr
  have g2 := gy _ hi' hr'
  have e1 := hx.same hi hr g1
  have e2 := hy.same hi' hr' g2
  have e3 : lowS k c' (raT ψ i).θ = lowS k c i.θ := by
    have hw : Rw k c'.state.w c'.state.last (i.θ + ψ) = Rw k c.state.w c.state.last i.θ := by
      refine rw_congr hk ?_
      have := (l3 i.θ).heights k
      exact ⟨∅, finite_empty, fun y _ => congrFun this y⟩
    show sampleStage (k, Rw k c'.state.w c'.state.last (i.θ + ψ), shift c'.state.h ((i.θ + ψ) * chi k)) = sampleStage (k, _, _)
    rw [hw, l2, N25_2Pin.shift_shift]
    congr 4; ring
  rw [e3] at e2
  have e4 : N8_3Fin.Same (c.state.strand k i.θ) (c'.state.strand k (raT ψ i).θ) := ⟨e1.1.symm.trans e2.1, e1.2.1.symm.trans e2.2.1, e1.2.2.symm.trans e2.2.2⟩
  exact ((l3 i.θ).stage g1.ok.reg g2.ok.reg e4 g1.ok.pos).symm

/-- **One step.** -/
theorem step (hk : 0 < k) (h : Sh k ψ c c') (hx : Low k u c) (hy : Low k (raise ψ u) c') (gx : N42_1Fin.Launch k u c) (gy : N42_1Fin.Launch k (raise ψ u) c') :
    Sh k ψ (c.step k u) (c'.step k (raise ψ u)) := by
  by_cases he : c.ended u
  · rwa [step_ended he, step_ended (h.ended.2 he)]
  have he' : ¬ c'.ended (raise ψ u) := fun h1 => he (h.ended.1 h1)
  obtain ⟨hd, i, -, hi⟩ := exists_turn he
  have hi' : (raise ψ u)[c'.index]? = some (raT ψ i) := by rw [h.idx, raise_get, hi]; rfl
  by_cases hr : c.state.runs k i.θ
  · have hr' : c'.state.runs k (raT ψ i).θ := (h.runs i.θ).2 hr
    rw [step_flow he hi hr, step_flow he' hi' hr']
    exact h.flow hd (gx i hi hr).ok (h.strand hk hx hy gx gy hi hr)
  · have hr' : ¬ c'.state.runs k (raT ψ i).θ := fun h1 => hr ((h.runs i.θ).1 h1)
    rw [step_walk he hi hr, step_walk he' hi' hr']
    exact h.goAlong hd

end Sh

/-! ### The start and the run -/

theorem word_cons (b : Steps) (k x : ℝ) : ∃ (A B : ℝ) (L R : Marks), ∀ θ, b.word k x θ = ⟨(0, A - θ * chi k / lam k) :: L, (0, B + θ * chi k / lam k) :: R⟩ := by
  have key : ∀ {n : ℕ} (f g : Fin (n + 1) → ℝ × ℝ) (a : ℝ), f 0 = (0, a) → (∀ i : Fin n, f i.succ = g i.succ) → List.ofFn f = (0, a) :: (List.ofFn g).tail := fun f g a h0 h => by
    rw [List.ofFn_succ, List.ofFn_succ, h0, List.tail_cons]
    exact congrArg _ (congrArg _ (funext h))
  refine ⟨-(N5_2Fin.limL b.value x) / lam k - 1, N5_2Fin.limR b.value x / lam k - 1, (b.word k x 0).left.tail, (b.word k x 0).right.tail, fun θ => ?_⟩
  refine congrArg₂ Word.mk (key _ _ _ (Prod.ext rfl ?_) fun i => rfl) (key _ _ _ (Prod.ext rfl ?_) fun i => rfl)
  · show -(N5_2Fin.limL _ x + θ * chi k) / lam k - 1 = _
    ring
  · show (N5_2Fin.limR _ x + θ * chi k) / lam k - 1 = _
    ring

theorem sh_zero (hb : b.valid) : Sh k ψ (Outward.atStage k b u h 0) (Outward.atStage k (low k ψ b) (raise ψ u) (shift h (-(ψ * chi k))) 0) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, ?_, fun θ => ?_⟩⟩
  · exact pull_shift_line _ _ _
  · obtain ⟨A, B, L, R, hw⟩ := word_cons (low k ψ b) k 0
    have h1 : (low k ψ b).word k 0 ψ = b.word k 0 0 := N43_4Fin.word_height hb k ψ
    show SimW (turnW k (b.word k 0 0) (θ - 0)) (turnW k ((low k ψ b).word k 0 0) (θ + ψ - 0))
    rw [← h1, hw, hw]
    exact ⟨SimL.two _ (by ring), SimL.two _ (by ring)⟩

/-- **Almost surely all states of the moved plan are the states of the plan.** -/
theorem ae_sh (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    ∀ᵐ h ∂b.law, ∀ n, Sh k ψ (Outward.atStage k b u h n) (Outward.atStage k (low k ψ b) (raise ψ u) (shift h (-(ψ * chi k))) n) := by
  have key : ∀ {b : Steps} {u : BoundaryPlan}, b.valid → u.valid → b.permits k u → ∀ᵐ h ∂b.law, Path k b u h ∧ ∀ n, Low k u (Outward.atStage k b u h n) :=
    fun {b u} hb hu ha => by
      have := prob_law hk hb
      refine (ae_path hk hb hu ha).and (ae_all_iff.2 fun n => ?_)
      obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha n
      exact ae_low hk ha h
  have h2 := key (low_valid (k := k) (ψ := ψ) hb) (raise_valid (ψ := ψ) hu) (raise_permits ha)
  unfold low at h2
  rw [← N42_4Fin.law_height hb] at h2
  filter_upwards [key hb hu ha, ae_of_ae_map (N42_4Fin.meas_shift _).aemeasurable h2] with h ⟨p1, p2⟩ ⟨q1, q2⟩ n
  induction n with
  | zero => exact sh_zero hb
  | succ n ih =>
    rw [atStage_succ, atStage_succ]
    exact ih.step hk.1 (p2 n) (q2 n) (p1.launch n) (q1.launch n)

/-- **The results agree.** -/
theorem sh_result (H : ∀ n, Sh k ψ (Outward.atStage k b u h n) (Outward.atStage k (low k ψ b) (raise ψ u) (shift h (-(ψ * chi k))) n)) :
    Sh k ψ (Outward.result k b u h) (Outward.result k (low k ψ b) (raise ψ u) (shift h (-(ψ * chi k)))) := by
  have h2 : Outward.count k (low k ψ b) (raise ψ u) (shift h (-(ψ * chi k))) = Outward.count k b u h := by
    unfold Outward.count
    congr 1
    ext n
    exact (H n).ended
  unfold Outward.result
  rw [h2]
  exact H _

end IGBlueprint.Lib.N72_8Fin.Dck
