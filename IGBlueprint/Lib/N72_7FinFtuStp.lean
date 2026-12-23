import IGBlueprint.Lib.N72_7FinFtuMea
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 72.7, `TurnStep`: one stage

`step_sim`: a link with its readings at the stage `n` gives a link with the new readings at the stage `n + 1`, if the path is still safe there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N30_2Rec (entry)

variable {k θ m e κ : ℝ} {a a' : Stage} {T T' : ℝ≥0}

/-! ### The time of an active stage -/

theorem Mat.sub (h : Mat e κ a a' T T') {S' : ℝ≥0} (hS : S' < T') : ∃ S < T, Mat e κ a a' S S' := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h
  have hs : Icc 0 S' ⊆ Icc 0 T' := Icc_subset_Icc_right hS.le
  exact ⟨σ S', h4 ▸ h2 ⟨bot_le, hS.le⟩ ⟨bot_le, le_rfl⟩ hS, σ, h1.mono hs, h2.mono hs, h3, rfl, fun t ht => h5 t (hs ht)⟩

theorem time_eq {τ τ' : ℝ≥0∞} (hT : min τ a.life = T) (hT' : (T' : ℝ≥0∞) ≤ a'.life) (hM : Mat e κ a a' T T')
    (hl : (T' : ℝ≥0∞) = a'.life ↔ (T : ℝ≥0∞) = a.life)
    (hτ : ∀ S S' : ℝ≥0, (S : ℝ≥0∞) ≤ a.life → (S' : ℝ≥0∞) ≤ a'.life → ((S' : ℝ≥0∞) = a'.life ↔ (S : ℝ≥0∞) = a.life) → Mat e κ a a' S S' →
      (τ' ≤ (S' : ℝ≥0∞) ↔ τ ≤ (S : ℝ≥0∞))) :
    min τ' a'.life = T' ∧ (a'.life ≤ τ' ↔ a.life ≤ τ) ∧ (τ' ≤ a'.life ↔ τ ≤ a.life) := by
  have hTl : (T : ℝ≥0∞) ≤ a.life := hT ▸ min_le_right _ _
  have hTt : (T : ℝ≥0∞) ≤ τ := hT ▸ min_le_left _ _
  have h0 := hτ T T' hTl hT' hl hM
  by_cases h : τ ≤ T
  · have e1 : τ = T := le_antisymm h hTt
    have h1 : τ' ≤ T' := h0.2 h
    have e2 : τ' = T' := by
      by_contra hn
      have h2 : τ' < T' := lt_of_le_of_ne h1 hn
      obtain ⟨S', rfl⟩ : ∃ S' : ℝ≥0, (S' : ℝ≥0∞) = τ' := ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt h2)⟩
      obtain ⟨S, hS, hm⟩ := hM.sub (ENNReal.coe_lt_coe.1 h2)
      have hS1 := ENNReal.coe_lt_coe.2 hS
      have h3 := (hτ S S' (hS1.le.trans hTl) (h2.le.trans hT') ⟨fun h => absurd h (h2.trans_le hT').ne, fun h => absurd h (hS1.trans_le hTl).ne⟩ hm).1 le_rfl
      rw [e1] at h3
      exact absurd h3 (not_le.2 hS1)
    rw [e1, e2]
    exact ⟨min_eq_left hT', ⟨fun h => (hl.1 (le_antisymm hT' h)).ge, fun h => (hl.2 (le_antisymm hTl h)).ge⟩, ⟨fun _ => hTl, fun _ => hT'⟩⟩
  · have e1 : (T : ℝ≥0∞) = a.life := by
      rcases min_choice τ a.life with h1 | h1
      · exact absurd (h1.symm.trans hT).le h
      · exact hT.symm.trans h1
    have e2 := hl.2 e1
    have h1 : a'.life < τ' := not_le.1 fun h' => h (h0.1 (e2 ▸ h'))
    have h2 : a.life < τ := not_le.1 fun h' => h (e1 ▸ h')
    exact ⟨(min_eq_right h1.le).trans e2.symm, ⟨fun _ => h2.le, fun _ => h1.le⟩, ⟨fun h' => absurd h' (not_le.2 h1), fun h' => absurd h' (not_le.2 h2)⟩⟩

/-! ### The point `m` -/

theorem Lnk.end_eq {c c' : SwitchState} (h : Lnk k θ m c c' e κ) (h1 : c'.chart pole = pole) : c.chart (realPt e) = realPt m := by
  have h2 := h.chart pole N1_1.pole_mem_closure_half
  rw [h1] at h2
  exact h2.symm

/-- A point of the chart beyond `e` is beyond `m`. -/
theorem beyond {f : SphereMap} {q : Curve} (hf : Geo f q) (he : 0 < e) (h : f (realPt e) = realPt m) (hm : realPt m ∉ q.trace) {y : ℝ} (hy : e ≤ y) :
    ∃ y' : ℝ, m ≤ y' ∧ f (realPt y) = realPt y' := by
  rcases hy.eq_or_lt with rfl | hy
  · exact ⟨m, le_rfl, h⟩
  · obtain ⟨y', h1, -, h2⟩ := hf.mono .right e (show 0 < Side.right.sign * e by simpa [Side.sign] using he) y (by simpa [Side.sign] using hy) m h hm
    exact ⟨y', by simpa [Side.sign] using h2.le, h1⟩

/-! ### The logs -/

theorem cv_vc {s : Side} {t : ℝ≥0∞} (he : 0 < e) (hκ : 0 < κ) (ht : t < ⊤) (h : s.sign * t.toReal < e) : vc e κ s (cv e κ s t) = t := by
  have h1 : 0 < e - s.sign * t.toReal := by linarith
  have h2 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  unfold vc cv
  rw [ite_eq_right (not_or.2 ⟨ht.ne, not_le.2 h⟩), ENNReal.toReal_ofReal (by positivity)]
  have h3 : e + s.sign * κ * (t.toReal * e / (κ * (e - s.sign * t.toReal))) = e ^ 2 / (e - s.sign * t.toReal) := by field_simp; ring
  rw [h3]
  generalize e - s.sign * t.toReal = x at h1
  rw [show e * κ * (t.toReal * e / (κ * x)) / (e ^ 2 / x) = t.toReal by field_simp]
  exact ENNReal.ofReal_toReal ht.ne

theorem take_snoc {α : Type} {l : List α} {x : α} {n : ℕ} (h : l.length = n) : (l ++ [x]).take n = l := by subst h; simp
theorem entry_snoc {α : Type} [Inhabited α] {l : List α} {x : α} {n : ℕ} (h : l.length = n) : entry (l ++ [x]) n = x := by subst h; simp [entry]

theorem reword_ceil (a : Stage) (v : Word) (T : ℝ≥0) : (cutStage a T).reword v (⌈T⌉₊ : ℝ≥0) = a.reword v T := by
  have h : cutT (⌈T⌉₊ : ℝ≥0) T = T := by rw [cutT_coe]; exact min_eq_right (Nat.le_ceil T)
  unfold Stage.reword Drive.left Drive.right
  simp only [cutStage_V, cutStage_W, h]

/-! ### One stage -/

variable {b b' : Steps} {U V : BoundaryPlan} {c c' : Outward} {i i' : BoundaryTurn} {L : WordLog → WordLog} {p : WordLog → ℝ × ℝ}
  {W : WordLog → Word × ℝ} {n : ℕ} {F : (ℝ × ℝ) × Stage → ℝ × ℝ} {R : ((ℝ × ℝ) × Word) × Stage → Stage}

theorem turn_ready (hS : St k b U c) (hS' : St k b' V c') (h : Lnk k θ m c.state c'.state e κ) (φ : ℝ) : c.state.runs k φ ↔ c'.state.runs k φ := by
  have h1 := turnW_ordered (k := k) (hS.live h.live).1.ord (φ - c.state.last)
  have h2 := turnW_ordered (k := k) (hS'.live h.live').1.ord (φ - c'.state.last)
  have h3 : ∀ s, (turnW k c'.state.w (φ - c'.state.last)).cum s 0 = (turnW k c.state.w (φ - c.state.last)).cum s 0 := fun s => by
    have hz := h.zero s
    rw [h.last, N14_1.cum_list', N14_1.cum_list']
    rw [N14_1.cum_list', N14_1.cum_list'] at hz
    cases s
    · show (List.map _ (_ :: c'.state.w.left)).sum = (List.map _ (_ :: c.state.w.left)).sum
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; exact congrArg _ hz
    · show (List.map _ (_ :: c'.state.w.right)).sum = (List.map _ (_ :: c.state.w.right)).sum
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; exact congrArg _ hz
  unfold SwitchState.runs
  rw [turn_eq, turn_eq, ready_iff, ready_iff]
  simp only [h1, h2, h3, h.live, h.live', true_and]

theorem step_sim (hk : flowing k) (hm : 0 < m) (hU : ∀ i ∈ U, ∀ j ∈ U, |i.θ - j.θ| ≤ π) (h5 : WalkStep)
    (hF : ∀ (θ m : ℝ) (b b' : Steps) (U V : BoundaryPlan) (c c' : Outward) (e κ : ℝ) (i i' : BoundaryTurn) (T T' : ℝ≥0), 0 < m → St k b U c → St k b' V c' →
      Lnk k θ m c.state c'.state e κ → i ∈ U → i' ∈ V → i'.θ = i.θ → c.state.runs k i.θ → c'.state.runs k i.θ →
      StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ) → StrandOK k (c'.state.turn k i.θ) (c'.state.strand k i.θ) →
      ftime c k i = T → ftime c' k i' = T' → Mat e κ (c.state.strand k i.θ) (c'.state.strand k i.θ) T T' →
      (∀ t ≤ T, ∀ y : ℝ, e ≤ y → (c.state.strand k i.θ).η t ≠ (y : ℂ)) →
        let q := F ((e, κ), cutStage (c.state.strand k i.θ) T)
        Lnk k θ m (c.flow k i).state (c'.flow k i').state q.1 q.2)
    (hR : ∀ (e κ : ℝ) (w v' : Word) (a a' : Stage) (T T' : ℝ≥0), 0 < e → 0 < κ → StrandOK k w a → StrandOK k v' a' →
      (T : ℝ≥0∞) ≤ a.life → (T' : ℝ≥0∞) ≤ a'.life → Mat e κ a a' T T' → R (((e, κ), w), cutStage a' T') = cutStage a T)
    (hS : St k b U c) (hS' : St k b' V c') (hg : N42_1Fin.Launch k U c) (hg' : N42_1Fin.Launch k V c') (h : Sim k θ m L p W c c')
    (hn : c.log.length = n) (hn' : c'.log.length = n) (he : ¬ c.ended U) (he' : ¬ c'.ended V)
    (hi : U[c.index]? = some i) (hi' : V[c'.index]? = some i') (hθ : i'.θ = i.θ) (hat : i'.atTie = i.atTie)
    (hτ : ∀ (a a' : Stage) (v' : Word) (S S' : ℝ≥0), StrandOK k (c.state.turn k i.θ) a → StrandOK k v' a' → (S : ℝ≥0∞) ≤ a.life → (S' : ℝ≥0∞) ≤ a'.life →
      ((S' : ℝ≥0∞) = a'.life ↔ (S : ℝ≥0∞) = a.life) → Mat (p c.log).1 (p c.log).2 a a' S S' → (i'.test c'.log a' ≤ (S' : ℝ≥0∞) ↔ i.test c.log a ≤ (S : ℝ≥0∞)))
    (hω : ∀ s, i'.walk c'.log s = cv (p c.log).1 (p c.log).2 s (i.walk c.log s))
    (hC : c.state.runs k i.θ → Cmp (p c.log).1 (p c.log).2 (c.state.strand k i.θ) (c'.state.strand k i.θ))
    (h0 : Safe m c) (h1 : Safe m (c.step k U)) :
    Sim k θ m (nL k R L p W n) (nP F p n) (nW k W n) (c.step k U) (c'.step k V) := by
  obtain ⟨hl, hidx, hlog, hw⟩ := h
  have hiU : i ∈ U := List.mem_of_getElem? hi
  have hiV : i' ∈ V := List.mem_of_getElem? hi'
  obtain ⟨hfit, -⟩ := hS.live hl.live
  obtain ⟨hfit', -⟩ := hS'.live hl.live'
  have hend := hl.end_eq hfit'.geo.inf
  have hmt := h0.2 m le_rfl
  set q := p c.log with hq
  have hr := turn_ready hS hS' hl i.θ
  have hvv : turnW k (W c.log).1 (i.θ - (W c.log).2) = c.state.turn k i.θ := by rw [hw]; rfl
  by_cases hrun : c.state.runs k i.θ
  · -- an active stage
    have hrun' := hr.1 hrun
    have hst := (hg i hi hrun).ok
    have hst' : StrandOK k (c'.state.turn k i.θ) (c'.state.strand k i.θ) := by
      have := (hg' i' hi' (hθ ▸ hrun')).ok
      rwa [hθ] at this
    rw [step_flow he hi hrun] at h1 ⊢
    rw [step_flow he' hi' (hθ ▸ hrun')]
    have hfin : ftime c k i < ⊤ := by
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with h | h
      · exact h
      · have h2 := h1.1; rw [flow_top h] at h2; exact absurd h2 (by simp)
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = ftime c k i := ⟨_, ENNReal.coe_toNNReal hfin.ne⟩
    have hTl : (T : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := hT ▸ min_le_right _ _
    have hav : ∀ t ≤ T, ∀ y : ℝ, q.1 ≤ y → (c.state.strand k i.θ).η t ≠ (y : ℂ) := by
      intro t ht y hy he1
      obtain ⟨y', h2, h3⟩ := beyond hfit.geo hl.pe hend hmt hy
      refine h1.2 y' h2 ?_
      rw [flow_fin hfin, ← hT, ENNReal.toNNReal_coe]
      show realPt y' ∈ (c.state.past.join (((c.state.strand k i.θ).segment T).map c.state.chart)).trace
      rw [(flow_fit hk hU hfit hiU hst hTl).2, ← h3]
      exact Or.inr ⟨_, mem_segment hst.reg T ht, by rw [he1]; rfl⟩
    obtain ⟨T', hTl', hM, hiff⟩ := hC hrun T hTl hav
    obtain ⟨e1, e2, e3⟩ := time_eq (τ := i.test c.log (c.state.strand k i.θ)) (τ' := i'.test c'.log (c'.state.strand k i.θ)) hT.symm hTl' hM hiff
      fun S S' h2 h3 h4 h5 => hτ _ _ _ S S' hst hst' h2 h3 h4 h5
    have hT' : ftime c' k i' = T' := by unfold ftime; rw [hθ]; exact e1
    have hfin' : ftime c' k i' < ⊤ := hT' ▸ ENNReal.coe_lt_top
    have hnext := hF θ m b b' U V c c' q.1 q.2 i i' T T' hm hS hS' hl hiU hiV hθ hrun hrun' hst hst' hT.symm hT' hM hav
    have hcut : R ((q, c.state.turn k i.θ), cutStage (c'.state.strand k i.θ) T') = cutStage (c.state.strand k i.θ) T :=
      hR q.1 q.2 _ _ _ _ T T' hl.pe hl.pk hst hst' hTl hTl' hM
    have lg : (c.flow k i).log = c.log ++ [⟨i.θ, some (cutStage (c.state.strand k i.θ) T), none, T,
        decide ((c.state.strand k i.θ).life ≤ i.test c.log (c.state.strand k i.θ)), decide (i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life)⟩] := by
      rw [flow_fin hfin, ← hT]
    have lg' : (c'.flow k i').log = c'.log ++ [⟨i.θ, some (cutStage (c'.state.strand k i.θ) T'), none, T',
        decide ((c.state.strand k i.θ).life ≤ i.test c.log (c.state.strand k i.θ)), decide (i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life)⟩] := by
      rw [flow_fin hfin', hT', hθ, decide_eq_decide.2 e2, decide_eq_decide.2 e3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : nP F p n (c.flow k i).log = F (q, cutStage (c.state.strand k i.θ) T) := by
        rw [lg]; unfold nP; rw [take_snoc hn, entry_snoc hn]; rfl
      rw [this]; exact hnext
    · rw [flow_fin hfin, flow_fin hfin', hθ]
      show (if _ then c'.index + 1 else c'.index) = if _ then c.index + 1 else c.index
      rw [hidx]; exact if_congr e3 rfl rfl
    · rw [lg, lg']; unfold nL; rw [take_snoc hn', entry_snoc hn', hlog]
      show c.log ++ [oE R q (turnW k (W c.log).1 (i.θ - (W c.log).2)) _] = _
      rw [hvv]
      show c.log ++ [(⟨i.θ, some (R ((q, c.state.turn k i.θ), cutStage (c'.state.strand k i.θ) T')), none,
        (R ((q, c.state.turn k i.θ), cutStage (c'.state.strand k i.θ) T')).life, _, _⟩ : WordEvent)] = _
      rw [hcut, cutStage_life hTl]
    · rw [lg]; unfold nW; rw [take_snoc hn, entry_snoc hn]
      show ((cutStage (c.state.strand k i.θ) T).reword (turnW k (W c.log).1 (i.θ - (W c.log).2)) (⌈(cutStage (c.state.strand k i.θ) T).life.toNNReal⌉₊ : ℝ≥0), i.θ) = _
      rw [hvv, cutStage_life hTl, ENNReal.toNNReal_coe, reword_ceil, flow_fin hfin, ← hT, ENNReal.toNNReal_coe]
  · -- a stage on the line
    have hrd : ¬ (c.state.turn k i.θ).ready := fun h => hrun ⟨hl.live, h⟩
    rw [step_walk he hi hrun] at h1 ⊢
    rw [step_walk he' hi' (hθ ▸ fun h => hrun (hr.2 h))]
    have hfin : wtime c k i < ⊤ := by
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with h | h
      · exact h
      · have h2 := h1.1; rw [walk_top h] at h2; exact absurd h2 (by simp)
    have hcum := wside_dead (turnW_ordered (k := k) hfit.ord (i.θ - c.state.last)) hrd
    have hwe : wend c k i < q.1 := by
      by_contra hn1
      rw [not_lt] at hn1
      refine h1.2 m le_rfl ?_
      rw [walk_fin hfin]
      show realPt m ∈ (c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart)).trace
      rw [(walk_fit hk hU hfit hiU hcum wend_nonneg fun x hx hx' => wend_free hx hx').2, ← hend]
      refine Or.inr ⟨_, ?_, rfl⟩
      rw [N62_7Fin.Slit.line_trace]
      exact ⟨q.1, by rw [uIcc_of_le (hl.pe.le.trans hn1)]; exact ⟨hl.pe.le, hn1⟩, rfl⟩
    obtain ⟨e1, e2, e3, e4, hnext⟩ := h5 k θ m b b' U V c c' q.1 q.2 i i' hk hm hS hS' hl hiU hiV hθ hat hrd hω hfin hwe
    have hsl : (wside c k i).sign * (wtime c k i).toReal < q.1 := hwe
    have hfin' : wtime c' k i' < ⊤ := by
      rw [e2]; unfold cv
      rw [ite_eq_right (not_or.2 ⟨hfin.ne, not_le.2 hsl⟩)]; exact ENNReal.ofReal_lt_top
    have lg : (c.goAlong k i).log = c.log ++ [⟨i.θ, none, some (wside c k i), wtime c k i,
        decide (Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) ≤ i.walk c.log (wside c k i)),
        decide (i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i))⟩] := by
      rw [walk_fin hfin]
    have lg' : (c'.goAlong k i').log = c'.log ++ [⟨i.θ, none, some (wside c k i), cv q.1 q.2 (wside c k i) (wtime c k i),
        decide (Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) ≤ i.walk c.log (wside c k i)),
        decide (i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i))⟩] := by
      rw [walk_fin hfin', decide_eq_decide.2 e3, decide_eq_decide.2 e4, e2, e1, hθ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : nP F p n (c.goAlong k i).log = (q.1 - wend c k i, q.2 * (q.1 - wend c k i) ^ 2 / q.1 ^ 2) := by
        rw [lg]; unfold nP; rw [take_snoc hn, entry_snoc hn]; rfl
      rw [this]; exact hnext
    · rw [walk_fin hfin, walk_fin hfin']
      show (if _ then c'.index + 1 else c'.index) = if _ then c.index + 1 else c.index
      rw [hidx]; exact if_congr e4 rfl rfl
    · rw [lg, lg']; unfold nL; rw [take_snoc hn', entry_snoc hn', hlog]
      show c.log ++ [(⟨i.θ, none, some (wside c k i), vc q.1 q.2 (wside c k i) (cv q.1 q.2 (wside c k i) (wtime c k i)), _, _⟩ : WordEvent)] = _
      rw [cv_vc hl.pe hl.pk hfin hsl]
    · rw [lg]; unfold nW; rw [take_snoc hn, entry_snoc hn]
      show ((turnW k (W c.log).1 (i.θ - (W c.log).2)).atNewRoot k (wend c k i), i.θ) = _
      rw [hvv, walk_fin hfin]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu
