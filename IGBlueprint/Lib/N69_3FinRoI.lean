import IGBlueprint.Lib.N69_3FinRoQ

/-!
# Node 69.3: strict programs from a boundary root stay on the chord

**`root_in`**, for fixed data: the proof of `N47_4Fin.runs_in`, with `first_fixed` (42.2) at rational stops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing side_valid abs_θ TriAt tipPlan)
open IGBlueprint.Lib.N59_1Fin (clean clean_valid clean_jump)
open IGBlueprint.Lib.N47_4Fin (ext qt qt_dense capP capP_strict capP_caps cap_tip run_in real_wall)

variable {K : ℝ} {b : Steps} {V : BoundaryPlan}

theorem tip_abs : ∀ i ∈ tipPlan, |i.θ| ≤ π / 2 := fun i hi => by
  have h : i = foreverTurn Side.left.θ .left ∨ i = foreverTurn Side.right.θ .right := by simpa [tipPlan] using hi
  rcases h with rfl | rfl <;> exact abs_θ _

theorem after_nil (v : BoundaryPlan) : after v [] = v := by
  unfold after
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun i _ => rfl

/-- **The runs of strict plans from the root stay on the chord**, for fixed data. -/
theorem root_in (h42 : Open42_2) (hK : 4 < K) (hb : b.valid) (hp : PerA (dual K) b) (hV : V.strict) :
    ∀ᵐ g ∂b.law, ∀ n, (Outward.atStage (dual K) b V g n).state.past.trace ⊆ exchange '' (crd K b g).trace := by
  have hk := dual_flowing hK
  have hVa := strict_abs hV
  have hl : (b.innerWord K).legal := N47_2Fin.Wal.inner_legal hK hb (hp _ tip_abs)
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded hk.1
  have h1 := root_prg hK hC hb hp hV.1 hVa
  have h2 : ∀ᵐ g ∂b.law, ∀ j : ℕ, ∀ i, V[j]? = some i → Prg (dual K) C (clean b) 0 (hat V j i) (rt (dual K) b g) g := by
    refine ae_all_iff.2 fun j => ?_
    cases hj : V[j]? with
    | none => exact ae_of_all _ fun g i h => absurd h (by simp)
    | some i₀ =>
      have hi := List.mem_of_getElem? hj
      filter_upwards [root_prg hK hC hb hp (hat_valid hV.1 hi (j := j)) fun a ha => (hat_mem ha).elim (hVa a) fun e => e ▸ hVa i₀ hi] with g h i h3
      rw [← Option.some_injective _ h3]; exact h
  have h3 : ∀ᵐ g ∂b.law, ∀ s : Side, Prg (dual K) C (clean b) 0 (ext s) (rt (dual K) b g) g := by
    have key := fun s : Side => root_prg hK hC hb hp (side_valid s) fun a ha => by rw [List.mem_singleton.1 ha]; exact abs_θ s
    filter_upwards [key .left, key .right] with g a1 a2 s
    cases s
    exacts [a1, a2]
  have h4 : ∀ᵐ g ∂b.law, ∀ (j m : ℕ) (q : ℚ) (i : BoundaryTurn), V[j]? = some i →
      (Outward.result (dual K) b (capP V j i m (qt q)) g).insideTip →
        First (crd K b g) ((Outward.result (dual K) b (capP V j i m (qt q)) g).state.past.map exchange)
          ((N47_2Fin.tipChord (Outward.result (dual K) b (capP V j i m (qt q)) g) K).map
            (exchange ∘ (Outward.result (dual K) b (capP V j i m (qt q)) g).state.chart ∘ exchange)) ∧
        (Outward.result (dual K) b (capP V j i m (qt q)) g).state.past.trace ⊆ closure half := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun q => ?_
    cases hj : V[j]? with
    | none => exact ae_of_all _ fun g i h => absurd h (by simp)
    | some i₀ =>
      have hs := capP_strict hV hj (m := m) (q := qt q)
      filter_upwards [first_fixed h42 hK hb hl hs, ae_path hk hb hs.1 (hp _ (strict_abs hs))] with g h h' i h3 hin
      rw [← Option.some_injective _ h3] at hin ⊢
      refine ⟨(h hin).2.2, ?_⟩
      rw [N42_1Fin.result_eq hk hs.1.2.2 h']
      exact (h'.st _).tame.sub
  filter_upwards [h1, h2, h3, h4, N47_2Fin.Wal.tri_fixed hK hb (hp _ tip_abs)] with g a1 a2 a3 a4 a5
  have hTri : TriAt K b g := a5
  set c := rt (dual K) b g with hc
  set T : Curve := (crd K b g).map exchange with hT
  obtain ⟨as, h5, h6⟩ := hTri.nice
  have hhalf := h5.halfChord
  rw [h6] at hhalf
  have hcrd : (crd K b g).trace ⊆ closure half := hhalf.2.2
  have hord : frontierOrder (N47_2Fin.Wal.wk (dual K) b .left g) (N47_2Fin.Wal.wk (dual K) b .right g) T := hTri.order
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hee := N3_2.exchange_exchange
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hcrd hex
  have hbv : (clean b).valid := clean_valid hb
  have hbc : ∀ y c, (∀ᶠ z in 𝓝[≠] y, (clean b).value z = c) → y ∉ (clean b).changes := fun y c h1 h2 => clean_jump hb h2 h1
  have hwd : b.word (dual K) 0 0 = (clean b).word (dual K) 0 0 :=
    (N63_6Fin.word_congr_ae hbv hb (Finset.finite_toSet _) (clean_agree hb) _).symm
  -- the extreme walks
  have hNs : ∀ s, ∃ N, Run (dual K) C (clean b) 0 (ext s) c g N 0 (foreverTurn s.θ s) := fun s =>
    Prg.hat_run (pl := []) (j := 0) (i := foreverTurn s.θ s) (a3 s) le_rfl
  choose Nf hE using hNs
  have hWk : ∀ s, N47_2Fin.Wal.wk (dual K) b s g = (runOf (dual K) (ext s) c (Nf s)).state.past := fun s => by
    have e1 : (Outward.atStage (dual K) b (ext s) g (Nf s)).ended (ext s) := Or.inl (by rw [← run_rt hK hb]; exact (hE s).done)
    rw [run_rt hK hb, ← result_at e1]; rfl
  have hB : ∀ s, (runOf (dual K) (ext s) c (Nf s)).state.past.trace ⊆ T.trace := fun s => by
    rw [← hWk]
    cases s
    · exact hord.2.2.2.2.2.2.2.2.1.1
    · exact hord.2.2.2.2.2.2.2.2.2.1.1
  have hres : ∀ (U : BoundaryPlan) (m : ℕ) (p : Sph), (runOf (dual K) U c m).ended U → (runOf (dual K) U c m).insideTip →
      (runOf (dual K) U c m).state.past.finish = p → (Outward.result (dual K) b U g).insideTip ∧ (Outward.result (dual K) b U g).state.past.finish = p :=
    fun U m p h1 h2 h3 => by
      rw [run_rt hK hb] at h1 h2 h3
      rw [result_at h1]; exact ⟨h2, h3⟩
  suffices h : ∀ n, (runOf (dual K) V c n).state.past.trace ⊆ T.trace by
    intro n
    have h7 := h n
    rw [run_rt hK hb, m3] at h7
    exact h7
  refine run_in hk a1.ang a1.path (N9_8.isClosed_trace _) ?_ ?_ ?_ ?_
  · rw [m3]; exact ⟨_, N7_3Fin.finish_mem _, by rw [show (crd K b g).finish = pole from hhalf.2.1]; exact N59_2Fin.exchange_pole⟩
  · rw [m3]; exact ⟨_, N7_3Fin.start_mem _, by rw [show (crd K b g).start = pt 0 from hhalf.1]; exact N59_2Fin.exchange_zero⟩
  · intro n i he hidx hr r hr1 hH
    set x := runOf (dual K) V c n with hx
    have hg : StrandOK (dual K) (x.state.turn (dual K) i.θ) (x.state.strand (dual K) i.θ) := (a1.path.launch n _ hidx hr).ok
    have hfit := ((a1.path.st n).live (exists_turn he).1).1
    set X := x.state.strand (dual K) i.θ with hX
    have hcont : Continuous fun s : ℝ≥0 => x.state.chart (pt (X.η s)) :=
      hfit.geo.cont.comp_continuous (OnePoint.continuous_coe.comp hg.reg.cont) fun s => N47_3Fin.mem_cl (N47_3Fin.eta_im hg.reg s)
    have hr0 : 0 < r := by
      refine pos_iff_ne_zero.2 fun e => ?_
      change X.η r ∈ H at hH
      rw [e, hg.reg.gen.1.1] at hH
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hH) (by simp)
    refine (N9_8.isClosed_trace _).closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
    have e1 : ∀ᶠ s : ℝ≥0 in 𝓝 r, x.state.chart (pt (X.η s)) ∈ U := hcont.continuousAt.eventually hU
    have e2 : ∀ᶠ s : ℝ≥0 in 𝓝 r, X.η s ∈ H := hg.reg.cont.continuousAt.eventually (QuantumZipper.isOpen_H.mem_nhds hH)
    have e3 : ∀ᶠ s : ℝ≥0 in 𝓝 r, (s : ℝ≥0∞) < ftime x (dual K) i := ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hr1)
    obtain ⟨q, ⟨⟨f1, f2⟩, f3⟩, f4⟩ : ∃ q : ℚ, ((x.state.chart (pt (X.η (qt q))) ∈ U ∧ X.η (qt q) ∈ H) ∧ (qt q : ℝ≥0∞) < ftime x (dual K) i) ∧ 0 < qt q := by
      obtain ⟨O, hO1, hO2, hO3⟩ := eventually_nhds_iff.1 (((e1.and e2).and e3).and (lt_mem_nhds hr0))
      obtain ⟨q, hq⟩ := qt_dense.exists_mem_open hO2 ⟨r, hO3⟩
      exact ⟨q, hO1 _ hq⟩
    refine ⟨_, f1, ?_⟩
    have hcaps := capP_caps hidx [] n (q := qt q)
    rw [after_nil, after_nil] at hcaps
    obtain ⟨g1, g2, g3⟩ := cap_tip hcaps a1.path he rfl hr f4 f3 f2
    have g4 : (runOf (dual K) (capP V x.index i (([] : WordLog).length + n) (qt q)) c (n + 1)).state.past.finish = x.state.chart (pt (X.η (qt q))) := g3
    obtain ⟨g2, g4⟩ := hres _ _ _ g1 g2 g4
    obtain ⟨ht, hsub⟩ := a4 _ _ q i hidx g2
    have ht := ht.1
    rw [(N7_3Fin.map_facts hsub hex).2.1, g4] at ht
    rw [m3]
    exact ⟨_, ht, hee _⟩
  · intro n i he hidx hr ih x hx hx'
    set y := runOf (dual K) V c n with hy
    have hlive : y.state.done = false := (exists_turn he).1
    have hfit := ((a1.path.st n).live hlive).1
    have hi : i ∈ V := List.mem_of_getElem? hidx
    have hang : |i.θ| ≤ π / 2 := hVa i hi
    have hcase : y.state.past.finish = pt 0 ∨ ∃ p : ℝ, p ≠ 0 ∧ y.state.past.finish = realPt p := by
      rcases N7_3Fin.closed_cases (a1.sub n (N7_3Fin.finish_mem _)) with h | h | ⟨p, h⟩
      · exact absurd ⟨hlive, ready_of c hk hfit h hi⟩ hr
      · exact absurd (h ▸ N7_3Fin.finish_mem y.state.past) hfit.geo.fin
      · by_cases h0 : p = 0
        · left; rw [h, h0]; rfl
        · exact Or.inr ⟨p, h0, h⟩
    rcases hcase with h0 | ⟨p, hp0, hp⟩
    · obtain ⟨s, h | h⟩ := stage_root hK hb hwd hc a1 (a2 _ i hidx) hidx hang hE hbv hbc hlive rfl hr h0 hx hx'
      · exact ih h
      · exact hB s h
    · obtain ⟨s, hs⟩ := N19_2.exists_side hp0
      have hpT : realPt p ∈ T.trace := ih (hp ▸ N7_3Fin.finish_mem _)
      have hpW := real_wall (Z := fun s => N47_2Fin.Wal.wk (dual K) b s g) hord hs hpT
      simp only [hWk] at hpW
      rcases stage_cover a1 (a2 _ i hidx) hidx hang (hE s) hbv hbc (rt_finish _ _ _) hlive rfl hr hs hp hpW hx hx' with h | h
      · exact ih h
      · exact hB s h

end IGBlueprint.Lib.N69_3Fin
