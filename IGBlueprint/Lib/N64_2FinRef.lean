import IGBlueprint.Lib.N64_2FinFrm
import IGBlueprint.Lib.N47_2FinSliPer
import IGBlueprint.Lib.N42_1FinFibS
import IGBlueprint.Lib.N42_1FinWalkP

/-!
# Node 64.2 is false as typed

`turned_cum`: the weights of the two walks at the start. For a word which is filling the weight of each walk on its own side is at most `-2`,
so the walk follows the boundary. `not_statement`: **`Statement` is false** (`K = 6`, weights `(-1; -1)`, `e = pole`): the two walks are the two
rays, the only cell is the whole disc, and `RoundCell.pins` asks for a piece of a walk in the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW turnW_heights turnW_marks turnW_ordered cum_heights cum_first ready_iff wside_dead wtime wside walk_top step_walk ray_off atStage_ended)
open IGBlueprint.Lib.N47_2Fin (consts outer_value dual_flowing outerSteps_valid)

variable {K : ℝ} {v : Word}

/-- The first word of the walk `σ`. -/
def T0 (K : ℝ) (v : Word) (σ : Side) : Word := turnW (dual K) ((v.outerSteps K).word (dual K) 0 0) σ.θ

theorem T0_ordered (σ : Side) : (T0 K v σ).ordered := turnW_ordered (N5_2.word_ordered _ _ _ _) _

theorem T0_marks {σ : Side} {x : ℝ} (hx : x ≠ 0) (hc : x ∉ (v.outerSteps K).changes) : x ∉ (T0 K v σ).marks := by
  unfold T0
  rw [turnW_marks, N5_2Fin.word_marks (outerSteps_valid K v)]
  rintro (h | h)
  · exact hx h
  · rw [add_zero] at h
    have := N5_2Fin.lim_eq_of_notMem (outerSteps_valid K v) hc
    exact h (this.1.trans this.2.symm)

/-- **The weights of the walk `σ` at the start.** -/
theorem turned_cum (hK : 4 < K) (hv : v.ordered) (σ : Side) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hc : x ∉ (v.outerSteps K).changes) :
    (T0 K v σ).cum s |x| = if s = σ then -4 + dual K + dual K / 4 * v.cum s.opp |x|⁻¹ else -2 + dual K / 2 + dual K / 4 * v.cum s.opp |x|⁻¹ := by
  obtain ⟨c1, c2, c3⟩ := consts hK
  have hk := (dual_flowing hK).1
  have hx0 : x ≠ 0 := fun h => by
    have : 0 < s.sign * x := hx
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hm := T0_marks (σ := σ) hx0 hc
  have hm' : x ∉ ((v.outerSteps K).word (dual K) 0 0).marks := by
    have := hm; unfold T0 at this; rwa [turnW_marks] at this
  rw [cum_heights hk (T0_ordered σ) hx hm]
  have e1 : (T0 K v σ).heights (dual K) x = (v.outerSteps K).value x + σ.θ * chi (dual K) := by
    unfold T0
    rw [turnW_heights hk _ _ hx0, N5_2Fin.word_heights hk (outerSteps_valid K v) 0 0 hm', add_zero, zero_mul, add_zero,
      (N5_2Fin.lim_eq_of_notMem (outerSteps_valid K v) hc).2]
  have e2 := outer_value hv hx hc
  rw [e1, mul_add, e2, c1]
  have e3 : s.sign * (σ.θ * chi (dual K)) = (if s = σ then -1 else 1) * ((1 - dual K / 4) * lam (dual K)) := by
    have : (1 - dual K / 4) * lam (dual K) = π * chi (dual K) / 2 := by rw [c2]; ring
    rw [this]
    cases s <;> cases σ <;> simp [Side.θ, Side.sign] <;> ring
  rw [e3, c2]
  split_ifs <;> field_simp <;> ring

/-- **A walk without a launch and without vertices is a ray.** -/
theorem wk_ray (hK : 4 < K) (hv : v.filling K) (hb : (v.outerSteps K).changes ⊆ {0}) (σ : Side) (h : HField) :
    (Outward.result (dual K) (v.outerSteps K) [foreverTurn σ.θ σ] h).state.past.trace = insert pole (realPt '' {x | 0 ≤ σ.sign * x}) := by
  set b := v.outerSteps K with hbd
  set k := dual K with hkd
  have hk := (dual_flowing hK).1
  set c := Outward.initial k b h with hcd
  set i := foreverTurn σ.θ σ with hi
  have hT : c.state.turn k i.θ = T0 K v σ := by
    show turnW k (b.word k 0 0) (σ.θ - 0) = _
    rw [sub_zero]; rfl
  have hfree : ∀ s : Side, ∀ x ∈ (T0 K v σ).sites s, x ∉ s.ray := fun s x hx hr => by
    have hx0 : x ≠ 0 := fun h => by
      have : 0 < s.sign * x := hr
      rw [h, mul_zero] at this; exact lt_irrefl _ this
    refine T0_marks (K := K) (v := v) (σ := σ) hx0 (fun h => hx0 (by simpa using hb h)) ?_
    rw [N7_1H.mem_marks]
    obtain ⟨m, hm⟩ := hx
    cases s
    · exact Or.inr (Or.inl ⟨_, hm, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, hm, rfl⟩)
  have hcum : ∀ s : Side, (T0 K v σ).cum s 0 = (T0 K v σ).cum s |s.sign| := fun s => by
    have h1 : s.sign ∈ s.ray := by show 0 < s.sign * s.sign; cases s <;> simp [Side.sign]
    exact (cum_first (T0_ordered σ) h1 fun x hx hr => absurd hr (hfree s x hx)).symm
  have hval : ∀ s : Side, (T0 K v σ).cum s 0 = if s = σ then -4 + k + k / 4 * v.cum s.opp 1 else -2 + k / 2 + k / 4 * v.cum s.opp 1 := fun s => by
    have h1 : s.sign ∈ s.ray := by show 0 < s.sign * s.sign; cases s <;> simp [Side.sign]
    have h2 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [hcum, turned_cum hK hv.1.1 σ h1 (fun h => by
      have := hb h
      cases s <;> simp [Side.sign] at this), h2, inv_one]
  have hkK : k * K = 16 := by rw [hkd]; unfold dual; field_simp
  have hown : (T0 K v σ).cum σ 0 ≤ -2 := by
    rw [hval, ite_eq_left rfl]
    have h1 := hv.2 σ.opp 1 zero_le_one
    unfold crit at h1
    nlinarith
  have hopp : ∀ s, s ≠ σ → -2 < (T0 K v σ).cum s 0 := fun s hs => by
    rw [hval, ite_eq_right hs]
    have h1 := hv.1.2 s.opp 1 zero_le_one
    nlinarith
  have hn : ¬ c.state.runs k i.θ := fun h1 => by
    have h2 := h1.2
    rw [hT] at h2
    exact absurd ((ready_iff.1 h2).2 σ) (not_lt.2 hown)
  have hs : wside c k i = σ := by
    by_contra h1
    have h2 := wside_dead (c := c) (k := k) (i := i) (hT ▸ T0_ordered σ) (fun h3 => hn ⟨rfl, h3⟩)
    rw [hT] at h2
    exact absurd (hopp _ h1) (not_lt.2 h2)
  have hw : wtime c k i = ⊤ := by
    unfold wtime
    rw [hs, hT, show i.walk c.log σ = ⊤ from rfl, top_inf_eq]
    unfold Outward.lengthToVertex
    rw [show (T0 K v σ).sites σ ∩ σ.ray = ∅ from eq_empty_of_forall_notMem fun x hx => hfree σ x hx.1 hx.2, image_empty, sInf_empty]
  have he0 : ¬ c.ended [i] := by
    rintro (h1 | h1)
    · exact absurd h1 (by simp [hcd, Outward.initial, SwitchState.start])
    · exact absurd h1 (by simp [hcd, Outward.initial])
  have e1 : Outward.atStage k b [i] h 1 = c.goAlong k i := by
    show Outward.step k [i] c = _
    exact step_walk he0 rfl hn
  have hend : (Outward.atStage k b [i] h 1).ended [i] := by rw [e1, walk_top hw]; exact Or.inl rfl
  have hcnt : Outward.count k b [i] h = 1 := by
    unfold Outward.count
    refine le_antisymm (Nat.sInf_le hend) ?_
    refine le_csInf ⟨1, hend⟩ fun n hn' => ?_
    rcases Nat.eq_zero_or_pos n with rfl | h1
    · exact absurd hn' he0
    · exact h1
  have e2 : (Outward.result k b [i] h).state.past = (Curve.const (realPt 0)).join ((alongRay σ).map (translate ((0 : ℝ) : ℂ))) := by
    unfold Outward.result
    rw [hcnt, e1, walk_top hw, hs]; rfl
  have e3 : (alongRay σ).map (translate ((0 : ℝ) : ℂ)) = alongRay σ := by
    have : translate ((0 : ℝ) : ℂ) = id := by
      funext p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + ((0 : ℝ) : ℂ)) = pt z; simp
    rw [this, N1_1.map_id]
  rw [e2, e3, N7_3Fin.trace_join (by
    rw [N14_1.alongRay_start, N42_1Fin.finish_const, N7_3Fin.realPt_zero]), DefectA06.trace_const, N7_3Fin.alongRay_trace]
  exact union_eq_self_of_subset_left (singleton_subset_iff.2 (Or.inr ⟨0, by simp, rfl⟩))

theorem pole_frontier : pole ∈ frontier half := by
  rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, N17_2Comp.pole_not_mem_half⟩

/-- The word of the counterexample. -/
def badWord : Word := ⟨[(0, -1)], [(0, -1)]⟩

theorem bad_cum (s : Side) {r : ℝ} (hr : 0 ≤ r) : badWord.cum s r = -1 := by
  rw [N14_1.cum_list']
  cases s <;> simp [badWord, Word.atSide, Side.select, hr]

theorem bad_legal : badWord.legal := by
  refine ⟨N42_1Fin.ordered_iff.2 fun s j hj => ?_, fun s r hr => by rw [bad_cum s hr]; norm_num⟩
  cases s <;> · 
    have hj' : j = 0 := by simpa [badWord, Word.atSide, Side.select] using hj
    subst hj'
    refine ⟨?_, fun i hi => by obtain rfl : i = 0 := by omega
                               exact le_rfl⟩
    show 0 ≤ _ * (0 : ℝ)
    rw [mul_zero]

theorem bad_filling : badWord.filling 6 := ⟨bad_legal, fun s r hr => by rw [bad_cum s hr]; unfold crit; norm_num⟩

theorem bad_branching : badWord.branching 6 := ⟨bad_legal, fun s r hr => by rw [bad_cum s hr]; norm_num⟩

theorem bad_changes : (badWord.outerSteps 6).changes ⊆ {0} := by
  intro x hx
  simpa [Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, badWord] using hx

/-- **There is a cell around `I`, and no chart of it is valid.** -/
theorem no_data (g : HField) (hB : Banded (TargetFrame.mk 6 badWord pole g)) :
    ∃ C, (TargetFrame.mk 6 badWord pole g).surrounds C Complex.I ∧ ∀ D₀, ¬ (TargetFrame.mk 6 badWord pole g).data C D₀ := by
  set d := TargetFrame.mk 6 badWord pole g with hd
  have he : d.e ∈ frontier half := pole_frontier
  have h0 : d.e ≠ pt 0 := OnePoint.infty_ne_coe _
  have hv : d.v = badWord := ite_eq_left rfl
  have htr : ∀ s, (d.walks s).trace = insert pole (realPt '' {x | 0 ≤ s.sign * x}) := fun s => by
    show (Outward.result (dual 6) (d.v.outerSteps 6) _ _).state.past.trace = _
    rw [hv]
    exact wk_ray (by norm_num) bad_filling bad_changes s _
  have hoff : ∀ s, ∀ x ∈ (d.walks s).trace, x ∉ half := fun s x hx => by
    rw [htr] at hx
    obtain rfl | ⟨y, -, rfl⟩ := hx
    exacts [N17_2Comp.pole_not_mem_half, N7_3Fin.realPt_not_half y]
  have hcl : ∀ s, (d.walks s).trace ⊆ closure half := fun s x hx => by
    rw [htr] at hx
    obtain rfl | ⟨y, -, rfl⟩ := hx
    exacts [N17_2Chart.pole_mem, N47_2Fin.real_cl y]
  have hrc : ContinuousOn (roundOut Complex.I) (closure half) :=
    (N47_2Fin.strip_roundIn I_mem).1.1.2.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hback : ∀ x ∈ closure half, toOut Complex.I (roundOut Complex.I x) = x := fun x hx => by
    show exchange (diskToHalf _ (roundIn _ (exchange x))) = x
    rw [(N47_2Fin.dth_roundIn I_mem (N17_2Raw.mapsTo_exchange hx)).2, N3_2.exchange_exchange]
  have hZ : ∀ s, (d.Z s).trace = roundOut Complex.I '' (d.walks s).trace := fun s => N19_2.trace_map_eq (hcl s) hrc
  have hdisc : ∀ x ∈ closure half, roundOut Complex.I x ∈ disc → x ∈ half := fun x hx h => by
    obtain ⟨y, hy, e⟩ := (N47_2Fin.bijOn_roundIn I_mem).surjOn h
    have h3 := congrArg (diskToHalf Complex.I) e
    rw [(N47_2Fin.dth_roundIn I_mem (subset_closure hy)).2] at h3
    have h4 : exchange y = x := (congrArg exchange h3).trans (hback x hx)
    rw [← h4]
    exact N17_2Raw.mapsTo_exchange_half hy
  obtain ⟨hb, hY⟩ := hB
  -- there is a cell
  have hm1 : realPt (-1) ∈ (d.walks .left).trace := by rw [htr]; exact Or.inr ⟨-1, by simp [Side.sign], rfl⟩
  have hm2 : realPt (-1) ∉ (d.walks .right).trace := by
    rw [htr]
    rintro (h | ⟨y, hy, e⟩)
    · exact OnePoint.coe_ne_infty _ h
    · obtain rfl : y = -1 := N7_3Fin.realPt_inj e
      norm_num [Side.sign] at hy
  obtain ⟨C, ⟨hC, -⟩, -⟩ := hb.1.2.2.2.1 .left (roundOut Complex.I (realPt (-1))) ⟨by rw [hZ]; exact mem_image_of_mem _ hm1, fun h => by
    have h3 := h.2
    rw [hZ] at h3
    obtain ⟨y, hy, e⟩ := h3
    have h4 := congrArg (toOut Complex.I) e
    rw [hback _ (hcl _ hy), hback _ (hcl _ hm1)] at h4
    exact hm2 (h4 ▸ hy)⟩
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  have hF : Frm d C ⟨f, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩ := ⟨he, h0, ⟨hb, hY⟩, hC, hf⟩
  have hno : ∀ z ∈ disc, z ∉ frontier C.U := fun z hz hz' => by
    have h4 : ∃ s, z ∈ (d.Z s).trace := (N47_2Fin.front_rim hC hz').elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨s, h5⟩ := h4
    rw [hZ] at h5
    obtain ⟨p, hp, rfl⟩ := h5
    exact hoff s p hp (hdisc p (hcl s hp) hz)
  have hU : disc ⊆ C.U := by
    intro x hx
    by_contra hx'
    obtain ⟨y, hy⟩ : C.U.Nonempty := hf.1.1.1.2.1.2.nonempty
    have hcov : ∀ z ∈ disc, z ∈ C.U ∨ z ∉ closure C.U := fun z hz => by
      by_contra h
      push Not at h
      exact hno z hz (by rw [hF.opn.frontier_eq]; exact ⟨h.2, h.1⟩)
    obtain ⟨z, -, h1, h2⟩ := N47_2Fin.isRegion_disc.2.isPreconnected C.U (closure C.U)ᶜ hF.opn isClosed_closure.isOpen_compl hcov
      ⟨y, hF.sub_disc hy, hy⟩ ⟨x, hx, (hcov x hx).resolve_left hx'⟩
    exact h2 (subset_closure h1)
  -- its chart cannot be valid
  refine ⟨C, ⟨hC, by
    have : pt Complex.I ∈ d.toParent '' disc := by rw [par_open he h0]; exact ⟨_, I_mem, rfl⟩
    exact image_mono hU this⟩, fun D₀ h3 => ?_⟩
  obtain ⟨-, -, ⟨-, -, s, t, ht, v, hv', x, -, y, -, h4, -⟩, -⟩ := h3
  have hWs : ((d.Z s).map (toOut Complex.I)).trace ⊆ (d.walks s).trace := by
    have hc1 : ContinuousOn (toOut Complex.I) (d.Z s).trace :=
      (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf _ I_mem)).continuousOn
    have hi1 : InjOn (toOut Complex.I) (d.Z s).trace := by
      rw [hZ]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
      rw [hback _ (hcl s ha), hback _ (hcl s hb)] at e
      rw [e]
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hc1 hi1
    rw [hσ.trace, hZ]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [hback _ (hcl s ha)]; exact ha
  have h5 : ((d.Z s).map (toOut Complex.I)).run t ∈ (((d.Z s).map (toOut Complex.I)).part t v).trace := by
    rw [N15_1.trace_part _ ht.1 hv'.1.le hv'.2.le]
    exact mem_image_of_mem _ ⟨le_rfl, hv'.1.le⟩
  exact hoff s _ (hWs (N47_2Fin.run_mem _ ⟨ht.1, ht.2.le⟩)) (h4 h5)

/-- **The statement is false as typed**,. -/
theorem not_statement : ¬ Statement := fun hS => by
  have h1 := (hS 6 badWord Complex.I ⟨by norm_num, by norm_num⟩ bad_branching I_mem).1 pole
    ⟨pole_frontier, fun h => OnePoint.infty_ne_coe _ h⟩
  have := N7_1F.isProb_word 6 badWord
  obtain ⟨g, h2⟩ := h1.exists
  obtain ⟨C, h3, h4⟩ := no_data g ⟨h2.1, h2.2.1⟩
  obtain ⟨D₀, h5⟩ := h2.2.2.2 C h3
  exact h4 D₀ h5.1

/-- **The same for our own frozen text.** -/
theorem not_frozen : ¬ ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    (∀ e ∈ frontier half \ {pt 0}, ∀ᵐ g ∂w.field K, (TargetFrame.mk K w e g).reduction u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K, ∃ i, let d := TargetFrame.mk K w (E i) g
      (fusedAt K w g u).witness (E i) ∧ d.reduction u ∧ ∃ C, d.surrounds C u := fun hS => by
  have h1 := (hS 6 badWord Complex.I ⟨by norm_num, by norm_num⟩ bad_branching I_mem).1 pole
    ⟨pole_frontier, fun h => OnePoint.infty_ne_coe _ h⟩
  have := N7_1F.isProb_word 6 badWord
  obtain ⟨g, h2⟩ := h1.exists
  have e : (TargetFrame.mk 6 badWord pole g).X = X (TargetFrame.mk 6 badWord pole g) := by
    have h3 : ¬ (pole = pt 0) := OnePoint.infty_ne_coe _
    exact ((ite_eq_right h3).trans (ite_eq_left rfl)).trans ((ite_eq_right h3).trans (ite_eq_left rfl)).symm
  obtain ⟨C, h3, h4⟩ := no_data g ⟨h2.1, h2.2.1.trans e⟩
  obtain ⟨D₀, h5⟩ := h2.2.2.2 C h3
  exact h4 D₀ h5.1

end IGBlueprint.Lib.N64_2Fin
