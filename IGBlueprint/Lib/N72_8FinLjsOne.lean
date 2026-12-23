import IGBlueprint.Lib.N72_6FinWlkCov
import IGBlueprint.Lib.N72_6FinWlk
import IGBlueprint.Lib.N72_5FinCmp
import IGBlueprint.Lib.N72_8FinHitFlw
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 72.8, `LandJoinR`: a piece of a walk off the line is one strand

`OneS`: let the last turn of the plan be held for ever. A piece of the walk after the start of this turn, in which no interval of times is on the real line, is drawn by one step.
Reason: a strand of this turn ends only with its life, and then the next step goes along the line for a positive length (`line_pos`, `die_line`). `one_ae`: almost every field has this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ljs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_6Fin (stg)

/-- **A piece of the last turn off the line is one strand.** -/
def OneS (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) : Prop := ∀ (v : BoundaryPlan) (θ : ℝ) (s : Side), u = v ++ [foreverTurn θ s] →
  let R := (Outward.result k b u h).state.past
  ∀ c ∈ Icc (0 : ℝ) 1, R.part 0 c = (Outward.result k b v h).state.past → ∀ q w, c ≤ q → q < w → w ≤ 1 →
    (∀ q' w', q ≤ q' → q' < w' → w' ≤ w → ∃ o ∈ Ioo q' w', R.run o ∉ range realPt) →
      ∃ j : ℕ, ∃ s₀ ∈ Icc (0 : ℝ) q, ∃ s₁ ∈ Icc w 1, (Outward.atStage k b u h j).state.past = R.part 0 s₀ ∧ (Outward.atStage k b u h (j + 1)).state.past = R.part 0 s₁

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {R : Curve} {n : ℕ} {T T' θ : ℝ} {s : Side} {i : BoundaryTurn}

theorem length_pos (w : Word) (s : Side) : 0 < Outward.lengthToVertex w s := by
  have hfin : (w.sites s ∩ s.ray).Finite := by
    refine Finite.subset (((w.atSide s).map Prod.fst).toFinset.finite_toSet) ?_
    rintro x ⟨⟨r, hr⟩, -⟩
    simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
    exact ⟨_, hr, rfl⟩
  unfold Outward.lengthToVertex
  rcases (w.sites s ∩ s.ray).eq_empty_or_nonempty with h | h
  · rw [h, image_empty, sInf_empty]; exact ENNReal.zero_lt_top
  · obtain ⟨x, hx, hx'⟩ := (h.image (ENNReal.ofReal ∘ abs)).csInf_mem (hfin.image _)
    rw [← hx']
    exact ENNReal.ofReal_pos.2 (abs_pos.2 (N7_2Fin.ray_ne hx.2))

/-- The step before a time of the walk begins at an earlier time. -/
theorem cut_dn (hk : flowing k) (P : Path k b u h) (hR : R.Simple) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T')
    (hu : ¬ (stg k b u h n).ended u → u[(stg k b u h n).index]? = some (foreverTurn θ s)) :
    ∃ T ∈ Icc 0 T', (stg k b u h n).state.past = R.part 0 T := by
  by_cases hd : (stg k b u h n).ended u
  · refine ⟨T', ⟨h0, le_rfl⟩, ?_⟩
    rw [← hT, show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_ended hd]
  have hi := hu hd
  by_cases hr : (stg k b u h n).state.runs k (foreverTurn θ s).θ
  · have hg := P.launch n _ hi hr
    have hfit := ((P.st n).live hr.1).1
    have hv := N72_5Fin.lv_of_st (P.st n) hr.1 hi
    have hP : (stg k b u h (n + 1)).state.past = (stg k b u h n).state.past.join (((stg k b u h n).state.strand k θ).path.map (stg k b u h n).state.chart) := by
      rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n]
      by_cases hl : ((stg k b u h n).state.strand k θ).life = ⊤
      · exact (N72_5Fin.flow_far hv hr hl).2
      · have hl' := lt_top_iff_ne_top.2 hl
        have hs : ((stg k b u h n).state.strand k θ).path = _ := N59_1Fin.path_seg hg.ok.reg hg.ok.pos hl'
        rw [hs]
        exact (N72_5Fin.flow_near hv hr hl').2.2.2.2.2.2
    obtain ⟨T, hT0, hT1, -⟩ := N72_6Fin.cut_at P hR hr.1 h0 h1 hT hP (N4_1.trace_path_subset hg.ok.reg.gen) (N4_3Start.path_start hg.ok.reg.gen)
      (N59_1Fin.reg_simple hg.ok.reg hg.ok.pos) fun σ x hx hm => by
        obtain ⟨r, hr', hx'⟩ := N62_8Fin.trace_time hg.ok.reg.gen hm
        exact hfit.exp_strand hk.1 (List.mem_of_getElem? hi) hg.ok hr' hx hx'
    exact ⟨T, ⟨hT0.1, hT0.2.le⟩, hT1⟩
  · rcases N72_6Fin.line_of hk P hR hd hi hr h0 h1 hT with h2 | ⟨T, hT0, h2, -⟩
    · exact ⟨T', ⟨h0, le_rfl⟩, h2⟩
    · exact ⟨T, ⟨hT0.1, hT0.2.le⟩, h2⟩

theorem done_one (P : Path k b u h) (hR : R.Simple) (hf : R.finish = pole) (hT' : T' ∈ Icc (0 : ℝ) 1) (hT : (stg k b u h n).state.past = R.part 0 T')
    (hd : (stg k b u h n).state.done = true) : T' = 1 := by
  have h1 := (P.st n).dead hd
  rw [show (Outward.atStage k b u h n).state.past = R.part 0 T' from hT, N60_4Fin.part_finish] at h1
  exact hR hT' ⟨zero_le_one, le_rfl⟩ (h1.trans hf.symm)

/-- **A step along the line takes time.** -/
theorem line_pos (hk : flowing k) (P : Path k b u h) (hu : u.valid) (hR : R.Simple) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some (foreverTurn θ s))
    (hr : ¬ (stg k b u h n).state.runs k θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') (hf : R.finish = pole)
    (hn : (stg k b u h n).state.past ≠ R.part 0 1) : ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T ∧ ∀ t ∈ Ioo T T', R.run t ∈ range realPt := by
  rcases N72_6Fin.line_of hk P hR hd hi hr h0 h1 hT with h2 | h2
  swap
  · exact h2
  exfalso
  set c := stg k b u h n with hc
  set i := foreverTurn θ s with hid
  have hdone : c.state.done = false := (exists_turn hd).1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := ((P.st n).live hdone).1
  have hst : stg k b u h (n + 1) = c.goAlong k i := by rw [show stg k b u h (n + 1) = c.step k u from atStage_succ n, step_walk hd hi hr]
  have hdead : (c.state.turn k i.θ).cum (wside c k i) 0 ≤ -2 := wside_dead (turnW_ordered hfit.ord _) fun h' => hr ⟨hdone, h'⟩
  have hw : 0 < wtime c k i := lt_min ENNReal.zero_lt_top (length_pos _ _)
  rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
  · have h3 := (walk_fit hk hu.2.2 hfit hiu hdead wend_nonneg fun x hx hx' => wend_free hx hx').2
    have h5 : wend c k i ∈ (wside c k i).ray := lt_of_le_of_ne wend_nonneg fun e => by
      unfold wend at e
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at e
      exact (ENNReal.toReal_pos hw.ne' ht.ne).ne e
    have h6 := hfit.exp_walk hk.1 hiu hdead h5 fun z hz hz' => wend_free hz hz'
    refine h6 ?_
    show _ ∈ c.state.past.trace
    rw [h2, ← hT, hst, walk_fin ht]
    show _ ∈ (c.state.past.join _).trace
    rw [h3]
    exact Or.inr ⟨_, (mem_linePiece wend_nonneg _).2 ⟨wend_nonneg, le_rfl⟩, rfl⟩
  · have h3 : (stg k b u h (n + 1)).state.done = true := by rw [hst, walk_top ht]
    exact hn (by rw [← done_one P hR hf ⟨h0, h1⟩ hT h3]; exact h2)

theorem one_of (hk : flowing k) (hu : u.valid) (P : Path k b u h) : OneS k b u h := by
  rintro v θ s rfl R c hc hcR q w hcq hqw hw hD
  set u := v ++ [foreverTurn θ s] with hud
  have hend := ended_bound hk hu.2.2 P
  set N := bound b u
  have hcomp : u.complete := ⟨foreverTurn θ s, by rw [hud, List.getLast?_append]; rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hdone : (stg k b u h N).state.done = true := hend.elim id (complete_done hcomp N)
  have hRN : R = (stg k b u h N).state.past := by show (Outward.result k b u h).state.past = _; rw [result_eq hk hu.2.2 P]
  have ht : Tame R := hRN ▸ (P.st N).tame
  have hfin : R.finish = pole := hRN ▸ (P.st N).dead hdone
  have hsim : R.Simple := ht.simple ⟨_, N15_8Fin.start_mem R, _, N15_8Fin.finish_mem R, fun e => by
    rw [ht.start, hfin] at e
    exact OnePoint.coe_ne_infty _ e⟩
  obtain ⟨n₀, a1, a2⟩ : ∃ n₀, stg k b u h n₀ = Outward.result k b v h ∧ (stg k b u h n₀).ended v := by
    obtain ⟨n₀, h1, h2⟩ := N72_6Fin.first_end (n := v.length) hk hu P
    rw [hud, List.take_left] at h1 h2
    exact ⟨n₀, h1, h2⟩
  have hidx : ∀ m, n₀ ≤ m → ¬ (stg k b u h m).ended u → u[(stg k b u h m).index]? = some (foreverTurn θ s) := fun m hm hd => by
    have h1 : v.length ≤ (stg k b u h m).index := by
      rcases a2 with h' | h'
      · exact absurd (by rw [show stg k b u h m = stg k b u h n₀ from atStage_ended hm (Or.inl h')]; exact Or.inl h') hd
      · exact h'.trans (N72_6Fin.index_mono hm)
    obtain ⟨-, i, -, hi⟩ := exists_turn hd
    have h2 := (List.getElem?_eq_some_iff.1 hi).1
    have h3 : (stg k b u h m).index = v.length := by rw [show u.length = v.length + 1 by simp [hud]] at h2; omega
    rw [h3, hud, List.getElem?_concat_length]
  have hlate : ∀ m, N ≤ m → (stg k b u h m).state.past = R.part 0 1 := fun m hm => by
    rw [N1_1.part_zero_one, hRN]; exact congrArg (fun a : Outward => a.state.past) (atStage_ended hm hend)
  have hall : ∀ e m, n₀ ≤ m → N ≤ m + e → ∃ T ∈ Icc (0 : ℝ) 1, (stg k b u h m).state.past = R.part 0 T := fun e => by
    induction e with
    | zero => exact fun m _ hm => ⟨1, ⟨zero_le_one, le_rfl⟩, hlate m hm⟩
    | succ e ih =>
      intro m h1 h2
      obtain ⟨T', hT', h3⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨T, hT, h4⟩ := cut_dn hk P hsim hT'.1 hT'.2 h3 (hidx m h1)
      exact ⟨T, ⟨hT.1, hT.2.trans hT'.2⟩, h4⟩
  choose! τ hτ hτ' using fun m (hm : n₀ ≤ m) => hall N m hm (by omega)
  have huq : ∀ {m T}, n₀ ≤ m → T ∈ Icc (0 : ℝ) 1 → (stg k b u h m).state.past = R.part 0 T → τ m = T := fun hm hT h1 =>
    N72_6Fin.at_unique hsim (hτ _ hm) hT ((hτ' _ hm).symm.trans h1)
  have hn0 : τ n₀ = c := huq le_rfl hc (by rw [a1]; exact hcR.symm)
  have hlast : τ (n₀ + N) = 1 := huq (by omega) ⟨zero_le_one, le_rfl⟩ (hlate _ (by omega))
  have hex : ∃ e, q < τ (n₀ + e) := ⟨N, by rw [hlast]; exact hqw.trans_le hw⟩
  classical
  obtain ⟨e, he, hmin⟩ : ∃ e, q < τ (n₀ + (e + 1)) ∧ τ (n₀ + e) ≤ q := by
    have h1 := Nat.find_spec hex
    obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := Nat.exists_eq_succ_of_ne_zero fun h2 => by
      rw [h2, add_zero, hn0] at h1; exact absurd hcq (not_le.2 h1)
    exact ⟨e, he ▸ h1, not_lt.1 (Nat.find_min hex (by omega))⟩
  set j := n₀ + e with hj
  have hj0 : n₀ ≤ j := by omega
  have hj1 : n₀ ≤ j + 1 := by omega
  have he : q < τ (j + 1) := he
  rcases le_or_gt w (τ (j + 1)) with hwT | hwT
  · exact ⟨j, τ j, ⟨(hτ j hj0).1, hmin⟩, τ (j + 1), ⟨hwT, (hτ _ hj1).2⟩, hτ' j hj0, hτ' _ hj1⟩
  exfalso
  have hlt : τ (j + 1) < 1 := hwT.trans_le hw
  have hne : ∀ m, n₀ ≤ m → τ m < 1 → ¬ (stg k b u h m).ended u := fun m hm h1 hd => by
    have h2 : (stg k b u h m).state.past = R.part 0 1 := by
      rw [← hlate (max m N) (le_max_right _ _)]
      exact congrArg (fun a : Outward => a.state.past) (atStage_ended (le_max_left _ _) hd).symm
    exact h1.ne (huq hm ⟨zero_le_one, le_rfl⟩ h2)
  have hn1 : ∀ m, n₀ ≤ m → τ m < 1 → (stg k b u h m).state.past ≠ R.part 0 1 := fun m hm h1 h2 => h1.ne (huq hm ⟨zero_le_one, le_rfl⟩ h2)
  have hdj := hne j hj0 (hmin.trans_lt (he.trans hlt))
  have hdj1 := hne (j + 1) hj1 hlt
  have hij := hidx j hj0 hdj
  by_cases hr : (stg k b u h j).state.runs k θ
  · -- the strand dies, and the next step is on the line
    have hv := N72_5Fin.lv_of_st (P.st j) hr.1 hij
    have hg := P.launch j _ hij hr
    have hst : stg k b u h (j + 1) = (stg k b u h j).step k u := atStage_succ j
    by_cases hl : ((stg k b u h j).state.strand k θ).life = ⊤
    · exact hdj1 (Or.inl (by rw [hst]; exact (N72_5Fin.flow_far hv hr hl).1))
    · have hl' := lt_top_iff_ne_top.2 hl
      obtain ⟨-, -, c1, c2, -⟩ := N72_5Fin.flow_near hv hr hl'
      have hnr : ¬ (stg k b u h (j + 1)).state.runs k θ := fun h1 => by
        have h2 := h1.2
        rw [turn_eq, hst, c1, sub_self, c2] at h2
        exact hg.thr hl' (ready_same h2)
      obtain ⟨T, hT, h1, h2⟩ := line_pos hk P hu hsim hdj1 (hidx _ hj1 hdj1) hnr (hτ (j + 1 + 1) (by omega)).1 (hτ (j + 1 + 1) (by omega)).2 (hτ' _ (by omega)) hfin (hn1 _ hj1 hlt)
      have h3 : τ (j + 1) = T := huq hj1 ⟨hT.1, hT.2.le.trans (hτ (j + 1 + 1) (by omega)).2⟩ h1
      obtain ⟨o, ho, h4⟩ := hD (τ (j + 1)) (min w (τ (j + 1 + 1))) he.le (lt_min hwT (h3 ▸ hT.2)) (min_le_left _ _)
      exact h4 (h2 o ⟨h3 ▸ ho.1, ho.2.trans_le (min_le_right _ _)⟩)
  · obtain ⟨T, hT, h1, h2⟩ := line_pos hk P hu hsim hdj hij hr (hτ _ hj1).1 (hτ _ hj1).2 (hτ' _ hj1) hfin (hn1 _ hj0 (hmin.trans_lt (he.trans hlt)))
    have h3 : τ j = T := huq hj0 ⟨hT.1, hT.2.le.trans (hτ _ hj1).2⟩ h1
    obtain ⟨o, ho, h4⟩ := hD q (τ (j + 1)) le_rfl he hwT.le
    exact h4 (h2 o ⟨h3 ▸ hmin.trans_lt ho.1, ho.2⟩)

/-- **Almost every field.** -/
theorem one_ae (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) : ∀ᵐ h ∂b.law, OneS k b u h :=
  (ae_path hk hb hu ha).mono fun _ P => one_of hk hu P

end IGBlueprint.Lib.N72_8Fin.Ljs
