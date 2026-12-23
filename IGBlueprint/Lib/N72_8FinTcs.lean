import IGBlueprint.Lib.N72_8FinTcsClk
import IGBlueprint.Lib.N72_8FinTcsAe
import IGBlueprint.Lib.N72_8FinRidStp
import IGBlueprint.Lib.N62_8FinRig

/-!
# Node 72.8, `CutSample`

`good_cut`: one good walk, cut at a rational hit of its last strand. `cutSample`: **almost surely the rest of the strand beyond each such cut is, in the slit chart, a sample with
each full property.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N72_6Fin (stg)
open IGBlueprint.Lib.N47_3Fin (rt)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS FullS cutTest CutSample)

/-- One test for the two positions of the cut. -/
theorem one_test {R : Curve} {v : ℝ} (h : ∃ (m₀ e₀ ρ₀ m e ρ : ℚ) (o₀ : ℝ),
      IsLeast {o : ℝ | value (R.run o) ∈ closedBall ((m₀ : ℂ) + (e₀ : ℂ) * Complex.I) ρ₀} o₀ ∧
      IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ closedBall ((m : ℂ) + (e : ℂ) * Complex.I) ρ} v) :
    ∃ (d : ℚ × ℚ × ℚ) (o₁ : ℝ), o₁ < v ∧ value (R.run v) ∈ closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) d.2.2 ∧
      ∀ o, o₁ ≤ o → o < v → value (R.run o) ∉ closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) d.2.2 := by
  obtain ⟨m₀, e₀, ρ₀, m, e, ρ, o₀, h1, h2⟩ := h
  rcases h2.1.1.eq_or_lt with h3 | h3
  · subst h3
    exact ⟨(m₀, e₀, ρ₀), o₀ - 1, by linarith, h1.1, fun o _ ho hm => absurd (h1.2 hm) (not_le.2 ho)⟩
  · exact ⟨(m, e, ρ), o₀, h3, h2.1.2, fun o ho ho' hm => absurd (h2.2 ⟨ho, hm⟩) (not_le.2 ho')⟩

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {G : HField} {S₀ : Set Sample} {E : Set StS}

/-- **One good walk.** -/
theorem good_cut (hk : flowing k) (hb : b.valid) (hu : u.valid) (hS₀ : Rigid k S₀) (P : Path k b u G) (hS : ∀ n, Rid.RodeAt k S₀ u (stg k b u G n))
    (hO : ∀ n i, u[(stg k b u G n).index]? = some i → (stg k b u G n).state.runs k i.θ →
      CutOK k E b (stg k b u G n).log ((stg k b u G n).state.turn k i.θ) ((stg k b u G n).state.strand k i.θ) (shift (stg k b u G n).state.h (i.θ * chi k))) :
    G ∈ cutTest E k b u := by
  intro n hn θ hθ c hc hcC v hv hH hcut j s₀ hs₀ s₁ hs₁ hp0 hp1
  set R := (Outward.result k b u G).state.past with hRd
  have hend := ended_bound hk hu.2.2 P
  have hres := result_eq hk hu.2.2 P
  set N := bound b u with hN
  have hRN : (stg k b u G N).state.past = R := (congrArg (fun a : Outward => a.state.past) hres).symm
  have hv0 : 0 < v := hc.1.trans_lt hv.1
  obtain ⟨zv, hzv, hzv'⟩ := hH
  have hnr : ∀ y : ℝ, R.run v ≠ realPt y := fun y hy => by
    have h1 : zv = (y : ℂ) := OnePoint.coe_injective (hzv'.trans hy)
    have h2 : 0 < zv.im := hzv
    rw [h1, Complex.ofReal_im] at h2; exact lt_irrefl _ h2
  -- the walk is simple
  have hR : R.Simple := by
    have ht := (P.st N).tame
    rw [show (Outward.atStage k b u G N).state.past = R from hRN] at ht
    refine ht.simple ⟨_, ⟨0, N43_4Fin.mem0, rfl⟩, _, ⟨v, ⟨hv0.le, hv.2.le⟩, rfl⟩, fun e => hnr 0 ?_⟩
    have h1 : R.run 0 = pt 0 := ht.start
    rw [← e, h1]; simp [realPt]
  have I0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1, hs₀.2.le.trans hv.2.le⟩
  have I1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hv0.le.trans hs₁.1.le, hs₁.2⟩
  have h01 : s₀ < s₁ := hs₀.2.trans hs₁.1
  have hne : (stg k b u G (j + 1)).state.past ≠ (stg k b u G j).state.past := fun h => h01.ne' (N72_6Fin.at_unique hR I1 I0 (hp1.symm.trans (h.trans hp0)))
  -- the stage is not ended, and its turn runs
  have hd : ¬ (stg k b u G j).ended u := fun h => hne (by rw [Rid.next_ended h])
  obtain ⟨hdone, i, hiu, hi⟩ := exists_turn hd
  have hr : (stg k b u G j).state.runs k i.θ := by
    by_contra hr
    rcases N72_6Fin.line_of hk P hR hd hi hr I1.1 I1.2 hp1 with h1 | ⟨T, hT, h1, h2⟩
    · exact hne (hp1.trans h1.symm)
    · obtain rfl : T = s₀ := N72_6Fin.at_unique hR ⟨hT.1, hT.2.le.trans I1.2⟩ I0 (h1.symm.trans hp0)
      obtain ⟨y, hy⟩ := h2 v ⟨hs₀.2, hs₁.1⟩
      exact hnr y hy.symm
  have hpos : 0 < ftime (stg k b u G j) k i := by
    rcases (bot_le : (0 : ℝ≥0∞) ≤ ftime (stg k b u G j) k i).eq_or_lt with e | e
    · exact absurd (Rid.past_zero P hd hi hr e.symm) hne
    · exact e
  obtain ⟨T, hT, h1, hgo⟩ := Rid.stage_go hk P hR hd hi hr I1.1 I1.2 hp1 hpos
  obtain rfl : T = s₀ := N72_6Fin.at_unique hR ⟨hT.1, hT.2.le.trans I1.2⟩ I0 (h1.symm.trans hp0)
  -- the angle
  have hang : i.θ = θ := by
    obtain ⟨n₀, h1, h2⟩ := N72_6Fin.first_end (n := n) hk hu P
    have hc0 : (stg k b u G n₀).state.past = R.part 0 c := by rw [h1]; exact hcC.symm
    have hlate : ∀ m, N ≤ m → (stg k b u G m).state.past = R.part 0 1 := fun m hm => by
      rw [show stg k b u G m = stg k b u G N from atStage_ended hm hend, hRN, N1_1.part_zero_one]
    have W : Rid.Run k S₀ b u G R n₀ N θ := by
      refine ⟨hk, hS₀, P, hS, hR, hlate, fun m i hm hd hi => hθ i ?_⟩
      have hidx : n ≤ (stg k b u G m).index := by
        rcases h2 with h2 | h2
        · exact absurd (by rw [show stg k b u G m = stg k b u G n₀ from atStage_ended hm (Or.inl h2)]; exact Or.inl h2) hd
        · rw [List.length_take, min_eq_left hn.le] at h2
          exact h2.trans (N72_6Fin.index_mono hm)
      refine List.mem_of_getElem? (i := (stg k b u G m).index - n) ?_
      rw [List.getElem?_drop, Nat.add_sub_cancel' hidx]; exact hi
    refine W.ang j i (not_lt.1 fun hlt => ?_) hd hi
    obtain ⟨T', hT', h3⟩ := W.down n₀ c hc hc0 (j + 1) hlt
    have h4 := N72_6Fin.at_unique hR I1 ⟨hT'.1, hT'.2.trans hc.2⟩ (hp1.symm.trans h3)
    exact absurd (hs₁.1.trans_le (h4.le.trans hT'.2)) (not_lt.2 hv.1.le)
  obtain ⟨σ, hσ0, hσS, hσ⟩ := hgo.hit v ⟨hs₀.2, hs₁.1⟩
  obtain ⟨f₁, θ₁, V⟩ := N72_6Fin.views P j
  have hok := (P.launch j i hi hr).ok
  have hO' := hO j i hi hr
  set st := stg k b u G j with hst
  set X := st.state.strand k i.θ with hX
  have C : Cu k b u G R i st.state.chart st.state.past st.state.w st.state.last st.state.h X (ftime st k i) f₁ θ₁ T s₁ v σ :=
    ⟨hk, hb, hu.2.2, hiu, hR, ((P.st j).live hdone).1, hok, hgo, hp0, fun z hz => V.eq z hz, V.plate, V.tame, V.fld, hσ0, hσS, hσ, ⟨hs₀.2, hs₁.1⟩, ⟨zv, hzv, hzv'⟩⟩
  -- the cut is a test
  obtain ⟨d, o₁, hd1, hd2, hd3⟩ := one_test hcut
  have hoI : max o₁ T ∈ Ico T s₁ := ⟨le_max_right _ _, (max_lt hd1 hs₀.2).trans hs₁.1⟩
  obtain ⟨s', hs', es'⟩ := C.bwd hoI
  have hlt : s' < σ := (C.lt_iff hs'.le hσS.le ⟨hoI.1, hoI.2.le⟩ C.hvI es' hσ).1 (max_lt hd1 hs₀.2)
  obtain ⟨q, -, hq1, hq2⟩ := NNReal.lt_iff_exists_rat_btwn s' σ |>.1 hlt
  have htq : tq (rt q) (cbS d) st.log X = σ := by
    refine tq_eq P hdone hok.reg (closed_cbS d) C.life.le hq2.le ?_ fun s h1 h2 hs => ?_
    · refine ⟨zv, ?_, hzv'.trans hσ⟩
      rw [← hzv'] at hd2; exact hd2
    · have hsS : (s : ℝ≥0∞) < ftime st k i := (ENNReal.coe_lt_coe.2 h2).trans hσS
      obtain ⟨o, ho, eo⟩ := C.fwd hsS.le
      have h3 : max o₁ T < o := (C.lt_iff hs'.le hsS.le ⟨hoI.1, hoI.2.le⟩ ho es' eo).2 (hq1.trans_le h1)
      have h4 : o < v := (C.lt_iff hsS.le hσS.le ho C.hvI eo hσ).2 h2
      obtain ⟨z, hz, ez⟩ := hs
      refine hd3 o ((le_max_left _ _).trans h3.le) h4 ?_
      rw [eo, ← show pt z = st.state.chart (pt (X.η s)) from ez]; exact hz
  obtain ⟨hgen, Y, hY1, hY2⟩ := hO'.test q d σ htq hσ0 C.life
  have hmiss : ∀ o ∈ Ioo v s₁, ∀ y ∈ b.changes, R.run o ≠ realPt y := fun o ho y hy e => by
    obtain ⟨s, h1, h2, h3⟩ := hgo.hit o ⟨hs₀.2.trans ho.1, ho.2⟩
    obtain ⟨r, -, hr1, hr2⟩ := NNReal.lt_iff_exists_rat_btwn 0 s |>.1 h1
    have h4 : (s : ℝ≥0∞) < X.life := h2.trans_le hgo.life
    have hr0 : (0 : ℚ) < r := by
      have := Real.toNNReal_pos.1 hr1
      exact_mod_cast this
    have h5 := (tq_le_iff (A := {realPt y}) (q := rt r) P hdone hok.reg isClosed_singleton h4.le).2 ⟨s, ⟨hr2.le, le_rfl⟩, h3.symm.trans e⟩
    exact absurd ((hO'.miss y hy r hr0).trans h5) (not_le.2 h4)
  obtain ⟨Z, α, κ, hrest⟩ := C.rest (N62_8Fin.later_rst hok.reg hgen hσ0 C.life) hY2 hmiss
  exact ⟨Z, α, _, _, _, κ, hY1, hang ▸ hrest⟩

end IGBlueprint.Lib.N72_8Fin.Tcs

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

/-- **`CutSample`.** -/
theorem cutSample : CutSample := by
  intro k hk E hE b u hb hu ha
  obtain ⟨S₀, h1, h2, -⟩ := N62_8Fin.rigidStep hk
  filter_upwards [ae_path hk hb hu ha, Rid.ae_rode hk hb hu ha h1, Tcs.ae_cut hk hb hu ha hE] with G h3 h4 h5
  exact Tcs.good_cut hk hb hu h2 h3 h4 h5

end IGBlueprint.Lib.N72_8Fin.Tsn
