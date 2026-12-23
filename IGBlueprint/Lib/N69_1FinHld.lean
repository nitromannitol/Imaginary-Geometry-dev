import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N42_4FinCst
import IGBlueprint.Lib.N42_4FinIns
import IGBlueprint.Lib.N40_4FinHc
import IGBlueprint.Lib.N63_1FinLvt
import IGBlueprint.Lib.N7_4FinAM
import IGBlueprint.Lib.N48_4FinOcc

/-!
# Node 69.1: the path of a held angle in a gap

`reset`: the data of a start state are the data of this state. `way_held`: the path `wayG` of a held angle in terms of its strand. `held_ae`: in the field
of a gap of the plane, an own step with this angle which ends at the pole is the path `wayG` of the signed field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N42_3Fin (hK_dual outer_valid)
open IGBlueprint.Lib.N42_1Fin (turnW)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K : ℝ}

/-! ### The data of the start state -/

/-- The start in the outward field `G`. -/
abbrev ini (K : ℝ) (G : HField) : Outward := Outward.initial (dual K) (wallB K) G

theorem wall_two (hK : 4 < K) : ∃ α β : ℝ, (wallB K).word (dual K) 0 0 = Word.adjacent α β := by
  set k := dual K
  have h1 : ∀ x < 0, (gapHeights k).value x = lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_left hx]
  have h2 : ∀ x > 0, (gapHeights k).value x = -lp k - π * chi k := fun x hx => by
    show (if x < 0 then lp k else -lp k) - π * chi k = _
    rw [ite_eq_right (not_lt.2 (le_of_lt hx))]
  exact ⟨_, _, word_two (k := k) (b := wallB K) (fun x hx => by rw [wallB, outer_crit hK hx.ne, h1 x hx])
    (fun x hx => by rw [wallB, outer_crit hK (ne_of_gt hx), h2 x hx])⟩

theorem adj_heights (q α β x : ℝ) : (x < 0 → (Word.adjacent α β).heights q x = -(lam q * (1 + α))) ∧
    (0 < x → (Word.adjacent α β).heights q x = lam q * (1 + β)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show InteractingSLE.forceBoundaryData q _ _ _ _ x = _
    unfold InteractingSLE.forceBoundaryData
    rw [ite_eq_left h]
    have h1 : ∀ i : Fin (Word.adjacent α β).left.length, (Word.adjacent α β).xL i = 0 ∧ (Word.adjacent α β).ρL i = α := fun i => by
      have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
      rw [this]; exact ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem fun i _ => by rw [(h1 i).1]; exact h, Finset.sum_congr rfl fun i _ => (h1 i).2]
    show -lam q * (1 + ∑ _i : Fin 1, α) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, neg_mul]
  · show InteractingSLE.forceBoundaryData q _ _ _ _ x = _
    unfold InteractingSLE.forceBoundaryData
    rw [ite_eq_right (not_lt.2 h.le)]
    have h1 : ∀ i : Fin (Word.adjacent α β).right.length, (Word.adjacent α β).xR i = 0 ∧ (Word.adjacent α β).ρR i = β := fun i => by
      have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
      rw [this]; exact ⟨rfl, rfl⟩
    rw [Finset.filter_true_of_mem fun i _ => by rw [(h1 i).1]; exact h.le, Finset.sum_congr rfl fun i _ => (h1 i).2]
    show lam q * (1 + ∑ _i : Fin 1, β) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]

theorem reset_word {α β : ℝ} (hk : 0 < dual K) {w : Word} (hw : w = Word.adjacent α β) :
    ((w.wallData (dual K)).withHeight (-0 * chi (dual K))).word (dual K) 0 0 = w := by
  have hl : lam (dual K) ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk).ne'
  have h1 : ∀ x < 0, ((w.wallData (dual K)).withHeight (-0 * chi (dual K))).value x = -(lam (dual K) * (1 + α)) := fun x hx => by
    show w.heights (dual K) x + -0 * chi (dual K) = _
    rw [hw, (adj_heights _ α β x).1 hx, neg_zero, zero_mul, add_zero]
  have h2 : ∀ x > 0, ((w.wallData (dual K)).withHeight (-0 * chi (dual K))).value x = lam (dual K) * (1 + β) := fun x hx => by
    show w.heights (dual K) x + -0 * chi (dual K) = _
    rw [hw, (adj_heights _ α β x).2 hx, neg_zero, zero_mul, add_zero]
  rw [word_two h1 h2, hw]
  congr 1 <;> field_simp <;> ring

theorem reset (hK : 4 < K) (G : HField) : Outward.initial (dual K) ((ini K G).stepMean (dual K)) (ini K G).state.h = ini K G := by
  obtain ⟨α, β, hw⟩ := wall_two hK
  have h1 := reset_word (K := K) (hK_dual hK).1 hw
  have h2 : (ini K G).state.h = G := N42_1Fin.pullAdd_zero G
  have h3 : ((ini K G).stepMean (dual K)).word (dual K) 0 0 = (wallB K).word (dual K) 0 0 := h1
  rw [h2]
  unfold ini Outward.initial SwitchState.start at h3 ⊢
  rw [h3]

/-! ### One held angle -/

/-- The curve of a strand which starts at the origin. -/
def whole (A : Stage) : Curve := (Curve.const (realPt 0)).join (A.path.map (translate ((0 : ℝ) : ℂ)))

theorem hit_empty (X : ℝ≥0 → Sph) : HitProgram.firstHit ∅ X = ⊤ := by
  unfold HitProgram.firstHit
  simp

theorem flow_top {k : ℝ} {c : Outward} {i : BoundaryTurn} (h1 : ∀ r a, i.test r a = ⊤) (hl : (c.state.strand k i.θ).life = ⊤) :
    (c.flow k i).state.done = true ∧ (c.flow k i).state.past = c.state.past.join ((c.state.strand k i.θ).path.map c.state.chart) := by
  have h2 : min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life = ⊤ := by rw [h1, hl]; exact min_self _
  constructor
  · show decide (min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life = ⊤) = true
    exact decide_eq_true h2
  · show (c.state.advance k (i.θ, fun _ _ => i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ)).past = _
    unfold SwitchState.advance
    dsimp only
    rw [ite_eq_left h2]
    rfl

/-- **The path of a held angle.** -/
theorem way_held (hK : 4 < K) (D : HitBook) (F : SphereMap) {θ : ℝ} {h : HField}
    (hr : (ini K (centeredOut (dual K) h)).state.runs (dual K) (θ - π))
    (hl : ((ini K (centeredOut (dual K) h)).state.strand (dual K) (θ - π)).life = ⊤) :
    wayG D K F (held θ) h = whole ((ini K (centeredOut (dual K) h)).state.strand (dual K) (θ - π)) := by
  set k := dual K
  set G := centeredOut k h
  set i := (held θ).instruction D F (ini K G) with hi
  have hθ : i.θ = θ - π := rfl
  have ht : ∀ r a, i.test r a = ⊤ := fun r a => hit_empty _
  obtain ⟨f1, f2⟩ := flow_top (k := k) (c := ini K G) (i := i) ht hl
  have h0 : ¬ (held θ).ended (ini K G) := by
    rintro (h | h)
    · exact Bool.noConfusion h
    · exact absurd h (by simp [held, HitProgram.letters, ini, Outward.initial])
  have h1 : (held θ).step D F k (ini K G) = (ini K G).flow k i := by
    unfold HitProgram.step
    rw [ite_eq_right h0]
    exact ite_eq_left hr
  have ha : ∀ n, (held θ).atStep D F k (ini K G) n = ((held θ).step D F k)^[n] (ini K G) := fun n => by
    unfold HitProgram.atStep; rw [reset hK]
  have hs : sInf {n | (held θ).ended ((held θ).atStep D F k (ini K G) n)} = 1 := by
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨1, ?_⟩ fun n hn => ?_)
    · show (held θ).ended _
      rw [ha, Function.iterate_one, h1]; exact Or.inl f1
    · show (held θ).ended _
      rw [ha, Function.iterate_one, h1]; exact Or.inl f1
    · by_contra hn0
      rw [Nat.lt_one_iff.1 (not_le.1 hn0)] at hn
      exact h0 (by have : (held θ).ended ((held θ).atStep D F k (ini K G) 0) := hn
                   rwa [ha] at this)
  have h2 : runG D K F (held θ) h = (ini K G).flow k i := by
    show (held θ).atStep D F k (ini K G) (sInf {n | (held θ).ended ((held θ).atStep D F k (ini K G) n)}) = _
    rw [hs, ha, Function.iterate_one, h1]
  unfold wayG
  rw [h2, f2]; rfl

/-- An own step which ends at the pole. -/
theorem own_step {k θ : ℝ} {T : OwnTest} {g : HField} {w : Word}
    (hg : (gst k g).runs k θ → N42_1Fin.Reg w ((gst k g).strand k θ))
    (hd : ((gst k g).run k [(θ, T)]).past.finish = pole) :
    (gst k g).runs k θ ∧ ((gst k g).strand k θ).life = ⊤ ∧ ((gst k g).run k [(θ, T)]).past = whole ((gst k g).strand k θ) := by
  have e : (gst k g).run k [(θ, T)] = (gst k g).step k (θ, T) := rfl
  rw [e] at hd ⊢
  by_cases hr : (gst k g).runs k θ
  · have h1 : (gst k g).step k (θ, T) = (gst k g).advance k (θ, T) ((gst k g).strand k θ) := ite_eq_left hr
    rw [h1] at hd ⊢
    unfold SwitchState.advance at hd ⊢
    dsimp only at hd ⊢
    by_cases h2 : min (T (gst k g).record ((gst k g).strand k θ)) ((gst k g).strand k θ).life = ⊤
    · rw [ite_eq_left h2]
      exact ⟨hr, top_le_iff.1 (h2 ▸ min_le_right _ _), rfl⟩
    · rw [ite_eq_right h2] at hd
      set t := (min (T (gst k g).record ((gst k g).strand k θ)) ((gst k g).strand k θ).life).toNNReal
      have h3 : (Curve.const (realPt 0)).join ((((gst k g).strand k θ).segment t).map (translate ((0 : ℝ) : ℂ))) =
        (Curve.const (realPt 0)).join (((gst k g).strand k θ).segment t) := by rw [N42_1Fin.translate_zero, N1_1.map_id]
      have h4 : (Curve.const (realPt 0)).finish = (((gst k g).strand k θ).segment t).start := by
        obtain ⟨R, hR, hRu⟩ := (hg hr).segment_eq t
        rw [N42_1Fin.finish_const, hR, N4_3Rep.start_ofRaw, hRu]
        simp [N4_1.eta_zero (hg hr).gen, N7_3Fin.realPt_zero]
      have h5 : ((Curve.const (realPt 0)).join (((gst k g).strand k θ).segment t)).finish = pole := by rw [← h3]; exact hd
      rw [N42_1Fin.finish_join h4, N40_1Fin.seg_finish (hg hr)] at h5
      exact absurd h5 (OnePoint.coe_ne_infty _)
  · have h1 : (gst k g).step k (θ, T) = {gst k g with done := true} := ite_eq_right hr
    rw [h1] at hd
    have h2 : (Curve.const (realPt 0)).finish = pole := hd
    rw [N42_1Fin.finish_const] at h2
    exact absurd h2 (OnePoint.coe_ne_infty _)

/-- **The path of the field of a gap.** There is a measurable curve which is the path of the angle `θ` of the signed field and any own step with this angle
which ends at the pole. -/
theorem held_ae (hK : 4 < K) {θ : ℝ} (hθ : θ ∈ strictAngles) : ∃ G : HField → Curve, Measurable G ∧ ∀ᵐ g ∂(gapHeights (dual K)).law,
    ∀ T : OwnTest, ((gst (dual K) g).run (dual K) [(θ, T)]).past.finish = pole →
      ((gst (dual K) g).run (dual K) [(θ, T)]).past = G g ∧ ∀ D F, wayG D K F (held θ) (sgn K g) = G g := by
  set k := dual K
  have hk := hK_dual hK
  let u : BoundaryPlan := plan [(θ, fun _ _ => ⊤)]
  have hu : u.valid := by
    refine ⟨by simp [u, plan], fun i hi => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      rw [List.mem_singleton.1 hx]; exact tn_valid ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
      rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy, sub_self, abs_zero]; exact Real.pi_pos.le
  have hp : (gapHeights k).permits k u := gap_permits hk fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    rw [List.mem_singleton.1 hx]; exact hθ
  have hb := N40_4Fin.heights_valid k
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := N42_1Fin.inv_all hk hb hu hp 1
  refine ⟨hI.mo.past.mk _, hI.mo.past.measurable_mk, ?_⟩
  filter_upwards [hI.mo.past.ae_eq_mk, N42_1Fin.ae_path hk hb hu hp, ae_rbs hk hb hu hp (b' := wallB K) fun g => gap_zero hK g] with g a1 a2 a3 T hT
  have h0 : u[(Outward.atStage k (gapHeights k) u g 0).index]? = some (tn (θ, fun _ _ => ⊤)) := rfl
  obtain ⟨b1, b2, b3⟩ := own_step (k := k) (θ := θ) (T := T) (g := g) (fun hr => (a2.2 0 _ h0 hr).ok.reg) hT
  obtain ⟨c1, c2⟩ := a3 0 fun m hm => absurd hm (Nat.not_lt_zero m)
  have c3 := c2 _ h0 b1
  have c4 : (Outward.atStage k (gapHeights k) u g 1).state.past = whole ((gst k g).strand k θ) := by
    have h1 : Outward.atStage k (gapHeights k) u g 1 = (Outward.atStage k (gapHeights k) u g 0).flow k (tn (θ, fun _ _ => ⊤)) := by
      rw [N42_1Fin.atStage_succ]
      have h2 : ¬ (Outward.atStage k (gapHeights k) u g 0).ended u := by
        rintro (h | h)
        · exact Bool.noConfusion h
        · exact absurd h (by simp [u, plan, Outward.atStage, Outward.initial])
      unfold Outward.step
      rw [ite_eq_right h2, h0]
      exact ite_eq_left b1
    rw [h1, (flow_top (fun _ _ => rfl) b2).2]; rfl
  have e : centeredOut k (sgn K g) = shift g (π * chi k) := N63_1Fin.out_in K _
  rw [← a1, c4]
  refine ⟨b3, fun D F => ?_⟩
  have c5 : (ini K (centeredOut k (sgn K g))).state.strand k (θ - π) = (gst k g).strand k θ := by rw [e]; exact c3
  rw [way_held hK D F ?_ ?_, c5]
  · rw [e]; exact (c1.runs θ).2 b1
  · rw [c5]; exact b2

end IGBlueprint.Lib.N69_1Fin
