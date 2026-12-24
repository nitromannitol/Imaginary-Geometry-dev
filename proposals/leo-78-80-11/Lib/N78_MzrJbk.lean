import IGBlueprint.Lib.N78_MzrHld
import IGBlueprint.Lib.N78_MzrCut
import IGBlueprint.Lib.N78_MziMea
import IGBlueprint.Lib.N78_MvsLow
import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N78_Mzo
import IGBlueprint.Lib.N78_MzlTop

/-!
# Node 78.1, `JoinBackStep`, 9: the end

`held_bit`: the landing of the held seed line with gap zero is one Borel condition on its ray. `Fine`: the null set of the fields. `back_one`: two fields. **`joinBackStep`**: `FactF → JoinBackStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Myu (Ln)
open IGBlueprint.Lib.N78_Muf (Moves)

attribute [-instance] IGBlueprint.curveTopology

open IGBlueprint.Lib.N78_Mzi IGBlueprint.Lib.N78_Gpz in
/-- **The landing with gap zero is one Borel condition on the ray.** -/
theorem held_bit {k : ℝ} (hk : flowing k) (w : Word) {z : ℂ} (hz : z ∈ H) (θ : ℝ) :
    ∃ A : Set Ray, MeasurableSet A ∧ ∀ᵐ h ∂w.field k, (∃ y, GapLands z (seedLine k w z θ h) y) ↔ seedLine k w z θ h ∈ A := by
  have hb := N7_1H.stepsOf_valid k w
  have e : seedLine k w z θ = halfRay k θ (N7_1H.stepsOf k w) z := N78_Myu.line_ray hz
  have hv := N43_2Fin.version (θ := θ) hk hb hz
  have hY := measurable_zland z
  have hZ : Measurable fun γ : Ray => (γ, z, realPt (zland z γ)) :=
    measurable_id.prodMk (measurable_const.prodMk (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp hY)))
  have hL := hZ (measurableSet_landsQ fun i => exhauster (around hWin z) i)
  have h1 : MeasurableSet {γ : Ray | LandsQ (fun i => exhauster (around hWin z) i) γ z (realPt (zland z γ)) ∧
      ((0 < zland z γ ∧ zIdx z 0 γ) ∨ (zland z γ < 0 ∧ zIdx z 1 γ))} :=
    N78_Bon.meas_and hL (((measurableSet_lt measurable_const hY).inter (measurableSet_zidx z 0)).union ((measurableSet_lt hY measurable_const).inter (measurableSet_zidx z 1)))
  refine ⟨_, h1, ?_⟩
  rw [e, ← N43_2Fin.law_stepsOf]
  filter_upwards [ae_of_ae_map hv.1.aemeasurable (half_nice hk hb hz θ)] with h ⟨hn, hr⟩
  set γ := halfRay k θ (N7_1H.stepsOf k w) z h
  have hl := fun w => lands_iff (V := fun i => exhauster (around hWin z) i) (u := z) (fun _ => rfl) (fun i => (hr i).1) w
  refine ⟨fun ⟨y, a1, a2, a3⟩ => ?_, fun ⟨a1, a2⟩ => ?_⟩
  · have a4 := lands_pos hn a2
    have a5 := zland_eq hn a4
    show LandsQ _ γ z (realPt (zland z γ)) ∧ ((0 < zland z γ ∧ _) ∨ (zland z γ < 0 ∧ _))
    rw [a5]
    refine ⟨(hl _).1 a2, ?_⟩
    have a6 := (zidx_iff hz hn a4 _).1 a3
    rcases lt_or_gt_of_ne a1 with b1 | b1
    · rw [ite_eq_right (not_lt.2 b1.le)] at a6; exact .inr ⟨b1, a6⟩
    · rw [ite_eq_left b1] at a6; exact .inl ⟨b1, a6⟩
  · have a4 := (hl _).2 a1
    have a5 := zidx_iff hz hn (lands_pos hn a4)
    rcases a2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨_, b1.ne', a4, by rw [ite_eq_left b1]; exact (a5 _).2 b2⟩
    · exact ⟨_, b1.ne, a4, by rw [ite_eq_right (not_lt.2 b1.le)]; exact (a5 _).2 b2⟩

theorem line_aem {k : ℝ} (hk : flowing k) {w : Word} {z : ℂ} (hz : z ∈ H) {θ : ℝ} : AEMeasurable (seedLine k w z θ) (w.field k) := by
  rw [N78_Myu.line_ray hz]
  exact (N43_2Fin.version (θ := θ) hk (N7_1H.stepsOf_valid k w) hz).1.aemeasurable

/-- What holds for almost every field, for one pair. -/
structure Fine (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (Cn : HField → Curve) (h : HField) : Prop where
  fld : Fld (zM e j x) (seedCurve p.q (movingWord p j) (zM e j x) 0 h) (lineAt p j h)
  good : N5_3Fin.Good (lineAt p j h)
  cont : Merged (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h) →
    AgreeToBank (afterEnd (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h)) (Cn h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h)
  held : Ln (zH e j x) (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h)
  land : ∀ y : ℝ, GapLands (zH e j x) (heldRay p e j x h) y → (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h).run 1 = realPt y

theorem fine_ae {p : PairParameters} (hp : p.good) {e : Exp} {j : Bool} {x : DirectedPair} (hs : SameLens e j (pr x j)) {Cn : HField → Curve}
    (hCn : Continued' p j (e.side j) (zM e j x) (zH e j x) Cn) : ∀ᵐ h ∂(movingWord p j).field p.q, Fine p e j x Cn h := by
  have zm : zM e j x ∈ H := point_mem hs.1
  have zh : zH e j x ∈ H := point_mem hs.2.1
  have hw := N78_Mpk.moving_legal hp j
  filter_upwards [hCn.2.1, N78_Myu.ae_ln (θ := 0) hp.1 zm, N78_Myu.ae_ln (θ := turn p j (e.side j)) hp.1 zh, N78_Mzl.ae_sees_line hp.1 hw, N78_Mom.ae_chordX hp.1 hw,
    N7_4Fin.ae_line ⟨hp.1.1, hp.1.2.le⟩ (N78_Mst.moving_ready p hp j), N78_Mvs.ae_off hp.1 hw zm, N78_Mco.seed_finish (θ := 0) hp.1 zm,
    N78_Mzo.ae_fin (θ := turn p j (e.side j)) hp.1 zh] with h a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨⟨a2, a8, a4, a5.2.1, a6, a7⟩, ⟨a5.1, a6.zero, a5.2.1, a5.2.2⟩, a1, a3, a9⟩

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x x₁ : DirectedPair} {γ₁ : Ray × Ray} {h₁ h₂ : HField} {Cn : HField → Curve} {S : Stop}

/-- What is used of the set of trials. -/
def Gd (p : PairParameters) (δ : Decor) (e : Exp) (j : Bool) : Set (DirectedPair × (Ray × Ray)) :=
  {y | Base e y.1 y.2 → DecorGood p e δ y.1 y.2 ∧ δ e (line e y.1 y.2 false, line e y.1 y.2 true) = Datum.trueDec p e (line e y.1 y.2 false, line e y.1 y.2 true)} ∩ N78_Myu.Ord j

/-- **Two fields.** -/
theorem back_one (hs : SameLens e j (pr x j)) (hx : N78_Mze.junk.finish ∉ (pr x j).trace ∨ N78_Mze.junk.finish = pt 0 ∨ N78_Mze.junk.finish = pole)
    (F₁ : Fine p e j x Cn h₁) (F₂ : Fine p e j x Cn h₂)
    (eL : seedCurve p.q (movingWord p j) (zM e j x) 0 h₁ = seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (eC : Cn h₁ = Cn h₂)
    (eH : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁ = seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂)
    (eB : HeldLands p e j x h₁ ↔ HeldLands p e j x h₂) (hS : S.good)
    (hF : ∀ t₁ t₂ s₁ s₂ : ℝ, Comes (lineAt p j h₁) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) t₁ s₁ → Comes (lineAt p j h₂) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) t₂ s₂ →
      (∀ s ∈ uIcc s₁ s₂, (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂).run s ∈ half ∧
        (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂).times ((seedCurve p.q (movingWord p j) (zM e j x) 0 h₂).run s) = {s}) →
      OneSide (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (lineAt p j h₁) (lineAt p j h₂) s₁ s₂ t₁ t₂ → RunsOn (lineAt p j h₁) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) s₁ →
        RunsOn (lineAt p j h₂) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) s₂ ∧ (onRight (lineAt p j h₂) (zM e j x) ↔ onRight (lineAt p j h₁) (zM e j x)))
    (hb : both p e j x h₁) (W : Witness p e δ u D j (Gd p δ e j) x h₁ x₁ γ₁) (hc : Comes2 p e j x S (obs e δ x₁ γ₁) h₂) : both p e j x h₂ ∧ Sides p e j x h₂ := by
  have hB : Base e x₁ γ₁ := W.2.1.1
  obtain ⟨w0, w1⟩ := W.1
  obtain ⟨hG, hδ⟩ := w0 hB
  have hM : Moves (pr x j) (pr x₁ (!j)) := W.2.2.1 ▸ (show Moves (pr x₁ j) (pr x₁ (!j)) from w1)
  have hO : SeedM.Good (N78_Muf.ta j x₁) := N78_Muf.Moves.lifts w1
  have f₁ := F₁.fld
  have c₁ := F₁.cont
  have hJ : N78_Myu.Joined (lineAt p j h₁) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₁) := hb.1
  rw [eL] at f₁ c₁ hJ
  rw [eC] at c₁
  have hC := c₁ (N78_Myu.Joined.merged F₁.good.1 hJ)
  obtain ⟨t₁, t₂, s₁, s₂, k1, k2, k3, k4, k5, k6⟩ := two_arrivals W hM hG hO hδ hs eL f₁ F₂.fld hJ hC hS hc.1 hc.2
  have hR1 : RunsOn (lineAt p j h₁) (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) s₁ := by have h := hJ; unfold N78_Myu.Joined at h; rwa [k5] at h
  obtain ⟨r1, r2⟩ := hF t₁ t₂ s₁ s₂ k1 k2 k3 k4 hR1
  have hju := N78_Mze.aux_junk hB (W.2.2.1 ▸ hx)
  obtain ⟨y, hy⟩ := eB.1 hb.2
  refine ⟨⟨joined_back F₁.good.1 f₁.one F₂.good.1 hJ k5 hC F₂.cont k2 (fun s hs' => (k3 s hs').2) r1, y, hy⟩, ?_⟩
  exact sides_back W hM hs hju eL f₁ hJ eH F₂.held hy.1 (F₂.land y hy) F₁.good F₂.good k6 (tail_sub F₁.good.1 f₁.one F₂.good.1 hJ hC F₂.cont k2 r1) r2

/-- **The junction comes back**, from `FactF`. -/
theorem joinBackStep (hF : FactF) : JoinBackStep := by
  intro p P hp hP u _ δ _ _ ht e D j
  refine ⟨Gd p δ e j, N78_Mxy.conull_inter (fun T => ?_) (N78_Mzl.ord_conull hP e j), ?_⟩
  · filter_upwards [goodOn_of_pieces p P hp hP δ ht P rfl e T, ht P rfl e T] with ω a b hB
    exact ⟨a hB, b hB⟩
  filter_upwards [N78_Mze.junk_off hp hP j] with x hx hs Cn hCn S hS k₀
  have zm : zM e j x ∈ H := point_mem hs.1
  have zh : zH e j x ∈ H := point_mem hs.2.1
  obtain ⟨φ₀, N₀, m₀, n₀, c₀⟩ := hF p hp j _ zm
  have a₁ := N78_Myu.limit_aem (w := movingWord p j) (θ := 0) hp.1 zm
  have a₂ := N78_Myu.limit_aem (w := movingWord p j) (θ := turn p j (e.side j)) hp.1 zh
  have b₁ := ae_of_ae_map (line_aem hp.1 zm) a₁.ae_eq_mk
  have b₂ := ae_of_ae_map (line_aem hp.1 zh) a₂.ae_eq_mk
  obtain ⟨A, hA, b₃⟩ := held_bit hp.1 (movingWord p j) zh (turn p j (e.side j))
  let f : Three × Curve → ((ℕ → Bool) × Curve) × (Curve × Curve) × Prop := fun r => ((φ₀ r.1.1, a₁.mk _ r.1.1), (r.1.2.1, a₂.mk _ r.1.2.2), r.1.2.2 ∈ A)
  have hr1 : Measurable fun r : Three × Curve => r.1.1 := measurable_fst.comp measurable_fst
  have hr2 : Measurable fun r : Three × Curve => r.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hr3 : Measurable fun r : Three × Curve => r.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hf : Measurable f := ((m₀.comp hr1).prodMk (a₁.measurable_mk.comp hr1)).prodMk
    ((hr2.prodMk (a₂.measurable_mk.comp hr3)).prodMk (measurable_mem.2 hA |>.comp hr3))
  refine ⟨fun r => MeasurableSpace.mapNatBool _ (f r), {h | h ∈ N₀ ∧ Fine p e j x Cn h ∧ _ ∧ _ ∧ _}, (MeasurableSpace.measurable_mapNatBool _).comp hf,
    n₀.and ((fine_ae hp hs hCn).and (b₁.and (b₂.and b₃))), ?_⟩
  rintro h₁ ⟨d₁, d₂, d₃, d₄, d₅⟩ h₂ ⟨e₁, e₂, e₃, e₄, e₅⟩ hφ hb x₁ γ₁ hw hc
  have hq := MeasurableSpace.injective_mapNatBool _ hφ
  have q1 : φ₀ (seedLine p.q (movingWord p j) (zM e j x) 0 h₁) = φ₀ (seedLine p.q (movingWord p j) (zM e j x) 0 h₂) := congrArg (fun r => r.1.1) hq
  have q2 : a₁.mk _ (seedLine p.q (movingWord p j) (zM e j x) 0 h₁) = a₁.mk _ (seedLine p.q (movingWord p j) (zM e j x) 0 h₂) := congrArg (fun r => r.1.2) hq
  have q3 : Cn h₁ = Cn h₂ := congrArg (fun r => r.2.1.1) hq
  have q4 : a₂.mk _ (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁) = a₂.mk _ (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂) :=
    congrArg (fun r => r.2.1.2) hq
  have q5 : (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁ ∈ A) = (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂ ∈ A) := congrArg (fun r => r.2.2) hq
  have eL : seedCurve p.q (movingWord p j) (zM e j x) 0 h₁ = seedCurve p.q (movingWord p j) (zM e j x) 0 h₂ := d₃.trans (q2.trans e₃.symm)
  exact back_one hs hx d₂ e₂ eL q3 (d₄.trans (q4.trans e₄.symm)) (d₅.trans ((iff_of_eq q5).trans e₅.symm)) hS
    (fun t₁ t₂ s₁ s₂ => c₀ h₁ d₁ h₂ e₁ q1 eL t₁ t₂ s₁ s₂) hb hw.1 hc

end IGBlueprint.Lib.N78_Mzr
