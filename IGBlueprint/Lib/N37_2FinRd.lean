import IGBlueprint.Lib.N30_4FinCutAsm
import IGBlueprint.Lib.N28_4FinNode

/-!
# Node 37.2: a stopped conical ray is read from the field near it

`version`: node 28.3 for every good seed. `turnread`, `read_any`, `cutAny`: the statements `exists_turnread`, `read_other`,
`cutRead` of node 30.4 for a seed whose plane ray is a function of the field, so also for conical sources. The proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N27_3K8 N30_4FinCut

/-- **Node 28.3 for a good seed.** -/
theorem version {p : Seed} (hp : p.good) (hq : p.q < 4) : ∃ F, PlaneVersion p F := by
  have hk : flowing p.q := ⟨hp.1, hq⟩
  have hl : 0 < lam p.q := N4_3.lam_pos hk.1
  have h1 : fullTurn * chi p.q = (4 - p.q) * lam p.q := (N28_3.four_sub_mul_lam hk.1).symm
  have hπ : 0 < fullTurn := by unfold fullTurn; positivity
  have h2 : p = Seed.flow p.q ((p.ρ - 2 + p.q) * lam p.q / fullTurn) p.b := by
    obtain ⟨q, ρ, b⟩ := p
    show _ = (⟨q, 2 - q + fullTurn * ((ρ - 2 + q) * lam q / fullTurn) / lam q, b⟩ : Seed)
    congr 1
    dsimp only at hl
    field_simp
    ring
  have h3 : -chi p.q < (p.ρ - 2 + p.q) * lam p.q / fullTurn := by
    rw [lt_div_iff₀ hπ]
    have := mul_pos (show 0 < p.ρ + 2 by linarith [hp.2]) hl
    nlinarith
  have h := (N28_4Fin.n28_3_of IGBlueprint.n27_5 IGBlueprint.n28_2 p.q _ p.b hk h3).2.2.2.1
  rw [← h2] at h
  exact h

variable {k : ℝ} {V O : Window}

/-- **The plane ray up to an exit is read from the field near it**, with its integer. -/
theorem turnread {p : Seed} (hp : p.good) (hver : ∃ F, PlaneVersion p F) (h0 : (0 : ℂ) ∈ points V) (hc : IsConnected (points V))
    (hVO : insideCompactly V O) :
    ∃ G : Fld O → PlaneRay, Measurable G ∧ (∀ f (l : ℤ), G (shift f (l * p.r)) = (G f).addIndex l) ∧
      RefAe p V O fun f a => a = G f := by
  obtain ⟨F, hF⟩ := hver
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  have hOne : (points O).Nonempty := ⟨0, hVO.2 (subset_closure h0)⟩
  have hprob : IsProbabilityMeasure (entrance p) := (pres hp).1
  have hE := entLaws_of h21 hp
  let h : PlanePair p → PlaneField := fun y => y.2.rep
  have hh : Measurable h := (N21_2.measurable_rep hr).comp measurable_snd
  have hred : ∀ y : PlanePair p, reduceField p.r (h y) = y.2 := fun y =>
    (N25_2Pin.rep_spec (V := ⊤) ⟨0, trivial⟩ hr y.2).1
  have hl : (entrance p).map h = (Background.plane p.r).law := by
    rw [N28_3.plane_background_law hp, ← N24_5.Closed.map_snd_entrance hp,
      Measure.map_map (N21_2.measurable_rep hr) measurable_snd]
    rfl
  -- the aligned sample on the space of the pairs
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated ∧ Continuous y.1.X := by
    have h2 := (N24_5.planeLaw_rayLaw hp).2.1
    rw [← N24_5.Closed.map_fst_entrance hp] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with y h3 using ⟨h3.1, h3.2.1⟩
  obtain ⟨S, hS, hSe⟩ := N29_2.exists_measurable_alignedSequence hp (fun y : PlanePair p => y.1) h measurable_fst hh hgen
  have hal : ∀ᵐ y ∂entrance p, ∃ i : ℤ, (y.1.addIndex i).aligned p (moveField ⊤ 0 0 (h y)) ∧
      S y = (y.1.addIndex i).sequence := by
    filter_upwards [N28_4Fin.ae_entrance_aligned hp, hSe] with y ⟨i, hi⟩ h2
    exact ⟨i, by rw [moveField_zero]; exact hi, h2 i hi⟩
  have hlaw : HasLawOn (entrance p) (fun y => (y.1, reduceField p.r (moveField ⊤ 0 0 (h y)))) (entrance p) := by
    have e1 : (fun y : PlanePair p => (y.1, reduceField p.r (moveField ⊤ 0 0 (h y)))) = id := funext fun y => by
      rw [moveField_zero, hred]; rfl
    rw [e1]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  let D := fdPlane hr hh hl
  have h0O : (0 : ℂ) ∈ points O := hVO.2 (subset_closure h0)
  obtain ⟨W, hW⟩ := exists_wins h0O
  let κ : Fld O → ℤ := fun f => ⌊f (unitTest O) / p.r⌋
  have hκ : Measurable κ := Int.measurable_floor.comp ((LQGMetric.measurable_distOn_apply _).div_const _)
  obtain ⟨A, -, hA1, hA2, hA3⟩ := rayLoc_plane hp hE.pres hE.full hE.ray D hS.aemeasurable hlaw hal h0O hW
    (N := fun y => -κ (restrictField O (h y))) (fun y => N25_2Pin.pin_turns hOne hr _)
  have hsee : sees (Background.plane p.r) h O ≤ observed h := D.le O le_top
  -- the local events are known from the field
  have hAk : ∀ j, A j ≤ Com (sees (Background.plane p.r) h O) (entrance p) := fun j => by
    refine known_of_loc hsee hh.comap_le (hA1 j) fun B hB => ?_
    have hBm := (hA1 j).1 B hB
    let ι : PlaneField → PlanePair p := fun g => (F (reduceField p.r g), reduceField p.r g)
    have hι : Measurable ι := (hF.1.comp (N21_2.measurable_reduce p.r)).prodMk (N21_2.measurable_reduce p.r)
    refine ⟨h ⁻¹' (ι ⁻¹' B), ⟨_, hι hBm, rfl⟩, ?_⟩
    filter_upwards [hF.2] with y hy
    have h3 : ι (h y) = y := by
      show (F (reduceField p.r (h y)), reduceField p.r (h y)) = y
      rw [hred, hy]
    show y ∈ B ↔ ι (h y) ∈ B
    rw [h3]
  have hrg : ∀ᵐ y ∂entrance p, Rg p ⊤ (S y) := by
    filter_upwards [hal, hE.full] with y ⟨i, _, hi⟩ hy
    rw [hi]; exact rg_plane hy i
  obtain ⟨j, hj⟩ := hW.cover (closure (points V)) hVO.1 hc.closure (subset_closure h0) fun w hw => by
    rw [add_zero]; exact hVO.2 hw
  have hWj : insideCompactly (W j) ⊤ := ⟨hW.cpt j, subset_univ _⟩
  have hVt : insideCompactly V ⊤ := ⟨hVO.1, subset_univ _⟩
  let C : PlanePair p → RayPath := fun y =>
    rayCode ((Ray.stop ⊤ V (S y)).addIndex (-κ (restrictField O (h y))))
  have hCk : Measurable[Com (sees (Background.plane p.r) h O) (entrance p)] C := by
    refine measurable_com_congr (g := fun y => rayCode (cutRay V ((Ray.stop ⊤ (W j) (S y)).addIndex
      (-κ (restrictField O (h y)))))) ?_ ?_
    · filter_upwards [hrg] with y hy
      have h3 := (hy.adm_stop (hW.zero j) hWj).good
      rw [cutRay_eq (N26_1Fin.good_addIndex h3 _), N25_1Fin.exitRay_addIndex,
        hy.stop_stop h0 hWj (subset_closure.trans hj)]
    · exact (measurable_rayCode.comp (measurable_cutRay V)).comp
        ((hA3 j).mono (com_le_com (sup_le (hAk j) le_com)) le_rfl)
  have hCm : AEMeasurable C (entrance p) := by
    obtain ⟨T, hT, hTe⟩ := aemeasurable_stop hrg h0 hVt
    refine ⟨fun y => rayCode ((T (S y)).addIndex (-κ (restrictField O (h y)))), ?_, hTe.mono fun y hy => ?_⟩
    · exact measurable_rayCode.comp (measurable_addIndexP.comp
        ((hκ.comp ((N25_2.measurable_restrictField le_top).comp hh)).neg.prodMk (hT.comp hS)))
    · show rayCode _ = rayCode _
      rw [hy]
  obtain ⟨G₁, hG₁, hGe⟩ := exists_code hCm hCk
  have hpin := N25_2Pin.measurable_pin_turns hOne hr
  let G : Fld O → PlaneRay := fun f => (rayDecode (G₁ ((Gauge.turns p.r).pin f))).addIndex (κ f)
  have hturn : ∀ f (l : ℤ), G (shift f (l * p.r)) = (G f).addIndex l := fun f l => by
    have h3 : κ (shift f (l * p.r)) = κ f + l := by
      show ⌊shift f (l * p.r) (unitTest O) / p.r⌋ = ⌊f (unitTest O) / p.r⌋ + l
      rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hOne, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne',
        Int.floor_add_intCast]
    show (rayDecode (G₁ ((Gauge.turns p.r).pin (shift f (l * p.r))))).addIndex (κ (shift f (l * p.r))) = _
    rw [N25_2Pin.pin_turns_shift hOne hr, h3, ← addIndex_addIndex]
  refine ⟨G, measurable_addIndexP.comp (hκ.prodMk (measurable_rayDecode.comp (hG₁.comp hpin))), hturn, ?_⟩
  intro M n h3
  filter_upwards [align_idx hp (pres hp) h3, hal, hE.full, hrg, hGe] with y y1 ⟨i, y2, y3⟩ y4 y5 y6 l
  have e1 : i = idx M n y := by
    have := y1 i 0 (by
      rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
      rwa [moveField_zero] at y2)
    rwa [add_zero] at this
  have e2 : Ray.stop ⊤ V (S y) = (y.1.addIndex i).exitRay V := by
    have := stop_plane y4 i 0 h0 hVO.1
    rw [addIndex_zero', add_zero] at this
    rw [y3, this]; rfl
  have e3 : G (restrictField O (h y)) = Ray.stop ⊤ V (S y) := by
    show (rayDecode (G₁ ((Gauge.turns p.r).pin (restrictField O (h y))))).addIndex _ = _
    have h4 : G₁ ((Gauge.turns p.r).pin (restrictField O (h y))) = C y := y6
    rw [h4]
    show (rayDecode (rayCode _)).addIndex _ = _
    rw [rayDecode_rayCode (N26_1Fin.good_addIndex (y5.adm_stop h0 hVt).good _), addIndex_addIndex, neg_add_cancel,
      addIndex_zero']
  show _ = G (shift (restrictField O (h y)) (l * p.r))
  rw [hturn, e3, e2, ← N25_1Fin.exitRay_addIndex, addIndex_addIndex, e1]

/-! ### Every ray -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A ray up to an exit is read from the field near it**, also after a common turn. -/
theorem read_any {p : Seed} (hp : p.good) (hver : ∃ F, PlaneVersion p F) {b : Background} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hb : b.fits p) (hs : RaySample b p P z θ h γ) (hO : O ≤ b.U)
    (h0 : (0 : ℂ) ∈ points V) (hc : IsConnected (points V)) (hV : IsCompact (closure (points V)))
    (hVO : ∀ w ∈ closure (points V), w + z ∈ points O) :
    ∃ T : Fld O → PlaneRay, Measurable T ∧ ∀ᵐ x ∂P, ∀ N : ℤ,
      T (restrictField O (shift (h x) (N * p.r))) =
        (Ray.stop (around b.U z) V (γ x)).addIndex N := by
  have hK := isCompact_shut (z := z) hV
  have hKO : shut z V ⊆ points O := by rintro _ ⟨w, hw, rfl⟩; exact hVO w hw
  obtain ⟨B, hB, hKB, hBO, hBc⟩ := exists_open_between_and_isCompact_closure hK O.isOpen hKO
  let O' : Window := ⟨B, hB⟩
  have hO'O : O' ≤ O := subset_closure.trans hBO
  have hO'U : O' ≤ b.U := hO'O.trans hO
  have hin : insideCompactly V (around O' z) := ⟨hV, fun w hw => mem_around.2 (hKB ⟨w, hw, rfl⟩)⟩
  have hOb : Ob b z V O' :=
    ⟨by show z ∈ B; simpa using hKB ⟨0, subset_closure h0, rfl⟩, h0, hc, hin, hBc, hBO.trans hO⟩
  obtain ⟨G, hG, hGt, hGr⟩ := turnread hp hver h0 hc hin
  refine ⟨fun f => G (moveField (around O' z) z (θ * p.σ) (restrictField O' f)),
    hG.comp ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp (N25_2.measurable_restrictField hO'O)), ?_⟩
  filter_upwards [upper hp hb hs hOb hGr] with x hx N
  have e1 : ∀ g : Fld b.U, restrictField O' (restrictField O g) = restrictField O' g := fun g =>
    N28_2Fin.restrict_restrict hO'O hO g
  show G (moveField _ z _ (restrictField O' (restrictField O _))) = _
  rw [e1, ← seen_eq hO'U, seen_shift hO'U, hGt, ← hx]

end IGBlueprint.Lib.N37_2Fin
