import IGBlueprint.Lib.N40_4FinOgr
import IGBlueprint.Lib.N40_4FinOlw
import IGBlueprint.Lib.N40_4FinChn

/-!
# Node 40.4: the field of the own state

`turn_legal`: the outgoing word of a fitted state is legal at an angle which is strictly between the walls. `own_gff`: the law of the
turned own field. `fd_own`: the plane field through the chart of the gap and the zipping map is the turned own field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf Fit Geo turnW turnW_ordered turnW_marks turnW_heights cum_heights cum_right exists_generic ray_ne)
open IGBlueprint.Lib.N42_4Fin (sta sta_succ Fair live_step cta)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ}

/-- The readings of the outgoing word exceed `-2` if the readings of the steps do. -/
theorem fit_low (hk : flowing k) (h : Fit k b u f q w l) {i : BoundaryTurn} (hi : i ∈ u)
    (ha : ∀ s : Side, ∀ x ∈ s.ray, x ∉ b.changes → -2 < b.reading k i.θ s x) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    -2 < (turnW k w (i.θ - l)).cum s |x| := by
  obtain ⟨S, hS, h1⟩ := h.vis
  obtain ⟨S', hS', h2⟩ := h.flank
  obtain ⟨x', hx', -, hn, he⟩ := exists_generic (turnW k w (i.θ - l)) hx
    (((hS.union hS').union (N7_1H.finite_marks w)).union
      (h.geo.finite_vis b.changes.finite_toSet))
  have hm : x' ∉ (turnW k w (i.θ - l)).marks := by
    rw [turnW_marks]
    exact fun h' => hn (Or.inl (Or.inr h'))
  rw [← he, cum_heights hk.1 (turnW_ordered h.ord _) hx' hm, turnW_heights hk.1 _ _ (ray_ne hx')]
  by_cases hq : f (realPt x') ∈ q.trace
  · have h3 := h2 s x' hx' (fun h' => hn (Or.inl (Or.inl (Or.inr h')))) hq i hi
    have h4 : -2 < avoid k := by unfold avoid; linarith [hk.1]
    exact h4.trans_le h3
  · rcases h.geo.bd s x' hx' with h3 | ⟨y, hy, h3⟩
    · exact absurd h3 hq
    · rw [h3] at hq
      have h4 := h1 s x' hx' (fun h' => hn (Or.inl (Or.inl (Or.inl h')))) y h3 hq
      have h5 := ha s y hy fun h' => hn (Or.inr ⟨⟨s, hx'⟩, y, h', h3, hq⟩)
      unfold Steps.reading at h5
      rw [← h4] at h5
      have h6 : w.heights k x' - l * chi k + i.θ * chi k = w.heights k x' + (i.θ - l) * chi k := by ring
      rwa [h6] at h5

theorem gap_low (hk : flowing k) {θ : ℝ} (hθ : θ ∈ strictAngles) (s : Side) {x : ℝ} (hx : x ∈ s.ray) : -2 < (gapHeights k).reading k θ s x := by
  obtain ⟨h1, h2⟩ := hθ
  have hl : 0 < lam k := N42_1Fin.lam_pos hk.1
  have hc : 0 < chi k := by
    have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
    unfold chi QuantumZipper.chiC
    rw [sub_pos, div_lt_div_iff₀ two_pos h1, h2]
    linarith [hk.2]
  have h3 := N7_3Fin.lp_lam hk.1
  cases s
  · have hx' : x < 0 := N29_7Fin.mem_ray.2.1 hx
    show -2 < -1 + -1 * ((if x < 0 then lp k else -lp k) - π * chi k + θ * chi k) / lam k
    rw [ite_eq_left hx']
    have e : -1 + -1 * (lp k - π * chi k + θ * chi k) / lam k = (3 * π / 2 - θ) * chi k / lam k - 2 := by
      field_simp
      linear_combination (-1 : ℝ) * h3
    have : 0 < (3 * π / 2 - θ) * chi k / lam k := div_pos (mul_pos (by linarith) hc) hl
    rw [e]; linarith
  · have hx' : 0 < x := N29_7Fin.mem_ray.1.1 hx
    show -2 < -1 + 1 * ((if x < 0 then lp k else -lp k) - π * chi k + θ * chi k) / lam k
    rw [ite_eq_right (not_lt.2 hx'.le)]
    have e : -1 + 1 * (-lp k - π * chi k + θ * chi k) / lam k = (θ - π / 2) * chi k / lam k - 2 := by
      field_simp
      linear_combination (-1 : ℝ) * h3
    have : 0 < (θ - π / 2) * chi k / lam k := div_pos (mul_pos (by linarith) hc) hl
    rw [e]; linarith

theorem fit_legal (hk : flowing k) (h : Fit k (gapHeights k) u f q w l) {i : BoundaryTurn} (hi : i ∈ u) (hθ : i.θ ∈ strictAngles) :
    (turnW k w (i.θ - l)).legal := by
  refine ⟨turnW_ordered h.ord _, fun s r hr => ?_⟩
  obtain ⟨r', h1, h2⟩ := ((cum_right (turnW k w (i.θ - l)) s r).and self_mem_nhdsWithin).exists
  have h3 : 0 < r' := hr.trans_lt h2
  have h4 : s.sign * (s.sign * r') = r' := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have h5 : s.sign * r' ∈ s.ray := by show 0 < s.sign * (s.sign * r'); rwa [h4]
  have h6 := fit_low hk h hi (fun s x hx _ => gap_low hk hθ s hx) h5
  rwa [N42_1Fin.abs_ray h5, h4, h1] at h6

variable {ps : ℕ → Switch} {m : ℕ} {κ : Measure HField} {c : SwitchState}

/-- **The outgoing word is legal.** -/
theorem Ofb.legal (hk : flowing k) (O : Ofb k ps m κ c) (hθ : (ps m).1 ∈ strictAngles) : (c.turn k (ps m).1).legal := by
  obtain ⟨u, ⟨i, hi, e⟩, h⟩ := O.fit
  have := fit_legal hk h hi (by rw [e]; exact hθ)
  rwa [e] at this

theorem gff_of_field {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {f : Ω → HField} (hf : Measurable f) (q : ℝ) (w : Word)
    (h : κ.map f = w.field q) : GFF κ f (w.mean q) := by
  have hZ : GFF (w.field q) id (w.mean q) := N25_2.gff_gffLaw N4_1.hWin_adm' (N7_1F.locInt_mean q w)
  have hκ : IsProbabilityMeasure κ := by
    have h1 := hZ.1
    have h2 : κ.map f univ = 1 := by rw [h]; exact h1.measure_univ
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at h2
    exact ⟨h2⟩
  refine N26_1Fin.gff_of_char N4_1.hWin_adm' (N7_1F.locInt_mean q w) hf fun ψ => ?_
  rw [← N26_1Fin.gff_char N4_1.hWin_adm' hZ ψ, ← h]
  exact (integral_map hf.aemeasurable (N21_2.continuous_cis.measurable.comp
    (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable).symm

/-- The chart and the field of the own state. -/
theorem own_ow {g : HField} (hF : Fair k ps g) (hd : (sta k ps g m).done = false) :
    ∀ j ≤ m, Ow k g (sta k ps g j) (acc k ps g j).1 (acc k ps g j).2 := by
  intro j
  induction j with
  | zero => exact fun _ => Ow.start k _ g
  | succ j ih =>
    intro hj
    have l := live_le hj hd
    have hs := hF.sound (live_prev l)
    rw [sta_succ] at l
    obtain ⟨hr, hl, e, -⟩ := live_step hs l
    have g1 := (hs.2 hr).ok
    have e1 : (ct k ps g j : ℝ≥0∞) < (sd k ps g j).life := by
      show ((cta k (sta k ps g j) (ps j)).toNNReal : ℝ≥0∞) < _
      rwa [ENNReal.coe_toNNReal hl.ne_top]
    have a5 : sta k ps g (j + 1) = N40_1Fin.cut (sta k ps g j) k (ps j) := by rw [sta_succ]; exact e
    exact (ih (Nat.le_of_succ_le hj)).cut g1.reg e1.le (by rw [a5]; rfl) (by rw [a5]; rfl)

/-- **The law of the turned own field.** -/
theorem Ofb.turned {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → HField} (hk : flowing k)
    (hY : AEMeasurable Y μ) (O : Ofb k ps m (μ.map Y) c) {Φ : HField → HField} (hΦ : Measurable Φ)
    (h0 : ∀ᵐ g ∂μ.map Y, (sta k ps g m).h = Φ g) {F : Ω → HField} (hF : Measurable F)
    (he : ∀ x, F x = shift (Φ (Y x)) ((ps m).1 * chi k)) : GFF μ F ((c.turn k (ps m).1).mean k) := by
  have h1 : (μ.map Y).map (fun g => shift (Φ g) (c.last * chi k)) = c.w.field k := by
    rw [← O.law]; exact Measure.map_congr (h0.mono fun g hg => by simp only [hg])
  have hs : ∀ (g : HField) (a b : ℝ), shift (shift g a) b = shift g (a + b) := fun g a b =>
    DFunLike.ext _ _ fun φ => by simp only [N25_2Pin.shift_apply]; ring
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have h4 := N42_1Fin.map_turn hk.1 ((N42_1Fin.measurable_shift (c.last * chi k)).comp hΦ) h1 ((ps m).1 - c.last)
  have h5 : (fun g => shift (shift (Φ g) (c.last * chi k)) (((ps m).1 - c.last) * chi k)) = fun g => shift (Φ g) ((ps m).1 * chi k) := by
    funext g; rw [hs]; congr 1; ring
  have h6 : (μ.map Y).map (fun g => shift (Φ g) ((ps m).1 * chi k)) = (turnW k c.w ((ps m).1 - c.last)).field k := by rw [← h5]; exact h4
  have hm : Measurable fun g => shift (Φ g) ((ps m).1 * chi k) := (N42_1Fin.measurable_shift _).comp hΦ
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hY] at h6
  refine gff_of_field hF k _ ?_
  rw [show F = (fun g => shift (Φ g) ((ps m).1 * chi k)) ∘ Y from funext he]
  exact h6

/-- **The plane field through the chart of the gap and the zipping map.** -/
theorem fd_own {p : Seed} {S : Set ℂ} {l : Lens} (C : Cell S l.liftMap l.argument) {G : ℂ → ℂ} (hG : Conf G) {B : ℂ → ℝ} (hB : ContinuousOn B H)
    (θ : ℝ) (h : PlaneField) : fd p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) θ h =
      shift (pullAdd hWin G (fun z => chi p.q * B z) (l.field p 0 h)) (θ * chi p.q) := by
  obtain ⟨hd, hb, -, -⟩ := C.chart
  have h1 := N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (V := hWin) (W := hWin) (f := pr l.liftMap) (g := G) hd hb.injOn
    (fun _ _ => by rw [N29_1.points_top]; trivial) (C.cor_cont p 0) hG.hol hG.inj hG.maps (b := fun z => chi p.q * B z) (continuousOn_const.mul hB) h
  have hs : shift h 0 = h := DFunLike.ext _ _ fun φ => by rw [N25_2Pin.shift_apply]; ring
  have h2 := N21_2Fin.pullAdd_shift (U := (⊤ : Window)) (V := hWin) (f := pr l.liftMap ∘ G) (hd.comp hG.hol hG.maps) (hb.injOn.comp hG.inj hG.maps)
    (fun _ _ => by rw [N29_1.points_top]; trivial) (g := fun z => cor p l.liftMap l.argument 0 (G z) + chi p.q * B z)
    (g' := cor p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) θ)
    (((C.cor_cont p 0).comp hG.hol.continuousOn hG.maps).add (continuousOn_const.mul hB)) 0 (-(θ * chi p.q)) (fun z _ => by
      show θ * chi p.q - (p.A + chi p.q) * _ - _ - chi p.q * (l.argument (G z) - B z) =
        0 * chi p.q - (p.A + chi p.q) * _ - _ - chi p.q * l.argument (G z) + chi p.q * B z - -(θ * chi p.q)
      ring) h
  rw [hs, zero_sub, neg_neg] at h2
  exact h2.trans (congrArg (fun g => shift g (θ * chi p.q)) h1.symm)

end IGBlueprint.Lib.N40_4Fin
