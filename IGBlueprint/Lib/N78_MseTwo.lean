import IGBlueprint.Lib.N78_MseOne

/-!
# Node 78.1, the Markov step: `one_side`, the difference of the two joint means at an exit through one set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)

variable {q : ℝ} {w : Word} {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω}

theorem pull_prod {P : Measure HField} [SFinite W] {p : HField → Prop} {p' : Ω → Prop} (h : ∀ᵐ x ∂P, p x) (h' : ∀ᵐ x ∂W, p' x) :
    ∀ᵐ z ∂P.prod W, p z.1 ∧ p' z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h')

/-- The fluctuations of the first record. -/
theorem fst_fluct {c C : ℝ} (hc : 0 < c) (hc1 : c < 1) (hG : GreenAt c C) (hF : FluctStep) (hq : flowing q) {Y : Type} [MeasurableSpace Y]
    {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField} (mF : Measurable F) (k : Kern (w.field q) F S T)
    (hA : ∀ᵐ h ∂w.field q, N78_Mco.Attached (S (F h))) {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ}
    (hx : ∀ ω, Z 0 ω = x₀) (hxH : x₀ ∈ H) {l : ℕ → ℕ} (t : Tendsto l atTop atTop) {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {η : Ξ → HField} {ξ : Ξ → Ω} (mη : Measurable η) (mξ : Measurable ξ)
    (hmap : Q.map (fun x => (η x, ξ x)) = (w.field q).prod W) :
    let U := fun j => H \ S j
    let f := fl F T (plc Z U l) (rad c U (plc Z U l)) (evt Ω x₀ U l)
    (∀ n, MemLp (fun x => f n (η x, ξ x)) 2 Q ∧ ∫ x, f n (η x, ξ x) ^ 2 ∂Q ≤ C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * f n (η x, ξ x) ∂Q) atTop (𝓝 0) := by
  intro U f
  have hW : IsProbabilityMeasure W := hZ.isProbabilityMeasure
  have zm : ∀ t, Measurable (Z t) := fun t => (hZ.measurable t).mono (𝓕.le t) le_rfl
  have mU : Measurable fun x : Y × ℂ => gauge (U x.1) x.2 := gauge_meas k.sets
  have my : ∀ n, Measurable (plc Z U l n) := fun n => lev_exit_meas mU zm hZ.continuous _
  have mr : ∀ n, Measurable (rad c U (plc Z U l) n) := fun n => ((measurable_room k.sets).comp (measurable_fst.prodMk (my n))).const_mul c
  have mB : ∀ n, MeasurableSet (evt Ω x₀ U l n) := fun n => lev_event mU (y := fun _ => x₀) measurable_const _
  have hfin : ∀ᵐ ω ∂W, exitTime H (Z · ω) ≠ ⊤ := (hZ.ae_exitTime_H_lt_top hx hxH).mono fun ω h => h.ne
  refine rec_fluct hG hF hq mF k mη mξ hmap my mr mB ((pull_prod (k.isOpen.and hA) hfin).mono ?_)
  rintro z ⟨⟨o, a⟩, hf⟩
  obtain ⟨p1, p2⟩ := plc_good hc hc1 o sdiff_subset (hZ.continuous z.2) (hx z.2) hf t
  exact ⟨o, a, p1, fun n hn => ⟨(p2 n hn).1, (p2 n hn).2, le_rfl⟩⟩

/-- The fluctuations of the joint record. -/
theorem snd_fluct {c C : ℝ} (hc : 0 < c) (hG : GreenAt c C) (hF : FluctStep) (hq : flowing q) {J : Type} [MeasurableSpace J]
    {G : HField → J} {s₁ s₂ : J → Set ℂ} {M : HField → HField} (mG : Measurable G) (k : Kern (w.field q) G (fun j => s₁ j ∪ s₂ j) M)
    (m₁ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (s₁ y) O}) (m₂ : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (s₂ y) O})
    (h₁ : ∀ᵐ h ∂w.field q, IsOpen (H \ s₁ (G h)) ∧ N78_Mco.Attached (s₁ (G h))) (h₂ : ∀ᵐ h ∂w.field q, IsOpen (H \ s₂ (G h)) ∧ N78_Mco.Attached (s₂ (G h)))
    {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ}
    (hx : ∀ ω, Z 0 ω = x₀) (hxH : x₀ ∈ H) {l l' : ℕ → ℕ} {m : ℕ} (hl : ∀ n, l' n ≤ l n + m) (t : Tendsto l atTop atTop) (t' : Tendsto l' atTop atTop)
    (hcm : c ≤ (1 / 2 : ℝ) ^ (m + 1)) {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] {η : Ξ → HField} {ξ : Ξ → Ω} (mη : Measurable η) (mξ : Measurable ξ)
    (hmap : Q.map (fun x => (η x, ξ x)) = (w.field q).prod W) :
    let U := fun j => H \ s₁ j
    let V := fun j => H \ s₂ j
    let f := fl G M (plc₂ Z U V l l') (rad c U (plc₂ Z U V l l')) (evt₂ Z x₀ U V l l')
    (∀ n, MemLp (fun x => f n (η x, ξ x)) 2 Q ∧ ∫ x, f n (η x, ξ x) ^ 2 ∂Q ≤ C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * f n (η x, ξ x) ∂Q) atTop (𝓝 0) := by
  intro U V f
  have hW : IsProbabilityMeasure W := hZ.isProbabilityMeasure
  have zm : ∀ t, Measurable (Z t) := fun t => (hZ.measurable t).mono (𝓕.le t) le_rfl
  have mU : Measurable fun x : J × ℂ => gauge (U x.1) x.2 := gauge_meas m₁
  have mV : Measurable fun x : J × ℂ => gauge (V x.1) x.2 := gauge_meas m₂
  have my : ∀ n, Measurable (plc₂ Z U V l l' n) := fun n => lev_exit_meas₂ mU mV zm hZ.continuous _ _
  have mr : ∀ n, Measurable (rad c U (plc₂ Z U V l l') n) := fun n => ((measurable_room m₁).comp (measurable_fst.prodMk (my n))).const_mul c
  have mB : ∀ n, MeasurableSet (evt₂ Z x₀ U V l l' n) := fun n =>
    ((lev_event mU (y := fun _ => x₀) measurable_const _).inter (lev_event mV (y := fun _ => x₀) measurable_const _)).inter (lev_event mU (my n) _).compl
  have hfin : ∀ᵐ ω ∂W, exitTime H (Z · ω) ≠ ⊤ := (hZ.ae_exitTime_H_lt_top hx hxH).mono fun ω h => h.ne
  refine rec_fluct hG hF hq mG k mη mξ hmap my mr mB ((pull_prod (h₁.and h₂) hfin).mono ?_)
  rintro z ⟨⟨⟨o, a⟩, o', a'⟩, hf⟩
  have e : H \ (s₁ (G z.1) ∪ s₂ (G z.1)) = U (G z.1) ∩ V (G z.1) := sdiff_inter_sdiff.symm
  obtain ⟨p1, p2⟩ := plc₂_good hc hcm o sdiff_subset o' sdiff_subset (hZ.continuous z.2) (hx z.2) hf hl t t'
  have hA : Att (H \ (s₁ (G z.1) ∪ s₂ (G z.1))) := Attached.union a a'
  rw [e] at hA ⊢
  exact ⟨o.inter o', hA, p1, fun n hn => p2 n hn.1 hn.2⟩

theorem fl_val {Y : Type} {F : HField → Y} {T : HField → HField} {y : ℕ → Y × Ω → ℂ} {r : ℕ → Y × Ω → ℝ} {B : ℕ → Set (Y × Ω)} {n : ℕ} {h : HField}
    {ω : Ω} (hB : (F h, ω) ∈ B n) {y' : ℂ} {r' : ℝ} (hy : y n (F h, ω) = y') (hr : r n (F h, ω) = r') :
    fl F T y r B n (h, ω) = h (tst y' r') - T h (tst y' r') := by
  subst hy hr
  exact indicator_of_mem (s := {z : HField × Ω | (F z.1, z.2) ∈ B n}) (a := (h, ω)) hB _

/-- **The four fluctuations are the difference** of the joint means. -/
theorem four_val {c : ℝ} (hc : 0 < c) {Y J : Type} {F : HField → Y} {S : Y → Set ℂ} {T M : HField → HField} {G : HField → J} {s₁ s₂ : J → Set ℂ}
    (e : ∀ h, s₁ (G h) = S (F h)) {Z : ℝ≥0 → Ω → ℂ} {x₀ : ℂ} {l l' : ℕ → ℕ} {m : ℕ} (hl : ∀ n, l' n ≤ l n + m) (hcm : c ≤ (1 / 2 : ℝ) ^ (m + 1))
    {a b : HField} {ω : Ω} (hγ : Continuous (Z · ω)) (hx : Z 0 ω = x₀) (hf : exitTime H (Z · ω) ≠ ⊤) (o : IsOpen (H \ S (F a))) (o' : IsOpen (H \ s₂ (G a)))
    (ab₁ : H \ S (F a) = H \ S (F b)) (ab₂ : H \ s₂ (G a) = H \ s₂ (G b)) (hT : T a = T b)
    (ha : HarmonicDist (M a) (H \ (s₁ (G a) ∪ s₂ (G a)))) (hb : HarmonicDist (M b) (H \ (s₁ (G b) ∪ s₂ (G b)))) {v : HField × ℂ → ℝ}
    (hv : ∀ (T : HField) (A : Set ℂ), IsOpen A → A ⊆ points hWin → HarmonicDist T A →
      Harmonic A (fun z => v (T, z)) ∧ Represents T A (fun z => v (T, z))) (n : ℕ) :
    let U := fun j => H \ S j
    let U' := fun j => H \ s₁ j
    let V := fun j => H \ s₂ j
    let f := fl F T (plc Z U l) (rad c U (plc Z U l)) (evt Ω x₀ U l)
    let g := fl G M (plc₂ Z U' V l l') (rad c U' (plc₂ Z U' V l l')) (evt₂ Z x₀ U' V l l')
    let y := exitPoint (lev (H \ S (F a)) (l n) ∩ lev (H \ s₂ (G a)) (l' n)) (Z · ω)
    x₀ ∈ lev (H \ S (F a)) (l n) ∩ lev (H \ s₂ (G a)) (l' n) → y ∉ lev (H \ S (F a)) (l n) →
      v (M a, y) - v (M b, y) = f n (a, ω) - g n (a, ω) - (f n (b, ω) - g n (b, ω)) := by
  intro U U' V f g y h0 hy
  set U₁ := H \ S (F a) with hU₁
  set U₂ := H \ s₂ (G a) with hU₂
  have ea : H \ s₁ (G a) = U₁ := by rw [e]
  have eb : H \ s₁ (G b) = U₁ := by rw [e, ab₁]
  have hs : lev U₁ (l n) ∩ lev U₂ (l' n) ⊆ U₁ ∩ U₂ := inter_subset_inter (lev_sub o sdiff_subset _) (lev_sub o' sdiff_subset _)
  have hfA : exitTime (lev U₁ (l n) ∩ lev U₂ (l' n)) (Z · ω) ≠ ⊤ := fin_of hf ((hs.trans inter_subset_left).trans sdiff_subset)
  obtain ⟨b1, b2⟩ := side_ball (hl n) hc hcm hγ (show Z 0 ω ∈ _ by rw [hx]; exact h0) hfA hy
  have hy1 : exitPoint (lev U₁ (l n)) (Z · ω) = y := exitPoint_eq inter_subset_left hfA hy
  set r := c * room U₁ y with hr
  have oA : IsOpen (U₁ ∩ U₂) := o.inter o'
  have sA : U₁ ∩ U₂ ⊆ H := inter_subset_left.trans sdiff_subset
  rw [← sdiff_inter_sdiff, ea] at ha
  rw [← sdiff_inter_sdiff, eb, ← ab₂] at hb
  have va : M a (tst y r) = v (M a, y) := tst_apply oA sA (hv _ _ oA sA ha).1 (hv _ _ oA sA ha).2 b1 b2
  have vb : M b (tst y r) = v (M b, y) := tst_apply oA sA (hv _ _ oA sA hb).1 (hv _ _ oA sA hb).2 b1 b2
  have f1 : f n (a, ω) = a (tst y r) - T a (tst y r) := fl_val h0.1 hy1 (by show c * room U₁ (exitPoint (lev U₁ (l n)) (Z · ω)) = r; rw [hy1])
  have p2 : plc Z U l n (F b, ω) = y := by
    show exitPoint (lev (H \ S (F b)) (l n)) (Z · ω) = y
    rw [← ab₁]; exact hy1
  have f2 : f n (b, ω) = b (tst y r) - T b (tst y r) := fl_val (show x₀ ∈ lev (H \ S (F b)) (l n) by rw [← ab₁]; exact h0.1) p2 (by
    show c * room (H \ S (F b)) (plc Z U l n (F b, ω)) = r
    rw [p2, ← ab₁])
  have p3 : plc₂ Z U' V l l' n (G a, ω) = y := by
    show exitPoint (lev (H \ s₁ (G a)) (l n) ∩ lev (H \ s₂ (G a)) (l' n)) (Z · ω) = y
    rw [ea]
  have p4 : plc₂ Z U' V l l' n (G b, ω) = y := by
    show exitPoint (lev (H \ s₁ (G b)) (l n) ∩ lev (H \ s₂ (G b)) (l' n)) (Z · ω) = y
    rw [eb, ← ab₂]
  have g1 : g n (a, ω) = a (tst y r) - M a (tst y r) := fl_val (B := evt₂ Z x₀ U' V l l') ⟨⟨show x₀ ∈ lev (H \ s₁ (G a)) (l n) by rw [ea]; exact h0.1, h0.2⟩,
    show plc₂ Z U' V l l' n (G a, ω) ∉ lev (H \ s₁ (G a)) (l n) by rw [p3, ea]; exact hy⟩ p3 (by
    show c * room (H \ s₁ (G a)) (plc₂ Z U' V l l' n (G a, ω)) = r
    rw [p3, ea])
  have g2 : g n (b, ω) = b (tst y r) - M b (tst y r) := fl_val (B := evt₂ Z x₀ U' V l l') ⟨⟨show x₀ ∈ lev (H \ s₁ (G b)) (l n) by rw [eb]; exact h0.1,
    show x₀ ∈ lev (H \ s₂ (G b)) (l' n) by rw [← ab₂]; exact h0.2⟩,
    show plc₂ Z U' V l l' n (G b, ω) ∉ lev (H \ s₁ (G b)) (l n) by rw [p4, eb]; exact hy⟩ p4 (by
    show c * room (H \ s₁ (G b)) (plc₂ Z U' V l l' n (G b, ω)) = r
    rw [p4, eb])
  rw [f1, f2, g1, g2, ← va, ← vb, hT]
  ring

end IGBlueprint.Lib.N78_Mse
