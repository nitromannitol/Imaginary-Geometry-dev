import IGBlueprint.Lib.N47_2FinPieMea
import IGBlueprint.Lib.N63_1FinSbc
import IGBlueprint.Lib.N60_1FinRun

/-!
# Node 63.1: curves whose interior stretches are stretches of given curves

`Cvd X Ψ R`: each stretch of `X` in the open half-plane is carried by `Ψ` to a stretch of one of the curves `R i`. `cvd_of_fol`: from the
property `Fol` of node 47.2. `Cvd.push`: a further chart. `Cvd.pre`: longer curves. `null_cvd`: measurability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (map_ofFun part_of mem0 mem1 aff_mem)
open IGBlueprint.Lib.N47_2Fin.Pie (Fol stdAe_id)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)

local notation "𝕀" => unitInterval

variable {ι ι' : Type} {X : Curve} {Ψ : SphereMap} {R : ι → Curve}

/-- The interior stretches of `X` are carried by `Ψ` into the curves `R i`. -/
def Cvd (X : Curve) (Ψ : SphereMap) (R : ι → Curve) : Prop :=
  ∀ r u v : ℚ, (0 : ℝ) < r → (r : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 → X.run '' Icc (r : ℝ) v ⊆ half →
    ∃ i, ((X.part u v).map Ψ).subarc (R i)

theorem subarc_part {c d : Curve} {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q') (hq' : q' ≤ 1) (h : c.subarc (d.part q q')) : c.subarc d := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  obtain ⟨κ, -, -, ks, -, kmo, hk⟩ := sub_clock d q q'
  obtain ⟨a, ha, rfl⟩ := ks hx
  obtain ⟨b, hb, hb'⟩ := ks ⟨hx.1.trans hy.1, hy.2⟩
  have hd : 0 ≤ q' - q := by linarith
  by_cases hab : a ≤ b
  · refine ⟨q + (q' - q) * a, ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩, q + (q' - q) * b,
      ⟨by nlinarith [mul_le_mul_of_nonneg_left hab hd], by nlinarith [hb.2]⟩, ?_⟩
    rw [← hk a b ha.1 hab hb.2, hb']
  · have h1 : κ a = y := le_antisymm hy.1 (hb' ▸ kmo hb ha (not_le.1 hab).le)
    refine ⟨q + (q' - q) * a, ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩, q + (q' - q) * a,
      ⟨le_rfl, by nlinarith [ha.2]⟩, ?_⟩
    rw [← hk a a ha.1 le_rfl ha.2, h1]

theorem subarc_trans {a b c : Curve} (h1 : a.subarc b) (h2 : b.subarc c) : a.subarc c := by
  obtain ⟨p, hp, q, hq, rfl⟩ := h2
  exact subarc_part hp.1 hq.1 hq.2 h1

/-- **From the property `Fol`** of a function whose normalized curve is `X`. -/
theorem cvd_of_fol {γ : ℝ → Sph} (hγ : ContinuousOn γ 𝕀) (hΨ : ContinuousOn Ψ (γ '' 𝕀)) (hF : Fol (Ψ '' half) (Ψ ∘ γ) R) :
    Cvd (Curve.ofFun γ) Ψ R := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨σ, hσ⟩ := exists_clocked hγ
  have hr1 : (r : ℝ) < 1 := h2.trans (h3.trans h4)
  obtain ⟨a, ha, ea⟩ := hσ.surj (show (r : ℝ) ∈ 𝕀 from ⟨h1.le, hr1.le⟩)
  obtain ⟨b, hb, eb⟩ := hσ.surj (show (u : ℝ) ∈ 𝕀 from ⟨(h1.trans h2).le, (h3.trans h4).le⟩)
  obtain ⟨c, hc, ec⟩ := hσ.surj (show (v : ℝ) ∈ 𝕀 from ⟨((h1.trans h2).trans h3).le, h4.le⟩)
  have hlt : ∀ {x y}, x ∈ 𝕀 → y ∈ 𝕀 → σ x < σ y → x < y := fun hx hy e => not_le.1 fun e' => e.not_ge (hσ.mono hy hx e')
  have hab : a < b := hlt ha hb (by rw [ea, eb]; exact h2)
  have hbc : b < c := hlt hb hc (by rw [eb, ec]; exact h3)
  have ha0 : 0 < a := hlt mem0 ha (by rw [hσ.zero, ea]; exact h1)
  have hc1 : c < 1 := hlt hc mem1 (by rw [hσ.one, ec]; exact h4)
  have hsub : ∀ {x y}, x ∈ 𝕀 → y ∈ 𝕀 → Icc x y ⊆ 𝕀 := fun hx hy => Icc_subset_Icc hx.1 hy.2
  obtain ⟨i, t, ht, v', hv', q, q', a1, a2, a3, a4, -⟩ := hF a b c ha0 hab hbc hc1 (by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hsub ha hc hx
    refine ⟨γ x, h5 ⟨σ x, ⟨?_, ?_⟩, hσ.run x hx'⟩, rfl⟩
    · rw [← ea]; exact hσ.mono ha hx' hx.1
    · rw [← ec]; exact hσ.mono hx' hc hx.2)
  refine ⟨i, subarc_part a1 a2 a3 ?_⟩
  rw [← a4]
  have mt : t ∈ 𝕀 := ⟨(ha0.trans ht.1).le, (ht.2.trans (hbc.trans hc1)).le⟩
  have mv' : v' ∈ 𝕀 := ⟨hc.1.trans hv'.1, hv'.2⟩
  have htv : t < v' := (ht.2.trans hbc).trans_le hv'.1
  -- the stretch of `X`
  have e1 : (Curve.ofFun γ).part u v = Curve.ofFun fun s => γ (b + (c - b) * s) := by
    rw [← eb, ← ec]
    exact part_of hbc.le (hσ.cont.mono (hsub hb hc)) (hσ.mono.mono (hsub hb hc)) fun x hx => hσ.run x (hsub hb hc hx)
  have m1 : ∀ s ∈ 𝕀, b + (c - b) * s ∈ 𝕀 := fun s hs => hsub hb hc (aff_mem hbc.le hs)
  have m2 : ∀ s ∈ 𝕀, t + (v' - t) * s ∈ 𝕀 := fun s hs => hsub mt mv' (aff_mem htv.le hs)
  have e2 : ((Curve.ofFun γ).part u v).map Ψ = Curve.ofFun fun s => Ψ (γ (b + (c - b) * s)) := by
    rw [e1]
    exact map_ofFun (F := fun s => γ (b + (c - b) * s)) (hγ.comp (by fun_prop) m1)
      (hΨ.mono (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, m1 s hs, rfl⟩))
  rw [e2]
  have hΨγ : ContinuousOn (Ψ ∘ γ) 𝕀 := hΨ.comp hγ fun x hx => ⟨x, hx, rfl⟩
  have c2 : ContinuousOn (fun s : ℝ => t + (v' - t) * s) 𝕀 := by fun_prop
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => (Ψ ∘ γ) (t + (v' - t) * s)) (hΨγ.comp c2 m2)
  have hd : 0 < v' - t := by linarith
  have m3 : ∀ s ∈ 𝕀, (b + (c - b) * s - t) / (v' - t) ∈ 𝕀 := fun s hs => by
    have := aff_mem hbc.le hs
    exact ⟨div_nonneg (by linarith [this.1, ht.2]) hd.le, (div_le_one hd).2 (by linarith [this.2, hv'.1])⟩
  have c3 : ContinuousOn (fun s : ℝ => (b + (c - b) * s - t) / (v' - t)) 𝕀 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).div_const _).continuousOn
  refine N60_1Fin.subarc_of_clock (τ := fun s => κ ((b + (c - b) * s - t) / (v' - t))) (fun s hs => hκ.maps (m3 s hs))
    (hκ.cont.comp c3 m3) (fun x hx y hy hxy => hκ.mono (m3 x hx) (m3 y hy) ?_) fun s hs => ?_
  · refine div_le_div_of_nonneg_right ?_ hd.le
    nlinarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ c - b by linarith)]
  · rw [hκ.run _ (m3 s hs)]
    show Ψ (γ _) = Ψ (γ _)
    rw [mul_div_cancel₀ _ hd.ne']
    congr 2; ring

/-- **Longer curves.** -/
theorem Cvd.pre {R' : ι' → Curve} (h : Cvd X Ψ R) (hR : ∀ i, ∃ i', (R i).subarc (R' i')) : Cvd X Ψ R' := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨i, hi⟩ := h r u v h1 h2 h3 h4 h5
  obtain ⟨i', hi'⟩ := hR i
  exact ⟨i', subarc_trans hi hi'⟩

theorem subarc_of_prefix {a b : Curve} (h : a.Prefix b) : a.subarc b := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨0, mem0, t, ht, rfl⟩

/-- **A further chart.** -/
theorem Cvd.push {φ : SphereMap} (h : Cvd X Ψ R) (hX : X.trace ⊆ closure half) (hΨ : ContinuousOn Ψ (closure half))
    (hm : MapsTo Ψ (closure half) (closure half)) (hφ : ContinuousOn φ (closure half)) (hR : ∀ i, (R i).trace ⊆ closure half) :
    Cvd X (φ ∘ Ψ) fun i => (R i).map φ := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨i, hi⟩ := h r u v h1 h2 h3 h4 h5
  refine ⟨i, ?_⟩
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  have ht : (X.part u v).trace ⊆ closure half := by
    rw [N15_1.trace_part X (h1.trans h2).le h3.le h4.le]
    exact (image_mono (Icc_subset_Icc (h1.trans h2).le h4.le)).trans hX
  rw [← N17_2Chart.map_map hc hc ht hΨ hm hφ]
  exact N60_1Fin.subarc_map hi (hφ.mono (hR i))

/-- **Another chart with the same values.** -/
theorem Cvd.congr {Ψ' : SphereMap} (h : Cvd X Ψ R) (hX : X.trace ⊆ closure half) (e : EqOn Ψ Ψ' (closure half)) : Cvd X Ψ' R := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨i, hi⟩ := h r u v h1 h2 h3 h4 h5
  refine ⟨i, ?_⟩
  have ht : (X.part u v).trace ⊆ closure half := by
    rw [N15_1.trace_part X (h1.trans h2).le h3.le h4.le]
    exact (image_mono (Icc_subset_Icc (h1.trans h2).le h4.le)).trans hX
  rwa [← N17_2Chart.map_congr ht e]

/-! ### Measurability -/

theorem null_subarc (μ : Measure (Curve × Curve)) [IsFiniteMeasure μ] : NullMeasurableSet {z | z.1.subarc z.2} μ := by
  have h1 : NullMeasurableSet {z : Curve × Curve | ∃ w : ℝ × ℝ, (0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1) ∧ z.2.part w.1 w.2 = z.1} μ := by
    refine N27_1Fin.proj_null (stdAe_id μ) (R := {y : (Curve × Curve) × (ℝ × ℝ) | (0 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2 ∧ y.2.2 ≤ 1) ∧
      y.1.2.part y.2.1 y.2.2 = y.1.1}) ?_
    have c1 : Measurable fun y : (Curve × Curve) × (ℝ × ℝ) => y.1.1 := by fun_prop
    have c2 : Measurable fun y : (Curve × Curve) × (ℝ × ℝ) => y.1.2 := by fun_prop
    have t1 : Measurable fun y : (Curve × Curve) × (ℝ × ℝ) => y.2.1 := by fun_prop
    have t2 : Measurable fun y : (Curve × Curve) × (ℝ × ℝ) => y.2.2 := by fun_prop
    exact ((measurableSet_le measurable_const t1).inter ((measurableSet_le t1 t2).inter (measurableSet_le t2 measurable_const))).inter
      (measurableSet_eq_fun (CurveMeas.measurable_part.comp (c2.prodMk (t1.prodMk t2))) c1)
  convert h1 using 1
  ext z
  constructor
  · rintro ⟨p, hp, q, hq, e⟩; exact ⟨(p, q), ⟨hp.1, hq.1, hq.2⟩, e⟩
  · rintro ⟨w, ⟨a1, a2, a3⟩, e⟩; exact ⟨w.1, ⟨a1, a2.trans a3⟩, w.2, ⟨a2, a3⟩, e⟩

/-- **The property is null measurable.** -/
theorem null_cvd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Countable ι] {Y : Ω → Curve} {Φ : Ω → SphereMap}
    {S : Ω → ι → Curve} (hY : AEMeasurable Y P) (hΦ : ∀ u v : ℚ, (0 : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 →
      AEMeasurable (fun x => ((Y x).part u v).map (Φ x)) P) (hS : ∀ i, AEMeasurable (fun x => S x i) P) :
    NullMeasurableSet {x | Cvd (Y x) (Φ x) (S x)} P := by
  have e : {x | Cvd (Y x) (Φ x) (S x)} = ⋂ r : ℚ, ⋂ u : ℚ, ⋂ v : ℚ, {x | (0 : ℝ) < r → (r : ℝ) < u → (u : ℝ) < v → (v : ℝ) < 1 →
      (Y x).run '' Icc (r : ℝ) v ⊆ half → ∃ i, (((Y x).part u v).map (Φ x)).subarc (S x i)} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq]; rfl
  rw [e]
  refine NullMeasurableSet.iInter fun r => NullMeasurableSet.iInter fun u => NullMeasurableSet.iInter fun v => ?_
  by_cases h : (0 : ℝ) < r ∧ (r : ℝ) < u ∧ (u : ℝ) < v ∧ (v : ℝ) < 1
  swap
  · convert (MeasurableSet.univ (α := Ω)).nullMeasurableSet using 1
    exact eq_univ_of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have n1 : NullMeasurableSet (Y ⁻¹' {c : Curve | c.run '' Icc (r : ℝ) v ⊆ half}) P :=
    hY.nullMeasurable (N43_4Fin.measurable_in_half r v h1.le (h2.trans h3).le h4.le)
  have n3 : NullMeasurableSet (⋃ i, (fun x => (((Y x).part u v).map (Φ x), S x i)) ⁻¹' {z | z.1.subarc z.2}) P :=
    NullMeasurableSet.iUnion fun i => N27_5Cnl.null_preimage ((hΦ u v (h1.trans h2) h3 h4).prodMk (hS i)) fun μ _ => null_subarc μ
  convert n1.compl.union n3 using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion]
  constructor
  · intro h
    by_cases h5 : (Y x).run '' Icc (r : ℝ) v ⊆ half
    · exact Or.inr (h h1 h2 h3 h4 h5)
    · exact Or.inl h5
  · rintro (h | h) - - - - h5
    · exact absurd h5 h
    · exact h

end IGBlueprint.Lib.N63_1Fin
