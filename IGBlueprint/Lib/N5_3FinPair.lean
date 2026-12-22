import IGBlueprint.Lib.N5_3FinHold
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N3_2Disintegrate
import IGBlueprint.Lib.N14_2Null

/-! The law of the two paths. Yu's identity between the two orders of sampling gives a joint law
with both conditional laws. The kernels are only a.e. probabilities; their measurability is a
consequence of the identity between the orders. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint

section Orders
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {L : X → Measure Y} {M : Y → Measure X}

/-- The lower integrals of the two orders are additive, hence the first kernel is measurable. -/
theorem ae_eval (hl : ∀ᵐ x ∂P, IsProbabilityMeasure (L x)) (hm : ∀ᵐ y ∂Q, IsProbabilityMeasure (M y))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, L x B ∂P = ∫⁻ y in B, M y A ∂Q)
    {B : Set Y} (hB : MeasurableSet B) : ∃ g : X → ℝ≥0∞, Measurable g ∧ g =ᵐ[P] fun x => L x B := by
  have hu (B : Set Y) (hB : MeasurableSet B) : ∫⁻ x, L x B ∂P = Q B := by
    have e := h univ B .univ hB
    rw [setLIntegral_univ] at e
    rw [e, lintegral_congr_ae (g := fun _ => 1) (ae_restrict_of_ae (hm.mono fun y hy => ?_)),
      setLIntegral_one]
    exact hy.measure_univ
  obtain ⟨g, hg, hgl, hge⟩ := exists_measurable_le_lintegral_eq P fun x => L x B
  obtain ⟨g', hg', hgl', hge'⟩ := exists_measurable_le_lintegral_eq P fun x => L x Bᶜ
  have hs : ∫⁻ x, g x + g' x ∂P = 1 := by
    rw [lintegral_add_left hg, ← hge, ← hge', hu B hB, hu _ hB.compl, measure_add_measure_compl hB,
      measure_univ]
  have h1 : (fun x => g x + g' x) ≤ᵐ[P] fun _ => 1 := by
    filter_upwards [hl] with x hx
    refine (add_le_add (hgl x) (hgl' x)).trans ?_
    show L x B + L x Bᶜ ≤ 1
    rw [measure_add_measure_compl hB, measure_univ]
  have h2 := ae_eq_of_ae_le_of_lintegral_le h1 (by rw [hs]; exact ENNReal.one_ne_top)
    aemeasurable_const (by rw [hs]; simp)
  refine ⟨g, hg, ?_⟩
  filter_upwards [h2, hl] with x hx hx'
  refine le_antisymm (hgl x) ?_
  have hb : L x Bᶜ ≠ ∞ := measure_ne_top _ _
  have : L x B + L x Bᶜ ≤ g x + L x Bᶜ := by
    rw [measure_add_measure_compl hB, measure_univ, ← hx]
    exact add_le_add_right (hgl' x) _
  exact (ENNReal.add_le_add_iff_right hb).1 this

theorem exists_kernel [StandardBorelSpace Y] [Nonempty Y] (hl : ∀ᵐ x ∂P, IsProbabilityMeasure (L x))
    (hm : ∀ᵐ y ∂Q, IsProbabilityMeasure (M y))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, L x B ∂P = ∫⁻ y in B, M y A ∂Q) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂P, κ x = L x := by
  choose g hg hge using fun n => ae_eval hl hm h (AeFactor.measurableSet_piGen (Y := Y) n)
  have hN : ∀ᵐ x ∂P, (∀ n, g n x = L x (AeFactor.piGen Y n)) ∧ IsProbabilityMeasure (L x) :=
    (ae_all_iff.2 hge).and hl
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  let y₀ : Y := Classical.arbitrary Y
  let κ : X → Measure Y := fun x => if x ∈ N then Measure.dirac y₀ else L x
  have hx {x : X} (hx : x ∉ N) := not_not.1 (notMem_subset hN1 hx)
  have hp (x : X) : IsProbabilityMeasure (κ x) := by
    by_cases h : x ∈ N
    · simp only [κ, ite_eq_left h]; infer_instance
    · simp only [κ, ite_eq_right h]; exact (hx h).2
  have hκ : Measurable κ := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure AeFactor.generateFrom_piGen
      AeFactor.isPiSystem_piGen ?_
    rintro _ ⟨n, rfl⟩
    have e : (fun x => κ x (AeFactor.piGen Y n)) =
        fun x => if x ∈ N then Measure.dirac y₀ (AeFactor.piGen Y n) else g n x := by
      funext x
      by_cases h : x ∈ N
      · simp only [κ, ite_eq_left h]
      · simp only [κ, ite_eq_right h, (hx h).1 n]
    rw [e]
    exact Measurable.ite hN2 measurable_const (hg n)
  refine ⟨⟨κ, hκ⟩, ⟨hp⟩, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hN3] with x hx
  exact ite_eq_right hx

/-- **A joint law from the two orders of sampling.** -/
theorem exists_joint [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (hl : ∀ᵐ x ∂P, IsProbabilityMeasure (L x)) (hm : ∀ᵐ y ∂Q, IsProbabilityMeasure (M y))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, L x B ∂P = ∫⁻ y in B, M y A ∂Q) :
    ∃ (J : Measure (X × Y)) (κ : Kernel X Y) (η : Kernel Y X), IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      J = P ⊗ₘ κ ∧ J.map Prod.swap = Q ⊗ₘ η ∧ (∀ᵐ x ∂P, κ x = L x) ∧ ∀ᵐ y ∂Q, η y = M y := by
  obtain ⟨κ, hκ, he⟩ := exists_kernel hl hm h
  obtain ⟨η, hη, he'⟩ := exists_kernel hm hl fun B A hB hA => (h A B hA hB).symm
  refine ⟨P ⊗ₘ κ, κ, η, hκ, hη, rfl, ?_, he, he'⟩
  have hJ' : IsProbabilityMeasure ((P ⊗ₘ κ).map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {B A} hB hA => ?_
  rw [Measure.map_apply measurable_swap (hB.prod hA), Measure.compProd_apply_prod hB hA,
    show Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B from Set.preimage_swap_prod _ _,
    Measure.compProd_apply_prod hA hB]
  have e1 : ∫⁻ x in A, κ x B ∂P = ∫⁻ x in A, L x B ∂P :=
    lintegral_congr_ae (ae_restrict_of_ae (he.mono fun x hx => by simp only [hx]))
  have e2 : ∫⁻ y in B, η y A ∂Q = ∫⁻ y in B, M y A ∂Q :=
    lintegral_congr_ae (ae_restrict_of_ae (he'.mono fun x hx => by simp only [hx]))
  rw [e1, e2, h A B hA hB]

end Orders

/-- The joint law of a pair of curves with both conditional resampling laws. -/
structure PairLaw (k : ℝ) (w₁ w₂ : Word) (σ : Side) (b : ℝ) (J : Measure (Curve × Curve)) : Prop where
  one : ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ J = chordal k w₁ ⊗ₘ κ ∧
    ∀ᵐ c ∂chordal k w₁, HolderLaw k w₂ σ b c (κ c)
  two : ∃ η : Kernel Curve Curve, IsMarkovKernel η ∧ J.map Prod.swap = chordal k w₂ ⊗ₘ η ∧
    ∀ᵐ y ∂chordal k w₂, HolderLaw k w₁ σ.opp b y (η y)

/-- A chord of a legal word is good and avoids the rationals off the origin. -/
theorem ae_ready {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (σ : Side) :
    ∀ᵐ c ∂chordal k w, Good c ∧ Thin σ ∅ c := by
  have h (q : ℚ) : ∀ᵐ c ∂chordal k w, 0 < q → realPt (σ.sign * q) ∉ c.trace := by
    by_cases hq : 0 < q
    · have hx : σ.sign * (q : ℝ) ≠ 0 :=
        mul_ne_zero (by cases σ <;> simp [Side.sign]) (by exact_mod_cast hq.ne')
      exact (N14_2.ordinary_polar hk hw hx).mono fun c hc _ => hc
    · exact Eventually.of_forall fun c hc => absurd hc hq
  filter_upwards [legal_good hk hw, ae_all_iff.2 h] with c hc hq
  exact ⟨hc, fun q hq' _ => hq q (by exact_mod_cast hq')⟩

theorem exists_holder {k : ℝ} (hk : ordinary k) {w v : Word} (hw : w.legal) (hv : v.legal) {b : ℝ}
    (hb : -2 < b) (σ : Side) :
    ∀ᵐ c ∂chordal k w, HolderLaw k v σ b c (holderDraw k v σ b c) :=
  (ae_ready hk hw σ).mono fun _ hc =>
    Classical.epsilon_spec ⟨_, resample_holder hk hc.1 hv hb finite_empty hc.2⟩

/-- Yu's Proposition 2.1 in its exact form. -/
def YuStatement : Prop := ∀ (k ρ : ℝ) (_ : flowing k) (w : Word) (_ : w.ordered)
    (_ : w.left.Pairwise (fun a b => b.1 < a.1)) (_ : w.right.Pairwise (fun a b => a.1 < b.1))
    (αL αR : ℝ → ℝ) (_ : -2 < ρ)
    (_ : ∀ s r, 0 ≤ r → -2 < w.cum s r) (_ : ∀ s r, 0 ≤ r → -2 < (YuWays.tildeWord w ρ).cum s r)
    (A B : Set Curve) (_ : MeasurableSet A) (_ : MeasurableSet B),
    YuWays.firstWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B ∧
      YuWays.secondWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B

theorem yu_rectangle (H : YuStatement) {k ρ : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hl : w.left.Pairwise (fun a b => b.1 < a.1)) (hr : w.right.Pairwise (fun a b => a.1 < b.1))
    (hρ : -2 < ρ) (ht : (YuWays.tildeWord w ρ).legal)
    {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw k (YuWays.tildeWord w ρ) .right ρ c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (YuWays.tildeWord w ρ) := by
  obtain ⟨h₁,h₂⟩ := H k ρ hk w hw.1 hl hr (fun _ => 0) (fun _ => 0) hρ hw.2 ht.2 A B hA hB
  simpa [YuWays.firstWay,YuWays.secondWay,N3_2.zero_factor] using h₁.trans h₂.symm

/-- What is used of Yu's proposition: for zero powers, the two orders of sampling the pair of curves
give the same measure of every rectangle. -/
def PairStatement : Prop := ∀ (k ρ : ℝ) (_ : flowing k) (w : Word) (_ : w.legal)
    (_ : w.left.Pairwise (fun a b => b.1 < a.1)) (_ : w.right.Pairwise (fun a b => a.1 < b.1))
    (_ : -2 < ρ) (_ : (YuWays.tildeWord w ρ).legal)
    (A B : Set Curve) (_ : MeasurableSet A) (_ : MeasurableSet B),
    (∫⁻ c in A, holderDraw k (YuWays.tildeWord w ρ) .right ρ c B ∂chordal k w) =
      ∫⁻ y in B, holderDraw k w .left ρ y A ∂chordal k (YuWays.tildeWord w ρ)

theorem pair_of_yu (H : YuStatement) : PairStatement := fun _ _ hk _ hw hl hr hρ ht _ _ hA hB =>
  yu_rectangle H hk hw hl hr hρ ht hA hB

/-- **The joint law for `κ < 4`.** -/
theorem exists_pair_flowing (H : PairStatement) {k d : ℝ} (hk : flowing k) (hd : 0 < d) {wL wR : Word}
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR) :
    ∃ J, PairLaw k wL wR .right (d / lam k - 2) J := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hb := N5_3.sep_weight_gt hk.1 hd
  set b := d / lam k - 2
  obtain ⟨u, hu, hul, hur, huc⟩ := exists_strict wL
  have hu' : u.legal := ⟨hu, fun s r hr => by rw [huc]; exact hL.2 s r hr⟩
  have hc : ∀ s r, 0 ≤ r → (YuWays.tildeWord u b).cum s r = wR.cum s r := by
    intro s r hr
    rw [N3_2.cum_add_root _ _ _ hr, huc]
    obtain ⟨h1, h2⟩ := N5_3.cum_of_diffBy hk.1 hL.1 hR.1 hw hr
    cases s <;> simp [Side.select, b, h1, h2] <;> ring
  have ht : (YuWays.tildeWord u b).legal :=
    ⟨N3_2.ordered_add_root hu b, fun s r hr => by rw [hc s r hr]; exact hR.2 s r hr⟩
  have e1 : chordal k u = chordal k wL :=
    N14_1.chordal_eq_of_cum hk.1 hu hL.1 fun s r _ => huc s r
  have e2 : chordal k (YuWays.tildeWord u b) = chordal k wR :=
    N14_1.chordal_eq_of_cum hk.1 ht.1 hR.1 hc
  have p1 : IsProbabilityMeasure (chordal k wL) := StageLaw.isProbabilityMeasure_chordal hk.1 hL.1
  have p2 : IsProbabilityMeasure (chordal k wR) := StageLaw.isProbabilityMeasure_chordal hk.1 hR.1
  have l1 := exists_holder ho hL ht hb .right
  have l2 := exists_holder ho hR hu' hb .left
  obtain ⟨J, κ, η, hκ, hη, j1, j2, j3, j4⟩ := exists_joint (P := chordal k wL) (Q := chordal k wR)
    (L := fun c => holderDraw k (YuWays.tildeWord u b) .right b c)
    (M := fun y => holderDraw k u .left b y)
    (l1.mono fun _ h => h.1) (l2.mono fun _ h => h.1) (fun A B hA hB => by
      have := H k b hk u hu' hul hur hb ht A B hA hB
      rwa [e1, e2] at this)
  refine ⟨J, ⟨κ, hκ, j1, ?_⟩, ⟨η, hη, j2, ?_⟩⟩
  · filter_upwards [j3, l1] with c h1 h2
    rw [h1]
    exact (holder_congr hc).1 h2
  · filter_upwards [j4, l2] with c h1 h2
    rw [h1]
    exact (holder_congr fun s r _ => huc s r).1 h2

theorem PairLaw.symm {k : ℝ} {w₁ w₂ : Word} {σ : Side} {b : ℝ} {J : Measure (Curve × Curve)}
    (h : PairLaw k w₁ w₂ σ b J) : PairLaw k w₂ w₁ σ.opp b (J.map Prod.swap) := by
  have e : (J.map Prod.swap).map Prod.swap = J := by
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  have eo : σ.opp.opp = σ := by cases σ <;> rfl
  refine ⟨h.two, ?_⟩
  rw [e, eo]
  exact h.one

end IGBlueprint.Lib.N5_3Fin
