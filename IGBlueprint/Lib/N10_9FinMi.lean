import IGBlueprint.Lib.N10_9FinShC
import IGBlueprint.Lib.N10_9FinMd
import IGBlueprint.Lib.N10_9CtFin

/-!
# Node 10.9: the middle paths of a strip chain

`ty_mid`, `ty_mret`: loops, closeness to the shields and returns of the redrawn middle path are rare where the two shields of the
row are apart and have no small returns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- No small returns of a shield around a level. -/
def Cm (S : Curve) (β ℓ : ℝ) : Prop :=
  ¬ Occ S.rep (Rt (ℓ + β / 2 + 1 / 8) (β / 2)) ∧ ¬ Occ S.rep (Rt (ℓ - β / 2 - 1 / 8) (β / 2))

/-- The shields are apart near the level `h`. -/
def Ap (Z : Shields) (B δ h : ℝ) : Prop := ¬ Mt (zm h Z.1) (zm h Z.2) (PrP B δ)

theorem apt_lr {B δ : ℝ} (hδ : 0 < δ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {Z : Shields} {h : ℝ},
    Ap Z (B + 1) δ h → Apt (Zt Z) h B d := by
  obtain ⟨μ, hμ, H⟩ := log_dist B (half_pos hδ)
  refine ⟨min (μ / 2) 1, by positivity, min_le_right _ _, fun {Z h} hn => ?_⟩
  have key : ∀ y ∈ Sclosed, ∀ y' ∈ Sclosed, logPoint y ∈ dl h '' Z.1.trace → logPoint y' ∈ dl h '' Z.2.trace →
      |y.re| ≤ B → |y'.re| ≤ B → 2 * min (μ / 2) 1 ≤ ‖y - y'‖ := fun y hy y' hy' h1 h2 hB hB' => by
    by_contra h3
    have h4 := H y ⟨hy, hB⟩ y' hy' (by linarith [min_le_left (μ / 2) 1])
    obtain ⟨_, ⟨t, ht, rfl⟩, h5⟩ := h1
    obtain ⟨_, ⟨t', ht', rfl⟩, h5'⟩ := h2
    refine hn ⟨⟨t, ht⟩, ⟨t', ht'⟩, ?_⟩
    show (dl h (Z.1.rep ⟨t, ht⟩), dl h (Z.2.rep ⟨t', ht'⟩)) ∈ _
    rw [← N17_2Chart.run_coe Z.1 ⟨t, ht⟩, ← N17_2Chart.run_coe Z.2 ⟨t', ht'⟩, h5, h5']
    exact ⟨Wd_log.2 (by linarith), Wd_log.2 (by linarith), show dist _ _ < δ by linarith⟩
  intro s y hy y' hy' h1 h2 hB hB'
  cases s
  · exact key y hy y' hy' h1 h2 hB hB'
  · rw [norm_sub_rev]; exact key y' hy' y hy h2 h1 hB' hB

theorem isOpen_mtdl {O : Set (Sph × Sph)} (hO : IsOpen O) (h : ℝ) :
    IsOpen {x : Curve × Curve | Mt (zm h x.1) (zm h x.2) O} :=
  Ts.isOpen_mt (O := {x | (dl h x.1, dl h x.2) ∈ O})
    (hO.preimage (((dil_cont h).comp continuous_fst).prodMk ((dil_cont h).comp continuous_snd)))

theorem meas_cm (β ℓ : ℝ) : MeasurableSet {S : Curve | Cm S β ℓ} :=
  (measurableSet_occ_rep (isOpen_Rt _ _)).compl.inter (measurableSet_occ_rep (isOpen_Rt _ _)).compl

theorem occ_near {S : Curve} {A δ h : ℝ} {Z : Shields} :
    Occ (zm h S) (OnP (NrP A δ (dl h '' (Z.1.trace ∪ Z.2.trace)))) ↔
      Mt (zm h S) (zm h Z.1) {x | x.1 ∈ Wd A ∧ dist x.1 x.2 < δ} ∨
      Mt (zm h S) (zm h Z.2) {x | x.1 ∈ Wd A ∧ dist x.1 x.2 < δ} := by
  refine occ_onP.trans ⟨?_, ?_⟩
  · rintro ⟨t, h1, _, ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩, h2⟩
    · exact Or.inl ⟨t, ⟨z, hz⟩, h1, by rwa [N17_2Chart.run_coe Z.1 ⟨z, hz⟩] at h2⟩
    · exact Or.inr ⟨t, ⟨z, hz⟩, h1, by rwa [N17_2Chart.run_coe Z.2 ⟨z, hz⟩] at h2⟩
  · rintro (⟨t, z, h1, h2⟩ | ⟨t, z, h1, h2⟩)
    · exact ⟨t, h1, _, ⟨Z.1.rep z, Or.inl ⟨z, z.2, N17_2Chart.run_coe Z.1 z⟩, rfl⟩, h2⟩
    · exact ⟨t, h1, _, ⟨Z.2.rep z, Or.inr ⟨z, z.2, N17_2Chart.run_coe Z.2 z⟩, rfl⟩, h2⟩

variable {p : Profile} {k : ℝ} {e : End} {s : Side}

/-- Sites of one class are separated. -/
theorem class_sep {Mc : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, ∀ j ∈ S, i % Mc = j % Mc)
    {L : ℝ} (hL : 0 < L) (e : End) (D : ℝ) : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Mc * L ≤ |hl e L D i - hl e L D j| :=
  fun i hi j hj hij => by
    have h1 : i % Mc = j % Mc := hS i hi j hj
    have h2 : (Mc : ℤ) ∣ (i : ℤ) - j := Nat.modEq_iff_dvd.1 h1.symm
    have h3 : (Mc : ℤ) ≤ |(i : ℤ) - j| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hij))) ((dvd_abs _ _).2 h2)
    have h4 : (Mc : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast h3
    rw [show |hl e L D i - hl e L D j| = _ from abs_lb false e _ _, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
      abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right h4 hL.le

/-- **The middle paths, with a condition on the shields.** -/
theorem mid_row (hp : p.valid) (hw : p.one = none) (hk : ordinary k) {P : Measure Chain} (hP : StripChain p k P)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {Mc : ℕ} (hMc : 0 < Mc) {A : ℕ → Set Shields} (hA : ∀ i, MeasurableSet (A i))
    {E : ℕ → Set (Shields × Curve)} (hE : ∀ i, MeasurableSet (E i))
    (h : ∀ (M : Curve) (Z : Shields), (M, Z) ∈ GP → ∀ S : Finset ℕ,
      (∀ i ∈ S, ∀ j ∈ S, i % Mc = j % Mc) → (∀ i ∈ S, Z ∈ A i) →
      rd k Z {N | ∀ i ∈ S, (Z, N) ∈ E i} ≤ ENNReal.ofReal ((θ ^ Mc) ^ S.card)) :
    Sp P θ (fun (u : Site) X => (X.visible p k u.1).2.1 ∈ A u.2 ∧ ((X.visible p k u.1).2.1, X.old (u.1 + 1)) ∈ E u.2) := by
  have hm : ∀ i, MeasurableSet {x : Shields × Curve | x.1 ∈ A i ∧ x ∈ E i} := fun i =>
    (measurable_fst (hA i)).inter (hE i)
  refine rows_middles p k hp hw hk hP hθ hm fun M Z hZ => ?_
  have hpr : IsProbabilityMeasure (rd k Z) := N9_4Fin.rd_prob hk (z := (M, Z)) hZ
  have key : Sp (rd k Z) θ (fun (i : ℕ) (N : Curve) => Z ∈ A i ∧ (Z, N) ∈ E i) := by
    refine sp_classes hθ hθ1 hMc (fun j => ⟨j % Mc, Nat.mod_lt _ hMc⟩) fun t S hS => ?_
    by_cases hall : ∀ i ∈ S, Z ∈ A i
    · refine (measure_mono ?_).trans (h M Z hZ S (fun i hi j hj =>
        congrArg Fin.val ((hS i hi).trans (hS j hj).symm)) hall)
      exact fun N hN i hi => (hN i hi).2
    · push Not at hall
      obtain ⟨i, hi, h1⟩ := hall
      have h5 : {N : Curve | ∀ i ∈ S, Z ∈ A i ∧ (Z, N) ∈ E i} = ∅ :=
        eq_empty_of_forall_notMem fun N hN => h1 (hN i hi).1
      rw [h5, measure_empty]; exact zero_le
  exact key

/-- **Loops of the middle paths.** -/
theorem ty_mid (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {Mc : ℕ} (hMc : 0 < Mc) : ∃ G : ℝ, 0 < G ∧ ∀ {L A g β δ₀ : ℝ}, 0 < L → 0 < A → 0 ≤ β → β + G ≤ g →
    0 < δ₀ → 2 * A + 5 * g + 7 < Mc * L → ∃ (ρ : ℕ → ℝ) (δ : ℝ), (∀ n, 0 < ρ n) ∧ 0 < δ ∧
    ∀ (A' D : ℝ) (P : Measure Chain), StripChain p k P →
      Sp P θ (fun (u : Site) X => (Ap (X.visible p k u.1).2.1 (A + 2 * g + 5) δ₀ (hl e L D u.2) ∧
          ∀ κ, Cm (X.visible p k u.1).2.1.1 β (hl e L D u.2 + lv (A + g + 1) (A + 3 * g + 6) κ)) ∧
        Occ (zm (hl e L D u.2) (X.old (u.1 + 1))) (LpP A A' ρ ∪ OnP (NrP A δ (dl (hl e L D u.2) ''
          ((X.visible p k u.1).2.1.1.trace ∪ (X.visible p k u.1).2.1.2.trace))))) := by
  obtain ⟨G, hG, H⟩ := mid_bad hk (θ := θ ^ Mc) (by positivity)
  refine ⟨G, hG, fun {L A g β δ₀} hL hA hβ hg hδ₀ hAL => ?_⟩
  obtain ⟨d, hd, hd1, hap⟩ := apt_lr (B := A + 2 * g + 4) hδ₀
  obtain ⟨ρ, δ, hρ, hδ, H⟩ := H (A := A) (g := g) (d := d) hA (by linarith) hd hd1
  refine ⟨ρ, δ, hρ, hδ, fun A' D P hP => ?_⟩
  have hc : Continuous (dl 0) := dil_cont 0
  refine mid_row hp hw hk hP hθ.le hθ1 hMc (A := fun i => {Z | Ap Z (A + 2 * g + 5) δ₀ (hl e L D i) ∧
      ∀ κ, Cm Z.1 β (hl e L D i + lv (A + g + 1) (A + 3 * g + 6) κ)})
    (E := fun i => {x | Occ (zm (hl e L D i) x.2) (LpP A A' ρ ∪ OnP (NrP A δ (dl (hl e L D i) ''
      (x.1.1.trace ∪ x.1.2.trace))))}) (fun i => ?_) (fun i => ?_) fun M Z hZ S hS hall => ?_
  · refine (isOpen_mtdl (Ts.isOpen_PrP _ _) _).measurableSet.compl.inter ?_
    have e1 : MeasurableSet (⋂ κ, {Z : Shields | Cm Z.1 β (hl e L D i + lv (A + g + 1) (A + 3 * g + 6) κ)}) :=
      .iInter fun κ => measurable_fst (meas_cm _ _)
    have e2 : {Z : Shields | ∀ κ, Cm Z.1 β (hl e L D i + lv (A + g + 1) (A + 3 * g + 6) κ)} =
        ⋂ κ, {Z | Cm Z.1 β (hl e L D i + lv (A + g + 1) (A + 3 * g + 6) κ)} := by ext; simp
    rw [← e2] at e1
    exact e1
  · have ho : IsOpen {x : Sph × Sph | x.1 ∈ Wd A ∧ dist x.1 x.2 < δ} :=
      ((isOpen_Wd A).preimage continuous_fst).inter (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
    simp only [occ_union, occ_near]
    refine (measurable_snd (measurableSet_occ_rep (isOpen_sh _ (isOpen_LpP _ _ _)))).union (.union ?_ ?_)
    · exact (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) (isOpen_mtdl ho _).measurableSet
    · exact (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) (isOpen_mtdl ho _).measurableSet
  · refine H hZ hβ hg S (fun i hi => hap ?_) (fun f hf i hi κ => ?_) (fun i hi j hj hij => ?_) A'
    · have h1 := (hall i hi).1
      rwa [show A + 2 * g + 5 = A + 2 * g + 4 + 1 by ring] at h1
    · exact cut_btw hZ hf .left hβ ((hall i hi).2 κ).1 ((hall i hi).2 κ).2
    · linarith [class_sep hS hL e D i hi j hj hij]

/-- **Returns of the middle paths.** -/
theorem ty_mret (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) : ∃ G : ℝ, 0 < G ∧ ∀ {L g β : ℝ}, 0 < L → 0 ≤ β → β + G ≤ g → g + 1 / 2 < L →
    ∀ (ℓ D : ℝ) (P : Measure Chain), StripChain p k P →
      Sp P θ (fun (u : Site) X => Cm (X.visible p k u.1).2.1.1 β (hl e L D u.2 + ℓ) ∧
        Occ (zm (hl e L D u.2) (X.old (u.1 + 1))) (Rt ℓ g)) := by
  obtain ⟨G, hG, H⟩ := mid_ret hk (θ := θ ^ 1) (by positivity)
  refine ⟨G, hG, fun {L g β} hL hβ hg hgL ℓ D P hP => ?_⟩
  refine mid_row hp hw hk hP hθ.le hθ1 one_pos (A := fun i => {Z | Cm Z.1 β (hl e L D i + ℓ)})
    (E := fun i => {x | Occ (zm (hl e L D i) x.2) (Rt ℓ g)}) (fun i => measurable_fst (meas_cm _ _))
    (fun i => measurable_snd (measurableSet_occ_rep (isOpen_sh _ (isOpen_Rt _ _)))) fun M Z hZ S hS hall => ?_
  refine H hZ hβ hg S ℓ (fun f hf i hi => cut_btw hZ hf .left hβ (hall i hi).1 (hall i hi).2) fun i hi j hj hij => ?_
  have := class_sep hS hL e D i hi j hj hij
  rw [Nat.cast_one, one_mul] at this
  linarith

end IGBlueprint.Lib.N10_9Fin
