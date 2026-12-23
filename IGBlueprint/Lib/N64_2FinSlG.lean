import IGBlueprint.Lib.N64_2FinSlF
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N47_2FinLawPrdStp
import IGBlueprint.Lib.N29_12FinSelect

/-!
# Node 64.2: the measurable choice of the code of the cell

`meas_hits`: the relation `Hit` is Borel. `exists_hit`: a typical field whose target is in a cell has a code. `measurable_scaled`: the word
of the cell is a measurable function of the word of the code and of the scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw
open InteractingSLE.Sec7.StripSysField (liftBoundary)

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-! ### The value of a code at a varying point -/

/-- A retraction onto the closed half-plane. -/
def ret (z : ℂ) : Ch := ⟨⟨z.re, |z.im|⟩, cl_iff.2 (abs_nonneg _)⟩

theorem ret_cont : Continuous ret := by
  refine Continuous.subtype_mk ?_ _
  have : (fun z : ℂ => (⟨z.re, |z.im|⟩ : ℂ)) = fun z => ((z.re : ℝ) : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp
  rw [this]
  fun_prop

theorem ret_of {z : ℂ} (hz : z ∈ closure H) : (ret z : ℂ) = z := Complex.ext rfl (abs_of_nonneg (cl_iff.1 hz))

theorem cf_ret {c : Cod} {z : ℂ} (hz : z ∈ closure H) : c.f z = c.1.2 (ret z) := by
  have h1 : ret z = ⟨z, hz⟩ := Subtype.ext (ret_of hz)
  rw [h1]; exact dite_eq_left hz

theorem meas_ev {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cod} {z : Ω → ℂ} (hc : Measurable c) (hz : Measurable z) :
    Measurable fun ω => (c ω).1.2 (ret (z ω)) := by
  have h1 : Continuous fun q : C(Ch, ℂ) × ℂ => q.1 (ret q.2) := continuous_eval.comp (continuous_fst.prodMk (ret_cont.comp continuous_snd))
  exact h1.measurable.comp (hc.fst.snd.prodMk hz)

/-! ### The relation -/

theorem over_iff {a z : ℂ} (hz : z ∈ H) : roundOut Complex.I (pt z) = pt a ↔ pt a ∈ disc ∧ z = value (InverseOn (roundOut Complex.I) half (pt a)) := by
  have hb := out_strip.1.1.1.2.2.1
  have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
  constructor
  · intro h
    have h1 : InverseOn (roundOut Complex.I) half (pt a) = pt z := by rw [← h]; exact N6_4Fin.inverseOn_eq hb.injOn hz'
    exact ⟨h ▸ hb.mapsTo hz', by rw [h1]; rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, ⟨z', hz1, rfl⟩, h3⟩ := hb.surjOn h1
    have h4 : InverseOn (roundOut Complex.I) half (pt a) = pt z' := by rw [← h3]; exact N6_4Fin.inverseOn_eq hb.injOn ⟨z', hz1, rfl⟩
    rw [h4] at h2
    have h5 : z = z' := h2
    rw [h5]; exact h3

theorem meas_over (i : ℕ) : MeasurableSet {c : Cod | ∃ z ∈ H, pt (c.f z) ∈ half ∧ roundOut Complex.I (pt (c.f z)) = pt (planeList i)} := by
  by_cases h : pt (planeList i) ∈ disc
  · set a := value (InverseOn (roundOut Complex.I) half (pt (planeList i))) with ha
    by_cases h2 : a ∈ H
    · convert meas_hit a using 1
      ext c
      constructor
      · rintro ⟨z, hz, ⟨z', hz', e1⟩, h3⟩
        exact ⟨z, hz, ((over_iff (OnePoint.coe_injective e1 ▸ hz')).1 h3).2⟩
      · rintro ⟨z, hz, h3⟩
        have h4 : c.f z ∈ H := h3 ▸ h2
        exact ⟨z, hz, ⟨_, h4, rfl⟩, (over_iff h4).2 ⟨h, h3⟩⟩
    · convert MeasurableSet.empty using 1
      ext c
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨z, hz, ⟨z', hz', e1⟩, h3⟩
      have h4 : c.f z ∈ H := OnePoint.coe_injective e1 ▸ hz'
      have h5 := ((over_iff h4).1 h3).2
      exact h2 (by rw [ha, ← h5]; exact h4)
  · convert MeasurableSet.empty using 1
    ext c
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨z, hz, ⟨z', hz', e1⟩, h3⟩
    exact h ((over_iff (OnePoint.coe_injective e1 ▸ hz')).1 h3).1

/-- The codes of the cell of `τ`, where the sets `B n` stand for `Btw`. -/
def Hits (K : ℝ) (p : Word × ℝ) (τ : ℂ) (B : ℕ → Set (Curve × Curve)) : Set ((Curve × Curve) × Pk) :=
  {q | q.1 ∈ B q.2.1.1 ∧ Hit K p τ q.1 q.2}

/-- **The relation is Borel.** -/
theorem meas_hits (hK : 4 < K) (p : Word × ℝ) (τ : ℂ) {B : ℕ → Set (Curve × Curve)} (hB : ∀ n, MeasurableSet (B n)) :
    MeasurableSet (Hits K p τ B) := by
  have mC : Measurable fun q : (Curve × Curve) × Pk => q.2.2.1 := measurable_snd.snd.fst
  have m0 : Measurable fun q : (Curve × Curve) × Pk => q.2.2.2.1 := measurable_snd.snd.snd.fst
  have m1 : Measurable fun q : (Curve × Curve) × Pk => q.2.2.2.2 := measurable_snd.snd.snd.snd
  have hH : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hR : ∀ n, MeasurableSet {q : (Curve × Curve) × Pk | Rel K p q.1.1 q.1.2 n q.2.2.1} := fun n => by
    have e1 : {q : (Curve × Curve) × Pk | Rel K p q.1.1 q.1.2 n q.2.2.1} =
        (fun q : (Curve × Curve) × Pk => (q.1, q.2.2.1)) ⁻¹' {q : (Curve × Curve) × Cod | ChtRel q.1.1 q.1.2 n q.2} ∩
        (fun q : (Curve × Curve) × Pk => ((p, q.1), q.2.2.1)) ⁻¹' {q : ((Word × ℝ) × (Curve × Curve)) × Cod | WrdRel K q.1.1 q.1.2.1 q.1.2.2 q.2} := by
      ext q; exact rel_iff
    rw [e1]
    exact ((chtStep n).preimage (measurable_fst.prodMk mC)).inter ((wrdStep K hK).preimage ((measurable_const.prodMk measurable_fst).prodMk mC))
  have e2 : Hits K p τ B = ⋃ k : ℕ × ℕ, {q | q.2.1 = k} ∩ ((Prod.fst ⁻¹' B k.1 ∩ {q | Rel K p q.1.1 q.1.2 k.1 q.2.2.1}) ∩
      (({q | q.2.2.2.1 ∈ H} ∩ ({q | pt (planeList k.2) ∈ disc} ∩ {q | q.2.2.1.1.2 (ret q.2.2.2.1) = value (InverseOn (roundOut Complex.I) half (pt (planeList k.2)))})) ∩
      ((⋂ i, ⋂ (_ : i < k.2), {q | q.2.2.1 ∈ {c : Cod | ∃ z ∈ H, pt (c.f z) ∈ half ∧ roundOut Complex.I (pt (c.f z)) = pt (planeList i)}ᶜ}) ∩
      ({q | q.2.2.2.2 ∈ H} ∩ {q | q.2.2.1.1.2 (ret q.2.2.2.2) = τ})))) := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨q.2.1, rfl, ⟨h1, h2.rel⟩, ⟨h2.h0, ?_⟩, ?_, h2.h1, ?_⟩
      · have h3 := (over_iff (h2.rel.up _ h2.h0)).1 h2.e0
        exact ⟨h3.1, by show _ = _; rw [← cf_ret (subset_closure h2.h0)]; exact h3.2⟩
      · simp only [mem_iInter]
        rintro i hi ⟨z, hz, -, h3⟩
        exact h2.lt i hi ⟨z, hz, h3⟩
      · show _ = _; rw [← cf_ret (subset_closure h2.h1)]; exact h2.e1
    · rintro ⟨k, rfl, ⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7, h8⟩
      simp only [mem_iInter] at h6
      refine ⟨h1, h2, h3, (over_iff (h2.up _ h3)).2 ⟨h4, (cf_ret (subset_closure h3)).trans h5⟩, fun i hi ⟨z, hz, h9⟩ => ?_, h7,
        (cf_ret (subset_closure h7)).trans h8⟩
      exact h6 i hi ⟨z, hz, ⟨_, h2.up _ hz, rfl⟩, h9⟩
  rw [e2]
  refine MeasurableSet.iUnion fun k => ((measurableSet_singleton k).preimage measurable_snd.fst).inter ((((hB _).preimage measurable_fst).inter (hR _)).inter
    (((hH.preimage m0).inter ((MeasurableSet.const _).inter (measurableSet_eq_fun (meas_ev mC m0) measurable_const))).inter
      ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (meas_over i).compl.preimage mC).inter
        ((hH.preimage m1).inter (measurableSet_eq_fun (meas_ev mC m1) measurable_const)))))

/-- **A typical field whose target is in a cell has a code.** -/
theorem Typ.exists_hit (h : Typ K w e g) (hf : ¬ (wordAt K w e).filling K) {ν : Measure HField}
    (hG : GoodAt K (base K (wordAt K w e)) (two K w e g).1 (two K w e g).2 ν) {D : Chamber}
    (hD : D ∈ gaps (TargetFrame.mk K w e g).walks) (hτ : pt τ ∈ D.U) :
    ∃ y : Pk, Btw (two K w e g).1 (two K w e g).2 y.1.1 ∧ Hit K (base K (wordAt K w e)) τ (two K w e g) y := by
  have hs := h.stq hf
  obtain ⟨-, h2, c, hc, e1⟩ := hs.exists_rel hG hD
  have hτ' := hτ
  rw [← e1] at hτ'
  obtain ⟨_, ⟨z₁, hz₁, e2⟩, e3⟩ := hτ'
  have hD' : c.cham ∈ gaps (TargetFrame.mk K w e g).walks := e1 ▸ hD
  have hst := hs.cell_strip (L := fun _ _ => 0) (b := ⟨fun _ => 0, ∅⟩) hc hD' zero_lt_one
  rw [place_d₀] at hst
  have hp : pole ∉ (c.cham.image (roundOut Complex.I ∘ id)).U := by
    rintro ⟨x, hx, e⟩
    obtain ⟨z, hz, rfl⟩ := (gap_sub hD').1 hx
    exact (h.emb.conf _ hD' z hx).1 e
  have hne : ∃ i, ∃ z ∈ H, roundOut Complex.I (pt (c.f z)) = pt (planeList i) := by
    obtain ⟨_, ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩, e⟩ := first_mem hst.1.1.1.2.1.1 hst.1.1.1.2.1.2.nonempty hp
    exact ⟨_, z₀, hz₀, e⟩
  obtain ⟨z₀, hz₀, e4⟩ := Nat.find_spec hne
  exact ⟨((_, Nat.find hne), c, z₀, z₁), h2, hc, hz₀, e4, fun i hi => Nat.find_min hne hi, hz₁, OnePoint.coe_injective (by rw [e2]; exact e3)⟩

/-! ### The word of the cell -/

/-- The dilated data. -/
def scaled (K ρ : ℝ) (v : Word) : Steps := ⟨fun x => (v.outerSteps K).value (ρ * x), (v.outerSteps K).changes.image (ρ⁻¹ * ·)⟩

theorem scaled_valid {ρ : ℝ} (hρ : 0 < ρ) (v : Word) : (scaled K ρ v).valid := by
  intro x hx
  have h1 : ρ * x ∉ (v.outerSteps K).changes := fun h => hx (by
    show x ∈ (v.outerSteps K).changes.image (ρ⁻¹ * ·)
    exact Finset.mem_image.2 ⟨_, h, inv_mul_cancel_left₀ hρ.ne' x⟩)
  have h2 := outerSteps_valid K v (ρ * x) h1
  exact ((continuous_const.mul continuous_id).tendsto x).eventually h2

theorem measurable_scaled (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] {ρ : Ω → ℝ} {v : Ω → Word} (hρ : Measurable ρ) (h0 : ∀ ω, 0 < ρ ω)
    (hv : Measurable v) : Measurable fun ω => (scaled K (ρ ω) (v ω)).innerWord K := by
  have hK0 : 0 < K := by linarith
  simp only [Wal.inner_eq]
  have hval : ∀ ω, (N19_1Cor.retS K (scaled K (ρ ω) (v ω))).valid := fun ω => N19_1Cor.retS_valid (scaled_valid (h0 ω) _)
  refine Wal.measurable_words hK0 hval fun q => ?_
  have hm : ∀ y : ℝ, Measurable fun ω => (N19_1Cor.retS K (scaled K (ρ ω) (v ω))).value y := fun y => by
    have h1 : Measurable fun ω => ρ ω * (-y⁻¹) := hρ.mul_const _
    have h2 : Measurable fun ω => ((v ω).outerSteps K).value (ρ ω * (-y⁻¹)) := by
      show Measurable fun ω => -((v ω).heights K (-(ρ ω * (-y⁻¹))⁻¹)) + (if ρ ω * (-y⁻¹) < 0 then -(-π * chi (dual K)) else -π * chi (dual K))
      exact (N42_1Fin.measurable_heights hv _ h1.inv.neg).neg.add (Measurable.ite (measurableSet_lt h1 measurable_const) measurable_const measurable_const)
    show Measurable fun ω => -((v ω).outerSteps K).value (ρ ω * (-y⁻¹)) + π * chi (dual K) + chi (dual K) * liftBoundary y
    exact (h2.neg.add_const _).add_const _
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => (N19_1Cor.retS K (scaled K (ρ ω) (v ω))).value ((q : ℝ) + 1 / ((n : ℝ) + 1)))
    (fun n => hm _) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := N5_2Fin.eventually_limR (hval ω) (q : ℝ)
  have h2 : Tendsto (fun n : ℕ => (q : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (q : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (q : ℝ)
    · show (q : ℝ) < q + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

/-- The word of the cell is the word of the dilated data. -/
theorem scaled_word {ρ : ℝ} (hρ : 0 < ρ) {b : Steps} (hb : b.valid) (h : ∀ x, b.value x = (v.outerSteps K).value (ρ * x)) :
    b.innerWord K = (scaled K ρ v).innerWord K := by
  rw [Wal.inner_eq, Wal.inner_eq]
  refine N63_6Fin.word_congr_ae (N19_1Cor.retS_valid hb) (N19_1Cor.retS_valid (scaled_valid hρ v)) finite_empty (fun y _ => ?_) K
  show -b.value (-y⁻¹) + _ + _ = -(v.outerSteps K).value (ρ * (-y⁻¹)) + _ + _
  rw [h]

end IGBlueprint.Lib.N64_2Fin
