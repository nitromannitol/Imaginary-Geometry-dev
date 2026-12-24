import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.S2_N11_4GateMarkov

/-! # Node 11.4, the strokes: one path and an antichain of arcs

`Typ γ`: what is used of a typical chordal path. `typ_of`: the path of a fine stage has it.
`Anti Q`: no curve has two beginnings in `Q`. `stopOf Q`: the stop at the beginning in `Q`.
`path_to`, `path_from`: a typical path `c` of the partition `P` has a beginning with picture `σ ∈ Q` off the gates exactly if it is confined for the
stop at the records with picture in `Q`, and then `σ` is the picture of the record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_cont upTo_congr map_upTo map_path trace_upTo prefix_iff clock_exists Par exists_par leg through_spec scale_mem')
open IGBlueprint.Lib.N11_1FinSta (core_cont core_inj core_maps core_zero closure_common common_rel wall_closed)
open IGBlueprint.Lib.N11_1FinHit (Reg)
open IGBlueprint.Lib.N11_3Fin (ends_upTo simple_upTo simple_ofFun phys_cont ends_ofFun)
open IGBlueprint.Lib.N11_4Gate (inner_closed)

local notation "I" => unitInterval

/-! ### Typical paths -/

/-- What is used of a typical chordal path. -/
structure Typ (γ : ℝ → Sph) : Prop where
  cont : ContinuousOn γ I
  shut : ∀ v ∈ I, γ v ∈ closure half
  start : γ 0 = pt 0
  inj : InjOn γ (Ico 0 1)
  dens : ∀ v ∈ Ioo (0:ℝ) 1, v ∈ closure {u | u ∈ Ioo (0:ℝ) 1 ∧ γ u ∈ half}

theorem typ_of {a : Stage} (ha : Reg a) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {γ : ℝ → Sph} {ρ : ℝ → ℝ≥0} {σ : ℝ≥0 → ℝ}
    (p : Par a γ ρ σ) : Typ γ where
  cont := p.cont
  shut := p.shut
  start := p.start ha.gen
  inj v hv w hw e := by
    rw [(p.val v hv).1, (p.val w hw).1] at e
    exact p.rmono.injOn hv hw (hi (p.val v hv).2 (p.val w hw).2 (OnePoint.coe_injective e))
  dens v hv := by
    have hv' : v ∈ Ico (0:ℝ) 1 := ⟨hv.1.le, hv.2⟩
    obtain ⟨u, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (p.val v hv').2
    have h1 : ρ v < u := ENNReal.coe_lt_coe.1 h1
    have hs := N10_6.dense_interior ha.gen ha.cont ha.zero (bot_le.trans_lt h1) h2 ⟨zero_le, h1.le⟩
    have hr0 : 0 < ρ v := by
      have := p.rmono ⟨le_rfl, zero_lt_one⟩ hv' hv.1
      rwa [p.zero] at this
    have hs' : ρ v ∈ closure (Ioi 0 ∩ {s | s < u ∧ a.η s ∈ QuantumZipper.H}) := isOpen_Ioi.inter_closure ⟨hr0, hs⟩
    have hsub : Ioi 0 ∩ {s | s < u ∧ a.η s ∈ QuantumZipper.H} ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} := fun s hs => (ENNReal.coe_lt_coe.2 hs.2.1).trans h2
    have e : σ (ρ v) = v := p.rmono.injOn (p.smem _ (p.val v hv').2).1 hv' (p.smem _ (p.val v hv').2).2
    have h3 := (p.scont _ (p.val v hv').2).mono hsub
    have h4 := h3.mem_closure_image hs'
    rw [e] at h4
    refine closure_mono ?_ h4
    rintro _ ⟨s, ⟨hs0, hs1, hs2⟩, rfl⟩
    have hsl : (s : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hs1).trans h2
    have h5 := p.smem s hsl
    have h6 : 0 < σ s := by
      have := p.smono (show (0 : ℝ≥0) ∈ {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} from ha.pos) hsl hs0
      rwa [p.zero'] at this
    refine ⟨⟨h6, h5.1.2⟩, ?_⟩
    rw [(p.val _ h5.1).1, h5.2]
    exact ⟨a.η s, hs2, rfl⟩

variable {γ : ℝ → Sph}

theorem Typ.dense (T : Typ γ) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : Icc 0 τ ⊆ closure {u | u ∈ Ioo 0 τ ∧ γ u ∈ half} := by
  rw [← closure_Ioo h0.ne]
  refine closure_minimal (fun v hv => ?_) isClosed_closure
  refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hv, T.dens v ⟨hv.1, hv.2.trans_le h1⟩⟩)
  rintro u ⟨h2, h3⟩; exact ⟨h2, h3.2⟩

/-- If the picture of a beginning is simple, the beginning is injective. -/
theorem Typ.inj_of (T : Typ γ) {f : Sph → Sph} (hf : ContinuousOn f (closure half)) (hi : InjOn f half) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)
    (hs : (upTo (f ∘ γ) τ).Simple) : InjOn γ (Icc 0 τ) := by
  have hsub : Icc 0 τ ⊆ I := Icc_subset_Icc_right h1
  have hc : ContinuousOn (f ∘ γ) (Icc 0 τ) := hf.comp (T.cont.mono hsub) fun v hv => T.shut v (hsub hv)
  -- not before the end
  have key : ∀ s ∈ Icc 0 τ, s < τ → γ s ≠ γ τ := by
    intro s hs' hlt e
    obtain ⟨φ, m1, m2, m3, m4, m5, m6, m7⟩ := clock_exists (upTo_cont h0.le hc)
    have hu : ∀ v ∈ Icc 0 τ, v / τ ∈ I := fun v hv => ⟨div_nonneg hv.1 h0.le, (div_le_one h0).2 hv.2⟩
    have hr : ∀ v ∈ Icc 0 τ, (upTo (f ∘ γ) τ).run (φ (v / τ)) = f (γ v) := fun v hv => by
      have := m7 (v / τ) (hu v hv)
      simp only [mul_div_cancel₀ _ h0.ne'] at this
      exact this
    have hτ : τ ∈ Icc 0 τ := ⟨h0.le, le_rfl⟩
    have e1 : φ (s / τ) = φ (τ / τ) := hs (m3 (hu s hs')) (m3 (hu τ hτ)) (by rw [hr s hs', hr τ hτ, e])
    have cst : ∀ v ∈ Icc s τ, f (γ v) = f (γ τ) := fun v hv => by
      have hv' : v ∈ Icc 0 τ := ⟨hs'.1.trans hv.1, hv.2⟩
      have a1 := m1 (hu s hs') (hu v hv') (div_le_div_of_nonneg_right hv.1 h0.le)
      have a2 := m1 (hu v hv') (hu τ hτ) (div_le_div_of_nonneg_right hv.2 h0.le)
      rw [← hr v hv', ← hr τ hτ, le_antisymm a2 (e1 ▸ a1)]
    have pick : ∀ x y, s ≤ x → x < y → y ≤ τ → ∃ u ∈ Ioo x y, γ u ∈ half := fun x y hx hxy hy => by
      have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 (T.dense h0 h1 ⟨by linarith [hs'.1], by linarith⟩) (Ioo x y) isOpen_Ioo hm
      exact ⟨u, hu1, hu2.2⟩
    obtain ⟨u, hu1, hu2⟩ := pick s ((s + τ) / 2) le_rfl (by linarith) (by linarith)
    obtain ⟨v, hv1, hv2⟩ := pick ((s + τ) / 2) τ (by linarith) (by linarith) le_rfl
    have e2 := hi hu2 hv2 ((cst u ⟨hu1.1.le, by linarith [hu1.2]⟩).trans (cst v ⟨by linarith [hv1.1], hv1.2.le⟩).symm)
    have := T.inj ⟨hs'.1.trans hu1.1.le, by linarith [hu1.2]⟩ ⟨by linarith [hs'.1, hv1.1], by linarith [hv1.2]⟩ e2
    linarith [hu1.2, hv1.1]
  intro s hs' t ht e
  rcases hs'.2.eq_or_lt with h2 | h2 <;> rcases ht.2.eq_or_lt with h3 | h3
  · rw [h2, h3]
  · rw [h2] at e; exact absurd e.symm (key t ht h3)
  · rw [h3] at e; exact absurd e (key s hs' h2)
  · exact T.inj ⟨hs'.1, h2.trans_le h1⟩ ⟨ht.1, h3.trans_le h1⟩ e

/-- A beginning in another chart is an inner curve. -/
theorem Typ.inner (T : Typ γ) {g : Sph → Sph} {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (hi : InjOn γ (Icc 0 τ)) (hg : ContinuousOn (g ∘ γ) (Icc 0 τ))
    (hj : InjOn g (γ '' Icc 0 τ)) (hs : g (pt 0) = pt 0) (hh : ∀ v ∈ Ioo 0 τ, γ v ∈ half → g (γ v) ∈ half) : upTo (g ∘ γ) τ ∈ N11_4Gate.Inner := by
  have hinj : InjOn (g ∘ γ) (Icc 0 τ) := fun s hs' t ht e => hi hs' ht (hj (mem_image_of_mem _ hs') (mem_image_of_mem _ ht) e)
  refine ⟨simple_upTo h0 hg hinj, ?_, fun z => ?_⟩
  · rw [(ends_upTo h0.le hg).1]; show g (γ 0) = _; rw [T.start, hs]
  rw [trace_upTo h0.le hg]
  rintro _ ⟨v, hv, rfl⟩
  set D : Set ℝ := {u | u ∈ Ioo 0 τ ∧ γ u ∈ half} with hD
  have hDI : D ⊆ Icc 0 τ := fun u hu => Ioo_subset_Icc_self hu.1
  -- one time less
  have h2 : v ∈ closure (D ∩ {u | (g ∘ γ) u ≠ z}) := by
    refine mem_closure_iff.2 fun O hO hvO => ?_
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 (T.dense h0 h1 hv) O hO hvO
    by_cases h : (g ∘ γ) u = z
    · -- another time next to it
      have hO' : IsOpen (O ∩ Ioo 0 τ) := hO.inter isOpen_Ioo
      obtain ⟨x, y, hxy, hs2⟩ := (mem_nhds_iff_exists_Ioo_subset).1 (hO'.mem_nhds ⟨hu1, hu2.1⟩)
      have hm : (u + y) / 2 ∈ Ioo u y := ⟨by linarith [hxy.2], by linarith [hxy.2]⟩
      have hm' := hs2 (show (u + y) / 2 ∈ Ioo x y from ⟨hxy.1.trans hm.1, hm.2⟩)
      obtain ⟨u', hu3, hu4⟩ := mem_closure_iff.1 (T.dense h0 h1 (Ioo_subset_Icc_self hm'.2)) (Ioo u y) isOpen_Ioo hm
      refine ⟨u', (hs2 ⟨hxy.1.trans hu3.1, hu3.2⟩).1, hu4, fun e => ?_⟩
      exact hu3.1.ne' (hinj (hDI hu4) (hDI hu2) (e.trans h.symm))
    · exact ⟨u, hu1, hu2, h⟩
  have h3 := ((hg v hv).mono (inter_subset_left.trans hDI)).mem_closure_image h2
  refine closure_mono ?_ h3
  rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
  exact ⟨⟨mem_image_of_mem _ (hDI hu), hh u hu.1 hu.2⟩, hu'⟩

end IGBlueprint.Lib.N11_4Sqe
