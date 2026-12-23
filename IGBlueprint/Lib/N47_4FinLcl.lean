import IGBlueprint.Lib.N47_4FinFbr

/-!
# Node 47.4: the record of a candidate is local

`loc_cand`: for an available candidate, every event of its slit and banks is read from the remainder of the outward field after the projection on a
unit test with support in the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N42_1Fin (Skel)

theorem null_pre {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {A : Set Ω} (hA : NullMeasurableSet A P) {r : Ω → X}
    (hr : AEMeasurable r (P.restrict A)) {D : Set X} (hD : MeasurableSet D) : NullMeasurableSet (A ∩ r ⁻¹' D) P := by
  obtain ⟨T, hT, he⟩ := hr.nullMeasurableSet_preimage hD
  refine (hA.inter hT.nullMeasurableSet).congr ?_
  filter_upwards [(ae_restrict_iff'₀ hA).1 he.mem_iff] with ω a
  exact propext ⟨fun b => ⟨b.1, (a b.1).2 b.2⟩, fun b => ⟨b.1, (a b.1).1 b.2⟩⟩

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate}

/-- The event that the candidate is available. -/
abbrev Av (d : Candidate) (K : ℝ) (w : Word) : Set HField := {g | d.available K w g}

/-- The record of a candidate: slit and banks. -/
abbrev rho (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Inf × BankPair := ((d.slit K w g).info, d.banks K w u g)

/-- The cells of a record. -/
abbrev Oc (u : ℂ) (x : Inf × BankPair) : Set ℂ := Ot u x.2

theorem live_ae (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → (d.slit K w g).state.done = false := by
  filter_upwards [N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd)] with g h1 ha
  exact N47_2Fin.live_of_available (K := K) (w := w) h1 ha

theorem safe_sub (hu : u ∈ H) (φ : HTest) : MeasurableSet {x : Inf × BankPair | x.2 ∈ Sub u (tsupport (φ : ℂ → ℝ))} :=
  measurable_snd (meas_Sub hu _)

/-- **The record of a candidate is local.** -/
theorem loc_cand (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) (hc : ∀ᵐ g ∂w.field K, d.available K w g → Cnd K w u d g)
    (hdis : disintegrates d K w u) {D : Set (Inf × BankPair)} (hD : MeasurableSet D) :
    Loc (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean (Av d K w) (rho d K w u) (Oc u) (rho d K w u ⁻¹' D) := by
  classical
  intro v hv
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK0 : 0 < K := by linarith
  obtain ⟨C, m1, m2, m3, X, Φ, γ, W, p, hdat, hlaw⟩ := exists_dat (d := d) hK hw hd
  obtain ⟨κ, hκ, -⟩ := hdis
  have hrm : AEMeasurable (rho d K w u) ((w.field K).restrict (Av d K w)) := hκ.1
  have hc' : ∀ᵐ g ∂w.field K, d.available K w g → (d.slit K w g).state.done = false ∧ Cnd K w u d g := by
    filter_upwards [hc, live_ae hK hw hd] with g h1 h2 h3 using ⟨h2 h3, h1 h3⟩
  set E := Saf (Av d K w) (rho d K w u) (Oc u) v ∩ rho d K w u ⁻¹' D with hEdef
  have hvc : IsCompact (tsupport (v : ℂ → ℝ)) := v.hasCompactSupport.isCompact
  have hEn : NullMeasurableSet E (w.field K) := by
    refine (null_pre hdat.mt hrm (hD.inter (safe_sub hu v))).congr ?_
    filter_upwards [hc'] with g h1
    refine propext ⟨fun h => ⟨⟨h.1, ((h1 h.1).2.rnd.sub_iff hvc).1 h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, ((h1 h.1.1).2.rnd.sub_iff hvc).2 h.1.2⟩⟩
  -- the banks as a function of the skeleton and the walks
  let bk' : C → Curve × Curve → BankPair := fun c x s => (s.select x.1 x.2).map (d.place u ∘ (Φ c).f)
  let J : C → Set (Curve × Curve) := fun c => {x | (Φ c).done = false ∧ ((Φ c).out 0).insideTip ∧
    tsupport (v : ℂ → ℝ) ⊆ Ot u (bk' c x) ∧ (((Φ c).out 0).info, bk' c x) ∈ D}
  have hJ : ∀ᵐ g ∂w.field K, g ∈ E ↔ W g ∈ J (X g) := by
    filter_upwards [hdat.same, hc'] with g h1 h2
    obtain ⟨s1, -, s3, s4⟩ := h1
    have e1 : (d.slit K w g).insideTip ↔ ((Φ (X g)).out 0).insideTip := by
      unfold Outward.insideTip
      rw [s1.q, s1.log]; rfl
    have e2 : (d.slit K w g).info = ((Φ (X g)).out 0).info := s1.info
    have e3 : (d.slit K w g).state.done = false → d.banks K w u g = bk' (X g) (W g) := fun hl => by
      funext s
      rw [(s4 hl).1]
      show (d.walks K w g s).map (d.place u ∘ (d.slit K w g).state.chart) = _
      rw [s1.f]
      cases s <;> rfl
    constructor
    · rintro ⟨⟨ha, hs⟩, hr⟩
      have hl := (h2 ha).1
      have hs' : tsupport (v : ℂ → ℝ) ⊆ Ot u (d.banks K w u g) := hs
      have hr' : ((d.slit K w g).info, d.banks K w u g) ∈ D := hr
      rw [e3 hl] at hs' hr'
      rw [e2] at hr'
      exact ⟨s1.done.symm.trans hl, e1.1 ha, hs', hr'⟩
    · rintro ⟨b1, b2, b3, b4⟩
      have hl : (d.slit K w g).state.done = false := s1.done.trans b1
      rw [← e3 hl] at b3 b4
      rw [← e2] at b4
      exact ⟨⟨e1.2 b2, b3⟩, b4⟩
  have hE : ∀ᵐ g ∂w.field K, g ∈ E → d.available K w g ∧ tsupport (v : ℂ → ℝ) ⊆ Ot u (d.banks K w u g) := ae_of_all _ fun g h => ⟨h.1.1, h.1.2⟩
  have hfib := fibre hK hw hd hdat hlaw hc' hv hEn hE hJ
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out (dual K)
  have h1 := known_fib (P := w.field K) hdat.mX (meas_Rm hm v) hEn hfib
  -- the slit is read as well
  obtain ⟨v', hv', hb', Θ₀, hΘ₀, hr₀⟩ := slit_rm hK0 hd hv
  have hγ : Measurable fun i : Inf => γ i.1 := hdat.mγ.comp measurable_fst
  obtain ⟨N, r, hR⟩ := rec_of (N47_2Fin.dual_flowing hK) (N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x) hd.2.2.1.1
    (N47_2Fin.profile_permits hK hw hd (N47_2Fin.plan_angles hd)) hv' hγ
  have a1 := N47_2Fin.slit_ae hK hw hd hR.ev
  have a2 := N47_2Fin.slit_ae hK hw hd hR.val
  refine known_drop h1 (S := {g | tsupport (v' : ℂ → ℝ) ⊆ H \ (d.slit K w g).state.past.finiteTrace}) (known_iff.2 ⟨Θ₀ ⁻¹' N, hΘ₀ hR.mN, ?_⟩) ?_
    (ξ := fun T => r (Θ₀ T)) (hR.mrd.comp hΘ₀) ?_
  · filter_upwards [a1] with g h2
    rw [hr₀, ← N47_2Fin.slit_eq] at h2
    exact h2.symm
  · filter_upwards [hc'] with g h2 hg z hz
    obtain ⟨-, hcn⟩ := h2 hg.1.1
    obtain ⟨hzH, h4⟩ := hb'.supp (uni_tr _) hz
    obtain ⟨z', hz', e, -⟩ := hcn.ot_sub (hg.1.2 h4)
    obtain ⟨l, hl⟩ := hcn.stp
    have e' : z = localCoord (d.slit K w g).state.chart z' := add_right_cancel e
    refine ⟨hzH, fun h5 => ?_⟩
    have h6 := hl.geo.up ⟨z', hz', rfl⟩
    rw [hl.pt_loc (subset_closure hz'), ← e'] at h6
    exact h6.2 h5
  · filter_upwards [a2, hdat.same] with g h2 h3 h4
    rw [hr₀, ← N47_2Fin.slit_eq] at h2
    exact h3.2.1.trans (h2 h4)

end IGBlueprint.Lib.N47_4Fin
