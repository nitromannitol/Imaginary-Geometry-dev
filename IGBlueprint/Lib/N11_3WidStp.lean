import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.3 for wider gates: the physical law up to the first hit of a set is the law of the records

`stop_path`: if the arcs of `Φ` end at their first hit of `Z` and are shielded from the gates, then a path has its arc in `Φ`
exactly if it is confined for the stop at the preimage of `Z`, and then the record is the arc. `stop_law`: the
same for the laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero dom_point excl_iff excl_imp fw gate_right left_limit leg near_common
  point_dom rect_rails right_limit same_gate same_record stay_core wall_closed wall_iff wall_imp
  wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin
open IGBlueprint.Lib.N11_1FinHit (Reg)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Rep (prefix_sub)
open IGBlueprint.Lib.Wid.N11_1Rep (Kc kc_compact into_cont)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

/-! ### Curves -/

variable {F : ℝ → Sph}

/-! ### One path -/

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {Z : Set Sph} {Φ : Set Curve} {a : Stage}

/-- The preimage of `Z` in the core. -/
def Zc (P : Partition n) (Z : Set Sph) : Set Sph := closure half ∩ (P.d.f ∘ P.core) ⁻¹' Z

theorem phys_cont (h : P.valid N B δ) : ContinuousOn (P.d.f ∘ P.core) (closure half) :=
  h.1.2.1.2.comp (core_cont h) (N11_1FinSta.core_maps h)

theorem Zc_closed (h : P.valid N B δ) (hZ : IsClosed Z) : IsClosed (Zc P Z) :=
  (phys_cont h).preimage_isClosed_of_isClosed isClosed_closure hZ

/-- The records which are arcs of `Φ`. -/
def Kp (P : Partition n) (Φ : Set Curve) : Set Curve := {e | e.trace ⊆ closure half ∧ P.physical e ∈ Φ}

/-- The arcs of `Φ` are shielded in one partition. -/
def Shd (P : Partition n) (Φ : Set Curve) : Prop :=
  ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → c.map P.d.f ∈ Φ →
    c.trace ⊆ closure P.common ∧ Disjoint c.trace P.excluded

theorem stop_path (h : P.valid N B δ) (hΦ : Arcs Z Φ) (hs : Shd P Φ) (ha : Reg a)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) :
    ((a.path.map P.d.f).through Z ∈ Φ ↔ P.confined (setStop (Zc P Z)) a.path ∧
      P.read (setStop (Zc P Z)) a.path ∈ Kp P Φ) ∧
    ((a.path.map P.d.f).through Z ∈ Φ →
      P.physical (P.read (setStop (Zc P Z)) a.path) = (a.path.map P.d.f).through Z) := by
  obtain ⟨γ, ρ, σ, p⟩ := exists_par ha.gen ha.pos
  have L := leg h p ha.gen hi
  have hfc : ContinuousOn P.d.f (closure half) := h.1.2.1.2
  have hγ := p.cont
  have hfγ : ContinuousOn (P.d.f ∘ γ) unitInterval := hfc.comp hγ p.shut
  have hmp : a.path.map P.d.f = Curve.ofFun (P.d.f ∘ γ) := by
    rw [p.path]; exact map_path hγ (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv))
  obtain ⟨τ, hτ, a1, a2, a3⟩ := through_spec hfγ hΦ.closed
  rw [hmp, a3]
  have hsub : ∀ {u : ℝ}, u ∈ unitInterval → Icc 0 u ⊆ unitInterval := fun hu => Icc_subset_Icc_right hu.2
  have hγ0 : γ 0 = pt 0 := p.start ha.gen
  -- from the arc to the record
  have key : upTo (P.d.f ∘ γ) τ ∈ Φ → (P.confined (setStop (Zc P Z)) a.path ∧
      P.read (setStop (Zc P Z)) a.path ∈ Kp P Φ) ∧
      P.physical (P.read (setStop (Zc P Z)) a.path) = upTo (P.d.f ∘ γ) τ := by
    intro hx
    obtain ⟨b1, b2⟩ := ends_upTo hτ.1 (hfγ.mono (hsub hτ))
    have hfin : P.d.f (γ τ) ∈ Z := by have := hΦ.fin _ hx; rwa [b2] at this
    have hτ0 : 0 < τ := by
      refine lt_of_le_of_ne hτ.1 fun e => ?_
      have h1 := hΦ.st _ hx
      rw [b1] at h1
      rw [← e] at hfin; exact h1 hfin
    have hinj : InjOn γ (Icc 0 τ) := by
      have hlt : ∀ s ∈ Icc 0 τ, s < τ → γ s ≠ γ τ := fun s hs h1 e =>
        a1 s (hsub hτ hs) h1 (by show P.d.f (γ s) ∈ Z; rw [e]; exact hfin)
      intro s hs t ht e
      rcases hs.2.eq_or_lt with rfl | h1 <;> rcases ht.2.eq_or_lt with h2 | h2
      · exact h2.symm
      · exact absurd e.symm (hlt t ht h2)
      · rw [h2] at e; exact absurd e (hlt s hs h1)
      · exact L.simple ⟨hs.1, h1.trans_le hτ.2⟩ ⟨ht.1, h2.trans_le hτ.2⟩ e
    have hc1 : (upTo γ τ).trace = γ '' Icc 0 τ := trace_upTo hτ.1 (hγ.mono (hsub hτ))
    obtain ⟨s1, s2⟩ := hs (upTo γ τ) (simple_upTo hτ0 (hγ.mono (hsub hτ)) hinj)
      ((ends_upTo hτ.1 (hγ.mono (hsub hτ))).1.trans hγ0)
      (by rw [hc1]; rintro _ ⟨v, hv, rfl⟩; exact p.shut v (hsub hτ hv))
      (by rw [map_upTo hτ.1 (hγ.mono (hsub hτ)) (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v (hsub hτ hv)))]; exact hx)
    rw [hc1] at s1 s2
    have hin : ∀ v ∈ Icc 0 τ, γ v ∈ P.core '' closure half := fun v hv => by
      rw [← N11_1FinSta.closure_common h]; exact s1 (mem_image_of_mem _ hv)
    have hnW : ∀ v ∈ Icc 0 τ, γ v ∉ P.wall := fun v hv h1 =>
      disjoint_left.1 s2 (mem_image_of_mem _ hv) (N11_1FinFin.wall_sub h h1)
    obtain ⟨u, t1, t2, t3, t4, t5⟩ := L.first half_compact
    have hτu : τ ≤ u := by
      by_contra h1
      exact hnW u ⟨t1.1, (not_le.1 h1).le⟩ (t3 ((not_le.1 h1).trans_le hτ.2))
    have hcy : ContinuousOn (P.into ∘ γ) (Icc 0 u) := L.pull half_compact t1.2 t4
    have hsp : ∀ v ∈ Icc 0 u, P.into (γ v) ∈ closure half ∧ P.core (P.into (γ v)) = γ v := fun v hv =>
      N14_1.inverseOn_spec (t4 v hv)
    have hy5 : ((Curve.ofFun γ).through P.wall).map P.into = upTo (P.into ∘ γ) u := t5
    have hZm : ∀ v ∈ Icc 0 u, (P.into ∘ γ) v ∈ Zc P Z ↔ P.d.f (γ v) ∈ Z := fun v hv => by
      show P.into (γ v) ∈ closure half ∧ P.d.f (P.core (P.into (γ v))) ∈ Z ↔ _
      rw [(hsp v hv).2]
      exact ⟨fun h => h.2, fun h => ⟨(hsp v hv).1, h⟩⟩
    have hyh : upTo (P.into ∘ γ) u ∈ (setStop (Zc P Z)).hits := by
      refine mem_trace_rep.2 ⟨(P.into ∘ γ) τ, ?_, (hZm τ ⟨hτ.1, hτu⟩).2 hfin⟩
      rw [trace_upTo t1.1 hcy]; exact mem_image_of_mem _ ⟨hτ.1, hτu⟩
    have hr : P.read (setStop (Zc P Z)) a.path = upTo (P.into ∘ γ) τ := by
      have h1 : P.read (setStop (Zc P Z)) a.path = (setStop (Zc P Z)).cut (upTo (P.into ∘ γ) u) := by
        unfold Partition.read
        simp only
        rw [p.path, hy5, ite_eq_left hyh]
      rw [h1]
      exact through_upTo t1.1 hcy (Zc_closed h hΦ.closed) ⟨hτ.1, hτu⟩ (fun s hs h2 h3 =>
        a1 s (hsub t1 hs) h2 ((hZm s hs).1 h3)) ((hZm τ ⟨hτ.1, hτu⟩).2 hfin)
    have hcyτ := hcy.mono (Icc_subset_Icc_right hτu)
    have htr : (upTo (P.into ∘ γ) τ).trace ⊆ closure half := by
      rw [trace_upTo hτ.1 hcyτ]; rintro _ ⟨v, hv, rfl⟩; exact (hsp v ⟨hv.1, hv.2.trans hτu⟩).1
    have hph : P.physical (upTo (P.into ∘ γ) τ) = upTo (P.d.f ∘ γ) τ := by
      unfold Partition.physical
      rw [map_upTo hτ.1 hcyτ ((phys_cont h).mono (by
        rintro _ ⟨v, hv, rfl⟩; exact (hsp v ⟨hv.1, hv.2.trans hτu⟩).1))]
      refine upTo_congr hτ.1 fun v hv => ?_
      show P.d.f (P.core (P.into (γ v))) = P.d.f (γ v)
      rw [(hsp v ⟨hv.1, hv.2.trans hτu⟩).2]
    have hco : (upTo (P.into ∘ γ) τ).map P.core = upTo γ τ := L.push half_compact hτ.1 hτ.2 hin
    rw [hr]
    refine ⟨⟨?_, htr, by rw [hph]; exact hx⟩, hph⟩
    show ((P.read _ a.path).map P.core).Prefix a.path ∧ Disjoint ((P.read _ a.path).map P.core).trace P.excluded
    rw [hr, hco, hc1, p.path]
    exact ⟨(prefix_iff hγ).2 ⟨τ, hτ, rfl⟩, s2⟩
  refine ⟨⟨fun hx => (key hx).1, fun ⟨h1, h2⟩ => ?_⟩, fun hx => (key hx).2⟩
  -- from the record to the arc
  obtain ⟨h3, h4⟩ := h1
  set e := P.read (setStop (Zc P Z)) a.path with he
  rw [p.path] at h3
  obtain ⟨u, hu, hue⟩ := (prefix_iff hγ).1 h3
  have h5 : P.physical e = upTo (P.d.f ∘ γ) u := by
    have h6 : (e.map P.core).map P.d.f = P.physical e :=
      N17_2Chart.map_map half_compact half_compact h2.1 (core_cont h) (N11_1FinSta.core_maps h) hfc
    rw [← h6]
    have h7 : e.map P.core = upTo γ u := hue
    rw [h7]
    exact map_upTo hu.1 (hγ.mono (hsub hu)) (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v (hsub hu hv)))
  have h6 : upTo (P.d.f ∘ γ) u ∈ Φ := h5 ▸ h2.2
  have h7 : P.d.f (γ u) ∈ Z := by
    have := hΦ.fin _ h6
    rwa [(ends_upTo hu.1 (hfγ.mono (hsub hu))).2] at this
  have h8 : τ ≤ u := not_lt.1 fun h9 => a1 u hu h9 h7
  have h9 : P.d.f (γ τ) ∈ Z := by
    rcases h8.eq_or_lt with rfl | h9
    · exact h7
    · exact a2 (h9.trans_le hu.2)
  have h10 := hΦ.first _ h6
  rw [through_upTo hu.1 (hfγ.mono (hsub hu)) hΦ.closed ⟨hτ.1, h8⟩ (fun s hs h => a1 s (hsub hu hs) h) h9] at h10
  rw [h10]; exact h6

end IGBlueprint.Lib.Wid.N11_3Fin
