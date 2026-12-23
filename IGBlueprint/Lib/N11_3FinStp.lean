import IGBlueprint.Lib.N11_1RepAsmC
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1FinOne
import IGBlueprint.Lib.N11_1FinStp
import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_1FinCap
import IGBlueprint.Lib.N11_1RepConv
import IGBlueprint.Lib.N11_1RepRead
import IGBlueprint.Lib.N11_1RepNear
import IGBlueprint.Lib.N15_4FinStop

/-! # Node 11.3: the physical law up to the first hit of a set is the law of the records

`stop_path`: if the arcs of `Φ` end at their first hit of `Z` and are shielded from the gates, then a path has its arc in `Φ`
exactly if it is confined for the stop at the preimage of `Z`, and then the record is the arc. `stop_law`: the
same for the laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N11_1FinHit (Reg)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Rep (Kc kc_compact into_cont prefix_sub)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

local notation "I" => unitInterval

/-! ### Curves -/

variable {F : ℝ → Sph}

theorem simple_ofFun (hF : ContinuousOn F I) (hi : InjOn F I) : (Curve.ofFun F).Simple := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hF
  intro t ht t' ht' e
  obtain ⟨s, hs, rfl⟩ := h5 t ht
  obtain ⟨s', hs', rfl⟩ := h5 t' ht'
  rw [h6 s hs, h6 s' hs'] at e
  rw [hi hs hs' e]

theorem ends_ofFun (hF : ContinuousOn F I) : (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hF
  have a := h6 0 ⟨le_rfl, zero_le_one⟩
  have b := h6 1 ⟨zero_le_one, le_rfl⟩
  rw [h4] at a; rw [h4'] at b
  exact ⟨a, b⟩

theorem ends_upTo {u : ℝ} (hu : 0 ≤ u) (hF : ContinuousOn F (Icc 0 u)) :
    (upTo F u).start = F 0 ∧ (upTo F u).finish = F u := by
  have h := ends_ofFun (upTo_cont hu hF)
  simpa [upTo] using h

theorem simple_upTo {u : ℝ} (hu : 0 < u) (hF : ContinuousOn F (Icc 0 u)) (hi : InjOn F (Icc 0 u)) : (upTo F u).Simple := by
  refine simple_ofFun (upTo_cont hu.le hF) fun s hs t ht e => ?_
  exact mul_left_cancel₀ hu.ne' (hi (scale_mem' hu.le hs) (scale_mem' hu.le ht) e)

/-- The first hit of a part of a path. -/
theorem through_upTo {u τ : ℝ} {A : Set Sph} (hu : 0 ≤ u) (hF : ContinuousOn F (Icc 0 u)) (hA : IsClosed A)
    (hτ : τ ∈ Icc 0 u) (h1 : ∀ s ∈ Icc 0 u, s < τ → F s ∉ A) (h2 : F τ ∈ A) : (upTo F u).through A = upTo F τ := by
  obtain ⟨σ, hσ, a1, a2, a3⟩ := through_spec (upTo_cont hu hF) hA
  have e : (upTo F u).through A = upTo (fun x => F (u * x)) σ := a3
  have e2 : upTo (fun x => F (u * x)) σ = upTo F (u * σ) := by
    refine N5_2.ofFun_congr fun x _ => ?_
    simp only [mul_assoc]
  rw [e, e2]
  congr 1
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_mul]; exact (le_antisymm hτ.2 hτ.1).symm
  have h3 : τ / u ∈ I := ⟨div_nonneg hτ.1 hu, (div_le_one hu').2 hτ.2⟩
  have h4 : u * (τ / u) = τ := mul_div_cancel₀ τ hu'.ne'
  rcases lt_trichotomy (u * σ) τ with h | h | h
  · have h5 : σ < 1 := by
      by_contra h6
      have : σ = 1 := le_antisymm hσ.2 (not_lt.1 h6)
      rw [this, mul_one] at h; exact absurd hτ.2 (not_le.2 h)
    exact absurd (a2 h5) (h1 _ (scale_mem' hu hσ) h)
  · exact h
  · refine absurd ?_ (a1 (τ / u) h3 ((div_lt_iff₀' hu').2 h))
    simp only [h4]; exact h2

theorem mem_trace_rep {c : Curve} {A : Set Sph} : (∃ t : I, c.rep t ∈ A) ↔ (c.trace ∩ A).Nonempty := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨_, N17_2Chart.rep_mem_trace c t, ht⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [← N1_2.run_eq_rep]; exact h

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

/-- What is needed of the arcs: they end at their first hit of `Z`, and they do not begin there. -/
structure Arcs (Z : Set Sph) (Φ : Set Curve) : Prop where
  closed : IsClosed Z
  meas : MeasurableSet Φ
  first : ∀ x ∈ Φ, x.through Z = x
  fin : ∀ x ∈ Φ, x.finish ∈ Z
  st : ∀ x ∈ Φ, x.start ∉ Z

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
  have hfγ : ContinuousOn (P.d.f ∘ γ) I := hfc.comp hγ p.shut
  have hmp : a.path.map P.d.f = Curve.ofFun (P.d.f ∘ γ) := by
    rw [p.path]; exact map_path hγ (hfc.mono (by rintro _ ⟨v, hv, rfl⟩; exact p.shut v hv))
  obtain ⟨τ, hτ, a1, a2, a3⟩ := through_spec hfγ hΦ.closed
  rw [hmp, a3]
  have hsub : ∀ {u : ℝ}, u ∈ I → Icc 0 u ⊆ I := fun hu => Icc_subset_Icc_right hu.2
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

end IGBlueprint.Lib.N11_3Fin
