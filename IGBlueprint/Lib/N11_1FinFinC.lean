import IGBlueprint.Lib.N11_1FinFinB

/-!
# Node 11.1, `Finish`, part C: the records of two paths which follow each other

`record_eq`: a confined record of the first path is a confined record of the second one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_1FinFin

open IGBlueprint
open scoped Classical in
/-- The decision of the stopping rule. -/
def cl (S : PrefixStop) (y : Curve) : Curve := if y ∈ S.hits then S.cut y else y

/-- The record of a path in the chart with inverse `j`. -/
def rd (S : PrefixStop) (W : Set Sph) (j : Sph → Sph) (γ : ℝ → Sph) : Curve :=
  cl S (((Curve.ofFun γ).through W).map j)

local notation "I" => unitInterval

variable {Q : Set Sph} {c c' : Sph → Sph} {W W' X X' : Set Sph} {γ γ' : ℝ → Sph}

theorem Leg.inv (hQ : IsCompact Q) (h : Leg Q c W X γ) : ContinuousOn (InverseOn c Q) (c '' Q) :=
  N14_1.continuousOn_inverseOn hQ h.cont h.inj

/-- The path in the chart. -/
theorem Leg.pull (hQ : IsCompact Q) (h : Leg Q c W X γ) {u : ℝ} (hu : u ≤ 1)
    (hin : ∀ v ∈ Icc 0 u, γ v ∈ c '' Q) : ContinuousOn (InverseOn c Q ∘ γ) (Icc 0 u) :=
  (h.inv hQ).comp (h.path.mono (Icc_subset_Icc_right hu)) hin

theorem Leg.push (hQ : IsCompact Q) (h : Leg Q c W X γ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1)
    (hin : ∀ v ∈ Icc 0 u, γ v ∈ c '' Q) : (upTo (InverseOn c Q ∘ γ) u).map c = upTo γ u := by
  rw [map_upTo hu0 (h.pull hQ hu hin) (h.cont.mono ?_)]
  · exact upTo_congr hu0 fun v hv => (N14_1.inverseOn_spec (hin v hv)).2
  · rintro _ ⟨v, hv, rfl⟩
    exact (N14_1.inverseOn_spec (hin v hv)).1

/-- The path up to the wall. -/
theorem Leg.first (hQ : IsCompact Q) (h : Leg Q c W X γ) : ∃ τ ∈ I, (∀ s ∈ I, s < τ → γ s ∉ W) ∧
    (τ < 1 → γ τ ∈ W) ∧ (∀ v ∈ Icc 0 τ, γ v ∈ c '' Q) ∧
    ((Curve.ofFun γ).through W).map (InverseOn c Q) = upTo (InverseOn c Q ∘ γ) τ := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := through_spec h.path h.wall
  have h5 := h.stay τ h1 h2
  refine ⟨τ, h1, h2, h3, h5, ?_⟩
  rw [h4]
  refine map_upTo h1.1 (h.path.mono (Icc_subset_Icc_right h1.2)) ((h.inv hQ).mono ?_)
  rintro _ ⟨v, hv, rfl⟩
  exact h5 v hv

/-- **The records agree.** -/
theorem record_eq (hQ : IsCompact Q) (h : Leg Q c W X γ) (h' : Leg Q c' W' X' γ')
    (eW : ∀ q ∈ Q, c q ∈ W ↔ c' q ∈ W') (eX : ∀ q ∈ Q, c q ∈ X ↔ c' q ∈ X')
    (f : Fw Q c c' W γ γ') (f' : Fw Q c' c W' γ' γ) {S : PrefixStop} (hS : S.Valid)
    (h2 : Disjoint ((rd S W (InverseOn c Q) γ).map c).trace X) :
    (((rd S W' (InverseOn c' Q) γ').map c').Prefix (Curve.ofFun γ') ∧
      Disjoint ((rd S W' (InverseOn c' Q) γ').map c').trace X') ∧
      rd S W (InverseOn c Q) γ = rd S W' (InverseOn c' Q) γ' := by
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := h.first hQ
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := h'.first hQ
  obtain ⟨r, hr⟩ : ∃ r, r = rd S W (InverseOn c Q) γ := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = rd S W' (InverseOn c' Q) γ' := ⟨_, rfl⟩
  rw [← hr] at h2 ⊢
  rw [← hr']
  unfold rd at hr hr'
  rw [t5] at hr
  rw [s5] at hr'
  unfold cl at hr hr'
  have hcy := h.pull hQ t1.2 t4
  -- the record is a part of the path
  obtain ⟨u, hu, hru, hend⟩ : ∃ u ∈ Icc 0 τ, r = upTo (InverseOn c Q ∘ γ) u ∧
      (upTo (InverseOn c Q ∘ γ) τ ∉ S.hits → u = τ) := by
    by_cases hy : upTo (InverseOn c Q ∘ γ) τ ∈ S.hits
    · rw [ite_eq_left hy] at hr
      obtain ⟨u, hu, e⟩ := (prefix_upTo t1.1 hcy).1 (hS.2.2 _ hy).1
      exact ⟨u, hu, hr.trans e, fun h => absurd hy h⟩
    · rw [ite_eq_right hy] at hr
      exact ⟨τ, ⟨t1.1, le_rfl⟩, hr, fun _ => rfl⟩
  have huI : u ∈ I := ⟨hu.1, hu.2.trans t1.2⟩
  have hinu : ∀ v ∈ Icc 0 u, γ v ∈ c '' Q := fun v hv => t4 v ⟨hv.1, hv.2.trans hu.2⟩
  have hX : ∀ v ∈ Icc 0 u, γ v ∉ X := by
    rw [hru, h.push hQ hu.1 huI.2 hinu, trace_upTo hu.1 (h.path.mono (Icc_subset_Icc_right huI.2))] at h2
    exact fun v hv => disjoint_left.1 h2 (mem_image_of_mem _ hv)
  obtain ⟨φ, hφ, hφ1, hφe⟩ := follow hQ h h' eW f f' huI fun v hv hw => hX v hv (h.sub hw)
  have hφ0 : 0 ≤ φ u := hφ.pos ⟨hu.1, le_rfl⟩
  have hφI : φ u ∈ I := ⟨hφ0, hφ1⟩
  have hsame : ∀ w ∈ Icc 0 (φ u), γ' w ∈ c' '' Q ∧ γ' w ∉ X' := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := hφ.surj hu.1 hw
    obtain ⟨q, hq, a1, a2⟩ := hφ.same v hv
    rw [← a2]
    exact ⟨mem_image_of_mem _ hq, fun hx => hX v hv (a1 ▸ (eX q hq).2 hx)⟩
  have hφσ : φ u ≤ σ := by
    by_contra hlt
    rw [not_le] at hlt
    exact (hsame σ ⟨s1.1, hlt.le⟩).2 (h'.sub (s3 (hlt.trans_le hφ1)))
  -- the same record
  have hrr : r = upTo (InverseOn c' Q ∘ γ') (φ u) := by
    rw [hru]
    refine upTo_clock hu.1 hφ.zero rfl hφ.mono.monotoneOn hφ.cont
      (h'.pull hQ hφ1 fun w hw => (hsame w hw).1) fun v hv => ?_
    obtain ⟨q, hq, a1, a2⟩ := hφ.same v hv
    have b1 := N14_1.inverseOn_spec (hinu v hv)
    have hv' : φ v ∈ Icc 0 (φ u) := ⟨hφ.pos hv, hφ.le hv⟩
    have b2 := N14_1.inverseOn_spec (hsame _ hv').1
    exact (h.inj b1.1 hq (b1.2.trans a1.symm)).trans (h'.inj b2.1 hq (b2.2.trans a2.symm)).symm
  have hpre : r.Prefix (upTo (InverseOn c' Q ∘ γ') σ) :=
    (prefix_upTo s1.1 (h'.pull hQ s1.2 s4)).2 ⟨φ u, ⟨hφ0, hφσ⟩, hrr⟩
  have hrec : r = r' := by
    by_cases hy : upTo (InverseOn c Q ∘ γ) τ ∈ S.hits
    · rw [ite_eq_left hy] at hr
      rw [hr] at hpre
      obtain ⟨d1, d2⟩ := (hS.2.2 _ hy).2 _ hpre
      rw [ite_eq_left d1] at hr'
      rw [hr, hr', d2]
    · have hut := hend hy
      have hu1 : u = 1 := by
        by_contra hne
        exact hX u ⟨hu.1, le_rfl⟩ (h.sub (hut ▸ t3 (hut ▸ lt_of_le_of_ne huI.2 hne)))
      have hσ : σ = φ u := le_antisymm (s1.2.trans_eq (hφe hu1).symm) hφσ
      rw [ite_eq_right hy] at hr
      rw [hσ, ← hrr, hr, ite_eq_right hy] at hr'
      rw [hr, hr']
  refine ⟨?_, hrec⟩
  rw [← hrec, hrr, h'.push hQ hφ0 hφ1 fun w hw => (hsame w hw).1]
  refine ⟨(prefix_iff h'.path).2 ⟨_, hφI, rfl⟩, ?_⟩
  rw [trace_upTo hφ0 (h'.path.mono (Icc_subset_Icc_right hφ1))]
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (hsame w hw).2

end IGBlueprint.Lib.N11_1FinFin
