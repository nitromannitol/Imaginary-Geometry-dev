import IGBlueprint.Lib.N49_3FinCrv
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N1_1Stop
import IGBlueprint.Lib.N17_3FinClock

/-!
# Node 49.3: from the two steps on curves to the clauses of the statement

`splitLaw_of`: the clause on splits, for every curve in the closed half-plane which starts on its boundary. `cells_eq`: the last clause.
`trace_part`: the trace of a prefix.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem trace_part (c : Curve) {s : ℝ} (hs : s ∈ I) : (c.part 0 s).trace = c.run '' Icc 0 s := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s * u, ⟨mul_nonneg hs.1 hu.1, mul_le_of_le_one_right hs.1 hu.2⟩, (N17_1Fin.part_run c hs hu).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [N17_1Fin.part_run c hs ⟨le_rfl, zero_le_one⟩, mul_zero, le_antisymm (hv.2.trans h0.symm.le) hv.1]
    · refine ⟨v / s, ⟨div_nonneg hv.1 h0.le, (div_le_one h0).2 hv.2⟩, ?_⟩
      rw [N17_1Fin.part_run c hs ⟨div_nonneg hv.1 h0.le, (div_le_one h0).2 hv.2⟩, mul_div_cancel₀ _ h0.ne']

theorem trace_prefix {A X : Curve} (h : A.Prefix X) : A.trace ⊆ X.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [trace_part X ht]
  exact image_mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩

theorem start_prefix {A X : Curve} (h : A.Prefix X) : A.start = X.start := by
  obtain ⟨t, ht, rfl⟩ := h
  show (X.part 0 t).run 0 = X.run 0
  rw [N17_1Fin.part_run X ht ⟨le_rfl, zero_le_one⟩, mul_zero]

/-- A component of the smaller cut contains each component of the larger one. -/
theorem face_mono {A B : Curve} (h : B.trace ⊆ A.trace) {U : Region} (hU : U ∈ A.faces) {x : Sph} (hx : x ∈ U) :
    connectedComponentIn (half \ B.trace) x ∈ B.faces ∧ U ⊆ connectedComponentIn (half \ B.trace) x := by
  have h1 : half \ A.trace ⊆ half \ B.trace := fun y hy => ⟨hy.1, fun h2 => hy.2 (h h2)⟩
  refine ⟨⟨x, h1 (face_sub hU hx), rfl⟩, ?_⟩
  rw [face_eq hU hx]
  exact connectedComponentIn_mono _ h1

/-- **The clause on splits.** -/
theorem splitLaw_of (hC : CutStep) (hL : LoseStep) {X : Curve} (h1 : X.start ∈ frontier half) (h2 : X.trace ⊆ closure half) :
    X.splitLaw := by
  intro A hA U V hUV
  obtain ⟨hU, hV, hne, hp⟩ := hUV
  have hA1 : A.start ∈ frontier half := by rwa [start_prefix hA]
  have hA2 := (trace_prefix hA).trans h2
  constructor
  · intro W hW hpW
    have := hC A hA1 hA2 U hU V hV W hW fun B hB => by
      obtain ⟨O, hO, h3⟩ := hp B hB
      obtain ⟨O', hO', h4⟩ := hpW B hB
      obtain ⟨x, hx⟩ := face_ne hU
      have h5 : O = O' := face_unique hO hO' (h3 (Or.inl hx)) (h4 (Or.inl hx))
      subst h5
      exact ⟨O, hO, union_subset h3 (subset_union_right.trans h4)⟩
    rcases this with h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    refine hne (hL A hA1 hA2 U hU V hV (fun B hB => ?_) hcon.1 hcon.2)
    obtain ⟨O, hO, h3, h4⟩ := h B hB
    exact ⟨⟨O, hO, subset_union_left.trans h3, h4⟩, O, hO, subset_union_right.trans h3, h4⟩

/-- **The last clause**: two targets with the same path up to the full fusions lie in the same component. -/
theorem cells_eq (hL : LoseStep) {A : Curve} (h1 : A.start ∈ frontier half) (h2 : A.trace ⊆ closure half) {u v : ℂ}
    (hu : pt u ∈ A.atPoint u) (hv : pt v ∈ A.atPoint v) (hu1 : ¬ A.collarAt (A.atPoint u)) (hv1 : ¬ A.collarAt (A.atPoint v))
    (hu2 : ∀ B : Curve, B.StrictPrefix A → B.collarAt (B.atPoint u)) (hv2 : ∀ B : Curve, B.StrictPrefix A → B.collarAt (B.atPoint v)) :
    A.atPoint u = A.atPoint v := by
  have hU : A.atPoint u ∈ A.faces := ⟨pt u, connectedComponentIn_subset _ _ hu, rfl⟩
  have hV : A.atPoint v ∈ A.faces := ⟨pt v, connectedComponentIn_subset _ _ hv, rfl⟩
  refine hL A h1 h2 _ hU _ hV (fun B hB => ⟨?_, ?_⟩) hu1 hv1
  · have := face_mono (trace_prefix hB.1) hU hu
    exact ⟨_, this.1, this.2, hu2 B hB⟩
  · have := face_mono (trace_prefix hB.1) hV hv
    exact ⟨_, this.1, this.2, hv2 B hB⟩

/-- The trace of a strict prefix of a curve given on any clock is the trace up to an earlier time of this clock. -/
theorem strict_trace {F : ℝ → Sph} (hF : ContinuousOn F I) {B : Curve} (hB : B.StrictPrefix (Curve.ofFun F)) :
    ∃ s ∈ Ico (0 : ℝ) 1, B.trace = F '' Icc 0 s := by
  obtain ⟨⟨t, ht, rfl⟩, hne⟩ := hB
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hF
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have ht1 : t ≠ 1 := fun h => hne (by rw [h]; exact N1_1.part_zero_one _)
  obtain ⟨s, hs, hst⟩ := hφ.surj ht
  have h1 : φ 1 = 1 := by
    obtain ⟨v, hv, h⟩ := hφ.surj h1I
    exact le_antisymm (hφ.maps h1I).2 (h.ge.trans (hφ.mono hv h1I hv.2))
  refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => ht1 (by rw [← hst, h, h1])⟩, ?_⟩
  rw [trace_part _ ht]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hφ.surj ⟨hy.1, hy.2.trans ht.2⟩
    rcases le_total v s with h | h
    · exact ⟨v, ⟨hv.1, h⟩, (hφ.run v hv).symm⟩
    · have h3 : φ v = φ s := le_antisymm (hst ▸ hy.2) (hφ.mono hs hv h)
      exact ⟨s, ⟨hs.1, le_rfl⟩, by rw [h3, hφ.run s hs]⟩
  · rintro ⟨v, hv, rfl⟩
    have hvI : v ∈ I := ⟨hv.1, hv.2.trans hs.2⟩
    exact ⟨φ v, ⟨(hφ.maps hvI).1, hst ▸ hφ.mono hvI hs hv.2⟩, hφ.run v hvI⟩

end IGBlueprint.Lib.N49_3Fin
