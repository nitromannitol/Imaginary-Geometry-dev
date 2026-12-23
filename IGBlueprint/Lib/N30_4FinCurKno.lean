import IGBlueprint.Lib.N30_4FinCurPast

/-!
# Node 30.4: the last cut of the own ray, read from its two stops

`tq`: the infimum of the rational times between the two stops at which a given event holds. `stop_tq`: with a far field which is
a function of the ray up to the first stop, this is an own optional time of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
  {i : Fin n} {k : ℕ} {s₀ ρ : ℝ} {c : ℂ}

/-- The stored past of the ray up to the time `t`. -/
def Pst (d : Survey n) (γ : Ω → Fin n → Ray) (i : Fin n) (t : ℝ) (x : Ω) : Reports n :=
  Request.report d.b.U d.z (γ x) [⟨i, .cut t, true⟩] .all

omit [MeasurableSpace Ω] in
theorem pst_eq (t : ℝ) (x : Ω) : Pst d γ i t x = [eN (γ x) i (oN d (γ x) i t) t] := report_one _ _ _

theorem measurable_single {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : A → B} (hf : Measurable f) :
    Measurable fun a => [f a] := by
  have := N25_1Fin.measurable_append (f := fun _ : A => ([] : List B)) measurable_const hf
  exact this

theorem measurable_two {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f g : A → B} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => [f a, g a] := by
  have := N25_1Fin.measurable_append (measurable_single hf) hg
  exact this

/-- **Events of the past up to `v` are read from the past up to `t`.** -/
theorem rd_past [NeZero n] (hs : d.samples P h γ) {v t : ℝ} (hv : v ≤ t) {A : Set Ω}
    (hA : Rd P (snocRun (run0 h γ) (fun _ => i) fun _ => .cut v).Z A) : Rd P (Pst d γ i t) A := by
  have h1 : Measurable fun L : Reports n => rM d.b.U i ((entry L 0).2.2.2, v, v) :=
    (measurable_rM _ _).comp ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))).prodMk
      measurable_const)
  refine hA.comp (f := fun L => [geo d.b.U d.z (rM d.b.U i ((entry L 0).2.2.2, v, v), false)])
    (measurable_single ((measurable_geo d.b.U d.z).comp (h1.prodMk measurable_const))) ?_
  filter_upwards [ae_rays' hs] with x hx
  have h2 : entry (Pst d γ i t x) 0 = eN (γ x) i (oN d (γ x) i t) t := by rw [pst_eq]; rfl
  rw [h2, eN_eq (hx i) hv hv, Z_snoc]
  have h3 : (run0 h γ).Z x = [] := List.length_eq_zero_iff.1 (length_Z (r := run0 h γ) x)
  rw [h3, List.nil_append]
  congr 1
  have h4 : rep1 d.b.U d.z (γ x) .geometric 0 ⟨i, .cut v, false⟩ =
      rep1 d.b.U d.z (γ x) .geometric (oN d (γ x) i v) ⟨i, .cut v, false⟩ := rfl
  show _ = rep1 d.b.U d.z (γ x) .geometric 0 ⟨i, .cut v, false⟩
  rw [h4, geo_rep1 hx]
  rfl

/-- The events read from an observation. -/
@[instance_reducible] def rdS (P : Measure Ω) {H : Type} [MeasurableSpace H] (Z : Ω → H) : MeasurableSpace Ω where
  MeasurableSet' A := Rd P Z A
  measurableSet_empty := (Rd.const False).congr (ae_of_all _ fun x => by simp)
  measurableSet_compl _ hA := hA.compl
  measurableSet_iUnion _ hA := Rd.iUnion hA

/-- A real function whose levels are read is a function of the observation. -/
theorem exists_val {H : Type} [MeasurableSpace H] {Z : Ω → H} {f : Ω → ℝ} (hf : ∀ t, Rd P Z {x | f x ≤ t}) :
    ∃ σ : H → ℝ, Measurable σ ∧ ∀ᵐ x ∂P, f x = σ (Z x) := by
  have h1 : Measurable[rdS P Z] f := by
    let _ := rdS P Z
    exact measurable_of_Iic hf
  exact known_factor fun B hB => h1 hB

theorem exists_sg [NeZero n] (hs : d.samples P h γ) (t : ℝ) :
    ∃ σ : Reports n → ℝ, Measurable σ ∧ ∀ᵐ x ∂P, min (sg d γ i k s₀ x) t = σ (Pst d γ i t x) := by
  refine exists_val fun v => ?_
  by_cases hv : t ≤ v
  · exact (Rd.const True).congr (ae_of_all _ fun x => iff_of_true trivial ((min_le_right _ _).trans hv))
  · refine (rd_past hs (not_le.1 hv).le (rd_sg (i := i) (k := k) (s₀ := s₀) hs v)).congr (ae_of_all _ fun x => ?_)
    show _ ≤ v ↔ min _ t ≤ v
    simp only [min_le_iff, hv, or_false]

/-- The record at the first stop and at the time `q`, from the record at the two stops. -/
def Ph [NeZero n] (U : Window) (i : Fin n) (q : ℝ) (L : Reports n) : Reports n :=
  [entry L 0, rM U i ((entry L 1).2.2.2, tcv (entry L 0).2.1, q)]

theorem measurable_Ph [NeZero n] (U : Window) (i : Fin n) (q : ℝ) : Measurable (Ph U i q) := by
  have hc : ∀ j, Measurable fun L : Reports n => tcv (entry L j).2.1 := fun j =>
    measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp (measurable_entry j)))
  exact measurable_two (measurable_entry 0) ((measurable_rM _ _).comp ((measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_entry 1)))).prodMk ((hc 0).prodMk measurable_const)))

omit [MeasurableSpace Ω] in
theorem ph_eq [NeZero n] {p : Seed} {x : Ω} (hx : Rg p (around d.b.U (d.z i)) (γ x i)) {q : ℝ} (hq : q ≤ tT d γ i k s₀ ρ c x) :
    Ph d.b.U i q ((run2 h γ i k s₀ ρ c).R x) = [eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (sg d γ i k s₀ x),
      eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) q] := by
  have h1 : sg d γ i k s₀ x ≤ tT d γ i k s₀ ρ c x := (tx_mem (hx.adm k).good.2.1 (sg_le x)).1
  have e1 : entry ((run2 h γ i k s₀ ρ c).R x) 0 = eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (sg d γ i k s₀ x) := by
    rw [R2_eq]; rfl
  have e2 : entry ((run2 h γ i k s₀ ρ c).R x) 1 = eN (γ x) i (oN d (γ x) i (sg d γ i k s₀ x)) (tT d γ i k s₀ ρ c x) := by
    rw [R2_eq]; rfl
  unfold Ph
  rw [e1, e2]
  show [_, rM d.b.U i (_, sg d γ i k s₀ x, q)] = _
  rw [eN_eq hx h1 hq]

/-- **An event of the two stops before `q`** is read from the past up to `t ≥ q`. -/
theorem rd_mix [NeZero n] {Y : Type} [MeasurableSpace Y] (hs : d.samples P h γ) {q t : ℝ} (hq : q ≤ t)
    {A : Set (Reports n × Y)} (hA : MeasurableSet A) {g : Reports n → Y} (hg : Measurable g) :
    Rd P (Pst d γ i t) {x | sg d γ i k s₀ x < q ∧ q < tT d γ i k s₀ ρ c x ∧
      (Ph d.b.U i q ((run2 h γ i k s₀ ρ c).R x), g ((run1 h γ i k s₀).R x)) ∈ A} := by
  obtain ⟨σ, hσ, he⟩ := exists_sg (i := i) (k := k) (s₀ := s₀) hs t
  have h1 : Rd P (Pst d γ i t) {x | tT d γ i k s₀ ρ c x ≤ q}ᶜ := (rd_past hs hq (rd_tT hs q)).compl
  have hr : Measurable fun L : Reports n => (entry L 0).2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))
  have m1 : Measurable fun L : Reports n => rM d.b.U i ((entry L 0).2.2.2, σ L, σ L) :=
    (measurable_rM _ _).comp (hr.prodMk (hσ.prodMk hσ))
  have m2 : Measurable fun L : Reports n => rM d.b.U i ((entry L 0).2.2.2, σ L, q) :=
    (measurable_rM _ _).comp (hr.prodMk (hσ.prodMk measurable_const))
  let G : Reports n → Reports n × Y := fun L => ([rM d.b.U i ((entry L 0).2.2.2, σ L, σ L), rM d.b.U i ((entry L 0).2.2.2, σ L, q)],
    g [rM d.b.U i ((entry L 0).2.2.2, σ L, σ L)])
  have hG : Measurable G := (measurable_two m1 m2).prodMk (hg.comp (measurable_single m1))
  have h2 : Rd P (Pst d γ i t) (Pst d γ i t ⁻¹' ({L | σ L < q} ∩ G ⁻¹' A)) :=
    Rd.pre ((measurableSet_lt hσ measurable_const).inter (hG hA))
  refine (h1.inter h2).congr ?_
  filter_upwards [he, ae_rays' hs] with x hx1 hx
  show ¬ (tT d γ i k s₀ ρ c x ≤ q) ∧ σ (Pst d γ i t x) < q ∧ G (Pst d γ i t x) ∈ A ↔ _
  rw [not_le, ← hx1, min_lt_iff]
  have h3 : ∀ (_ : sg d γ i k s₀ x < q) (_ : q < tT d γ i k s₀ ρ c x),
      G (Pst d γ i t x) = (Ph d.b.U i q ((run2 h γ i k s₀ ρ c).R x), g ((run1 h γ i k s₀).R x)) := fun h4 h5 => by
    have h6 : entry (Pst d γ i t x) 0 = eN (γ x) i (oN d (γ x) i t) t := by rw [pst_eq]; rfl
    have h7 : σ (Pst d γ i t x) = sg d γ i k s₀ x := by rw [← hx1, min_eq_left (h4.le.trans hq)]
    show ([rM d.b.U i ((entry (Pst d γ i t x) 0).2.2.2, σ (Pst d γ i t x), σ (Pst d γ i t x)),
      rM d.b.U i ((entry (Pst d γ i t x) 0).2.2.2, σ (Pst d γ i t x), q)],
      g [rM d.b.U i ((entry (Pst d γ i t x) 0).2.2.2, σ (Pst d γ i t x), σ (Pst d γ i t x))]) = _
    rw [h7, h6, eN_eq (hx i) (h4.le.trans hq) (h4.le.trans hq), eN_eq (hx i) (h4.le.trans hq) hq, ph_eq (hx i) h5.le, R1_eq]
  constructor
  · rintro ⟨h4, h5, h6⟩
    have h5 := h5.resolve_right (not_lt.2 hq)
    exact ⟨h5, h4, h3 h5 h4 ▸ h6⟩
  · rintro ⟨h4, h5, h6⟩
    exact ⟨h5, Or.inl h4, (h3 h4 h5).symm ▸ h6⟩

end IGBlueprint.Lib.N30_4FinCur
