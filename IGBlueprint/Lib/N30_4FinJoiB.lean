import IGBlueprint.Lib.N30_4FinJoiA

/-!
# Node 30.4, `OneMoreJoin`: records with an earlier cut

`Kn.recovers`: the record with a later cut gives the record with an earlier cut which is decided by the
past. `Kn.mono`: more requests in the older record. `Kn.down`: a cut decided by the past of a run whose
last request is an earlier cut of the same ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c : Ω → RayCut}

/-- The first cut is not after the second. -/
def Le (a b : RayCut) : Prop := a ≠ .seed → b ≠ .seed ∧ tcv a ≤ tcv b

theorem cut_cases {a : RayCut} (h : a ≠ .full) : a = .seed ∨ ∃ s, a = .cut s := by
  cases a with
  | seed => exact Or.inl rfl
  | cut s => exact Or.inr ⟨s, rfl⟩
  | full => exact absurd rfl h

theorem cut_of {a : RayCut} (h : a ≠ .full) (h0 : a ≠ .seed) : a = .cut (tcv a) := by
  obtain rfl | ⟨s, rfl⟩ := cut_cases h
  · exact absurd rfl h0
  · rfl

section

variable [NeZero n]

omit [MeasurableSpace Ω] [NeZero n] in
theorem take_snocZ (x : Ω) : ((snocRun r l c).Z x).take m = r.Z x := by rw [Z_snoc, take_Z]

omit [MeasurableSpace Ω] in
theorem entry_snocZ (x : Ω) : entry ((snocRun r l c).Z x) m = rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, c x, false⟩ := by
  rw [Z_snoc, entry_Z]

/-- **The record with a later cut gives the record with an earlier one.** -/
theorem Kn.recovers (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (ha : Kn P r l a)
    (hb : ∀ᵐ x ∂P, b x ≠ .full) (hab : ∀ᵐ x ∂P, Le (a x) (b x)) (hZ : AEMeasurable (snocRun r l b).Z P) :
    Recovers P (snocRun r l b).Z (snocRun r l a).Z := by
  obtain ⟨S, hS, hSe⟩ := ha.seed
  choose C hC hCe using fun q : ℚ => ha.time q
  have hT : Measurable fun M : Reports n => M.take m := measurable_take m
  have hE : Measurable fun M : Reports n => entry M m := measurable_entry m
  have hc : ∀ {g : Reports n → ℝ}, Measurable g → Measurable fun M => ct d.b.U d.z (g M, entry M m) := fun hg =>
    (measurable_ct _ _).comp (hg.prodMk hE)
  obtain ⟨f, hf, hfe⟩ := exists_real (E := fun q : ℚ => {M : Reports n | tcv (entry M m).2.1 ≤ q} ∪
      (fun M => M.take m ++ [ct d.b.U d.z ((q : ℝ), entry M m)]) ⁻¹' C q) fun q =>
    (measurableSet_le (measurable_tcv.comp ((measurable_fst.comp measurable_snd).comp hE)) measurable_const).union
      ((measurable_append hT (hc measurable_const)) (hC q))
  refine ⟨hZ, fun M => M.take m ++ [if M.take m ∈ S then ((entry M m).1, .seed, false, default) else
    ct d.b.U d.z (f M, entry M m)], measurable_append hT (Measurable.ite (hT hS)
      ((measurable_fst.comp hE).prodMk measurable_const) (hc hf)), ?_⟩
  filter_upwards [hrg, ha.full, hb, hab, hSe, ae_all_iff.2 hCe] with x h1 h2 h3 h4 h5 h6
  rw [take_snocZ, entry_snocZ, Z_snoc (c := a)]
  refine congrArg (fun e => r.Z x ++ [e]) ?_
  by_cases h0 : a x = .seed
  · rw [ite_eq_left (h5.1 h0), h0]
    simp [rep1, Request.shows]
  · rw [ite_eq_right fun h => h0 (h5.2 h)]
    obtain ⟨hb0, hle⟩ := h4 h0
    have e1 := cut_of h2 h0
    have e2 := cut_of h3 hb0
    have key : f ((snocRun r l b).Z x) = tcv (a x) := hfe _ _ fun q => by
      show (tcv (entry ((snocRun r l b).Z x) m).2.1 ≤ q ∨
        ((snocRun r l b).Z x).take m ++ [ct d.b.U d.z ((q : ℝ), entry ((snocRun r l b).Z x) m)] ∈ C q) ↔ _
      rw [take_snocZ, entry_snocZ]
      show (tcv (b x) ≤ q ∨ _) ↔ _
      by_cases hq : tcv (b x) ≤ q
      · exact iff_of_true (Or.inl hq) (hle.trans hq)
      · rw [or_iff_right hq, e2, ct_eq h1 (not_le.1 hq).le false false]
        have h7 := h6 q
        rw [Z_snoc] at h7
        exact h7.symm.trans (or_iff_right h0)
    rw [key, e2, ct_eq h1 hle false false, ← e1]

/-- **More requests in the older record.** -/
theorem Kn.mono {r' : SurveyRun d m' Ω} (hγ : r'.γ = r.γ) (hr : AEMeasurable r'.Z P) (φ : Reports n → Reports n)
    (hφ : Measurable φ) (he : ∀ᵐ x ∂P, φ (r'.Z x) = r.Z x) (h : Kn P r l a) : Kn P r' l a := by
  obtain ⟨-, f, hf, hfe⟩ := h.lab
  refine ⟨⟨hr, f ∘ φ, hf.comp hφ, ?_⟩, h.seed.comp hφ he, fun t => ?_, h.full, by rw [hγ]; exact h.valid⟩
  · filter_upwards [he, hfe] with x h1 h2
    rw [Function.comp, h1, h2]
  · refine (h.time t).comp (f := fun M => φ (M.take m') ++ [entry M m']) (measurable_append (hφ.comp (measurable_take m'))
      (measurable_entry m')) (he.mono fun x h1 => ?_)
    rw [take_snocZ, entry_snocZ, h1, Z_snoc, hγ]

/-- The earlier one of a cut and a time. -/
def mnc (b : RayCut) (t : ℝ) : RayCut := if b = .seed then .seed else .cut (min (tcv b) t)

omit [NeZero n] in
theorem Kn.least (hb : Kn P r l b) (t : ℝ) (hv : ∀ᵐ x ∂P, (mnc (b x) t).valid (around d.b.U (d.z (l x))) (r.γ x (l x))) :
    Kn P r l fun x => mnc (b x) t := by
  have h1 : ∀ x, mnc (b x) t = .seed ↔ b x = .seed := fun x => by unfold mnc; split_ifs with h <;> simp [h]
  refine ⟨hb.lab, hb.seed.congr (ae_of_all _ fun x => (h1 x).symm), fun s => ?_, hb.full.mono fun x hx => ?_, hv⟩
  · by_cases hts : t ≤ s
    · refine (Rd.const True).congr (ae_of_all _ fun x => iff_of_true trivial ?_)
      show Bef _ _
      unfold mnc
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr ((min_le_right _ _).trans hts)
    · refine (hb.time s).congr (ae_of_all _ fun x => ?_)
      show Bef _ _ ↔ Bef _ _
      unfold mnc
      split_ifs with h
      · simp [h, Bef]
      · simp only [Bef, h, false_or, reduceCtorEq, tcv]
        exact ⟨fun h => min_le_iff.2 (Or.inl h), fun h' => (min_le_iff.1 h').resolve_right hts⟩
  · unfold mnc; split_ifs <;> simp

/-- **A cut decided by the past, after an earlier cut of the same ray.** -/
theorem Kn.down (hs : d.samples P r.h r.γ) (hr : AEMeasurable r.Z P) (hb : Kn P r l b) (hb0 : ∀ᵐ x ∂P, b x ≠ .seed)
    (ha : Kn P (snocRun r l b) l a) (t : ℝ) :
    Rd P (snocRun r l fun _ => .cut t).Z {x | Bef (b x) t ∧ Bef (a x) t} := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hk := hb.least t (by
    filter_upwards [hb.valid, hb.full] with x h1 h2
    unfold mnc
    split_ifs with h
    · trivial
    · rw [cut_of h2 h] at h1
      exact live_mono h1 (min_le_left _ _))
  obtain ⟨-, φ, hφ, hφe⟩ := hk.recovers hrg (b := fun _ => .cut t) (ae_of_all _ fun _ => by simp)
    (ae_of_all _ fun x hx => ⟨by simp, by
      unfold mnc at hx ⊢
      split_ifs at hx ⊢ with h
      · exact absurd rfl hx
      · exact min_le_right _ _⟩) (aem_rec hs hr (aem_right hb.lab) aemeasurable_const)
  obtain ⟨B, hB, hBe⟩ := hb.time t
  obtain ⟨A, hA, hAe⟩ := ha.time t
  refine ⟨B ∩ (fun M => φ M ++ [entry M m]) ⁻¹' A, hB.inter ((measurable_append hφ (measurable_entry m)) hA), ?_⟩
  filter_upwards [hφe, hBe, hAe, hb0, hb.full] with x h1 h2 h3 h4 h5
  refine and_congr_right_iff.2 (fun h6 => ?_) |>.trans (and_congr_left fun _ => h2)
  have e : (snocRun (snocRun r l b) l fun _ => .cut t).Z x =
      φ ((snocRun r l fun _ => .cut t).Z x) ++ [entry ((snocRun r l fun _ => .cut t).Z x) m] := by
    rw [h1, entry_snocZ, Z_snoc, Z_snoc, Z_snoc]
    have : mnc (b x) t = b x := by
      unfold mnc
      rw [ite_eq_right h4, min_eq_left (h6.resolve_left h4), ← cut_of h5 h4]
    rw [this]; rfl
  rw [mem_preimage, ← e]
  exact h3

end

end IGBlueprint.Lib.N30_4FinJoi
