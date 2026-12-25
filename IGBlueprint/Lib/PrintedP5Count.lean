import IGBlueprint.Lib.PrintedP5Stand
import IGBlueprint.Lib.PrintedP5Cocycle
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.PrintedP5Read

/-!
# IG IV, Theorem 1.7: a measurable integer with the jumps of the line

Two samples with the same line up to the size `Q` have rays whose functions differ there by `D P`, with one integer `D`.
Here is one measurable integer `N` of the field with `N h - N h' = D` for almost all such pairs (`exists_line_integer`).

`D` is read from the means of the line stopped at one size `T` (`lineRel_iff`). This is a measurable condition on
the pair, so `exists_cocycle_integer` applies. The record `R` stands for the stopped line, and `E` for the event that the size `Q` is
reached.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt rayOf pathOf measurable_pathOf pathOf_ray measurable_size)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {w : ℂ}

section Pair

variable {U : Window} {h h' : Fld U} {a a' : OffRay} {K K' : Lbl → Set ℂ} {V V' : Lbl → ℂ → ℝ} {Q T T' : ℝ}
  {V₀ V₀' : ℂ → ℝ}

/-- **The integer is read from the two means**, at any place below the sizes at which they are taken. -/
theorem lineRel_iff (s : Stand hk hG F φ w h a T K V V₀) (s' : Stand hk hG F φ w h' a' T' K' V' V₀') (hQ : 0 < Q)
    (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = Q) (he : offStopped a Q = offStopped a' Q) {N : ℤ}
    (H : Jumps hk hG F φ w h h' a a' K V V' Q N) (k : ℤ) :
    (∃ t : ℚ, 0 < t ∧ a.size t < min Q T ∧ a.size t < min Q T' ∧
      Differs (points U) (Complex.exp (a.u t)) (ratC ⁻¹' offSet (offStopped a T)) (ratC ⁻¹' offSet (offStopped a' T'))
        (V₀ ∘ ratC) (V₀' ∘ ratC) (k * (sd p.q).r)) ↔ k = N := by
  have ha := s.clear.arcy
  have ha' := s'.clear.arcy
  obtain ⟨S, hSdef⟩ : ∃ S, S = min Q (min T T') := ⟨_, rfl⟩
  have hS : 0 < S := hSdef ▸ lt_min hQ (lt_min s.pos s'.pos)
  have hSQ : S ≤ Q := hSdef.trans_le (min_le_left _ _)
  have hST : S ≤ T := hSdef.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hST' : S ≤ T' := hSdef.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hm := time_mem ha hs ⟨hS.le, hSQ⟩
  have hsS : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S := ⟨_, hm.1.1, hm.2⟩
  have heS := stopped_mono ha ha' hs hQ he hS.le hSQ
  have HS := H.mono ha hs hS.le hSQ
  have free := fun {t d : ℝ} (ht : t ∈ Ioo 0 (offTime a S)) (hd : 0 < d) =>
    free_places s s' hS hsS heS hST hST' HS ht hd
  have hP : 0 < (sd p.q).r := N21_2.seed_r_pos (good hk)
  constructor
  · rintro ⟨t, ht, h1, h2, h3⟩
    have ht0 : (0 : ℝ) < t := Rat.cast_pos.2 ht
    have htS : a.size t < S := by
      rw [hSdef]
      exact lt_min (h1.trans_le (min_le_left _ _))
        (lt_min (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)))
    have htI : (t : ℝ) ∈ Ioo 0 (offTime a S) := ⟨ht0, by
      by_contra hc
      exact absurd (hm.2.symm.trans_le (size_mono ha hm.1.1 (not_lt.1 hc))) (not_le.2 htS)⟩
    have h4 := Differs.eq (x := fun m => Complex.exp (a.u m)) (t := t) (d := N * (sd p.q).r) U.isOpen s.closed s'.closed
      (Complex.continuous_exp.comp ha.1).continuousAt h3 (by
        refine Filter.frequently_iff.2 fun {O} hO => ?_
        obtain ⟨d, hd, hdO⟩ := Metric.mem_nhds_iff.1 hO
        obtain ⟨b, c, hbc, hsub, hfree⟩ := free htI hd
        have hmid : (b + c) / 2 ∈ Ioo b c := ⟨by linarith, by linarith⟩
        refine ⟨(b + c) / 2, hdO ?_, hfree _ hmid⟩
        rw [Real.ball_eq_Ioo]
        exact (hsub (Ioo_subset_Icc_self hmid)).1)
    exact Int.cast_injective (mul_right_cancel₀ hP.ne' h4)
  · rintro rfl
    have h0 := offTime_pos ha hS hsS
    obtain ⟨b, c, hbc, hsub, hfree⟩ :=
      free (t := offTime a S / 2) (d := 1) ⟨by linarith, by linarith⟩ one_pos
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hbc
    have htI := (hsub ⟨ht1.le, ht2.le⟩).2
    have htS : a.size t < S := (size_lt ha htI.1.le htI.2).trans_eq hm.2
    exact ⟨t, Rat.cast_pos.1 htI.1, htS.trans_le (le_min hSQ hST), htS.trans_le (le_min hSQ hST'),
      differs_of_tendsto (hfree t ⟨ht1, ht2⟩).2.2⟩

end Pair

section Sets

variable {U : Window} {μ : Measure (Fld U)} {a : Fld U → OffRay}

/-- The size of a path at a time, as one function of the pair. -/
private def sizeAt (q : IGBlueprint.Lib.N29_12Fin.Pt × ℝ) : ℝ := (rayOf q.1).size q.2

private theorem measurable_sizeAt : Measurable sizeAt := by
  unfold sizeAt
  exact measurable_size

private theorem sizeAt_pathOf {r : OffRay} (h : Continuous r.u) (t : ℝ) : sizeAt (pathOf r, t) = r.size t := by
  unfold sizeAt
  rw [pathOf_ray h]

/-- A measurable function of the path and a fixed time is measurable in the field. -/
private theorem measurable_at_path {g : IGBlueprint.Lib.N29_12Fin.Pt × ℝ → ℝ} (hg : Measurable g) (ha : Measurable a)
    (t : ℝ) : Measurable fun h => g (pathOf (a h), t) := by
  have hpath : Measurable fun h => pathOf (a h) := measurable_pathOf.comp ha
  have hpair : Measurable fun h => (pathOf (a h), t) := hpath.prodMk measurable_const
  exact hg.comp hpair

/-- The size of the path of the line at a fixed time is measurable in the field. -/
theorem measurable_size_pathOf (ha : Measurable a) (t : ℝ) : Measurable fun h => (rayOf (pathOf (a h))).size t := by
  have h1 := measurable_at_path measurable_sizeAt ha t
  unfold sizeAt at h1
  exact h1

/-- **The size at a fixed time is a measurable function of the field**, on the continuous rays. -/
theorem exists_size_version (ha : Measurable a) (t : ℝ) : ∃ s : Fld U → ℝ, Measurable s ∧
    ∀ h, Continuous (a h).u → s h = (a h).size t :=
  ⟨fun h => sizeAt (pathOf (a h), t), measurable_at_path measurable_sizeAt ha t, fun _ h1 => sizeAt_pathOf h1 t⟩

/-- The sizes at the rational times are measurable functions of the field. -/
private theorem line_sizes (ha : Measurable a) : ∃ sz : ℚ → Fld U → ℝ, (∀ t, Measurable (sz t)) ∧
    ∀ (t : ℚ) (h : Fld U), Continuous (a h).u → sz t h = (a h).size (t : ℝ) := by
  choose sz h1 h2 using fun t : ℚ => exists_size_version ha (t : ℝ)
  exact ⟨sz, h1, h2⟩

private theorem place_pathOf {r : OffRay} (h : Continuous r.u) (t : ℝ) : pathOf r t = r.u t := by
  have e := congrArg OffRay.u (pathOf_ray h)
  exact congrFun e t

/-- The place at a rational time is a measurable function of the field. -/
private theorem line_places (ha : Measurable a) : ∃ P : ℚ → Fld U → ℂ, (∀ t, Measurable (P t)) ∧
    ∀ (t : ℚ) (h : Fld U), Continuous (a h).u → P t h = Complex.exp ((a h).u (t : ℝ)) := by
  have hpath : Measurable fun h => pathOf (a h) := measurable_pathOf.comp ha
  refine ⟨fun t h => Complex.exp (pathOf (a h) (t : ℝ)), fun t => ?_, fun t h h1 => ?_⟩
  · have h2 : Measurable fun h => pathOf (a h) (t : ℝ) := ContinuousMap.measurable_iff_eval.1 hpath (t : ℝ)
    exact Complex.measurable_exp.comp h2
  · show Complex.exp (pathOf (a h) (t : ℝ)) = _
    rw [place_pathOf h1]

/-- A measurable version of the bound for the sizes. -/
private theorem line_bound {T Q : Fld U → ℝ} (hT : AEMeasurable T μ) (hQ : AEMeasurable Q μ) :
    ∃ B : Fld U → ℝ, Measurable B ∧ ∀ᵐ h ∂μ, B h = min (Q h) (T h) := by
  have h1 : AEMeasurable (fun h => min (Q h) (T h)) μ := hQ.min hT
  exact ⟨h1.mk _, h1.measurable_mk, h1.ae_eq_mk.mono fun h e => e.symm⟩

/-- A measurable version of the rational places on the stopped line. -/
private theorem line_off {T : Fld U → ℝ} (hH : AEMeasurable (fun h => offStopped (a h) (T h)) μ) :
    ∃ L : Fld U → Set (ℚ × ℚ), (∀ z, MeasurableSet {h | z ∈ L h}) ∧
      ∀ᵐ h ∂μ, L h = ratC ⁻¹' offSet (offStopped (a h) (T h)) := by
  refine ⟨fun h => ratC ⁻¹' offSet (hH.mk _ h), fun z => ?_,
    hH.ae_eq_mk.mono fun h e => congrArg (fun c => ratC ⁻¹' offSet c) e.symm⟩
  have e : {h | z ∈ ratC ⁻¹' offSet (hH.mk _ h)} = (hH.mk _ ⁻¹' {D : Curve | Disjoint (offSet D) {ratC z}})ᶜ := by
    ext h
    show ratC z ∈ offSet (hH.mk _ h) ↔ ¬ Disjoint (offSet (hH.mk _ h)) {ratC z}
    rw [disjoint_singleton_right, not_not]
  rw [e]
  exact (hH.measurable_mk (measurableSet_disjoint_offSet isClosed_singleton)).compl

end Sets

/-- The condition on a pair depends only on the sizes, the places, the bounds, the sets and the values off the sets. -/
private theorem rel_congr {D : Set ℂ} {s s₁ : ℚ → ℝ} {P P₁ : ℚ → ℂ} {β β' β₁ β₁' c : ℝ} {L L' L₁ L₁' : Set (ℚ × ℚ)}
    {W W' W₁ W₁' : ℚ × ℚ → ℝ} (hs : ∀ t, s t = s₁ t) (hP : ∀ t, P t = P₁ t) (hβ : β = β₁) (hβ' : β' = β₁')
    (hL : L = L₁) (hL' : L' = L₁') (hW : ∀ z, ratC z ∈ D → z ∉ L₁ → W₁ z = W z)
    (hW' : ∀ z, ratC z ∈ D → z ∉ L₁' → W₁' z = W' z) :
    (∃ t : ℚ, 0 < t ∧ s t < β ∧ s t < β' ∧ Differs D (P t) L L' W W' c) ↔
      ∃ t : ℚ, 0 < t ∧ s₁ t < β₁ ∧ s₁ t < β₁' ∧ Differs D (P₁ t) L₁ L₁' W₁ W₁' c := by
  subst hβ hβ' hL hL'
  refine exists_congr fun t => ?_
  rw [hs t, hP t]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun H => H.congr (fun z h1 h2 => (hW z h1 h2).symm) fun z h1 h2 => (hW' z h1 h2).symm, fun H => H.congr hW hW'⟩

/-- **Measurable sets of pairs.** For almost all pairs with one reference size, the set with the number `k` holds exactly the
pairs whose means differ by `c k` at some place of the line. -/
theorem exists_line_sets {U : Window} {μ : Measure (Fld U)} {a : Fld U → OffRay} (ha : Measurable a) {T Q : Fld U → ℝ}
    (hT : AEMeasurable T μ) (hQ : AEMeasurable Q μ) (hc : ∀ᵐ h ∂μ, Continuous (a h).u) {V₀ : Fld U → ℂ → ℝ}
    (hH : AEMeasurable (fun h => offStopped (a h) (T h)) μ)
    (hV : ∀ z : ℚ × ℚ, ∃ W : Fld U → ℝ, Measurable W ∧ ∀ᵐ h ∂μ, ratC z ∈ points U →
      ratC z ∉ offSet (offStopped (a h) (T h)) → V₀ h (ratC z) = W h) (c : ℤ → ℝ) :
    ∃ S : ℤ → Set (Fld U × Fld U), (∀ k, MeasurableSet (S k)) ∧ ∃ Ω : Set (Fld U), (∀ᵐ h ∂μ, h ∈ Ω) ∧
      ∀ h ∈ Ω, ∀ h' ∈ Ω, Q h = Q h' → ∀ k, (h, h') ∈ S k ↔
        ∃ t : ℚ, 0 < t ∧ (a h).size t < min (Q h) (T h) ∧ (a h).size t < min (Q h) (T h') ∧
          Differs (points U) (Complex.exp ((a h).u t)) (ratC ⁻¹' offSet (offStopped (a h) (T h)))
            (ratC ⁻¹' offSet (offStopped (a h') (T h'))) (V₀ h ∘ ratC) (V₀ h' ∘ ratC) (c k) := by
  obtain ⟨sz, hsz, hsz'⟩ := line_sizes ha
  obtain ⟨P, hP, hP'⟩ := line_places ha
  obtain ⟨B, hB, hB'⟩ := line_bound hT hQ
  obtain ⟨L, hL, hL'⟩ := line_off hH
  choose W hW hWe using hV
  refine ⟨fun k => lineRel (points U) sz P B L (fun h z => W z h) (c k),
    fun k => measurableSet_lineRel hsz hP hB hL hW _,
    {h | Continuous (a h).u ∧ B h = min (Q h) (T h) ∧ L h = ratC ⁻¹' offSet (offStopped (a h) (T h)) ∧
      ∀ z : ℚ × ℚ, ratC z ∈ points U → ratC z ∉ offSet (offStopped (a h) (T h)) → V₀ h (ratC z) = W z h}, ?_, ?_⟩
  · filter_upwards [hc, hB', hL', ae_all_iff.2 hWe] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro h ⟨c1, e3, e4, e5⟩ h' ⟨-, e3', e4', e5'⟩ hq k
    show (∃ t : ℚ, 0 < t ∧ sz t h < B h ∧ sz t h < B h' ∧
      Differs (points U) (P t h) (L h) (L h') (fun z => W z h) (fun z => W z h') (c k)) ↔ _
    exact rel_congr (fun t => hsz' t h c1) (fun t => hP' t h c1) e3 (e3'.trans (by rw [hq])) e4 e4' e5 e5'

/-- **The difference as a function of the pair.** -/
theorem exists_line_diff (hS : CommonArc p.q) {U : Window} (a : Fld U → OffRay) (T Q : Fld U → ℝ)
    (K : Lbl → Fld U → Set ℂ) (V : Lbl → Fld U → ℂ → ℝ) (V₀ : Fld U → ℂ → ℝ) :
    ∃ D : Fld U → Fld U → ℤ, ∀ h h',
      Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h) →
      Stand hk hG F φ w h' (a h') (T h') (fun α => K α h') (fun α => V α h') (V₀ h') →
      0 < Q h → (∃ t : ℝ, 0 ≤ t ∧ (a h).size t = Q h) → offStopped (a h) (Q h) = offStopped (a h') (Q h) →
        Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') (Q h) (D h h') := by
  have key : ∀ h h', ∃ N : ℤ,
      Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h) →
      Stand hk hG F φ w h' (a h') (T h') (fun α => K α h') (fun α => V α h') (V₀ h') →
      0 < Q h → (∃ t : ℝ, 0 ≤ t ∧ (a h).size t = Q h) → offStopped (a h) (Q h) = offStopped (a h') (Q h) →
        Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') (Q h) N := by
    intro h h'
    by_cases H : ∃ N : ℤ,
        Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') (Q h) N
    · obtain ⟨N, hN⟩ := H
      exact ⟨N, fun _ _ _ _ _ => hN⟩
    · refine ⟨0, fun s s' h0 hs he => (H ?_).elim⟩
      obtain ⟨N, hN⟩ := line_jump hS s.sample s'.sample s.clear s'.clear h0 hs he
      exact ⟨N, hN⟩
  choose D hD using key
  exact ⟨D, hD⟩

variable {b : Background} {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **A measurable integer with the jumps of the line.** -/
theorem exists_line_integer (hb : Bgd b p) (hp : p.good) (hS : CommonArc p.q) {a : Fld b.U → OffRay}
    (ha : Measurable a) {T Q : Fld b.U → ℝ} (hT : AEMeasurable T b.law) (hQ : AEMeasurable Q b.law)
    {K : Lbl → Fld b.U → Set ℂ} {V : Lbl → Fld b.U → ℂ → ℝ} {V₀ : Fld b.U → ℂ → ℝ}
    (hst : ∀ᵐ h ∂b.law, Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h))
    (hH : AEMeasurable (fun h => offStopped (a h) (T h)) b.law)
    (hV : ∀ z : ℚ × ℚ, ∃ W : Fld b.U → ℝ, Measurable W ∧ ∀ᵐ h ∂b.law, ratC z ∈ points b.U →
      ratC z ∉ offSet (offStopped (a h) (T h)) → V₀ h (ratC z) = W h)
    {R : Fld b.U → Y} (hR : AEMeasurable R b.law) {E : Set Y}
    (hRQ : ∀ h h', R h = R h' → R h ∈ E → Q h = Q h' ∧ offStopped (a h) (Q h) = offStopped (a h') (Q h))
    (hRE : ∀ h, R h ∈ E → 0 < Q h ∧ ∃ t : ℝ, 0 ≤ t ∧ (a h).size t = Q h) :
    ∃ N : Fld b.U → ℤ, Measurable N ∧ ∃ Ω : Set (Fld b.U), (∀ᵐ h ∂b.law, h ∈ Ω) ∧
      (∀ h ∈ Ω, Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h)) ∧
      ∀ h ∈ Ω, ∀ h' ∈ Ω, R h = R h' → R h ∈ E →
        Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') (Q h) (N h - N h') := by
  have := hb.isProb hp hk
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn b.U
  have : Nonempty (Fld b.U) := ⟨0⟩
  obtain ⟨S, hSm, Ω₁, hΩ₁, hS₁⟩ := exists_line_sets ha hT hQ (hst.mono fun h s => s.clear.arcy.1) hH hV
    (fun k => k * (sd p.q).r)
  obtain ⟨D, hD⟩ := exists_line_diff (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) hS a T Q K V V₀
  obtain ⟨R', hR', hRe⟩ : ∃ R' : Fld b.U → Y, Measurable R' ∧ ∀ᵐ h ∂b.law, R h = R' h :=
    ⟨hR.mk R, hR.measurable_mk, hR.ae_eq_mk⟩
  -- the good samples
  obtain ⟨Ω₀, hΩ₀, hin⟩ : ∃ Ω₀ : Set (Fld b.U), (∀ᵐ h ∂b.law, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀,
      Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h) ∧ R' h = R h ∧ h ∈ Ω₁ := by
    refine ⟨{h | Stand hk hG F φ w h (a h) (T h) (fun α => K α h) (fun α => V α h) (V₀ h) ∧ R' h = R h ∧ h ∈ Ω₁}, ?_,
      fun h hh => hh⟩
    filter_upwards [hst, hRe, hΩ₁] with h h1 h2 h3
    exact ⟨h1, h2.symm, h3⟩
  have hJ : ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, R h = R h' → R h ∈ E →
      Jumps hk hG F φ w h h' (a h) (a h') (fun α => K α h) (fun α => V α h) (fun α => V α h') (Q h) (D h h') :=
    fun h hh h' hh' hr hE =>
      hD h h' (hin h hh).1 (hin h' hh').1 (hRE h hE).1 (hRE h hE).2 (hRQ h h' hr hE).2
  have c1 : ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, R' h = R' h' → R' h ∈ E → ∀ k, (h, h') ∈ S k ↔ k = D h h' := by
    intro h hh h' hh' hr hE k
    obtain ⟨s, e1, o1⟩ := hin h hh
    obtain ⟨s', e2, o2⟩ := hin h' hh'
    rw [e1, e2] at hr
    rw [e1] at hE
    obtain ⟨hq, he⟩ := hRQ h h' hr hE
    exact (hS₁ h o1 h' o2 hq k).trans (lineRel_iff s s' (hRE h hE).1 (hRE h hE).2 he (hJ h hh h' hh' hr hE) k)
  have c2 : ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, ∀ g ∈ Ω₀, R' h = R' h' → R' h = R' g → R' h ∈ E → D h g = D h h' + D h' g := by
    intro h hh h' hh' g hg hr hr' hE
    obtain ⟨s, e1, -⟩ := hin h hh
    obtain ⟨s', e2, -⟩ := hin h' hh'
    obtain ⟨s'', e3, -⟩ := hin g hg
    rw [e1, e2] at hr
    rw [e1, e3] at hr'
    rw [e1] at hE
    obtain ⟨hq, he⟩ := hRQ h h' hr hE
    have H1 := hJ h hh h' hh' hr hE
    have H2 := hJ h' hh' g hg (hr.symm.trans hr') (hr ▸ hE)
    have H3 := hJ h hh g hg hr' hE
    rw [← hq] at H2
    exact H3.unique (H1.add H2 s.sample s'.sample s.clear s'.clear (hRE h hE).1 (hRE h hE).2 he)
      s.sample s.clear s''.clear (hRE h hE).1 (hRE h hE).2 (hRQ h g hr' hE).2
  obtain ⟨N, hN, Ω, hsub, hΩ, hNd⟩ := exists_cocycle_integer (μ := b.law) hR' hSm hΩ₀ c1 c2
  refine ⟨N, hN, Ω, hΩ, fun h hh => (hin h (hsub hh)).1, fun h hh h' hh' hr hE => ?_⟩
  have e1 := (hin h (hsub hh)).2.1
  have e2 := (hin h' (hsub hh')).2.1
  rw [hNd h hh h' hh' (e1.trans (hr.trans e2.symm)) (by rwa [e1])]
  exact hJ h (hsub hh) h' (hsub hh') hr hE

end IGBlueprint.PrintedP5
