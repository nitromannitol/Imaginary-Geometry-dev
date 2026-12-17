import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1RestartProd
import IGBlueprint.Lib.N1_1LiftAS
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 1.1, item 3(b): the restart identity as a product formula on curves

At a valid prefix stop `S`, the curve is recovered from the cut and the tail by the Borel map
`N1_1J.joinC` (item 3(a)) on a measurable set `goodPairs S E'` of pairs. So any event `{Δ ∈ A}` of
the whole curve is an event of the pair (cut, tail). The restart kernel then gives
`μ(live ∩ cut⁻¹ B ∩ {Δ ∈ A}) = μ(live ∩ cut⁻¹ B) · p` as soon as every restarted law gives the
mass `p` to `{Δ ∘ joinC (a, ·) ∈ A}` along its good pairs (**`restart_mul`**).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The abstract step with a good set -/

section Abstract

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **The product formula along good pairs.** The section mass only has to be known for the kernel
laws carried by the good pairs. -/
theorem measure_live_inter_of_conditional_good [Nonempty Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : Set Ω} (hL : MeasurableSet L) {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop}
    (hC : Conditional (μ.restrict L) F G R) {S Gd : Set (X × Y)} (hS : MeasurableSet S)
    (hGd : MeasurableSet Gd) (hGdae : ∀ᵐ ω ∂μ.restrict L, (F ω, G ω) ∈ Gd) {p : ℝ≥0∞}
    (hp : ∀ x ν, R x ν → (∀ᵐ y ∂ν, (x, y) ∈ Gd) → ν (Prod.mk x ⁻¹' S) = p) {B : Set X}
    (hB : MeasurableSet B) {D : Set Ω} (hD : ∀ᵐ ω ∂μ.restrict L, ω ∈ D ↔ (F ω, G ω) ∈ S)
    (hFm : Measurable F) :
    μ (L ∩ F ⁻¹' B ∩ D) = μ (L ∩ F ⁻¹' B) * p := by
  obtain ⟨K, hG, hR⟩ := hC
  obtain ⟨κ, hκ, hκK, hlaw⟩ := map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) (μ.restrict L) := hG.1.prodMk hG.2.1
  have h1 : ∀ᵐ q ∂(μ.restrict L).map (fun ω => (F ω, G ω)), q ∈ Gd :=
    (ae_map_iff hFG hGd).2 hGdae
  rw [hlaw, Measure.ae_compProd_iff (p := fun q => q ∈ Gd) hGd] at h1
  have hgood : ∀ᵐ x ∂(μ.restrict L).map F, ∀ᵐ y ∂K x, (x, y) ∈ Gd := by
    filter_upwards [h1, hκK] with x hx hxK
    rw [← hxK]
    exact hx
  have hC' : Conditional (μ.restrict L) F G (fun x ν => R x ν ∧ ∀ᵐ y ∂ν, (x, y) ∈ Gd) :=
    ⟨K, hG, by filter_upwards [hR, hgood] with x h1 h2 using ⟨h1, h2⟩⟩
  exact measure_live_inter_of_conditional hL hC' hS (fun x ν h => hp x ν h.1 h.2) hB hD hFm

end Abstract

/-! ### Good pairs at a stop -/

section Stop

variable {S : PrefixStop} {E' : Set Curve}

/-- The pairs that are the cut and the tail of a curve of `E'` at the stop `S`. -/
def goodPairs (S : PrefixStop) (E' : Set Curve) : Set (Curve × Curve) :=
  {p | p.1.finish = p.2.start ∧ N1_1J.joinC p ∈ E' ∧ N1_1J.joinC p ∈ S.live ∧
    S.cut (N1_1J.joinC p) = p.1}

theorem measurable_finish : Measurable fun c : Curve => c.finish := by
  have e : (fun c : Curve => c.finish) = fun c => c.rep 1 :=
    funext fun c => N1_2.run_eq_rep c 1
  rw [e]
  exact (continuous_eval_const (1 : I)).measurable.comp
    CurveRepMeasurable.measurable_rep

theorem measurable_start : Measurable fun c : Curve => c.start := by
  have e : (fun c : Curve => c.start) = fun c => c.rep 0 :=
    funext fun c => N1_2.run_eq_rep c 0
  rw [e]
  exact (continuous_eval_const (0 : I)).measurable.comp
    CurveRepMeasurable.measurable_rep

theorem measurableSet_liveR (hS : S.Valid) : MeasurableSet S.live :=
  hS.1.inter (measurableSet_eq_fun hS.2.1 measurable_id).compl

theorem measurableSet_goodPairs (hS : S.Valid) (hE' : MeasurableSet E') :
    MeasurableSet (goodPairs S E') := by
  have hJ := N1_1J.measurable_joinC
  refine (measurableSet_eq_fun (measurable_finish.comp measurable_fst)
    (measurable_start.comp measurable_snd)).inter ((hJ hE').inter
      ((hJ (measurableSet_liveR hS)).inter (measurableSet_eq_fun (hS.2.1.comp hJ) measurable_fst)))

/-- A curve of positive clock is not constant on an initial piece. -/
theorem exists_ne_part {c : Curve} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hL : 0 < Lc c) :
    ∃ x ∈ I, (c.part 0 τ).run x ≠ (c.part 0 τ).run 0 := by
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  by_contra hcon
  push Not at hcon
  have hconst : ∀ u : I, u ≤ 1 → (c.part 0 τ).rep u = (c.part 0 τ).rep 0 := fun u _ => by
    rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    exact hcon u u.2
  have hz : Lc (c.part 0 τ) = 0 := N6_2.clock_eq_zero_of_const hconst
  rw [Lc_part c hτI] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact hτ.1.ne' h
  · exact hL.ne' h

theorem join_finish (a b : Curve) (hab : a.finish = b.start) :
    (Curve.join a b).finish = b.finish := by
  rw [N1_1J.join_eq]
  show (Curve.ofRaw _).finish = _
  rw [N4_3Rep.finish_ofRaw, N1_2.ofFun_spec (N1_1J.continuous_joinF hab).continuousOn 1]
  show (if (1 : ℝ) ≤ 1 / 2 then _ else b.run (2 * 1 - 1)) = b.run 1
  rw [if_neg (by norm_num)]
  norm_num

/-- The second piece of a join is determined by the curve and the first piece. -/
theorem join_right_unique {a b b' : Curve} (hab : a.finish = b.start) (hab' : a.finish = b'.start)
    (ha : ∃ x ∈ I, a.run x ≠ a.run 0) (hb : b.start ≠ b.finish) (hb' : b'.start ≠ b'.finish)
    (h : Curve.join a b = Curve.join a b') (hL : 0 < Lc (Curve.join a b)) : b = b' := by
  obtain ⟨θ, hθ0, hθ1, hpa, hpb⟩ := N1_1J.join_parts hab ha hb
  obtain ⟨θ', hθ0', hθ1', hpa', hpb'⟩ := N1_1J.join_parts hab' ha hb'
  rw [← h] at hpa' hpb'
  have hθ : θ = θ' := by
    have e := congrArg Lc (hpa.trans hpa'.symm)
    rw [Lc_part _ ⟨hθ0.le, hθ1.le⟩, Lc_part _ ⟨hθ0'.le, hθ1'.le⟩] at e
    exact mul_right_cancel₀ hL.ne' e
  rw [← hpb, ← hpb', hθ]

/-- The hypothesis on the regular curves at the stop. -/
def CutAt (S : PrefixStop) (E' : Set Curve) : Prop :=
  ∀ c ∈ E', c ∈ S.live → ∃ τ ∈ Ioo (0 : ℝ) 1, S.cut c = c.part 0 τ ∧ 0 < Lc c ∧ c.run τ ≠ c.run 1

/-- **A good pair is the cut and the tail of its join.** -/
theorem goodPairs_spec (hE : CutAt S E') {p : Curve × Curve} (hp : p ∈ goodPairs S E') :
    N1_1J.joinC p ∈ E' ∧ N1_1J.joinC p ∈ S.live ∧ S.cut (N1_1J.joinC p) = p.1 ∧
      S.tail (N1_1J.joinC p) = p.2 := by
  obtain ⟨hab, hE', hlive, hcut⟩ := hp
  refine ⟨hE', hlive, hcut, ?_⟩
  set c := N1_1J.joinC p with hcdef
  obtain ⟨τ, hτ, hcτ, hL, h1⟩ := hE c hE' hlive
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have hc : c = Curve.join p.1 p.2 := N1_1J.joinC_eq_join hab
  have htail : S.tail c = c.part τ 1 := by
    show c.after (S.cut c) = _
    rw [hcτ, after_part c hτI hL]
  rw [htail]
  have ha : p.1 = c.part 0 τ := hcut.symm.trans hcτ
  have hjoin : Curve.join (c.part 0 τ) (c.part τ 1) = c := N1_1J.join_part c hτ hL h1
  have hne := exists_ne_part hτ hL
  rw [← ha] at hne hjoin
  have hfin : c.finish = p.2.finish := by rw [hc, join_finish _ _ hab]
  refine (join_right_unique hab ?_ hne ?_ ?_ ?_ (hc ▸ hL)).symm
  · rw [ha, N1_1J.part_finish, N1_1J.part_start]
  · intro h
    apply h1
    have e1 : p.2.start = c.run τ := by rw [← hab, ha, N1_1J.part_finish]
    have e2 : p.2.finish = c.run 1 := hfin.symm
    rw [← e1, ← e2]
    exact h
  · rw [N1_1J.part_start, N1_1J.part_finish]
    exact h1
  · rw [hjoin, ← hc]

/-- On the regular live curves the pair (cut, tail) is a good pair whose join is the curve. -/
theorem mem_goodPairs (hE : CutAt S E') {c : Curve} (hc : c ∈ E') (hlive : c ∈ S.live) :
    (S.cut c, S.tail c) ∈ goodPairs S E' ∧ N1_1J.joinC (S.cut c, S.tail c) = c := by
  obtain ⟨τ, hτ, hcτ, hL, h1⟩ := hE c hc hlive
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have htail : S.tail c = c.part τ 1 := by
    show c.after (S.cut c) = _
    rw [hcτ, after_part c hτI hL]
  have hJ : N1_1J.joinC (S.cut c, S.tail c) = c := by
    rw [hcτ, htail]
    exact N1_1J.joinC_part c hτ hL h1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hJ⟩
  · show (S.cut c).finish = (S.tail c).start
    rw [hcτ, htail, N1_1J.part_finish, N1_1J.part_start]
  · rw [hJ]; exact hc
  · rw [hJ]; exact hlive
  · rw [hJ]

/-- **Item 3(b): the restart identity as a product formula.** Let `E'` be a measurable conull set
of curves on which the live cut of `S` is a prefix at an interior time (`CutAt`). If every
restarted law `ν'` carried by good pairs gives the mass `p` to `{d | Δ (joinC (a, d.map f)) ∈ A}`,
then `μ(live ∩ cut⁻¹ B ∩ {Δ ∈ A}) = μ(live ∩ cut⁻¹ B) · p` for every measurable `B`. -/
theorem restart_mul {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) (hS : S.Valid) (hE'm : MeasurableSet E') (hE' : ∀ᵐ c ∂μ, c ∈ E')
    (hE : CutAt S E') {Δ : Curve → ℝ} (hΔ : Measurable Δ) {A : Set ℝ} (hA : MeasurableSet A)
    {p : ℝ≥0∞}
    (hkey : ∀ a U f ν', IsComp (half \ a.trace) U → ChordChart f U a.finish pole → Q a f ν' →
      (∀ᵐ d ∂ν', (a, d.map f) ∈ goodPairs S E') →
      ν' {d | Δ (N1_1J.joinC (a, d.map f)) ∈ A} = p)
    {B : Set Curve} (hB : MeasurableSet B) :
    μ (S.live ∩ S.cut ⁻¹' B ∩ Δ ⁻¹' A) = μ (S.live ∩ S.cut ⁻¹' B) * p := by
  haveI : IsProbabilityMeasure μ := hR.1
  have hL := measurableSet_liveR hS
  have hSm : MeasurableSet {q : Curve × Curve | Δ (N1_1J.joinC q) ∈ A} :=
    (hΔ.comp N1_1J.measurable_joinC) hA
  have hae : ∀ᵐ c ∂μ.restrict S.live, (S.cut c, S.tail c) ∈ goodPairs S E' ∧
      N1_1J.joinC (S.cut c, S.tail c) = c := by
    filter_upwards [ae_restrict_of_ae hE', ae_restrict_mem hL] with c hc hlive
    exact mem_goodPairs hE hc hlive
  refine measure_live_inter_of_conditional_good hL (hR.2.2 S hS) hSm
    (measurableSet_goodPairs hS hE'm) (hae.mono fun c h => h.1) (fun a ν hν hgood => ?_) hB
    (hae.mono fun c h => ?_) hS.2.1
  · obtain ⟨U, f, ν', hU, hf, hq, hlaw⟩ := hν
    rw [← hlaw.2] at hgood ⊢
    have hsec : MeasurableSet (Prod.mk a ⁻¹' {q : Curve × Curve | Δ (N1_1J.joinC q) ∈ A}) :=
      measurable_prodMk_left hSm
    have hgsec : MeasurableSet {y : Curve | (a, y) ∈ goodPairs S E'} :=
      measurable_prodMk_left (measurableSet_goodPairs hS hE'm)
    rw [Measure.map_apply_of_aemeasurable hlaw.1 hsec]
    exact hkey a U f ν' hU hf hq ((ae_map_iff hlaw.1 hgsec).1 hgood)
  · show Δ c ∈ A ↔ Δ (N1_1J.joinC (S.cut c, S.tail c)) ∈ A
    rw [h.2]

end Stop

/-! ### First-passage stops cut at an interior time -/

open scoped ENNReal in
/-- **`CutAt` for a first-passage stop.** On curves of positive clock that reach their end only at
time `1`, and whose trivial prefix does not reach the level, the live cut of `passStop Φ ℓ` is a
prefix at an interior time. -/
theorem cutAt_passStop {Φ : Curve → ℝ≥0∞} {ℓ : ℝ≥0∞} {E' : Set Curve}
    (hE : ∀ c ∈ E', 0 < Lc c ∧ (∀ τ : ℝ, τ < 1 → c.run τ ≠ c.run 1) ∧ ¬ ℓ ≤ Φ (c.part 0 0)) :
    CutAt (passStop Φ ℓ) E' := by
  intro c hc hlive
  obtain ⟨hL, hend, h0⟩ := hE c hc
  obtain ⟨hhit, hne⟩ := hlive
  set τ := passT Φ ℓ c with hτdef
  have hτI : τ ∈ I := passT_mem c
  have hcut : (passStop Φ ℓ).cut c = c.part 0 τ := passStop_cut c
  have hτ0 : τ ≠ 0 := by
    intro h
    have : ℓ ≤ Φ (c.part 0 τ) := hhit
    rw [h] at this
    exact h0 this
  have hτ1 : τ ≠ 1 := by
    intro h
    apply hne
    rw [hcut, h, part_zero_one]
  have hτ1' : τ < 1 := lt_of_le_of_ne hτI.2 hτ1
  exact ⟨τ, ⟨lt_of_le_of_ne hτI.1 (Ne.symm hτ0), hτ1'⟩, hcut, hL, hend τ hτ1'⟩

/-! ### The hypothesis `hR` of `levy_of_restart` -/

open scoped NNReal in
/-- **From the product formula to `hR`.** With `𝓖 s` generated by the cut of a stop `S s` that is
live almost surely, the product formulas at the stops give the restart identity of
`levy_of_restart`. -/
theorem hR_of_restart_mul {μ : Measure Curve} {Sf : ℝ≥0 → PrefixStop}
    (hlive : ∀ s, ∀ᵐ c ∂μ, c ∈ (Sf s).live) {Y : ℝ≥0 → Curve → ℝ}
    (hmul : ∀ s t, s ≤ t → ∀ A : Set ℝ, MeasurableSet A → ∀ B : Set Curve, MeasurableSet B →
      μ ((Sf s).live ∩ (Sf s).cut ⁻¹' B ∩ (fun c => Y t c - Y s c) ⁻¹' A) =
        μ ((Sf s).live ∩ (Sf s).cut ⁻¹' B) * μ (Y (t - s) ⁻¹' A)) :
    ∀ s t, s ≤ t → ∀ B A, MeasurableSet[MeasurableSpace.comap (Sf s).cut inferInstance] B →
      MeasurableSet A →
      μ (B ∩ (fun c => Y t c - Y s c) ⁻¹' A) = μ B * μ (Y (t - s) ⁻¹' A) := by
  intro s t hst B A hB hA
  obtain ⟨B', hB', rfl⟩ := hB
  have e1 : ((Sf s).live ∩ (Sf s).cut ⁻¹' B' ∩ (fun c => Y t c - Y s c) ⁻¹' A : Set Curve) =ᵐ[μ]
      ((Sf s).cut ⁻¹' B' ∩ (fun c => Y t c - Y s c) ⁻¹' A : Set Curve) := by
    filter_upwards [hlive s] with c hc
    exact propext ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hc, h.1⟩, h.2⟩⟩
  have e2 : ((Sf s).live ∩ (Sf s).cut ⁻¹' B' : Set Curve) =ᵐ[μ] ((Sf s).cut ⁻¹' B' : Set Curve) := by
    filter_upwards [hlive s] with c hc
    exact propext ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  rw [← measure_congr e1, ← measure_congr e2]
  exact hmul s t hst A hA B' hB'

end IGBlueprint.Lib.N1_1
