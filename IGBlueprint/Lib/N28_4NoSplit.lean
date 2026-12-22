import IGBlueprint.Lib.N28_4Defs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N27_1ShortTail

/-! Node 28.4: two directed pieces of the plane family which agree on a stretch go on together
from that match up to every later time (IG 12060–80).

This file is the deterministic continuation argument. It asks of the two passages that they be
tame and that a meeting with a common incoming piece has a common outgoing piece. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

/-- A passage along a whole proper line in the plane, with a local arc at every time. -/
structure Tame (a : Passage) : Prop where
  all : a.I = univ
  cont : Continuous a.pos
  arcs : ∀ s, a.localArc s
  proper : Tendsto (fun t => ‖a.pos t‖) atTop atTop

/-- A meeting with a common incoming piece has a common outgoing piece. -/
def ContRule (a b : Passage) : Prop :=
  ∀ s t, a.pairedAt b s t → a.sameIn b s t → a.sameOut b s t

/-- The stretch `[s,u]` of `a` is the stretch `[t,v]` of `b`, with a change of clock. -/
def Match (a b : Passage) (s t u v : ℝ) : Prop :=
  s < u ∧ ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc s u) ∧ ContinuousOn ψ (Icc s u) ∧
    ψ s = t ∧ ψ u = v ∧ EqOn (b.pos ∘ ψ) a.pos (Icc s u)

private theorem affine_mem {s u : ℝ} (h : s ≤ u) (y : unitInterval) :
    s + (u - s) * (y : ℝ) ∈ Icc s u := by
  have h0 := y.2.1
  have h1 := y.2.2
  constructor <;> nlinarith

/-- The raw curve of a piece of a passage with continuous position. -/
private def raw (a : Passage) (ha : Continuous a.pos) (s u : ℝ) : RawCurve :=
  ⟨fun y => pt (a.pos (s + (u - s) * (y : ℝ))),
    OnePoint.continuous_coe.comp (ha.comp (by fun_prop))⟩

private theorem piece_eq_raw (a : Passage) (ha : Continuous a.pos) (s u : ℝ) :
    a.piece s u = Curve.ofRaw (raw a ha s u) :=
  N17_2Chart.ofFun_eq fun _ => rfl

private theorem not_const {a : Passage} (ha : Tame a) {s u : ℝ} (h : s < u)
    (x y : unitInterval) (hxy : x < y) :
    ¬ ∀ z ∈ Icc x y, raw a ha.cont s u z = raw a ha.cont s u x := by
  intro hc
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  have hm : ((x : ℝ) + y) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  set m : unitInterval := ⟨((x : ℝ) + y) / 2, hm⟩ with hmdef
  set g : ℝ → ℝ := fun z => s + (u - s) * z with hg
  obtain ⟨d, hd, -, -, hinj, -⟩ := ha.arcs (g m)
  -- two different times near the midpoint
  set e : ℝ := min (((y : ℝ) - x) / 2) (d / (u - s)) with he
  have hus : 0 < u - s := by linarith
  have he0 : 0 < e := lt_min (by linarith) (by positivity)
  have he1 : e ≤ ((y : ℝ) - x) / 2 := min_le_left _ _
  have he2 : (u - s) * e ≤ d := by
    have := min_le_right (((y : ℝ) - x) / 2) (d / (u - s))
    rw [← he, le_div_iff₀ hus] at this
    linarith
  have hm' : ((x : ℝ) + y) / 2 + e ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  set m' : unitInterval := ⟨((x : ℝ) + y) / 2 + e, hm'⟩ with hm'def
  have h1 : m ∈ Icc x y := by
    constructor
    · change (x : ℝ) ≤ ((x : ℝ) + y) / 2
      linarith
    · change ((x : ℝ) + y) / 2 ≤ (y : ℝ)
      linarith
  have h2 : m' ∈ Icc x y := by
    constructor
    · change (x : ℝ) ≤ ((x : ℝ) + y) / 2 + e
      linarith
    · change ((x : ℝ) + y) / 2 + e ≤ (y : ℝ)
      linarith
  have heq : a.pos (g m) = a.pos (g m') :=
    OnePoint.coe_injective ((hc m h1).trans (hc m' h2).symm)
  have hgm' : g m' = g m + (u - s) * e := by
    change s + (u - s) * (((x : ℝ) + y) / 2 + e) = s + (u - s) * (((x : ℝ) + y) / 2) + (u - s) * e
    ring
  have hpos : 0 < (u - s) * e := mul_pos hus he0
  have := hinj (show g m ∈ Icc (g m - d) (g m + d) by constructor <;> linarith)
    (show g m' ∈ Icc (g m - d) (g m + d) by rw [hgm']; constructor <;> linarith) heq
  linarith

/-- Equal pieces are matching stretches. -/
theorem match_of_piece {a b : Passage} (ha : Tame a) (hb : Tame b) {s t u v : ℝ}
    (hsu : s < u) (htv : t < v) (h : a.piece s u = b.piece t v) : Match a b s t u v := by
  rw [piece_eq_raw a ha.cont, piece_eq_raw b hb.cont] at h
  have h0 : matchCost (raw a ha.cont s u) (raw b hb.cont t v) = 0 := by
    rw [← CurveBorel.fd_ofRaw, h, CurveBorel.fd_ofRaw]
    exact CurveBorel.matchCost_self _
  obtain ⟨φ, hφ⟩ := N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0 (not_const ha hsu) (not_const hb htv)
  have hus : 0 < u - s := by linarith
  have hvt : 0 < v - t := by linarith
  set pr : ℝ → unitInterval := fun x => projIcc (0 : ℝ) 1 zero_le_one ((x - s) / (u - s)) with hpr
  have hmem : ∀ x ∈ Icc s u, (x - s) / (u - s) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) hus.le, (div_le_one hus).2 (by linarith [hx.2])⟩
  have hprv : ∀ x ∈ Icc s u, (pr x : ℝ) = (x - s) / (u - s) := fun x hx => by
    simp only [hpr, projIcc_of_mem zero_le_one (hmem x hx)]
  have hprs : pr s = ⊥ := by
    apply Subtype.ext
    rw [hprv s (left_mem_Icc.2 hsu.le)]
    simp
  have hpru : pr u = ⊤ := by
    apply Subtype.ext
    rw [hprv u (right_mem_Icc.2 hsu.le), div_self hus.ne']
    rfl
  refine ⟨hsu, fun x => t + (v - t) * (φ (pr x) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : pr x < pr y := by
      change (pr x : ℝ) < (pr y : ℝ)
      rw [hprv x hx, hprv y hy]
      exact div_lt_div_of_pos_right (by linarith) hus
    have h2 : (φ (pr x) : ℝ) < (φ (pr y) : ℝ) := φ.strictMono h1
    have := mul_lt_mul_of_pos_left h2 hvt
    show t + (v - t) * (φ (pr x) : ℝ) < t + (v - t) * (φ (pr y) : ℝ)
    linarith
  · have : Continuous pr := continuous_projIcc.comp (by fun_prop)
    exact (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (φ.continuous.comp this)))).continuousOn
  · show t + (v - t) * (φ (pr s) : ℝ) = t
    rw [hprs, φ.map_bot]
    change t + (v - t) * (0 : ℝ) = t
    ring
  · show t + (v - t) * (φ (pr u) : ℝ) = v
    rw [hpru, φ.map_top]
    change t + (v - t) * (1 : ℝ) = v
    ring
  · intro x hx
    have := hφ (pr x)
    have h' : b.pos (t + (v - t) * (φ (pr x) : ℝ)) = a.pos (s + (u - s) * (pr x : ℝ)) :=
      OnePoint.coe_injective this
    show b.pos (t + (v - t) * (φ (pr x) : ℝ)) = a.pos x
    rw [h', hprv x hx]
    congr 1
    field_simp
    ring

/-- Matching stretches are equal pieces. -/
theorem piece_of_match {a b : Passage} (ha : Tame a) (hb : Tame b) {s t u v : ℝ}
    (h : Match a b s t u v) : t < v ∧ a.piece s u = b.piece t v := by
  obtain ⟨hsu, ψ, hm, hc, hs, hu, heq⟩ := h
  have htv : t < v := by
    rw [← hs, ← hu]
    exact hm (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
  refine ⟨htv, ?_⟩
  have hus : 0 < u - s := by linarith
  have hvt : 0 < v - t := by linarith
  have hg : ∀ y : unitInterval, s + (u - s) * (y : ℝ) ∈ Icc s u := affine_mem hsu.le
  have hrange : ∀ x ∈ Icc s u, ψ x ∈ Icc t v := fun x hx =>
    ⟨hs ▸ hm.monotoneOn (left_mem_Icc.2 hsu.le) hx hx.1,
      hu ▸ hm.monotoneOn hx (right_mem_Icc.2 hsu.le) hx.2⟩
  have hmem : ∀ y : unitInterval, (ψ (s + (u - s) * (y : ℝ)) - t) / (v - t) ∈ unitInterval :=
    fun y => by
      have := hrange _ (hg y)
      exact ⟨div_nonneg (by linarith [this.1]) hvt.le,
        (div_le_one hvt).2 (by linarith [this.2])⟩
  let φ : unitInterval → unitInterval := fun y => ⟨_, hmem y⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact ((hc.comp_continuous (by fun_prop) hg).sub continuous_const).div_const _
  have hφm : Monotone φ := fun y y' hy => by
    have hy' : s + (u - s) * (y : ℝ) ≤ s + (u - s) * (y' : ℝ) := by
      have : (y : ℝ) ≤ y' := hy
      nlinarith
    have := hm.monotoneOn (hg y) (hg y') hy'
    change (ψ (s + (u - s) * (y : ℝ)) - t) / (v - t) ≤ (ψ (s + (u - s) * (y' : ℝ)) - t) / (v - t)
    exact div_le_div_of_nonneg_right (by linarith) hvt.le
  have h0 : φ 0 = 0 := by
    apply Subtype.ext
    change (ψ (s + (u - s) * 0) - t) / (v - t) = 0
    rw [mul_zero, add_zero, hs, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    apply Subtype.ext
    change (ψ (s + (u - s) * 1) - t) / (v - t) = 1
    rw [mul_one, add_sub_cancel, hu, div_self hvt.ne']
  have hcomp : raw a ha.cont s u = (raw b hb.cont t v).comp ⟨φ, hφc⟩ := by
    ext y
    change pt (a.pos (s + (u - s) * (y : ℝ))) =
      pt (b.pos (t + (v - t) * ((ψ (s + (u - s) * (y : ℝ)) - t) / (v - t))))
    rw [mul_div_cancel₀ _ hvt.ne', add_sub_cancel]
    exact congrArg pt (heq (hg y)).symm
  rw [piece_eq_raw a ha.cont, piece_eq_raw b hb.cont, hcomp]
  exact Quot.sound (N5_2.matchCost_comp_zero _ hφc hφm h0 h1)

/-- A match restricts to a later start. -/
theorem match_right {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) {x : ℝ}
    (hsx : s ≤ x) (hxu : x < u) : ∃ y, Match a b x y u v := by
  obtain ⟨-, ψ, hm, hc, -, hu, heq⟩ := h
  have hsub : Icc x u ⊆ Icc s u := Icc_subset_Icc_left hsx
  exact ⟨ψ x, hxu, ψ, hm.mono hsub, hc.mono hsub, rfl, hu, heq.mono hsub⟩

/-- Two changes of clock with the same start agree as long as both are defined. -/
theorem clock_unique {a b : Passage} (hb : Tame b) {s m : ℝ} {ψ χ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc s m)) (hχ : ContinuousOn χ (Icc s m)) (hs : ψ s = χ s)
    (hψm : StrictMonoOn ψ (Icc s m)) (hχm : StrictMonoOn χ (Icc s m))
    (hψe : EqOn (b.pos ∘ ψ) a.pos (Icc s m)) (hχe : EqOn (b.pos ∘ χ) a.pos (Icc s m)) :
    EqOn ψ χ (Icc s m) := by
  intro z hz
  have hsm : s ≤ m := hz.1.trans hz.2
  have hcl : IsClosed ({x | ψ x = χ x} ∩ Icc s m) := by
    have h := (hψ.sub hχ).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert h using 1
    ext x
    simp [sub_eq_zero, and_comm]
  have key : Icc s m ⊆ {x | ψ x = χ x} := by
    refine hcl.Icc_subset_of_forall_exists_gt hs fun x hx y hy => ?_
    obtain ⟨hxe, hxs, hxm⟩ := hx
    obtain ⟨d, hd, -, -, hinj, -⟩ := hb.arcs (ψ x)
    have hxI : x ∈ Icc s m := ⟨hxs, hxm.le⟩
    have hnear : ∀ f : ℝ → ℝ, ContinuousOn f (Icc s m) →
        ∀ᶠ x' in 𝓝[Ioc x (min y m)] x, f x' ∈ Ioo (f x - d) (f x + d) := by
      intro f hf
      have hsub : Ioc x (min y m) ⊆ Icc s m := fun w hw =>
        ⟨hxs.trans hw.1.le, hw.2.trans (min_le_right _ _)⟩
      exact ((hf x hxI).mono hsub).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    have hlt : x < min y m := lt_min hy hxm
    haveI : (𝓝[Ioc x (min y m)] x).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
      infer_instance
    have hχn := hnear χ hχ
    have hxe' : ψ x = χ x := hxe
    rw [← hxe'] at hχn
    obtain ⟨x', ⟨h1, h2⟩, h3⟩ :=
      (((hnear ψ hψ).and hχn).and self_mem_nhdsWithin).exists
    have hx'I : x' ∈ Icc s m := ⟨hxs.trans h3.1.le, h3.2.trans (min_le_right _ _)⟩
    refine ⟨x', ?_, h3.1, h3.2.trans (min_le_left _ _)⟩
    exact hinj (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2)
      ((hψe hx'I).trans (hχe hx'I).symm)
  exact key hz

/-- **No split** (deterministic form): a common piece of two tame passages which continue at every
meeting with a common incoming piece goes on up to every later time. -/
theorem match_unbounded {a b : Passage} (ha : Tame a) (hb : Tame b) (hR : ContRule a b)
    {s t u₀ v₀ : ℝ} (h₀ : Match a b s t u₀ v₀) (T : ℝ) :
    ∃ u v, T ≤ u ∧ Match a b s t u v := by
  set S : Set ℝ := {u | ∃ v, Match a b s t u v} with hS
  have hne : S.Nonempty := ⟨u₀, v₀, h₀⟩
  suffices hun : ¬ BddAbove S by
    obtain ⟨u, ⟨v, hv⟩, hu⟩ := not_bddAbove_iff.1 hun T
    exact ⟨u, v, hu.le, hv⟩
  intro hbdd
  set U := sSup S with hU
  have hsU : s < U := h₀.1.trans_le (le_csSup hbdd ⟨v₀, h₀⟩)
  have hex : ∀ x, ∃ u, x < U → x < u ∧ u ∈ S := by
    intro x
    by_cases hx : x < U
    · obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hne hx
      exact ⟨u, fun _ => ⟨hxu, hu⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose w hw using hex
  have hclock : ∀ u ∈ S, ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc s u) ∧ ContinuousOn ψ (Icc s u) ∧
      ψ s = t ∧ EqOn (b.pos ∘ ψ) a.pos (Icc s u) := by
    rintro u ⟨v, -, ψ, h1, h2, h3, -, h5⟩
    exact ⟨ψ, h1, h2, h3, h5⟩
  choose! c hcm hcc hcs hce using hclock
  have hagree : ∀ u ∈ S, ∀ u' ∈ S, EqOn (c u) (c u') (Icc s (min u u')) := by
    intro u hu u' hu'
    have h1 : Icc s (min u u') ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
    have h2 : Icc s (min u u') ⊆ Icc s u' := Icc_subset_Icc_right (min_le_right _ _)
    exact clock_unique hb ((hcc u hu).mono h1) ((hcc u' hu').mono h2)
      ((hcs u hu).trans (hcs u' hu').symm) ((hcm u hu).mono h1) ((hcm u' hu').mono h2)
      ((hce u hu).mono h1) ((hce u' hu').mono h2)
  set Ψ : ℝ → ℝ := fun x => c (w x) x with hΨ
  have hΨc : ∀ u ∈ S, ∀ x ∈ Icc s u, x < U → Ψ x = c u x := by
    intro u hu x hx hxU
    exact hagree _ (hw x hxU).2 u hu ⟨hx.1, le_min (hw x hxU).1.le hx.2⟩
  have hΨm : StrictMonoOn Ψ (Ico s U) := by
    intro x hx y hy hxy
    have hu := (hw y hy.2).2
    have hyu := (hw y hy.2).1
    have hxI : x ∈ Icc s (w y) := ⟨hx.1, (hxy.trans hyu).le⟩
    have hyI : y ∈ Icc s (w y) := ⟨hy.1, hyu.le⟩
    rw [hΨc _ hu x hxI (hxy.trans hy.2), hΨc _ hu y hyI hy.2]
    exact hcm _ hu hxI hyI hxy
  have hΨe : ∀ x ∈ Ico s U, b.pos (Ψ x) = a.pos x := by
    intro x hx
    exact hce _ (hw x hx.2).2 ⟨hx.1, (hw x hx.2).1.le⟩
  have hΨs : Ψ s = t := hcs _ (hw s hsU).2
  -- the clock stays bounded because the second passage leaves every disk
  have hΨb : BddAbove (Ψ '' Ico s U) := by
    obtain ⟨M, hM⟩ : BddAbove ((fun x => ‖a.pos x‖) '' Icc s U) :=
      (isCompact_Icc.image ha.cont.norm).bddAbove
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.proper.eventually_gt_atTop M)
    refine ⟨N, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra hcon
    have h1 := hN (Ψ x) (le_of_lt (not_le.1 hcon))
    rw [hΨe x hx] at h1
    exact absurd (hM ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩) (not_le.2 h1)
  set V := sSup (Ψ '' Ico s U) with hV
  set ψ : ℝ → ℝ := fun x => if x < U then Ψ x else V with hψ
  have hψlt : ∀ x, x < U → ψ x = Ψ x := fun x hx => if_pos hx
  have hψU : ψ U = V := if_neg (lt_irrefl U)
  have hbelow : ∀ x ∈ Ico s U, Ψ x < V := by
    intro x hx
    have hm : (x + U) / 2 ∈ Ico s U := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    exact (hΨm hx hm (by linarith [hx.2])).trans_le (le_csSup hΨb ⟨_, hm, rfl⟩)
  have hψm : StrictMonoOn ψ (Icc s U) := by
    intro x hx y hy hxy
    have hxU : x < U := hxy.trans_le hy.2
    rcases hy.2.lt_or_eq with hyU | rfl
    · rw [hψlt x hxU, hψlt y hyU]
      exact hΨm ⟨hx.1, hxU⟩ ⟨hy.1, hyU⟩ hxy
    · rw [hψlt x hxU, hψU]
      exact hbelow x ⟨hx.1, hxU⟩
  have hψc : ContinuousOn ψ (Icc s U) := by
    intro x hx
    rcases hx.2.lt_or_eq with hxU | rfl
    · have hu := (hw x hxU).2
      have hxu := (hw x hxU).1
      have hm : min (w x) U ≤ U := min_le_right _ _
      have hxm : x < min (w x) U := lt_min hxu hxU
      have h1 : ContinuousWithinAt (c (w x)) (Icc s (w x)) x := hcc _ hu x ⟨hx.1, hxu.le⟩
      have h2 : Icc s (w x) ∈ 𝓝[Icc s U] x := by
        refine mem_nhdsWithin.2 ⟨Iio (min (w x) U), isOpen_Iio, hxm, fun y hy => ?_⟩
        exact ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩
      refine (h1.mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq ?_ ?_
      · refine mem_nhdsWithin.2 ⟨Iio (min (w x) U), isOpen_Iio, hxm, fun y hy => ?_⟩
        have hyU : y < U := lt_of_lt_of_le hy.1 hm
        show ψ y = c (w x) y
        rw [hψlt y hyU]
        exact hΨc _ hu y ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩ hyU
      · rw [hψlt x hxU]
    · refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
      have hne' : (Ψ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne' (show V - ε < V by linarith)
      refine ⟨U - x₀, by linarith [hx₀.2], fun y hy hd => ?_⟩
      rw [hψU]
      rcases hy.2.lt_or_eq with hyU | rfl
      · rw [Real.dist_eq, abs_sub_lt_iff] at hd
        have hx₀y : x₀ < y := by linarith [hd.2]
        have h1 := hΨm hx₀ ⟨hy.1, hyU⟩ hx₀y
        have h2 := hbelow y ⟨hy.1, hyU⟩
        rw [hψlt y hyU, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      · rw [hψU, dist_self]
        exact hε
  have hposU : b.pos V = a.pos U := by
    haveI : (𝓝[Ico s U] U).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hsU]
      infer_instance
    have h1 : Tendsto ψ (𝓝[Ico s U] U) (𝓝 V) := by
      have := (hψc U (right_mem_Icc.2 hsU.le)).mono (Ico_subset_Icc_self : Ico s U ⊆ Icc s U)
      rw [ContinuousWithinAt, hψU] at this
      exact this
    have h2 : Tendsto (fun x => b.pos (ψ x)) (𝓝[Ico s U] U) (𝓝 (b.pos V)) :=
      (hb.cont.tendsto V).comp h1
    have h3 : Tendsto (fun x => b.pos (ψ x)) (𝓝[Ico s U] U) (𝓝 (a.pos U)) := by
      refine Tendsto.congr' ?_ ((ha.cont.tendsto U).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hψlt x hx.2, hΨe x hx]
    exact tendsto_nhds_unique h2 h3
  have hψe : EqOn (b.pos ∘ ψ) a.pos (Icc s U) := by
    intro x hx
    rcases hx.2.lt_or_eq with hxU | rfl
    · show b.pos (ψ x) = a.pos x
      rw [hψlt x hxU]
      exact hΨe x ⟨hx.1, hxU⟩
    · show b.pos (ψ U) = a.pos U
      rw [hψU]
      exact hposU
  have hψs : ψ s = t := (hψlt s hsU).trans hΨs
  have hM : Match a b s t U V := ⟨hsU, ψ, hψm, hψc, hψs, hψU, hψe⟩
  -- the meeting at the end of the stretch has a common incoming piece, hence an outgoing one
  have hin : a.sameIn b U V := by
    obtain ⟨y, hy⟩ := match_right hM (x := (s + U) / 2) (by linarith) (by linarith)
    obtain ⟨hyV, hp⟩ := piece_of_match ha hb hy
    exact ⟨_, ha.all ▸ mem_univ _, y, hb.all ▸ mem_univ _, by linarith, hyV, hp⟩
  obtain ⟨u, -, v, -, hUu, hVv, hp⟩ := hR U V ⟨ha.arcs U, hb.arcs V, hposU.symm⟩ hin
  obtain ⟨-, χ, hχm, hχc, hχs, hχv, hχe⟩ := match_of_piece ha hb hUu hVv hp
  set φ : ℝ → ℝ := fun x => if x ≤ U then ψ x else χ x with hφ
  have hφl : EqOn φ ψ (Icc s U) := fun x hx => if_pos hx.2
  have hφr : EqOn φ χ (Icc U u) := fun x hx => by
    by_cases h : x ≤ U
    · have hxU : x = U := le_antisymm h hx.1
      show (if x ≤ U then ψ x else χ x) = χ x
      rw [if_pos h, hxU, hψU, hχs]
    · exact if_neg h
  have hun : Icc s U ∪ Icc U u = Icc s u := Icc_union_Icc_eq_Icc hsU.le hUu.le
  have hM' : Match a b s t u v := by
    refine ⟨hsU.trans hUu, φ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hun]
      exact StrictMonoOn.union (hψm.congr hφl.symm) (hχm.congr hφr.symm)
        (isGreatest_Icc hsU.le) (isLeast_Icc hUu.le)
    · rw [← hun]
      exact (hψc.congr hφl).union_of_isClosed (hχc.congr hφr) isClosed_Icc isClosed_Icc
    · rw [hφl (left_mem_Icc.2 hsU.le), hψs]
    · rw [hφr (right_mem_Icc.2 hUu.le), hχv]
    · intro x hx
      rw [← hun] at hx
      rcases hx with hx | hx
      · show b.pos (φ x) = a.pos x
        rw [hφl hx]
        exact hψe hx
      · show b.pos (φ x) = a.pos x
        rw [hφr hx]
        exact hχe hx
  exact absurd (le_csSup hbdd ⟨v, hM'⟩) (not_le.2 hUu)

/-- **No split**, in the terms of the pair statement. -/
theorem no_split_of_rule {a b : Passage} (ha : Tame a) (hb : Tame b) (hR : ContRule a b) :
    ∀ s t, a.sameOut b s t → ∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I,
      T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v := by
  rintro s t ⟨u₀, -, v₀, -, hsu, htv, hp⟩ T -
  obtain ⟨u, v, hTu, hM⟩ := match_unbounded ha hb hR (match_of_piece ha hb hsu htv hp) T
  obtain ⟨htv', hp'⟩ := piece_of_match ha hb hM
  exact ⟨u, ha.all ▸ mem_univ _, v, hb.all ▸ mem_univ _, hTu, hM.1, htv', hp'⟩

end IGBlueprint.Lib.N28_4
