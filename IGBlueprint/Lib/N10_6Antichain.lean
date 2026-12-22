import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N22_1CurveParts

/-!
# Node 10.6: stopping on a closed antichain of curves

A closed set of curves, no two of which are proper prefixes of one another, defines a valid prefix
rule: stop a curve at its unique prefix in the set. Every proper prefix of the path of a generated
stage is a segment of the stage at a time before the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical unitInterval

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_6PrefixGeom

/-! ### The rule -/

/-- Two prefixes of one curve are comparable. -/
theorem prefix_comparable {a b c : Curve} (ha : a.Prefix c) (hb : b.Prefix c) :
    a.Prefix b ∨ b.Prefix a := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  rcases le_total s t with h | h
  · exact Or.inl (prefix_part hs ht h)
  · exact Or.inr (prefix_part ht hs h)

theorem prefix_refl (c : Curve) : c.Prefix c :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one' c⟩

/-- The curves with a prefix in `F`. -/
def reach (F : Set Curve) : Set Curve := {d | ∃ c ∈ F, c.Prefix d}

theorem measurableSet_reach {F : Set Curve} (hF : IsClosed F) : MeasurableSet (reach F) := by
  let g : RawCurve × I → Curve := fun q => Curve.ofRaw (partOf q.1 0 q.2)
  have hg : Continuous g := CurveBorel.continuous_ofRaw.comp (continuous_partOf.comp
    (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))))
  have hC : IsClosed (Prod.fst '' (g ⁻¹' F)) :=
    isClosedMap_fst_of_compactSpace _ (hF.preimage hg)
  have he : reach F = Curve.rep ⁻¹' (Prod.fst '' (g ⁻¹' F)) := by
    ext d
    constructor
    · rintro ⟨c, hc, t, ht, h⟩
      refine ⟨(d.rep, ⟨t, ht⟩), ?_, rfl⟩
      change Curve.ofRaw (partOf d.rep 0 t) ∈ F
      rw [← part_eq_partOf, h]
      exact hc
    · rintro ⟨⟨r, t⟩, hq, hr⟩
      have hr : r = d.rep := hr
      subst hr
      refine ⟨d.part 0 t, ?_, t, t.2, rfl⟩
      rw [part_eq_partOf]
      exact hq
  rw [he]
  exact CurveRepMeasurable.measurable_rep hC.measurableSet

/-- The prefix in `K`, when there is one. -/
def chainCut (K : Set Curve) (d : Curve) : Curve :=
  if h : ∃ c ∈ K, c.Prefix d then h.choose else d

/-- No curve of `K` is a proper prefix of another curve of `K`. -/
def Antichain (K : Set Curve) : Prop := ∀ c ∈ K, ∀ d ∈ K, c.Prefix d → c = d

variable {K : Set Curve}

theorem chainCut_eq (hK : Antichain K) {c d : Curve} (hc : c ∈ K) (hcd : c.Prefix d) :
    chainCut K d = c := by
  have h : ∃ c ∈ K, c.Prefix d := ⟨c, hc, hcd⟩
  have h1 : chainCut K d = h.choose := dif_pos h
  rw [h1]
  obtain ⟨h2, h3⟩ := h.choose_spec
  rcases prefix_comparable h3 hcd with h4 | h4
  · exact hK _ h2 _ hc h4
  · exact (hK _ hc _ h2 h4).symm

theorem chainCut_of_not {d : Curve} (h : d ∉ reach K) : chainCut K d = d := dif_neg h

/-- Stop at the prefix in `K`. -/
def antichainStop (K : Set Curve) : PrefixStop := ⟨reach K, chainCut K⟩

theorem antichainStop_valid (hKc : IsClosed K) (hK : Antichain K) : (antichainStop K).Valid := by
  refine ⟨measurableSet_reach hKc, ?_, ?_⟩
  · refine measurable_of_isClosed fun F hF => ?_
    have he : chainCut K ⁻¹' F = reach (K ∩ F) ∪ ((reach K)ᶜ ∩ F) := by
      ext d
      constructor
      · intro hd
        by_cases h : d ∈ reach K
        · obtain ⟨c, hc, hcd⟩ := h
          have hd : chainCut K d ∈ F := hd
          rw [chainCut_eq hK hc hcd] at hd
          exact Or.inl ⟨c, ⟨hc, hd⟩, hcd⟩
        · have hd : chainCut K d ∈ F := hd
          rw [chainCut_of_not h] at hd
          exact Or.inr ⟨h, hd⟩
      · rintro (⟨c, ⟨hc, hcF⟩, hcd⟩ | ⟨h, hd⟩)
        · change chainCut K d ∈ F
          rw [chainCut_eq hK hc hcd]
          exact hcF
        · change chainCut K d ∈ F
          rw [chainCut_of_not h]
          exact hd
    change MeasurableSet (chainCut K ⁻¹' F)
    rw [he]
    exact (measurableSet_reach (hKc.inter hF)).union
      ((measurableSet_reach hKc).compl.inter hF.measurableSet)
  · rintro d ⟨c, hc, hcd⟩
    have h1 : (antichainStop K).cut d = c := chainCut_eq hK hc hcd
    rw [h1]
    exact ⟨hcd, fun e he => ⟨⟨c, hc, he⟩, chainCut_eq hK hc he⟩⟩

/-- A curve of `K` is stopped at itself. -/
theorem antichainStop_self (hK : Antichain K) {c : Curve} (hc : c ∈ K) :
    c ∈ (antichainStop K).hits ∧ (antichainStop K).cut c = c :=
  ⟨⟨c, hc, prefix_refl c⟩, chainCut_eq hK hc (prefix_refl c)⟩

/-- A live curve is cut at a proper prefix in `K`. -/
theorem antichainStop_live (hK : Antichain K) {d : Curve} (h : d ∈ (antichainStop K).live) :
    ∃ c ∈ K, c.Prefix d ∧ (antichainStop K).cut d = c ∧ c ≠ d := by
  obtain ⟨⟨c, hc, hcd⟩, hne⟩ := h
  have h1 : (antichainStop K).cut d = c := chainCut_eq hK hc hcd
  exact ⟨c, hc, hcd, h1, fun e => hne (h1.trans e)⟩

/-! ### Proper prefixes are segments -/

variable {a : Stage}

theorem raw_const_after (hg : a.generated) {x z : I} (hx : (x : ℝ) < 1) (hxz : x ≤ z)
    (hl : a.life ≤ (((x : ℝ) / (1 - x)).toNNReal : ℝ≥0∞)) :
    raw a z = pt (a.η a.life.toNNReal) := by
  have htop : a.life ≠ ⊤ := fun h => by
    rw [h] at hl
    exact absurd hl (not_le.2 ENNReal.coe_lt_top)
  rw [raw_apply, if_pos (good_of_generated hg)]
  unfold Stage.fromTime
  split_ifs with hz
  · have h1 : (x : ℝ) / (1 - x) ≤ (z : ℝ) / (1 - z) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : (x : ℝ) ≤ z := hxz
      nlinarith
    rw [hg.2.2.1 _ (hl.trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal h1)))]
  · unfold Stage.endPoint
    rw [if_neg htop]

/-- A proper prefix of the path is a segment at a time before the lifetime. -/
theorem segment_of_prefix (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) {c : Curve} (hc : c.Prefix a.path) (hne : c ≠ a.path) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.segment t = c := by
  obtain ⟨u, hu, rfl⟩ := hc
  have hL := clock_raw_pos_alive hg hW h0 hl
  obtain ⟨x, hx⟩ := N4_3Rep.Phi_surj (raw a) hL ⟨u, hu⟩
  have hu1 : u ≠ 1 := by
    rintro rfl
    exact hne (part_zero_one' _)
  have hx1 : (x : ℝ) < 1 := by
    refine lt_of_le_of_ne x.2.2 fun h => hu1 ?_
    have h1 : x = 1 := Subtype.ext h
    rw [h1, N4_3Rep.Phi_one (raw a) hL] at hx
    exact (congrArg Subtype.val hx).symm
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hq : (0 : ℝ) ≤ (x : ℝ) / (1 - x) := div_nonneg x.2.1 h1x.le
  refine ⟨((x : ℝ) / (1 - x)).toNNReal, ?_, ?_⟩
  · by_contra hn
    have hn := not_lt.1 hn
    have h2 : ∀ z : I, x ≤ z → z ≤ 1 → raw a z = raw a x := fun z hz _ =>
      (raw_const_after hg hx1 hz hn).trans (raw_const_after hg hx1 le_rfl hn).symm
    have h3 := N1_1.clock_eq_of_const (raw a) (show x ≤ 1 from x.2.2) h2
    have h4 : N4_3Rep.Phi (raw a) x = N4_3Rep.Phi (raw a) 1 := by
      apply Subtype.ext
      rw [N4_3Rep.Phi_coe (raw a) hL, N4_3Rep.Phi_coe (raw a) hL, h3]
    rw [hx, N4_3Rep.Phi_one (raw a) hL] at h4
    exact hu1 (congrArg Subtype.val h4)
  · rw [segment_eq_part_alive hg hL]
    have h5 : cl a ((x : ℝ) / (1 - x)).toNNReal = u := by
      have h6 : (x : ℝ) / (1 - x) / (1 + (x : ℝ) / (1 - x)) = x := by
        field_simp
        ring
      unfold cl phr
      rw [Real.coe_toNNReal _ hq, h6, projIcc_val, hx]
    rw [h5]

/-- Two segments of one stage are comparable, and so are the segments below a common curve. -/
theorem segment_prefix_segment (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) {s t : ℝ≥0} (hst : s ≤ t) : (a.segment s).Prefix (a.segment t) := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  rw [segment_eq_part_alive hg hL, segment_eq_part_alive hg hL]
  exact prefix_part (cl_mem a s) (cl_mem a t) (cl_mono a hst)

end IGBlueprint.Lib.N10_6
