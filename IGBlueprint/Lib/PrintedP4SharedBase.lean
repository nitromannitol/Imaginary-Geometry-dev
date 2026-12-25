import IGBlueprint.Lib.PrintedP4Shared
import IGBlueprint.Lib.N28_4NoSplit

/-! Pieces and matching stretches of two passages with local arcs: equal pieces are stretches which
follow each other under an increasing change of clock. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Shared

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.PrintedIV

theorem ev_lt {x w : ℝ} (h : x < w) : ∀ᶠ z in 𝓝[>] x, z < w :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)

theorem arcs_continuousOn {a : Passage} (ha : Arcs a) : ContinuousOn a.pos a.I := by
  intro s hs
  obtain ⟨d, hd, -, hc, -, -⟩ := ha s hs
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

theorem arcs_mem_nhds {a : Passage} (ha : Arcs a) {s : ℝ} (hs : s ∈ a.I) : a.I ∈ 𝓝 s := by
  obtain ⟨d, hd, hI, -, -, -⟩ := ha s hs
  exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI

theorem affine_mem {s u : ℝ} (h : s ≤ u) (y : unitInterval) :
    s + (u - s) * (y : ℝ) ∈ Icc s u := by
  have h0 := y.2.1
  have h1 := y.2.2
  constructor <;> nlinarith

/-- The raw curve of a piece of a passage. -/
def raw (a : Passage) (s u : ℝ) (h : s ≤ u) (hc : ContinuousOn a.pos (Icc s u)) :
    RawCurve :=
  ⟨fun y => pt (a.pos (s + (u - s) * (y : ℝ))),
    OnePoint.continuous_coe.comp (hc.comp_continuous (by fun_prop) (affine_mem h))⟩

theorem piece_eq_raw (a : Passage) (s u : ℝ) (h : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) : a.piece s u = Curve.ofRaw (raw a s u h hc) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

theorem not_const {a : Passage} (ha : Arcs a) {s u : ℝ} (h : s < u)
    (hI : Icc s u ⊆ a.I) (hc' : ContinuousOn a.pos (Icc s u))
    (x y : unitInterval) (hxy : x < y) :
    ¬ ∀ z ∈ Icc x y, raw a s u h.le hc' z = raw a s u h.le hc' x := by
  intro hc
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  have hm : ((x : ℝ) + y) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  set m : unitInterval := ⟨((x : ℝ) + y) / 2, hm⟩ with hmdef
  set g : ℝ → ℝ := fun z => s + (u - s) * z with hg
  obtain ⟨d, hd, -, -, hinj, -⟩ := ha (g m) (hI (affine_mem h.le m))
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
theorem match_of_piece' {a b : Passage} (ha : Arcs a) (hb : Arcs b) {s t u v : ℝ}
    (hsu : s < u) (htv : t < v) (haI : Icc s u ⊆ a.I) (hbI : Icc t v ⊆ b.I)
    (h : a.piece s u = b.piece t v) : Match a b s t u v := by
  have hac := (arcs_continuousOn ha).mono haI
  have hbc := (arcs_continuousOn hb).mono hbI
  rw [piece_eq_raw a s u hsu.le hac, piece_eq_raw b t v htv.le hbc] at h
  have h0 : matchCost (raw a s u hsu.le hac) (raw b t v htv.le hbc) = 0 := by
    rw [← IGBlueprint.Lib.CurveBorel.fd_ofRaw, h, IGBlueprint.Lib.CurveBorel.fd_ofRaw]
    exact IGBlueprint.Lib.CurveBorel.matchCost_self _
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0
    (not_const ha hsu haI hac) (not_const hb htv hbI hbc)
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
theorem piece_of_match' {a b : Passage} {s t u v : ℝ}
    (hac : ContinuousOn a.pos (Icc s u)) (hbc : ContinuousOn b.pos (Icc t v))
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
  have hcomp : raw a s u hsu.le hac = (raw b t v htv.le hbc).comp ⟨φ, hφc⟩ := by
    ext y
    change pt (a.pos (s + (u - s) * (y : ℝ))) =
      pt (b.pos (t + (v - t) * ((ψ (s + (u - s) * (y : ℝ)) - t) / (v - t))))
    rw [mul_div_cancel₀ _ hvt.ne', add_sub_cancel]
    exact congrArg pt (heq (hg y)).symm
  rw [piece_eq_raw a s u hsu.le hac, piece_eq_raw b t v htv.le hbc, hcomp]
  exact Quot.sound (IGBlueprint.Lib.N5_2.matchCost_comp_zero _ hφc hφm h0 h1)

/-- A match restricts to an earlier end. -/
theorem match_left {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) {x : ℝ}
    (hsx : s < x) (hxu : x ≤ u) : ∃ y, y ≤ v ∧ Match a b s t x y := by
  obtain ⟨hsu, ψ, hm, hc, hs, hu, heq⟩ := h
  have hsub : Icc s x ⊆ Icc s u := Icc_subset_Icc_right hxu
  refine ⟨ψ x, ?_, hsx, ψ, hm.mono hsub, hc.mono hsub, hs, rfl, heq.mono hsub⟩
  exact hu ▸ hm.monotoneOn ⟨hsx.le, hxu⟩ (right_mem_Icc.2 hsu.le) hxu

/-- Two changes of clock with the same start agree as long as both are defined. -/
theorem clock_unique' {a b : Passage} (hb : Arcs b) {s m : ℝ} {ψ χ : ℝ → ℝ}
    (hI : MapsTo ψ (Icc s m) b.I)
    (hψ : ContinuousOn ψ (Icc s m)) (hχ : ContinuousOn χ (Icc s m)) (hs : ψ s = χ s)
    (hψe : EqOn (b.pos ∘ ψ) a.pos (Icc s m)) (hχe : EqOn (b.pos ∘ χ) a.pos (Icc s m)) :
    EqOn ψ χ (Icc s m) := by
  intro z hz
  have hcl : IsClosed ({x | ψ x = χ x} ∩ Icc s m) := by
    have h := (hψ.sub hχ).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert h using 1
    ext x
    simp [sub_eq_zero, and_comm]
  have key : Icc s m ⊆ {x | ψ x = χ x} := by
    refine hcl.Icc_subset_of_forall_exists_gt hs fun x hx y hy => ?_
    obtain ⟨hxe, hxs, hxm⟩ := hx
    have hxI : x ∈ Icc s m := ⟨hxs, hxm.le⟩
    obtain ⟨d, hd, -, -, hinj, -⟩ := hb (ψ x) (hI hxI)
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

end IGBlueprint.PrintedIV.Shared
