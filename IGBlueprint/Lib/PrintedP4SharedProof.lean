import IGBlueprint.Lib.PrintedP4Shared
import IGBlueprint.Lib.N28_4NoSplit

/-! Proof of `NoLeavingOfRule`: if the rule of Theorem 1.7 holds at every common point of two
passages with local arcs, then one passage cannot leave the other after running along it, either
backwards or forwards. The argument is deterministic. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4

private theorem ev_lt {x w : ℝ} (h : x < w) : ∀ᶠ z in 𝓝[>] x, z < w :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)

private theorem arcs_continuousOn {a : Passage} (ha : Arcs a) : ContinuousOn a.pos a.I := by
  intro s hs
  obtain ⟨d, hd, -, hc, -, -⟩ := ha s hs
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private theorem arcs_mem_nhds {a : Passage} (ha : Arcs a) {s : ℝ} (hs : s ∈ a.I) : a.I ∈ 𝓝 s := by
  obtain ⟨d, hd, hI, -, -, -⟩ := ha s hs
  exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI

private theorem affine_mem {s u : ℝ} (h : s ≤ u) (y : unitInterval) :
    s + (u - s) * (y : ℝ) ∈ Icc s u := by
  have h0 := y.2.1
  have h1 := y.2.2
  constructor <;> nlinarith

/-- The raw curve of a piece of a passage. -/
private def raw (a : Passage) (s u : ℝ) (h : s ≤ u) (hc : ContinuousOn a.pos (Icc s u)) :
    RawCurve :=
  ⟨fun y => pt (a.pos (s + (u - s) * (y : ℝ))),
    OnePoint.continuous_coe.comp (hc.comp_continuous (by fun_prop) (affine_mem h))⟩

private theorem piece_eq_raw (a : Passage) (s u : ℝ) (h : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) : a.piece s u = Curve.ofRaw (raw a s u h hc) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

private theorem not_const {a : Passage} (ha : Arcs a) {s u : ℝ} (h : s < u)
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
private theorem match_of_piece' {a b : Passage} (ha : Arcs a) (hb : Arcs b) {s t u v : ℝ}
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
private theorem piece_of_match' {a b : Passage} {s t u v : ℝ}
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
private theorem match_left {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) {x : ℝ}
    (hsx : s < x) (hxu : x ≤ u) : ∃ y, y ≤ v ∧ Match a b s t x y := by
  obtain ⟨hsu, ψ, hm, hc, hs, hu, heq⟩ := h
  have hsub : Icc s x ⊆ Icc s u := Icc_subset_Icc_right hxu
  refine ⟨ψ x, ?_, hsx, ψ, hm.mono hsub, hc.mono hsub, hs, rfl, heq.mono hsub⟩
  exact hu ▸ hm.monotoneOn ⟨hsx.le, hxu⟩ (right_mem_Icc.2 hsu.le) hxu

/-- Two changes of clock with the same start agree as long as both are defined. -/
private theorem clock_unique' {a b : Passage} (hb : Arcs b) {s m : ℝ} {ψ χ : ℝ → ℝ}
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

theorem noLeavingOfRule : NoLeavingOfRule := by
  intro k G a b hG haI hbI ha hb h s hs t ht hst hrun S hS hsS hGS T hT htT
  have hsa : Icc s S ⊆ a.I := haI.out hs hS
  have hsb : Icc t T ⊆ b.I := hbI.out ht hT
  have hac := arcs_continuousOn ha
  have hbc := arcs_continuousOn hb
  -- the arcs at the common point, and the times of `b` which lie on the arc of `a`
  obtain ⟨d, hd, hdI, hdc, hdinj, -⟩ := ha s hs
  obtain ⟨e, he, heI, -, heinj, -⟩ := hb t ht
  set K : Set ℝ := Icc (s - d) (s + d) with hK
  have hsK : s ∈ K := ⟨by linarith, by linarith⟩
  have hGt : ∀ᶠ u in 𝓝 t, b.pos u ∈ G :=
    (hbc.continuousAt (arcs_mem_nhds hb ht)).preimage_mem_nhds
      (hG.mem_nhds (hst ▸ hGS s (left_mem_Icc.2 hsS.le)))
  have hev : ∀ᶠ u in 𝓝[>] t,
      b.pos u ∈ a.pos '' K ∧ b.pos u ∈ G ∧ u < t + e ∧ u < T := by
    refine ((hrun d hd).mono fun u hu => ?_).and ((hGt.filter_mono nhdsWithin_le_nhds).and
      ((ev_lt (by linarith)).and
        (ev_lt htT)))
    obtain ⟨x, hx, hxe⟩ := hu
    exact ⟨x, hx.2, hxe⟩
  obtain ⟨w, htw, hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have htw : t < w := htw
  have hwe : w < t + e := (hw (right_mem_Ioc.2 htw)).2.2.1
  have hwT : w < T := (hw (right_mem_Ioc.2 htw)).2.2.2
  set J : Set ℝ := Icc t w with hJ
  have hJe : J ⊆ Icc (t - e) (t + e) := Icc_subset_Icc (by linarith) hwe.le
  have hJb : J ⊆ b.I := hJe.trans heI
  have hJK : ∀ u ∈ J, ∃ x ∈ K, a.pos x = b.pos u := by
    intro u hu
    rcases hu.1.lt_or_eq with h' | h'
    · exact (hw ⟨h', hu.2⟩).1
    · exact ⟨s, hsK, h' ▸ hst⟩
  -- the change of clock from `b` to `a`
  set ψ : ℝ → ℝ := fun u => Function.invFunOn a.pos K (b.pos u) with hψ
  have hψK : ∀ u ∈ J, ψ u ∈ K := fun u hu => Function.invFunOn_mem (hJK u hu)
  have hψa : ∀ u ∈ J, a.pos (ψ u) = b.pos u := fun u hu => Function.invFunOn_eq (hJK u hu)
  have htJ : t ∈ J := left_mem_Icc.2 htw.le
  have hwJ : w ∈ J := right_mem_Icc.2 htw.le
  have hψt : ψ t = s := hdinj (hψK t htJ) hsK ((hψa t htJ).trans hst.symm)
  have hψc : ContinuousOn ψ J := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
    have hf : Topology.IsClosedEmbedding (K.restrict a.pos) :=
      (continuousOn_iff_continuous_restrict.1 hdc).isClosedEmbedding (injOn_iff_injective.1 hdinj)
    have hg : Continuous (fun u : J => (⟨ψ u, hψK u u.2⟩ : K)) := by
      refine hf.isEmbedding.continuous_iff.2 ?_
      have : (K.restrict a.pos ∘ fun u : J => (⟨ψ u, hψK u u.2⟩ : K)) = J.restrict b.pos :=
        funext fun u => hψa u u.2
      rw [this]
      exact continuousOn_iff_continuous_restrict.1 (hbc.mono hJb)
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hg)
  have hψinj : InjOn ψ J := by
    intro u hu u' hu' huu
    refine heinj (hJe hu) (hJe hu') ?_
    rw [← hψa u hu, ← hψa u' hu', huu]
  rcases hψc.strictMonoOn_of_injOn_Icc' htw.le hψinj with hmono | hanti
  swap
  · -- backwards: impossible by the rule at a point of the common stretch
    exfalso
    set u : ℝ := (t + w) / 2 with hu
    have htu : t < u := by linarith
    have huw : u < w := by linarith
    have huJ : u ∈ J := ⟨htu.le, huw.le⟩
    set x : ℝ := ψ u with hx
    have hxs : x < s := hψt ▸ hanti htJ huJ htu
    have hxd : s - d < x := lt_of_le_of_lt (hψK w hwJ).1 (hanti huJ hwJ huw)
    have hxK : x ∈ K := hψK u huJ
    have hxa : x ∈ a.I := hdI hxK
    have hax : a.pos x = b.pos u := hψa u huJ
    have huG : a.pos x ∈ G := hax ▸ (hw ⟨htu, huw.le⟩).2.1
    obtain ⟨h1, h2⟩ := h x hxa u (hJb huJ) hax huG
    by_cases hin : a.sameIn b x u
    · obtain ⟨w1, hw1, v1, hv1, hxw, huv, hag⟩ := (h1 hin).2
      have hM := match_of_piece' ha hb hxw huv (haI.out hxa hw1) (hbI.out (hJb huJ) hv1) hag.1
      obtain ⟨-, χ, χm, χc, χx, -, χe⟩ := hM
      have hev1 : ∀ᶠ z in 𝓝[>] x, χ z < w ∧ z < w1 ∧ z < s := by
        have hcw : ContinuousWithinAt χ (Ioi x) x :=
          (χc x (left_mem_Icc.2 hxw.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hxw)
        refine (hcw.eventually (Iio_mem_nhds (by rw [χx]; exact huw))).and
          ((ev_lt hxw).and
            (ev_lt hxs))
      obtain ⟨z, ⟨hzw, hzw1, hzs⟩, hxz⟩ := (hev1.and self_mem_nhdsWithin).exists
      have hxz : x < z := hxz
      have hzI : z ∈ Icc x w1 := ⟨hxz.le, hzw1.le⟩
      have hχz : u < χ z := χx ▸ χm (left_mem_Icc.2 hxw.le) hzI hxz
      have hχJ : χ z ∈ J := ⟨htu.le.trans hχz.le, hzw.le⟩
      have hzK : z ∈ K := ⟨by linarith, by linarith⟩
      have hzψ : ψ (χ z) = z :=
        hdinj (hψK _ hχJ) hzK ((hψa _ hχJ).trans (χe hzI))
      have := hanti huJ hχJ hχz
      rw [hzψ] at this
      exact lt_asymm this hxz
    · obtain ⟨e', d', -, f, hstr, hfrom, -⟩ := (h2 hin).1
      obtain ⟨-, -, N, hN, -, him⟩ := hstr
      have hJu : J ∈ 𝓝 u := Icc_mem_nhds htu huw
      have hNu : ∀ᶠ u' in 𝓝 u, ψ u' ∈ N := (hψc.continuousAt hJu).preimage_mem_nhds hN
      have hzero : ∀ᶠ u' in 𝓝[<] u, ¬ 0 < f.height e' b u' := by
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [hNu, hJu] with u' h' h''
        have := him _ h'
        rw [hψa u' h''] at this
        simp [Flattening.height, this]
      exact hfrom.2 hzero
  · -- forwards: the common stretch starts, and it can end only when one passage ends
    have hψw : s < ψ w := hψt ▸ hmono htJ hwJ htw
    have hψwd : ψ w ≤ s + d := (hψK w hwJ).2
    have hsub : Icc s (ψ w) ⊆ K := Icc_subset_Icc (by linarith) hψwd
    have hMba : Match b a t s w (ψ w) := ⟨htw, ψ, hmono, hψc, hψt, rfl, fun u hu => hψa u hu⟩
    obtain ⟨hsw, hp⟩ := piece_of_match' (hbc.mono hJb) (hdc.mono hsub) hMba
    have hM0 : Match a b s t (ψ w) w :=
      match_of_piece' ha hb hsw htw (hsub.trans hdI) hJb hp.symm
    set M : Set ℝ := {u | u ≤ S ∧ ∃ v, v ≤ T ∧ Match a b s t u v} with hM
    obtain ⟨v0, hv0, hM1⟩ := match_left hM0 (x := min (ψ w) S) (lt_min hψw hsS) (min_le_left _ _)
    have hne : M.Nonempty := ⟨_, min_le_right _ _, v0, hv0.trans hwT.le, hM1⟩
    have hbdd : BddAbove M := ⟨S, fun u hu => hu.1⟩
    set m := sSup M with hm
    have hmS : m ≤ S := csSup_le hne fun u hu => hu.1
    have hsm : s < m :=
      (lt_min hψw hsS).trans_le (le_csSup hbdd ⟨min_le_right _ _, v0, hv0.trans hwT.le, hM1⟩)
    have hex : ∀ x, ∃ u, x < m → x < u ∧ u ∈ M := by
      intro x
      by_cases hx : x < m
      · obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hne hx
        exact ⟨u, fun _ => ⟨hxu, hu⟩⟩
      · exact ⟨0, fun h' => (hx h').elim⟩
    choose q hq using hex
    have hclock : ∀ u ∈ M, ∃ χ : ℝ → ℝ, StrictMonoOn χ (Icc s u) ∧ ContinuousOn χ (Icc s u) ∧
        χ s = t ∧ EqOn (b.pos ∘ χ) a.pos (Icc s u) ∧ MapsTo χ (Icc s u) (Icc t T) := by
      rintro u ⟨-, v, hvT, hsu, χ, h1, h2, h3, h4, h5⟩
      refine ⟨χ, h1, h2, h3, h5, fun z hz => ⟨?_, ?_⟩⟩
      · exact h3 ▸ h1.monotoneOn (left_mem_Icc.2 hsu.le) hz hz.1
      · exact (h4 ▸ h1.monotoneOn hz (right_mem_Icc.2 hsu.le) hz.2 : χ z ≤ v).trans hvT
    choose! c hcm hcc hcs hce hcr using hclock
    have hagree : ∀ u ∈ M, ∀ u' ∈ M, EqOn (c u) (c u') (Icc s (min u u')) := by
      intro u hu u' hu'
      have h1 : Icc s (min u u') ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
      have h2 : Icc s (min u u') ⊆ Icc s u' := Icc_subset_Icc_right (min_le_right _ _)
      exact clock_unique' hb (fun z hz => hsb (hcr u hu (h1 hz)))
        ((hcc u hu).mono h1) ((hcc u' hu').mono h2)
        ((hcs u hu).trans (hcs u' hu').symm) ((hce u hu).mono h1) ((hce u' hu').mono h2)
    set Ψ : ℝ → ℝ := fun x => c (q x) x with hΨ
    have hΨc : ∀ u ∈ M, ∀ x ∈ Icc s u, x < m → Ψ x = c u x := by
      intro u hu x hx hxm
      exact hagree _ (hq x hxm).2 u hu ⟨hx.1, le_min (hq x hxm).1.le hx.2⟩
    have hΨm : StrictMonoOn Ψ (Ico s m) := by
      intro x hx y hy hxy
      have hu := (hq y hy.2).2
      have hyu := (hq y hy.2).1
      have hxI : x ∈ Icc s (q y) := ⟨hx.1, (hxy.trans hyu).le⟩
      have hyI : y ∈ Icc s (q y) := ⟨hy.1, hyu.le⟩
      rw [hΨc _ hu x hxI (hxy.trans hy.2), hΨc _ hu y hyI hy.2]
      exact hcm _ hu hxI hyI hxy
    have hΨe : ∀ x ∈ Ico s m, b.pos (Ψ x) = a.pos x := by
      intro x hx
      exact hce _ (hq x hx.2).2 ⟨hx.1, (hq x hx.2).1.le⟩
    have hΨr : ∀ x ∈ Ico s m, Ψ x ∈ Icc t T := by
      intro x hx
      exact hcr _ (hq x hx.2).2 ⟨hx.1, (hq x hx.2).1.le⟩
    have hΨs : Ψ s = t := hcs _ (hq s hsm).2
    have hne' : (Ψ '' Ico s m).Nonempty := ⟨_, s, ⟨le_rfl, hsm⟩, rfl⟩
    have hΨb : BddAbove (Ψ '' Ico s m) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (hΨr x hx).2
    set V := sSup (Ψ '' Ico s m) with hV
    have hVT : V ≤ T := csSup_le hne' (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hΨr x hx).2)
    have htV : t ≤ V := le_csSup hΨb ⟨s, ⟨le_rfl, hsm⟩, hΨs⟩
    have hVb : V ∈ b.I := hsb ⟨htV, hVT⟩
    set φ : ℝ → ℝ := fun x => if x < m then Ψ x else V with hφ
    have hφlt : ∀ x, x < m → φ x = Ψ x := fun x hx => if_pos hx
    have hφm' : φ m = V := if_neg (lt_irrefl m)
    have hbelow : ∀ x ∈ Ico s m, Ψ x < V := by
      intro x hx
      have hmid : (x + m) / 2 ∈ Ico s m := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
      exact (hΨm hx hmid (by linarith [hx.2])).trans_le (le_csSup hΨb ⟨_, hmid, rfl⟩)
    have hφm : StrictMonoOn φ (Icc s m) := by
      intro x hx y hy hxy
      have hxm : x < m := hxy.trans_le hy.2
      rcases hy.2.lt_or_eq with hym | hym
      · rw [hφlt x hxm, hφlt y hym]
        exact hΨm ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
      · rw [hφlt x hxm, hym, hφm']
        exact hbelow x ⟨hx.1, hxm⟩
    have hφc : ContinuousOn φ (Icc s m) := by
      intro x hx
      rcases hx.2.lt_or_eq with hxm | hxm
      · have hu := (hq x hxm).2
        have hxu := (hq x hxm).1
        have hmin : min (q x) m ≤ m := min_le_right _ _
        have hxm' : x < min (q x) m := lt_min hxu hxm
        have h1 : ContinuousWithinAt (c (q x)) (Icc s (q x)) x := hcc _ hu x ⟨hx.1, hxu.le⟩
        have h2 : Icc s (q x) ∈ 𝓝[Icc s m] x := by
          refine mem_nhdsWithin.2 ⟨Iio (min (q x) m), isOpen_Iio, hxm', fun y hy => ?_⟩
          exact ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩
        refine (h1.mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq ?_ ?_
        · refine mem_nhdsWithin.2 ⟨Iio (min (q x) m), isOpen_Iio, hxm', fun y hy => ?_⟩
          have hym : y < m := lt_of_lt_of_le hy.1 hmin
          show φ y = c (q x) y
          rw [hφlt y hym]
          exact hΨc _ hu y ⟨hy.2.1, (le_of_lt hy.1).trans (min_le_left _ _)⟩ hym
        · rw [hφlt x hxm]
      · rw [hxm]
        refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
        obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h'⟩ := exists_lt_of_lt_csSup hne' (show V - ε < V by linarith)
        refine ⟨m - x₀, by linarith [hx₀.2], fun y hy hd' => ?_⟩
        rw [hφm']
        rcases hy.2.lt_or_eq with hym | hym
        · rw [Real.dist_eq, abs_sub_lt_iff] at hd'
          have hx₀y : x₀ < y := by linarith [hd'.2]
          have h1 := hΨm hx₀ ⟨hy.1, hym⟩ hx₀y
          have h2 := hbelow y ⟨hy.1, hym⟩
          rw [hφlt y hym, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith
        · rw [hym, hφm', dist_self]
          exact hε
    have hma : m ∈ a.I := hsa ⟨hsm.le, hmS⟩
    have hposm : b.pos V = a.pos m := by
      haveI : (𝓝[Ico s m] m).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hsm]
        infer_instance
      have h1 : Tendsto φ (𝓝[Ico s m] m) (𝓝 V) := by
        have := (hφc m (right_mem_Icc.2 hsm.le)).mono (Ico_subset_Icc_self : Ico s m ⊆ Icc s m)
        rw [ContinuousWithinAt, hφm'] at this
        exact this
      have h2 : Tendsto (fun x => b.pos (φ x)) (𝓝[Ico s m] m) (𝓝 (b.pos V)) :=
        (hbc.continuousAt (arcs_mem_nhds hb hVb)).tendsto.comp h1
      have h3 : Tendsto (fun x => b.pos (φ x)) (𝓝[Ico s m] m) (𝓝 (a.pos m)) := by
        refine Tendsto.congr' ?_
          ((hac.continuousAt (arcs_mem_nhds ha hma)).tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [hφlt x hx.2, hΨe x hx]
      exact tendsto_nhds_unique h2 h3
    have hφe : EqOn (b.pos ∘ φ) a.pos (Icc s m) := by
      intro x hx
      rcases hx.2.lt_or_eq with hxm | hxm
      · show b.pos (φ x) = a.pos x
        rw [hφlt x hxm]
        exact hΨe x ⟨hx.1, hxm⟩
      · show b.pos (φ x) = a.pos x
        rw [hxm, hφm']
        exact hposm
    have hφs : φ s = t := (hφlt s hsm).trans hΨs
    have hMm : Match a b s t m V := ⟨hsm, φ, hφm, hφc, hφs, hφm', hφe⟩
    have htV' : t < V := hφs ▸ hφm' ▸ hφm (left_mem_Icc.2 hsm.le) (right_mem_Icc.2 hsm.le) hsm
    have haM : Icc s m ⊆ a.I := haI.out hs hma
    have hbM : Icc t V ⊆ b.I := hbI.out ht hVb
    rcases hmS.lt_or_eq with hmS' | hmS'
    swap
    · left
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono haM) (hbc.mono hbM) hMm
      exact ⟨V, hVb, htV', hmS' ▸ hp'⟩
    rcases hVT.lt_or_eq with hVT' | hVT'
    swap
    · right
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono haM) (hbc.mono hbM) hMm
      exact ⟨m, ⟨hsm, hmS⟩, hVT' ▸ hp'⟩
    -- both passages go on past the end of the stretch, so the stretch goes on
    exfalso
    have hin : a.sameIn b m V := by
      have hx1 : (s + m) / 2 ∈ Icc s m := ⟨by linarith, by linarith⟩
      have hxm : (s + m) / 2 < m := by linarith
      have hsub : Icc ((s + m) / 2) m ⊆ Icc s m := Icc_subset_Icc_left hx1.1
      set y : ℝ := φ ((s + m) / 2) with hy
      have hyV : y < V := hφm' ▸ hφm hx1 (right_mem_Icc.2 hsm.le) hxm
      have hyt : t ≤ y := hφs ▸ hφm.monotoneOn (left_mem_Icc.2 hsm.le) hx1 hx1.1
      have hMy : Match a b ((s + m) / 2) y m V :=
        ⟨hxm, φ, hφm.mono hsub, hφc.mono hsub, rfl, hφm', hφe.mono hsub⟩
      obtain ⟨-, hp'⟩ := piece_of_match' (hac.mono (hsub.trans haM))
        (hbc.mono (Icc_subset_Icc_left hyt |>.trans hbM)) hMy
      exact ⟨_, haM hx1, y, hbM ⟨hyt, hyV.le⟩, hxm, hyV, hp'⟩
    have hmV : a.pos m = b.pos V := hposm.symm
    have hmG : a.pos m ∈ G := hGS m ⟨hsm.le, hmS⟩
    obtain ⟨h1, -⟩ := h m hma V hVb hmV hmG
    obtain ⟨w1, hw1, v1, hv1, hmw, hVv, hag⟩ := (h1 hin).2
    have hM2 := match_of_piece' ha hb hmw hVv (haI.out hma hw1) (hbI.out hVb hv1) hag.1
    obtain ⟨-, χ, χm, χc, χm0, -, χe⟩ := hM2
    -- choose a later time at which both are still in range
    have hev1 : ∀ᶠ z in 𝓝[>] m, χ z < T ∧ z < w1 ∧ z < S := by
      have hcw : ContinuousWithinAt χ (Ioi m) m :=
        (χc m (left_mem_Icc.2 hmw.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hmw)
      refine (hcw.eventually (Iio_mem_nhds (by rw [χm0]; exact hVT'))).and
        ((ev_lt hmw).and
          (ev_lt hmS'))
    obtain ⟨z, ⟨hzT, hzw1, hzS⟩, hmz⟩ := (hev1.and self_mem_nhdsWithin).exists
    have hmz : m < z := hmz
    set θ : ℝ → ℝ := fun x => if x ≤ m then φ x else χ x with hθ
    have hθl : EqOn θ φ (Icc s m) := fun x hx => if_pos hx.2
    have hθr : EqOn θ χ (Icc m z) := fun x hx => by
      by_cases h' : x ≤ m
      · have hxm : x = m := le_antisymm h' hx.1
        show (if x ≤ m then φ x else χ x) = χ x
        rw [if_pos h', hxm, hφm', χm0]
      · exact if_neg h'
    have hun : Icc s m ∪ Icc m z = Icc s z := Icc_union_Icc_eq_Icc hsm.le hmz.le
    have hχsub : Icc m z ⊆ Icc m w1 := Icc_subset_Icc_right hzw1.le
    have hM3 : Match a b s t z (χ z) := by
      refine ⟨hsm.trans hmz, θ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hun]
        exact StrictMonoOn.union (hφm.congr hθl.symm) ((χm.mono hχsub).congr hθr.symm)
          (isGreatest_Icc hsm.le) (isLeast_Icc hmz.le)
      · rw [← hun]
        exact (hφc.congr hθl).union_of_isClosed ((χc.mono hχsub).congr hθr) isClosed_Icc
          isClosed_Icc
      · rw [hθl (left_mem_Icc.2 hsm.le), hφs]
      · rw [hθr (right_mem_Icc.2 hmz.le)]
      · intro x hx
        rw [← hun] at hx
        rcases hx with hx | hx
        · show b.pos (θ x) = a.pos x
          rw [hθl hx]
          exact hφe hx
        · show b.pos (θ x) = a.pos x
          rw [hθr hx]
          exact χe (hχsub hx)
    exact absurd (le_csSup hbdd ⟨hzS.le, χ z, hzT.le, hM3⟩) (not_le.2 hmz)

end IGBlueprint.PrintedIV
