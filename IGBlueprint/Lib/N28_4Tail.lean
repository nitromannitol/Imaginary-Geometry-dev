import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.N24_5RayCore

/-! Node 28.4, deterministic: two tame passages which agree on stretches up to every later
time have compactified paths with a common tail (IG 12082–90). -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The normalized curve of a path without pauses is a reparametrization of the path. -/
theorem run_param_of_noPause {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hnp : ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y, F z = F x) :
    ∃ φ : I ≃o I, ∀ t : I, (Curve.ofFun F).run t = F (φ t) := by
  have hp : ∀ u : I, N5_2.rawOf F u = F u := fun u => N1_2.ofFun_spec hF u
  have hnp' : ∀ a b : I, a < b → ¬ ∀ z ∈ Icc a b, N5_2.rawOf F z = N5_2.rawOf F a :=
    fun a b hab h => hnp a b hab fun z hz => by
      have := h z hz
      rwa [hp, hp] at this
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    refine lt_of_le_of_ne (clock_nonneg _ _) fun h => ?_
    refine hnp' 0 1 zero_lt_one fun z _ => ?_
    have h0 : Curve.clock (N5_2.rawOf F) 0 = Curve.clock (N5_2.rawOf F) z := by
      refine le_antisymm (N4_3Rep.clock_mono _ unitInterval.nonneg') ?_
      rw [clock_zero, h]
      exact N4_3Rep.clock_mono _ unitInterval.le_one'
    exact (eq_of_clock_eq _ unitInterval.nonneg' h0).symm
  have hsm : StrictMono (Phi (N5_2.rawOf F)) := by
    intro a b hab
    refine lt_of_le_of_ne (Phi_mono _ hab.le) fun h => ?_
    refine hnp' a b hab fun z hz => ?_
    have hz' : Phi (N5_2.rawOf F) a = Phi (N5_2.rawOf F) z :=
      le_antisymm (Phi_mono _ hz.1) (h ▸ Phi_mono _ hz.2)
    exact (eq_of_Phi_eq _ hL hz').symm
  let e := hsm.orderIsoOfSurjective _ (Phi_surj _ hL)
  refine ⟨e.symm, fun t => ?_⟩
  have h := N5_2.run_Phi hF hL (e.symm t)
  have he : Phi (N5_2.rawOf F) (e.symm t) = t := e.apply_symm_apply t
  rwa [he] at h

/-- A path which follows a tame passage in logit time has no pauses. -/
theorem noPause_of_sig {a : Passage} (ha : Tame a) {g : ℝ → Sph}
    (hga : ∀ u, g (sig u) = pt (a.pos u)) :
    ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y, g z = g x := by
  intro x y hxy hc
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  have hsig : ∀ w : ℝ, 0 < w → w < 1 → sig (Real.log (w / (1 - w))) = w := fun w h0 h1 => by
    have h2 : 0 < w / (1 - w) := div_pos h0 (sub_pos.2 h1)
    have h3 : (1 : ℝ) - w ≠ 0 := (sub_pos.2 h1).ne'
    unfold sig
    rw [Real.exp_log h2]
    field_simp
    ring
  set w := ((x : ℝ) + y) / 2 with hw
  have hw0 : 0 < w := by
    have := x.2.1
    linarith
  have hw1 : w < 1 := by
    have := y.2.2
    linarith
  set u0 := Real.log (w / (1 - w)) with hu0
  have hu0w : sig u0 = w := hsig w hw0 hw1
  obtain ⟨d, hd, -, -, hinj, -⟩ := ha.arcs u0
  have hcont : Continuous sig := by
    unfold sig
    refine Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun u => ?_
    positivity
  have hmem : ∀ᶠ u in 𝓝 u0, sig u ∈ Ioo (x : ℝ) y := by
    refine hcont.continuousAt.eventually (Ioo_mem_nhds ?_ ?_) <;> rw [hu0w] <;> linarith
  obtain ⟨e, he, hsub⟩ := Metric.eventually_nhds_iff.1 hmem
  set u1 := u0 + min (e / 2) d with hu1
  have hm0 : 0 < min (e / 2) d := lt_min (half_pos he) hd
  have h1 : sig u1 ∈ Ioo (x : ℝ) y := by
    refine hsub ?_
    rw [Real.dist_eq, hu1, add_sub_cancel_left, abs_of_pos hm0]
    exact (min_le_left _ _).trans_lt (half_lt_self he)
  have h0 : sig u0 ∈ Ioo (x : ℝ) y := hsub (by rw [dist_self]; exact he)
  have hval : ∀ u, sig u ∈ Ioo (x : ℝ) y → pt (a.pos u) = g x := fun u hu => by
    have := hc ⟨sig u, (sig_pos u).le, (sig_lt_one u).le⟩ ⟨hu.1.le, hu.2.le⟩
    rw [← hga]
    exact this
  have heq : a.pos u0 = a.pos u1 :=
    OnePoint.coe_injective ((hval u0 h0).trans (hval u1 h1).symm)
  have := hinj (show u0 ∈ Icc (u0 - d) (u0 + d) by constructor <;> linarith)
    (show u1 ∈ Icc (u0 - d) (u0 + d) by
      constructor
      · linarith
      · have := min_le_right (e / 2) d
        linarith) heq
  linarith

/-- Stretches up to every later time glue to one clock change on a half line. -/
theorem exists_tail_clock {a b : Passage} (ha : Tame a) (hb : Tame b) {s t : ℝ}
    (hlong : ∀ T, ∃ u v, T ≤ u ∧ Match a b s t u v) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ici s) ∧ ContinuousOn ψ (Ici s) ∧ ψ s = t ∧
      EqOn (b.pos ∘ ψ) a.pos (Ici s) ∧ Tendsto ψ atTop atTop := by
  have hM : ∀ x : ℝ, ∃ χ : ℝ → ℝ, ∃ u, x + 1 ≤ u ∧ StrictMonoOn χ (Icc s u) ∧
      ContinuousOn χ (Icc s u) ∧ χ s = t ∧ EqOn (b.pos ∘ χ) a.pos (Icc s u) := by
    intro x
    obtain ⟨u, v, hu, -, χ, h1, h2, h3, -, h5⟩ := hlong (x + 1)
    exact ⟨χ, u, hu, h1, h2, h3, h5⟩
  choose χ U hU hm hc hs he using hM
  set ψ : ℝ → ℝ := fun x => χ x x with hψ
  -- any two of the clocks agree where both are defined
  have huniq : ∀ x y m : ℝ, m ≤ U x → m ≤ U y → EqOn (χ x) (χ y) (Icc s m) := by
    intro x y m hx hy
    have sx : Icc s m ⊆ Icc s (U x) := Icc_subset_Icc_right hx
    have sy : Icc s m ⊆ Icc s (U y) := Icc_subset_Icc_right hy
    exact clock_unique hb ((hc x).mono sx) ((hc y).mono sy) ((hs x).trans (hs y).symm)
      ((hm x).mono sx) ((hm y).mono sy) ((he x).mono sx) ((he y).mono sy)
  have hψχ : ∀ x : ℝ, EqOn ψ (χ x) (Icc s (U x)) := by
    intro x y hy
    have hyU : y ≤ U y := le_of_lt (lt_of_lt_of_le (lt_add_one y) (hU y))
    exact huniq y x y hyU hy.2 ⟨hy.1, le_rfl⟩
  have hxU : ∀ x, x < U x := fun x => lt_of_lt_of_le (lt_add_one x) (hU x)
  have hmono : StrictMonoOn ψ (Ici s) := by
    intro x hx y hy hxy
    have hxm : x ∈ Icc s (U y) := ⟨hx, hxy.le.trans (hxU y).le⟩
    have hym : y ∈ Icc s (U y) := ⟨hy, (hxU y).le⟩
    rw [hψχ y hxm, hψχ y hym]
    exact hm y hxm hym hxy
  have hcont : ContinuousOn ψ (Ici s) := by
    intro x hx
    have h1 : ContinuousWithinAt (χ x) (Icc s (U x)) x := hc x x ⟨hx, (hxU x).le⟩
    have h2 : Icc s (U x) ∈ 𝓝[Ici s] x := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hxU x)))
    exact (h1.mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq
      (eventually_of_mem h2 (hψχ x)) (hψχ x ⟨hx, (hxU x).le⟩)
  have hψs : ψ s = t := hs s
  have heq : EqOn (b.pos ∘ ψ) a.pos (Ici s) := fun x hx => he x ⟨hx, (hxU x).le⟩
  refine ⟨ψ, hmono, hcont, hψs, heq, ?_⟩
  refine tendsto_atTop.2 fun B => ?_
  by_contra hB
  -- a bounded clock would keep the second passage, hence the first, bounded
  have hbdd : ∀ x ∈ Ici s, ψ x ∈ Icc t B := by
    intro x hx
    refine ⟨hψs ▸ hmono.monotoneOn (self_mem_Ici) hx hx, ?_⟩
    by_contra hlt
    refine hB ((eventually_ge_atTop x).mono fun y hy => ?_)
    exact (not_le.1 hlt).le.trans (hmono.monotoneOn hx (le_trans hx hy) hy)
  obtain ⟨M, hMb⟩ : BddAbove ((fun x => ‖b.pos x‖) '' Icc t B) :=
    (isCompact_Icc.image hb.cont.norm).bddAbove
  obtain ⟨y, hy1, hy2⟩ := ((ha.proper.eventually_gt_atTop M).and (eventually_ge_atTop s)).exists
  have h3 : ‖b.pos (ψ y)‖ ≤ M := hMb ⟨ψ y, hbdd y hy2, rfl⟩
  have h4 : b.pos (ψ y) = a.pos y := heq hy2
  rw [h4] at h3
  exact absurd hy1 (not_lt.2 h3)

/-- A clock change between two tame passages gives a pair of the common tail. -/
theorem tail_pair_of_clock {a b : Passage} (ha : Tame a) {g h : ℝ → Sph}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hga : ∀ u, g (sig u) = pt (a.pos u)) (hhb : ∀ u, h (sig u) = pt (b.pos u))
    (hg1 : g 1 = pole) (hh1 : h 1 = pole) {s t : ℝ} {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ (Ici s))
    (hc : ContinuousOn ψ (Ici s)) (hs : ψ s = t) (he : EqOn (b.pos ∘ ψ) a.pos (Ici s))
    (htop : Tendsto ψ atTop atTop) {φ χ : I ≃o I}
    (hφ : ∀ u : I, (Curve.ofFun g).run u = g (φ u))
    (hχ : ∀ u : I, (Curve.ofFun h).run u = h (χ u)) {r q : I}
    (hφr : (φ r : ℝ) = sig s) (hχq : (χ q : ℝ) = sig t) :
    ((r : ℝ), (q : ℝ)) ∈ (Curve.ofFun g).tailPairs (Curve.ofFun h) := by
  set α := sig s with hα
  set β := sig t with hβ
  have hα0 : 0 < α := sig_pos s
  have hα1 : α < 1 := sig_lt_one s
  have hβ0 : 0 < β := sig_pos t
  have hβ1 : β < 1 := sig_lt_one t
  have hsig : ∀ w : ℝ, 0 < w → w < 1 → sig (Real.log (w / (1 - w))) = w := fun w h0 h1 => by
    have h2 : 0 < w / (1 - w) := div_pos h0 (sub_pos.2 h1)
    have h3 : (1 : ℝ) - w ≠ 0 := (sub_pos.2 h1).ne'
    unfold sig
    rw [Real.exp_log h2]
    field_simp
    ring
  set L : ℝ → ℝ := fun x => Real.log ((α + (1 - α) * x) / (1 - (α + (1 - α) * x))) with hL
  have hw : ∀ x ∈ Icc (0 : ℝ) 1, x < 1 → sig (L x) = α + (1 - α) * x ∧ s ≤ L x := by
    intro x hx hx1
    have h0 : 0 < α + (1 - α) * x := by nlinarith [hx.1]
    have h1 : α + (1 - α) * x < 1 := by nlinarith
    have e1 : sig (L x) = α + (1 - α) * x := hsig _ h0 h1
    refine ⟨e1, sig_strictMono.le_iff_le.1 ?_⟩
    rw [e1, ← hα]
    nlinarith [hx.1]
  have hsur : ∀ v, t ≤ v → ∃ u, s ≤ u ∧ ψ u = v := by
    intro v hv
    obtain ⟨u, h1, h2⟩ := ((htop.eventually_ge_atTop v).and (eventually_ge_atTop s)).exists
    have := intermediate_value_Icc h2 (hc.mono Icc_subset_Ici_self)
    obtain ⟨z, hz, hzv⟩ := this ⟨hs.symm ▸ hv, h1⟩
    exact ⟨z, hz.1, hzv⟩
  have hψt : ∀ u, s ≤ u → t ≤ ψ u := fun u hu =>
    hs ▸ hm.monotoneOn self_mem_Ici hu hu
  set ρ : ℝ → ℝ := fun x => if x < 1 then (sig (ψ (L x)) - β) / (1 - β) else 1 with hρ
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  have hρval : ∀ x < (1 : ℝ), β + (1 - β) * ρ x = sig (ψ (L x)) := fun x hx => by
    simp only [hρ, if_pos hx]
    field_simp
    ring
  have hρ1 : ρ 1 = 1 := by simp only [hρ, lt_irrefl, if_false]
  have hmap : ∀ x ∈ I, ρ x ∈ I := by
    intro x hx
    by_cases hx1 : x < 1
    · have h1 := (hw x hx hx1).2
      have h2 : β ≤ sig (ψ (L x)) := sig_strictMono.monotone (hψt _ h1)
      simp only [hρ, if_pos hx1]
      exact ⟨div_nonneg (sub_nonneg.2 h2) hβ'.le,
        (div_le_one hβ').2 (by linarith [sig_lt_one (ψ (L x))])⟩
    · simp only [hρ, if_neg hx1]
      exact unitInterval.one_mem
  have hsm : StrictMonoOn ρ I := by
    intro x hx y hy hxy
    have hx1 : x < 1 := hxy.trans_le hy.2
    by_cases hy1 : y < 1
    · have h1 := hw x hx hx1
      have h2 := hw y hy hy1
      have h3 : L x < L y := by
        refine sig_strictMono.lt_iff_lt.1 ?_
        rw [h1.1, h2.1]
        have := mul_lt_mul_of_pos_left hxy (sub_pos.2 hα1)
        linarith
      have h4 : sig (ψ (L x)) < sig (ψ (L y)) := sig_strictMono (hm h1.2 h2.2 h3)
      simp only [hρ, if_pos hx1, if_pos hy1]
      exact div_lt_div_of_pos_right (by linarith) hβ'
    · simp only [hρ, if_pos hx1, if_neg hy1]
      rw [div_lt_one hβ']
      linarith [sig_lt_one (ψ (L x))]
  have h00 : ρ 0 = 0 := by
    have h1 : L 0 = s := by
      refine sig_strictMono.injective ?_
      rw [(hw 0 unitInterval.zero_mem one_pos).1, ← hα]
      ring
    simp only [hρ, if_pos one_pos, h1, hs, ← hβ, sub_self, zero_div]
  have hsurρ : ∀ y ∈ I, ∃ x ∈ I, ρ x = y := by
    intro y hy
    rcases hy.2.eq_or_lt with hy1 | hy1
    · exact ⟨1, unitInterval.one_mem, hρ1.trans hy1.symm⟩
    have h0 : 0 < β + (1 - β) * y := by nlinarith [hy.1]
    have h1 : β + (1 - β) * y < 1 := by nlinarith
    set v := Real.log ((β + (1 - β) * y) / (1 - (β + (1 - β) * y))) with hv
    have hsv : sig v = β + (1 - β) * y := hsig _ h0 h1
    have htv : t ≤ v := by
      refine sig_strictMono.le_iff_le.1 ?_
      rw [hsv, ← hβ]
      nlinarith [hy.1]
    obtain ⟨u, hu, huv⟩ := hsur v htv
    have hau : α ≤ sig u := sig_strictMono.monotone hu
    have hα' : 0 < 1 - α := sub_pos.2 hα1
    set x := (sig u - α) / (1 - α) with hx
    have hx1 : x < 1 := by
      rw [hx, div_lt_one hα']
      linarith [sig_lt_one u]
    have hxm : x ∈ I := ⟨div_nonneg (sub_nonneg.2 hau) hα'.le, hx1.le⟩
    have hLx : L x = u := by
      refine sig_strictMono.injective ?_
      rw [(hw x hxm hx1).1, hx]
      field_simp
      ring
    refine ⟨x, hxm, ?_⟩
    simp only [hρ, if_pos hx1, hLx, huv, hsv]
    field_simp
    ring
  have hρc : ContinuousOn ρ I := by
    let f : I → I := fun x => ⟨ρ x, hmap x x.2⟩
    have hf : StrictMono f := fun x y hxy => hsm x.2 y.2 hxy
    have hfs : Function.Surjective f := fun y => by
      obtain ⟨x, hx, hxy⟩ := hsurρ y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hfc : Continuous f := (hf.orderIsoOfSurjective f hfs).continuous
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hfc)
  -- the two parts are the same curve
  have hkey : ∀ x ∈ I, h (β + (1 - β) * ρ x) = g (α + (1 - α) * x) := by
    intro x hx
    by_cases hx1 : x < 1
    · have h1 := hw x hx hx1
      rw [hρval x hx1, ← h1.1, hhb, hga]
      exact congrArg _ (he h1.2)
    · have : x = 1 := le_antisymm hx.2 (not_lt.1 hx1)
      subst this
      rw [hρ1]
      simp only [mul_one, add_sub_cancel]
      rw [hg1, hh1]
  have hinner : ∀ (e : I ≃o I) (x : I) (w : ℝ), (e x : ℝ) = w → 0 < w → w < 1 →
      (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro e x w hx h0 h1
    constructor
    · have : e ⊥ < e x := by
        rw [e.map_bot]
        change (0 : ℝ) < (e x : ℝ)
        rwa [hx]
      exact e.lt_iff_lt.1 this
    · have : e x < e ⊤ := by
        rw [e.map_top]
        change (e x : ℝ) < 1
        rwa [hx]
      exact e.lt_iff_lt.1 this
  have hrI := hinner φ r α hφr hα0 hα1
  have hqI := hinner χ q β hχq hβ0 hβ1
  refine ⟨hrI, hqI, ?_⟩
  show (Curve.ofFun g).part r 1 = (Curve.ofFun h).part q 1
  have h1 : (Curve.ofFun g).part r 1 = Curve.ofFun (fun x => g (α + (1 - α) * x)) := by
    have := N27_5.part_ofFun_param hg hφ (r := r) (s := 1) hrI.2
    have htop1 : (φ 1 : ℝ) = 1 := congrArg Subtype.val φ.map_top
    rw [hφr, htop1] at this
    exact this
  have h2 : (Curve.ofFun h).part q 1 = Curve.ofFun (fun x => h (β + (1 - β) * x)) := by
    have := N27_5.part_ofFun_param hh hχ (r := q) (s := 1) hqI.2
    have htop1 : (χ 1 : ℝ) = 1 := congrArg Subtype.val χ.map_top
    rw [hχq, htop1] at this
    exact this
  rw [h1, h2]
  have haff : MapsTo (fun x : ℝ => β + (1 - β) * x) I I := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hF : ContinuousOn (fun x => h (β + (1 - β) * x)) I :=
    hh.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff
  rw [← StrongMarkov.ofFun_comp' hF hmap hρc hsm.monotoneOn h00 hρ1]
  exact N1_2.ofFun_congr fun x hx => (hkey x hx).symm

theorem sameTail_of_long {a b : Passage} (ha : Tame a) (hb : Tame b) {g h : ℝ → Sph}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hga : ∀ u, g (sig u) = pt (a.pos u)) (hhb : ∀ u, h (sig u) = pt (b.pos u))
    (hg1 : g 1 = pole) (hh1 : h 1 = pole) {s t : ℝ}
    (hlong : ∀ T, ∃ u v, T ≤ u ∧ Match a b s t u v) :
    (Curve.ofFun g).sameTail (Curve.ofFun h) := by
  obtain ⟨ψ, hm, hc, hs, he, htop⟩ := exists_tail_clock ha hb hlong
  obtain ⟨φ, hφ⟩ := run_param_of_noPause hg (noPause_of_sig ha hga)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause hh (noPause_of_sig hb hhb)
  set r : I := φ.symm ⟨sig s, (sig_pos s).le, (sig_lt_one s).le⟩ with hr
  set q : I := χ.symm ⟨sig t, (sig_pos t).le, (sig_lt_one t).le⟩ with hq
  have hφr : (φ r : ℝ) = sig s := by rw [hr, φ.apply_symm_apply]
  have hχq : (χ q : ℝ) = sig t := by rw [hq, χ.apply_symm_apply]
  have h := tail_pair_of_clock ha hg hh hga hhb hg1 hh1 hm hc hs he htop hφ hχ hφr hχq
  exact ⟨(r : ℝ), h.1, (q : ℝ), h.2.1, h.2.2⟩

end IGBlueprint.Lib.N28_4
