import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N36_3Probe
import IGBlueprint.Lib.N10_6Antichain

/-!
# Node 36.3: arcs of one birth close, from a restart of the bare tree

Restart the bare tree at a time `r` inside an excursion, in a chart which sends the force point to
the pole. There the branches are read by new probes on an independent bare field (`BareCut`), and
some of them finish a turn of either sense arbitrarily far out after following a given excursion
(`FarTurns`). Such turns extend the excursion and end near its birth point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable (K : ℝ) (z : SeedList) (h : HField)

/-- Probe `q` follows probe `k` up to the time `r` of `k` (its own time `s₀`), with the same gap
ends. -/
def Upto (k : ℕ) (r : ℝ≥0) (q : ℕ) (s₀ : ℝ≥0) : Prop :=
  ∃ ρ : ℝ≥0 → ℝ≥0, ContinuousOn ρ (Icc 0 r) ∧ MonotoneOn ρ (Icc 0 r) ∧ ρ 0 = 0 ∧ ρ r = s₀ ∧
    ∀ s ≤ r, pos K .bare h (z k) s = pos K .bare h (z q) (ρ s) ∧
      (gapAt (radialTarget K .bare (z k) h) 1 s = 0 ↔
        gapAt (radialTarget K .bare (z q) h) 1 (ρ s) = 0) ∧
      (gapAt (radialTarget K .bare (z k) h) 1 s = fullTurn ↔
        gapAt (radialTarget K .bare (z q) h) 1 (ρ s) = fullTurn) ∧
      (gapAt (radialTarget K .bare (z k) h) 1 s ∈ Ioo 0 fullTurn ↔
        gapAt (radialTarget K .bare (z q) h) 1 (ρ s) ∈ Ioo 0 fullTurn)

/-- After its time `s₀` the branch of probe `q` is the `φ`-image of the branch of the seed `q'`
on the field `h'`, with the same gap. -/
def BareFollows (h' : HField) (φ : Sph → Sph) (y : SeedList) (q q' : ℕ) (s₀ : ℝ≥0) : Prop :=
  (∀ t : ℝ≥0, pos K .bare h (z q) (s₀ + t) = φ (pos K .bare h' (y q') t)) ∧
    ∀ t : ℝ≥0, gapAt (radialTarget K .bare (z q) h) 1 (s₀ + t) =
      gapAt (radialTarget K .bare (y q') h') 1 t

/-- The force point of probe `k` flows back to the tip at the last time the gap was at an end. -/
def BirthPoint (k : ℕ) : Prop :=
  ∀ σ r : ℝ≥0, σ ≤ r →
    (gapAt (radialTarget K .bare (z k) h) 1 σ = 0 ∨
      gapAt (radialTarget K .bare (z k) h) 1 σ = fullTurn) →
    (∀ s ∈ Ioc σ r, gapAt (radialTarget K .bare (z k) h) 1 s ∈ Ioo 0 fullTurn) →
    radialInv (radialTarget K .bare (z k) h).W r (cis ((radialTarget K .bare (z k) h).V 1 r)) =
      (radialTarget K .bare (z k) h).tip σ

/-- The restart of the bare tree at the time `r` of probe `k`, in the chart `φ`: the pole goes to
the force point, probe `k` is followed by a new probe, and every new probe follows an old one. -/
def BareCut (k : ℕ) (r : ℝ≥0) (h' : HField) (φ : Sph → Sph) (y : SeedList) : Prop :=
  ContinuousOn φ (closure half) ∧
    φ pole = diskToHalf (z k) (pt (radialInv (radialTarget K .bare (z k) h).W r
      (cis ((radialTarget K .bare (z k) h).V 1 r)))) ∧
    (∃ q', BareFollows K z h h' φ y k q' r) ∧
    ∀ q', ∃ q s₀, Upto K z h k r q s₀ ∧ BareFollows K z h h' φ y q q' s₀

/-- In a bare tree, any excursion from the start is extended by turns of either sense which end
arbitrarily far out. -/
def FarTurns (y : SeedList) : Prop :=
  ∀ (m : ℕ) (τm : ℝ≥0),
    (∀ s < τm, gapAt (radialTarget K .bare (y m) h) 1 s ∈ Ioo 0 fullTurn) →
    pos K .bare h (y m) τm ≠ pole →
    ∀ α : ℝ, α = 0 ∨ α = fullTurn → ∀ N : ℕ,
      ∃ (q : ℕ) (τ : ℝ≥0) (ρ : ℝ≥0 → ℝ≥0),
        (∀ s < τ, gapAt (radialTarget K .bare (y q) h) 1 s ∈ Ioo 0 fullTurn) ∧
        gapAt (radialTarget K .bare (y q) h) 1 τ = α ∧
        pos K .bare h (y q) τ ∈ closure half ∧
        pos K .bare h (y q) τ ∉ pt '' closedBall 0 N ∧
        ContinuousOn ρ (Icc 0 τm) ∧ MonotoneOn ρ (Icc 0 τm) ∧ ρ 0 = 0 ∧ ρ τm < τ ∧
        ∀ s ≤ τm, pos K .bare h (y m) s = pos K .bare h (y q) (ρ s)

theorem pole_mem_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1 : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    have e : (fun n : ℕ => dist (((n : ℝ) + 1 : ℂ) * Complex.I) 0) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp
    (h1.mono_right Filter.coclosedCompact_eq_cocompact.ge)) (Eventually.of_forall fun n => ?_)
  refine mem_image_of_mem _ ?_
  show 0 < (((n : ℝ) + 1 : ℂ) * Complex.I).im
  simp
  positivity

/-- A chart continuous at the pole sends far points near the image of the pole. -/
theorem far_maps_near {φ : Sph → Sph} (hφ : ContinuousOn φ (closure half)) {O : Set Sph}
    (hO : IsOpen O) (h0 : φ pole ∈ O) :
    ∃ N : ℕ, ∀ w ∈ closure half, w ∉ pt '' closedBall 0 N → φ w ∈ O := by
  have h1 : φ ⁻¹' O ∈ 𝓝[closure half] pole :=
    hφ pole pole_mem_closure_half (hO.mem_nhds h0)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨S, ⟨-, hS⟩, hSV⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 hV
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨⌈R⌉₊, fun w hw hwN => hsub ⟨hSV ?_, hw⟩⟩
  induction w using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe v =>
    refine Or.inl ⟨v, fun hv => hwN ⟨v, ?_, rfl⟩, rfl⟩
    exact closedBall_subset_closedBall (Nat.le_ceil R) (hR hv)

section
variable (hz : inHalf z) (hr : ∀ n, RdOk K .bare z h n)
include hz hr

/-- Every excursion is extended by a turn of the same birth ending near the birth point. -/
theorem extend_of_cut (b : Excursion) (hb : occursAt K .bare 1 z h b) {r : ℝ≥0}
    (hsr : b.s < r) (hrt : r < b.t) (hbp : BirthPoint K z h b.index) {h' : HField} {φ : Sph → Sph} {y : SeedList}
    (hcut : BareCut K z h b.index r h' φ y) (hfar : FarTurns K h' y)
    (O : Set Sph) (hO : IsOpen O) (hstart : (arcAt K .bare z h b).start ∈ O) :
    ∃ b', occursAt K .bare 1 z h b' ∧ stemAt K .bare z h b = stemAt K .bare z h b' ∧
      (arcAt K .bare z h b).Prefix (arcAt K .bare z h b') ∧
      (arcAt K .bare z h b').finish ∈ O := by
  obtain ⟨hst, hends, hint⟩ := hb
  set k := b.index with hk
  by_cases hfin : (arcAt K .bare z h b).finish ∈ O
  · exact ⟨b, ⟨hst, hends, hint⟩, rfl, rd_pcPrefix K .bare z h hz hr k hst.le le_rfl, hfin⟩
  obtain ⟨hφ, hpole, ⟨m, hm⟩, hall⟩ := hcut
  have hstartpos : (arcAt K .bare z h b).start = pos K .bare h (z k) b.s := by
    have hc : ContinuousOn (fun x : ℝ => pos K .bare h (z k) (b.s + (b.t - b.s) * x.toNNReal)) I :=
      ((rd_cont K .bare z h hz hr k).comp (continuous_const.add
        (continuous_const.mul continuous_real_toNNReal))).continuousOn
    have h1 := N4_3Rep.start_ofFun hc
    rw [Real.toNNReal_zero, mul_zero, add_zero] at h1
    exact h1
  have hbirth : gapAt (radialTarget K .bare (z k) h) 1 b.s = 0 ∨
      gapAt (radialTarget K .bare (z k) h) 1 b.s = fullTurn := by
    rcases hends with h1 | h1
    exacts [Or.inl h1.1, Or.inr h1.1]
  have hφp : φ pole = pos K .bare h (z k) b.s := by
    rw [hpole, hbp b.s r hsr.le hbirth fun s hs => hint s ⟨hs.1, hs.2.trans_lt hrt⟩]
    rfl
  obtain ⟨N, hN⟩ := far_maps_near hφ hO (hφp ▸ hstartpos ▸ hstart)
  -- the other end of the circle
  obtain ⟨α, hα, hturn⟩ : ∃ α : ℝ, (α = 0 ∨ α = fullTurn) ∧
      ((gapAt (radialTarget K .bare (z k) h) 1 b.s = 0 ∧ α = fullTurn) ∨
        (gapAt (radialTarget K .bare (z k) h) 1 b.s = fullTurn ∧ α = 0)) := by
    rcases hbirth with h1 | h1
    exacts [⟨fullTurn, Or.inr rfl, Or.inl ⟨h1, rfl⟩⟩, ⟨0, Or.inl rfl, Or.inr ⟨h1, rfl⟩⟩]
  set τm : ℝ≥0 := b.t - r with hτm
  have hrτ : r + τm = b.t := add_tsub_cancel_of_le hrt.le
  have hmint : ∀ s < τm, gapAt (radialTarget K .bare (y m) h') 1 s ∈ Ioo 0 fullTurn := by
    intro s hs
    rw [← hm.2 s]
    refine hint _ ⟨hsr.trans_le le_self_add, ?_⟩
    rw [← hrτ]
    exact add_lt_add_right hs r
  have hne : pos K .bare h' (y m) τm ≠ pole := by
    intro he
    refine hfin ?_
    have hc : ContinuousOn (fun x : ℝ =>
        pos K .bare h (z k) (b.s + (b.t - b.s) * x.toNNReal)) I :=
      ((rd_cont K .bare z h hz hr k).comp (continuous_const.add
        (continuous_const.mul continuous_real_toNNReal))).continuousOn
    have h1 : (arcAt K .bare z h b).finish = pos K .bare h (z k)
        (b.s + (b.t - b.s) * (1 : ℝ).toNNReal) := by
      change (Curve.ofRaw _).finish = _
      rw [N4_3Rep.finish_ofRaw]
      exact N1_2.ofFun_spec hc 1
    rw [Real.toNNReal_one, mul_one, add_tsub_cancel_of_le hst.le] at h1
    have h2 : pos K .bare h (z k) b.t = pos K .bare h (z k) b.s := by
      rw [← hrτ, hm.1 τm, he, hφp]
    rw [h1, h2, ← hstartpos]
    exact hstart
  obtain ⟨q', τ, ρ', hq'int, hq'α, hq'cl, hq'far, hρ'c, hρ'm, hρ'0, hρ'τ, hρ'p⟩ :=
    hfar m τm hmint hne α hα N
  obtain ⟨q, s₀, ⟨ρq, hρc, hρm, hρ0, hρr, hρ⟩, hq⟩ := hall q'
  set σ : ℝ≥0 → ℝ≥0 := fun v => if v ≤ r then ρq v else s₀ + ρ' (v - r) with hσ
  have hσ1 : EqOn σ ρq (Icc 0 r) := fun v hv => if_pos hv.2
  have hσ2 : EqOn σ (fun v => s₀ + ρ' (v - r)) (Icc r b.t) := by
    intro v hv
    rcases hv.1.eq_or_lt with h1 | h1
    · subst h1
      simp only [hσ, if_pos le_rfl, tsub_self, hρ'0, add_zero, hρr]
    · exact if_neg h1.not_ge
  have hsub : ∀ v ∈ Icc r b.t, v - r ∈ Icc 0 τm := fun v hv => ⟨bot_le, tsub_le_tsub_right hv.2 r⟩
  have hσc : ContinuousOn σ (Icc 0 b.t) := by
    have h0r : (0 : ℝ≥0) ≤ r := r.2
    rw [← Icc_union_Icc_eq_Icc h0r hrt.le]
    refine ContinuousOn.union_of_isClosed (hρc.congr hσ1) (ContinuousOn.congr ?_ hσ2)
      isClosed_Icc isClosed_Icc
    exact continuousOn_const.add
      (hρ'c.comp (continuous_id.sub continuous_const).continuousOn hsub)
  have hσm : MonotoneOn σ (Icc 0 b.t) := by
    intro u hu v hv huv
    rcases le_or_gt v r with h1 | h1
    · rw [hσ1 ⟨bot_le, huv.trans h1⟩, hσ1 ⟨bot_le, h1⟩]
      exact hρm ⟨bot_le, huv.trans h1⟩ ⟨bot_le, h1⟩ huv
    · rw [hσ2 ⟨h1.le, hv.2⟩]
      rcases le_or_gt u r with h2 | h2
      · rw [hσ1 ⟨bot_le, h2⟩]
        refine le_trans ?_ le_self_add
        exact hρr ▸ hρm ⟨bot_le, h2⟩ ⟨bot_le, le_rfl⟩ h2
      · rw [hσ2 ⟨h2.le, hu.2⟩]
        exact add_le_add_right (hρ'm (hsub u ⟨h2.le, hu.2⟩) (hsub v ⟨h1.le, hv.2⟩)
          (tsub_le_tsub_right huv r)) s₀
  have hpos : ∀ v ≤ b.t, pos K .bare h (z k) v = pos K .bare h (z q) (σ v) := by
    intro v hv
    rcases le_or_gt v r with h1 | h1
    · rw [hσ1 ⟨bot_le, h1⟩]
      exact (hρ v h1).1
    · have h2 : v - r ∈ Icc 0 τm := hsub v ⟨h1.le, hv⟩
      have h3 : r + (v - r) = v := add_tsub_cancel_of_le h1.le
      rw [hσ2 ⟨h1.le, hv⟩]
      show _ = pos K .bare h (z q) (s₀ + ρ' (v - r))
      rw [hq.1, ← hρ'p _ h2.2, ← hm.1, h3]
  have hσ0 : σ 0 = 0 := by rw [hσ1 ⟨le_rfl, bot_le⟩, hρ0]
  have hσs : σ b.s = ρq b.s := hσ1 ⟨bot_le, hsr.le⟩
  have hσt : σ b.t = s₀ + ρ' τm := hσ2 ⟨hrt.le, le_rfl⟩
  have hρs : ρq b.s ≤ s₀ := hρr ▸ hρm ⟨bot_le, hsr.le⟩ ⟨bot_le, le_rfl⟩ hsr.le
  have hr0 : gapAt (radialTarget K .bare (z q) h) 1 s₀ ∈ Ioo 0 fullTurn := by
    rw [← hρr]
    exact (hρ r le_rfl).2.2.2.1 (hint r ⟨hsr, hrt⟩)
  have h2π : (0 : ℝ) < fullTurn := hr0.1.trans hr0.2
  have hτ0 : 0 < τ := lt_of_le_of_lt bot_le hρ'τ
  have hqs : gapAt (radialTarget K .bare (z q) h) 1 (ρq b.s) =
      gapAt (radialTarget K .bare (z k) h) 1 b.s := by
    have h1 := hρ b.s hsr.le
    rcases hbirth with h2 | h2
    · rw [h2, h1.2.1.1 h2]
    · rw [h2, h1.2.2.1.1 h2]
  have hqt : gapAt (radialTarget K .bare (z q) h) 1 (s₀ + τ) = α := by rw [hq.2, hq'α]
  have hρsτ : ρq b.s < s₀ + τ := lt_of_le_of_lt hρs (lt_add_of_pos_right _ hτ0)
  have hocc : occursAt K .bare 1 z h ⟨q, ρq b.s, s₀ + τ⟩ := by
    refine ⟨hρsτ, ?_, fun u hu => ?_⟩
    · show (gapAt (radialTarget K .bare (z q) h) 1 (ρq b.s) = 0 ∧
          gapAt (radialTarget K .bare (z q) h) 1 (s₀ + τ) = fullTurn) ∨
        (gapAt (radialTarget K .bare (z q) h) 1 (ρq b.s) = fullTurn ∧
          gapAt (radialTarget K .bare (z q) h) 1 (s₀ + τ) = 0)
      rw [hqs, hqt]
      exact hturn
    · show gapAt (radialTarget K .bare (z q) h) 1 u ∈ Ioo 0 fullTurn
      have hu1 : ρq b.s < u := hu.1
      have hu2 : u < s₀ + τ := hu.2
      rcases le_or_gt u s₀ with h1 | h1
      · have h2 : u ∈ Icc (ρq b.s) (ρq r) := ⟨hu1.le, hρr.symm ▸ h1⟩
        obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hsr.le
          (hρc.mono (Icc_subset_Icc bot_le le_rfl)) h2
        refine (hρ v hv.2).2.2.2.1 (hint v ⟨lt_of_le_of_ne hv.1 fun e => ?_, hv.2.trans_lt hrt⟩)
        exact hu1.ne (by rw [e])
      · have h2 : u - s₀ < τ := (tsub_lt_iff_left h1.le).2 hu2
        have h3 : s₀ + (u - s₀) = u := add_tsub_cancel_of_le h1.le
        rw [← h3, hq.2]
        exact hq'int _ h2
  have htc : ∀ {a c : ℝ≥0}, a ≤ c → c ≤ b.t → rdPc K .bare z h q (σ a) (σ c) =
      rdPc K .bare z h k a c := fun hac hct =>
    ofFun_timeChange (rd_cont K .bare z h hz hr q) hσc hσm hpos hac hct
  have harc : arcAt K .bare z h b = rdPc K .bare z h q (ρq b.s) (σ b.t) := by
    rw [← hσs, htc hst.le le_rfl]
    rfl
  have hle1 : ρq b.s ≤ σ b.t := by
    rw [← hσs]
    exact hσm ⟨bot_le, hst.le⟩ ⟨bot_le, le_rfl⟩ hst.le
  have hle2 : σ b.t ≤ s₀ + τ := by
    rw [hσt]
    exact add_le_add_right hρ'τ.le s₀
  refine ⟨⟨q, ρq b.s, s₀ + τ⟩, hocc, ?_, ?_, ?_⟩
  · show rdPc K .bare z h k 0 b.s = rdPc K .bare z h q 0 (ρq b.s)
    rw [← hσs, ← htc (b.s.coe_nonneg : (0 : ℝ≥0) ≤ b.s) hst.le, hσ0]
  · rw [harc]
    exact rd_pcPrefix K .bare z h hz hr q hle1 hle2
  · have hc : ContinuousOn (fun x : ℝ =>
        pos K .bare h (z q) (ρq b.s + (s₀ + τ - ρq b.s) * x.toNNReal)) I :=
      ((rd_cont K .bare z h hz hr q).comp (continuous_const.add
        (continuous_const.mul continuous_real_toNNReal))).continuousOn
    have h1 : (rdPc K .bare z h q (ρq b.s) (s₀ + τ)).finish = pos K .bare h (z q)
        (ρq b.s + (s₀ + τ - ρq b.s) * (1 : ℝ).toNNReal) := by
      change (Curve.ofRaw _).finish = _
      rw [N4_3Rep.finish_ofRaw]
      exact N1_2.ofFun_spec hc 1
    rw [Real.toNNReal_one, mul_one, add_tsub_cancel_of_le hρsτ.le, hq.1] at h1
    change (rdPc K .bare z h q (ρq b.s) (s₀ + τ)).finish ∈ O
    rw [h1]
    exact hN _ hq'cl hq'far

/-- The completion clause from one chord, a restart at rational times and the far turns. -/
theorem chordCloses_of_cut (hc : CommonChord K .bare 1 z h) (hbp : ∀ k, BirthPoint K z h k)
    (hcut : ∀ (k : ℕ) (r : ℚ),
      gapAt (radialTarget K .bare (z k) h) 1 (r : ℝ).toNNReal ∈ Ioo 0 fullTurn →
      ∃ (h' : HField) (φ : Sph → Sph) (y : SeedList),
        BareCut K z h k (r : ℝ).toNNReal h' φ y ∧ FarTurns K h' y) :
    ChordCloses K .bare 1 z h := by
  intro a b ha hb hab O hO hstart
  obtain ⟨c, hcc⟩ := hc a ha
  have haa : (arcAt K .bare z h a).Prefix (arcAt K .bare z h a) :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _⟩
  have hsa : sameBirthAt K .bare z h a a :=
    ⟨rfl, _, arc_nontrivial K .bare z h a hz ⟨(hr a.index).1, (hr a.index).2.1⟩ ha.1, haa, haa⟩
  have h1 : (arcAt K .bare z h a).Prefix c := hcc a ha hsa
  have h2 : (arcAt K .bare z h b).Prefix c := hcc b hb hab
  -- extend the longer of the two
  have key : ∀ e : Excursion, occursAt K .bare 1 z h e →
      stemAt K .bare z h a = stemAt K .bare z h e →
      (arcAt K .bare z h a).Prefix (arcAt K .bare z h e) →
      (arcAt K .bare z h b).Prefix (arcAt K .bare z h e) →
      ∃ b', occursAt K .bare 1 z h b' ∧ sameBirthAt K .bare z h a b' ∧
        (arcAt K .bare z h b).Prefix (arcAt K .bare z h b') ∧
        (arcAt K .bare z h b').finish ∈ O := by
    intro e he hse hae hbe
    have hest : (arcAt K .bare z h e).start ∈ O := by
      obtain ⟨t, -, ht⟩ := hae
      rw [← ht, N31_6.start_part] at hstart
      exact hstart
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 he.1)
    have hr0 : (0 : ℝ) ≤ r := e.s.coe_nonneg.trans hr1.le
    have hsr : e.s < (r : ℝ).toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]
      exact hr1
    have hrt : (r : ℝ).toNNReal < e.t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]
      exact hr2
    obtain ⟨h', φ, y, hbc, hfar⟩ := hcut e.index r (he.2.2 _ ⟨hsr, hrt⟩)
    obtain ⟨b', hb', hst, hpre, hfin⟩ :=
      extend_of_cut K z h hz hr e he hsr hrt (hbp _) hbc hfar O hO hest
    refine ⟨b', hb', ⟨hse.trans hst, _, hsa.2.choose_spec.1, hsa.2.choose_spec.2.1, ?_⟩,
      StrongMarkov.prefix_trans hbe hpre, hfin⟩
    exact StrongMarkov.prefix_trans (StrongMarkov.prefix_trans hsa.2.choose_spec.2.1 hae) hpre
  have hbb : (arcAt K .bare z h b).Prefix (arcAt K .bare z h b) :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _⟩
  rcases N10_6.prefix_comparable h1 h2 with h3 | h3
  · exact key b hb hab.1 h3 hbb
  · exact key a ha rfl haa h3

end

end IGBlueprint.Lib.N36_3
