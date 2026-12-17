import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Supplement.LP4AvoidHalfBall
import QuantumZipper.Proofs.RS.HullBasics
import QuantumZipper.Proofs.Loewner.ForwardODE

/-!
# Node 15.1 (A): strict growth of the chord

IG.tex 7089-7100, "a repeat forces a positive interval in the old range, contrary to strict
capacity growth".

* `eta_grows`: for a generating trace with a continuous driver, `η([a, b])` is not contained in
  `η([0, a]) ∪ ℝ` when `a < b` lie before the lifetime. Both hulls are filled by the traces, and the
  new points off `ℝ` are old points, so the two hulls agree (`eq_of_isFilling_of_subset`), which the
  strict growth of Loewner hulls (`not_fwdHull_subset`) forbids.
* `fromTime_grows`: the same in the time of `Stage.fromTime`, with `realClosure` for `ℝ`.
* `growsOff_path`: the constant-clock path of a regular stage has `GrowsOff realClosure`. The path
  and `fromTime` have matching cost zero; along a subsequence of matchings the interval `[s₁, s₂]`
  goes to `[A, B]`. If `[A, B]` meets the live part of the stage, growth fails there; otherwise
  the path is constant on `[s₁, s₂]`, so its clock is zero (`const_of_const_on`) and the path is
  constant, which the growth at the start forbids.
* `runs_growsOff`: on every run of a ready word the path has `GrowsOff realClosure`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

local notation "I" => unitInterval

/-! ### Strict growth of a generating trace -/

theorem eta_grows {w : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace w T η) (hw : Continuous w) (hw0 : w 0 = 0)
    {a b : ℝ≥0} (hab : a < b) (hb : (b : ℝ≥0∞) < T) :
    ¬ η '' Icc a b ⊆ η '' Icc 0 a ∪ {z | z.im = 0} := by
  intro hsub
  have hWc : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simp [hw0]
  have ha : (a : ℝ≥0∞) < T := lt_trans (ENNReal.coe_lt_coe.2 hab) hb
  have h1 := hη.2.2 a ha
  have h2 := hη.2.2 b hb
  have heq : QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) (a : ℝ) =
      QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) (b : ℝ) := by
    refine InteractingSLE.LP.eq_of_isFilling_of_subset h1 h2 ?_
      (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 hab.le))
      (QuantumZipper.fwdHull_mono.2 _)
    rintro z ⟨t, ht, rfl⟩ hzH hzn
    exfalso
    rcases le_total t a with hta | hta
    · exact hzn ⟨t, ⟨ht.1, hta⟩, rfl⟩
    · rcases hsub ⟨t, ⟨hta, ht.2⟩, rfl⟩ with h | h
      · exact hzn h
      · exact (show (0 : ℝ) < (η t).im from hzH).ne' h
  exact QuantumZipper.RS.not_fwdHull_subset hWc hW0 (NNReal.coe_nonneg a)
    (NNReal.coe_lt_coe.2 hab) (le_of_eq heq.symm)

theorem im_eq_zero_of_mem_realClosure {z : ℂ} (h : pt z ∈ realClosure) : z.im = 0 := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hR : range realPt = ((↑) : ℂ → OnePoint ℂ) '' range (fun x : ℝ => (x : ℂ)) :=
    Set.range_comp _ _
  have hz : z ∈ closure (range (fun x : ℝ => (x : ℂ))) := by
    rw [hind.closure_eq_preimage_closure_image, ← hR]
    exact h
  have hc : IsClosed {z : ℂ | z.im = 0} := isClosed_eq Complex.continuous_im continuous_const
  exact closure_minimal (by rintro _ ⟨x, rfl⟩; simp) hc hz

/-! ### The time change of `Stage.fromTime` -/

/-- The capacity time of the path time `u`. -/
def tau (u : ℝ) : ℝ≥0 := (u / (1 - u)).toNNReal

theorem coe_tau {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : (tau u : ℝ) = u / (1 - u) :=
  Real.coe_toNNReal _ (div_nonneg hu0 (by linarith))

theorem tau_inv {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) / (1 - t / (1 + t)) = t := by
  have h1 : (1 : ℝ) + t ≠ 0 := by linarith
  have h1x : 1 - t / (1 + t) = 1 / (1 + t) := by
    field_simp
    try ring
  rw [h1x]
  field_simp

theorem le_div_iff_tau {u t : ℝ} (hu1 : u < 1) (ht : 0 ≤ t) :
    u ≤ t / (1 + t) ↔ u / (1 - u) ≤ t := by
  rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem div_le_iff_tau {u t : ℝ} (hu1 : u < 1) (ht : 0 ≤ t) :
    t / (1 + t) ≤ u ↔ t ≤ u / (1 - u) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem lt_div_iff_tau {u t : ℝ} (hu1 : u < 1) (ht : 0 ≤ t) :
    u < t / (1 + t) ↔ u / (1 - u) < t := by
  rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem tau_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : tau u ≤ tau v := by
  rw [← NNReal.coe_le_coe, coe_tau hu (huv.trans_lt hv), coe_tau (hu.trans huv) hv,
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tau_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) : tau u < tau v := by
  rw [← NNReal.coe_lt_coe, coe_tau hu (huv.trans hv), coe_tau (hu.trans huv.le) hv,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Strict growth in the time of `fromTime`.** -/
theorem fromTime_grows {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {α γ : ℝ} (hα : 0 ≤ α) (hαγ : α < γ) (hγ : γ < 1) (hγl : (tau γ : ℝ≥0∞) < a.life) :
    ¬ a.fromTime '' Icc α γ ⊆ a.fromTime '' Icc 0 α ∪ realClosure := by
  intro hsub
  have hα1 : α < 1 := hαγ.trans hγ
  refine eta_grows hg.1 hW hW0 (tau_lt hα hαγ hγ) hγl ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) ≤ t := t.2
  set u : ℝ := (t : ℝ) / (1 + t) with hu
  have hu1 : u < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hu0 : 0 ≤ u := div_nonneg ht0 (by linarith)
  have htu : tau u = t := by
    apply NNReal.coe_injective
    rw [coe_tau hu0 hu1, hu, tau_inv ht0]
  have huα : α ≤ u := (le_div_iff_tau hα1 ht0).2 (by
    rw [← coe_tau hα hα1]; exact_mod_cast ht.1)
  have huγ : u ≤ γ := (div_le_iff_tau hγ ht0).2 (by
    rw [← coe_tau (hα.trans hαγ.le) hγ]; exact_mod_cast ht.2)
  have hmem := hsub ⟨u, ⟨huα, huγ⟩, rfl⟩
  rw [N6_2.fromTime_of_lt hu1] at hmem
  change pt (a.η (tau u)) ∈ _ at hmem
  rw [htu] at hmem
  rcases hmem with ⟨v, hv, hve⟩ | hE
  · left
    have hv1 : v < 1 := lt_of_le_of_lt hv.2 hα1
    rw [N6_2.fromTime_of_lt hv1] at hve
    exact ⟨tau v, ⟨zero_le, tau_le hv.1 hv.2 hα1⟩, OnePoint.coe_injective hve⟩
  · right
    exact im_eq_zero_of_mem_realClosure hE

/-- The path time at which the stage stops. -/
def ell (a : Stage) : ℝ := if a.life = ⊤ then 1 else a.life.toReal / (1 + a.life.toReal)

theorem ell_pos {a : Stage} (hl : 0 < a.life) : 0 < ell a := by
  unfold ell
  split_ifs with h
  · exact one_pos
  · have : 0 < a.life.toReal := ENNReal.toReal_pos hl.ne' h
    positivity

theorem live_of_lt_ell {a : Stage} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ < ell a) :
    σ < 1 ∧ (tau σ : ℝ≥0∞) < a.life := by
  unfold ell at hσ
  split_ifs at hσ with hl
  · exact ⟨hσ, by rw [hl]; exact ENNReal.coe_lt_top⟩
  · have hL := ENNReal.toReal_nonneg (a := a.life)
    have hσ1 : σ < 1 := hσ.trans_le ((div_le_one (by linarith)).2 (by linarith))
    refine ⟨hσ1, ?_⟩
    rw [← ENNReal.coe_toNNReal hl, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      ENNReal.coe_toNNReal_eq_toReal, coe_tau hσ0 hσ1]
    exact (lt_div_iff_tau hσ1 hL).1 hσ

theorem frozen_of_ell_le {a : Stage} (hg : a.generated) {σ : ℝ} (hσ : ell a ≤ σ) (hσ1 : σ ≤ 1) :
    a.fromTime σ = a.endPoint := by
  rcases hσ1.lt_or_eq with hlt | heq
  · unfold ell at hσ
    split_ifs at hσ with hl
    · linarith
    · have hL := ENNReal.toReal_nonneg (a := a.life)
      have hσ0 : 0 ≤ σ := le_trans (div_nonneg hL (by linarith)) hσ
      rw [N6_2.fromTime_of_lt hlt]
      have hle : a.life ≤ (tau σ : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hl, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
          ENNReal.coe_toNNReal_eq_toReal, coe_tau hσ0 hlt]
        exact (div_le_iff_tau hlt hL).1 hσ
      change pt (a.η (tau σ)) = a.endPoint
      rw [hg.2.2.1 _ hle]
      simp [Stage.endPoint, hl]
  · rw [heq, N6_2.fromTime_one]

/-! ### Matchings and limits of times -/

theorem eq_of_subseq {p q : RawCurve} {e : ℕ → I ≃o I}
    (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u σ : I} (h : Tendsto (fun k => e (φ k) u) atTop (𝓝 σ)) : q u = p σ := by
  have h3 : Tendsto (fun k => p (e (φ k) u)) atTop (𝓝 (p σ)) := (p.continuous.tendsto σ).comp h
  have hd : ∀ k, sdist (q u) (p (e (φ k) u)) < 1 / ((k : ℝ) + 1) := fun k => by
    have hk : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
    exact (he (φ k) u).trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact tendsto_nhds_unique tendsto_const_nhds
    (N6_2.tendsto_of_sdist (a := fun _ => q u) (N6_2.tendsto_sdist_seq hd) h3)

theorem exists_limit {p q : RawCurve} {e : ℕ → I ≃o I}
    (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {s₁ s₂ A B : I} (hA : Tendsto (fun k => e (φ k) s₁) atTop (𝓝 A))
    (hB : Tendsto (fun k => e (φ k) s₂) atTop (𝓝 B)) (t : I) :
    ∃ σ : I, q t = p σ ∧ (t ≤ s₁ → σ ≤ A) ∧ (s₁ ≤ t → A ≤ σ) ∧ (t ≤ s₂ → σ ≤ B) := by
  obtain ⟨σ, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => e (φ k) t) (fun _ => mem_univ _)
  have hA' := hA.comp hψ.tendsto_atTop
  have hB' := hB.comp hψ.tendsto_atTop
  refine ⟨σ, eq_of_subseq he (hφ.comp hψ) hlim, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact le_of_tendsto_of_tendsto' hlim hA' fun k => (e (φ (ψ k))).monotone h
  · exact le_of_tendsto_of_tendsto' hA' hlim fun k => (e (φ (ψ k))).monotone h
  · exact le_of_tendsto_of_tendsto' hlim hB' fun k => (e (φ (ψ k))).monotone h

theorem mem_image_of_between {p q : RawCurve} {e : ℕ → I ≃o I}
    (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {s₁ s₂ A B σ : I} (hA : Tendsto (fun k => e (φ k) s₁) atTop (𝓝 A))
    (hB : Tendsto (fun k => e (φ k) s₂) atTop (𝓝 B)) (hAσ : A < σ) (hσB : σ < B) :
    ∃ t : I, s₁ ≤ t ∧ t ≤ s₂ ∧ q t = p σ := by
  have hev : ∀ᶠ k in atTop, (e (φ k)).symm σ ∈ Icc s₁ s₂ := by
    filter_upwards [hA.eventually (eventually_lt_nhds hAσ),
      hB.eventually (eventually_gt_nhds hσB)] with k h1 h2
    exact ⟨(e (φ k)).le_symm_apply.2 h1.le, (e (φ k)).symm_apply_le.2 h2.le⟩
  obtain ⟨t, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e (φ k)).symm σ) (fun _ => mem_univ _)
  have ht : t ∈ Icc s₁ s₂ := isClosed_Icc.mem_of_tendsto hlim (hψ.tendsto_atTop.eventually hev)
  refine ⟨t, ht.1, ht.2, ?_⟩
  have h1 : Tendsto (fun k => q ((e (φ (ψ k))).symm σ)) atTop (𝓝 (q t)) :=
    (q.continuous.tendsto t).comp hlim
  have hd : ∀ k, sdist (q ((e (φ (ψ k))).symm σ)) (p σ) < 1 / ((k : ℝ) + 1) := fun k => by
    have h0 := he (φ (ψ k)) ((e (φ (ψ k))).symm σ)
    rw [OrderIso.apply_symm_apply] at h0
    have hk : (k : ℝ) ≤ φ (ψ k) := by exact_mod_cast (hφ.comp hψ).id_le k
    exact h0.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact tendsto_nhds_unique h1
    (N6_2.tendsto_of_sdist (b := fun _ => p σ) (N6_2.tendsto_sdist_seq hd) tendsto_const_nhds)

/-- A constant-clock curve that is constant on a positive interval is constant. -/
theorem const_of_const_on {q : RawCurve}
    (hq : ∀ t, Curve.clock q t = (t : ℝ) * Curve.clock q 1)
    {s₁ s₂ : I} (h12 : s₁ < s₂) (hc : ∀ x : I, s₁ ≤ x → x ≤ s₂ → q x = q s₁) (t : I) :
    q t = q 0 := by
  have hle : Curve.clock q s₂ ≤ Curve.clock q s₁ := by
    rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq]
    refine Summable.tsum_le_tsum (fun n => ?_) (N4_3Rep.summable_term q s₂)
      (N4_3Rep.summable_term q s₁)
    have htv : N4_3Rep.tv q s₂ n ≤ N4_3Rep.tv q s₁ n := by
      have h := N4_3Rep.tv_le_add q h12.le (N4_3Rep.dn_pos n) le_rfl
        (fun x y hx1 hx2 hy1 hy2 => by
          rw [hc x hx1 hx2, hc y hy1 hy2, N1_2.sdist_self]; exact N4_3Rep.dn_pos n)
        (fun y hy1 hy2 => le_of_eq (by rw [hc y hy1 hy2, N1_2.sdist_self]))
      simpa [N4_3Rep.tv] using h
    exact mul_le_mul_of_nonneg_left
      (N4_3Rep.ratio_le (N4_3Rep.tv_nonneg q s₂ (N4_3Rep.dn_pos n)) htv) (N4_3Rep.dn_pos n).le
  rw [hq s₂, hq s₁] at hle
  have hC : Curve.clock q 1 = 0 := by
    have h0 := N4_3Rep.clock_nonneg q 1
    by_contra hne
    have hpos : 0 < Curve.clock q 1 := lt_of_le_of_ne h0 (Ne.symm hne)
    have : (s₁ : ℝ) * Curve.clock q 1 < s₂ * Curve.clock q 1 := mul_lt_mul_of_pos_right h12 hpos
    linarith
  exact N6_2.const_of_clock_one hC t

/-! ### Strict growth of the path of a stage -/

theorem growsOff_path {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : 0 < a.life) (hc : ContinuousOn a.fromTime I) : GrowsOff realClosure a.path := by
  have hrep := N4_3Rep.hasRep a.path
  set p : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = a.fromTime u
    with hpdef
  have hp : ∀ u : I, p u = a.fromTime u := fun u => N1_2.ofFun_spec hc u
  have hq : Curve.ofRaw a.path.rep = Curve.ofRaw p := N1_2.ofRaw_rep hrep
  have hm : matchCost a.path.rep p = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  have hqc : ∀ t, Curve.clock a.path.rep t = (t : ℝ) * Curve.clock a.path.rep 1 :=
    (Classical.epsilon_spec hrep).2
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hrun : ∀ t : I, a.path.run t = a.path.rep t := N1_2.run_eq_rep a.path
  set r := a.path.rep with hrdef
  -- the path is not constant
  have hell := ell_pos hl
  have hnc : ¬ ∀ t : I, r t = r 0 := by
    intro hconst
    have hpc : ∀ s : I, p s = r 0 := fun s => by
      obtain ⟨u, hu⟩ := N6_2.limit_point e he s
      rw [← hu, hconst u]
    have hγ0 : 0 < ell a / 2 := by linarith
    obtain ⟨hγ1, hγl⟩ := live_of_lt_ell hγ0.le (by linarith : ell a / 2 < ell a)
    refine fromTime_grows hg hW hW0 le_rfl hγ0 hγ1 hγl ?_
    rintro _ ⟨u, hu, rfl⟩
    left
    refine ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
    have h1 := hpc ⟨u, hu.1, by linarith [hu.2]⟩
    have h2 := hpc 0
    rw [hp] at h1 h2
    exact h2.trans h1.symm
  intro s₁ s₂ hs₁ h12 hs₂ hsub
  set S₁ : I := ⟨s₁, hs₁, by linarith⟩ with hS₁
  set S₂ : I := ⟨s₂, by linarith, hs₂.le⟩ with hS₂
  have hS12 : S₁ < S₂ := h12
  obtain ⟨⟨A, B⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k S₁, e k S₂)) (fun _ => mem_univ _)
  have hA : Tendsto (fun k => e (φ k) S₁) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hlim
  have hB : Tendsto (fun k => e (φ k) S₂) atTop (𝓝 B) := (continuous_snd.tendsto _).comp hlim
  have hpt := fun t => exists_limit he hφ hA hB t
  by_cases hlive : A < B ∧ (A : ℝ) < ell a
  · obtain ⟨hAB, hAl⟩ := hlive
    have hm' : (A : ℝ) < min (B : ℝ) (ell a) := lt_min hAB hAl
    set γ : ℝ := (A + min (B : ℝ) (ell a)) / 2 with hγ
    have hAγ : (A : ℝ) < γ := by linarith
    have hγB : γ < B := by linarith [min_le_left (B : ℝ) (ell a)]
    have hγl' : γ < ell a := by linarith [min_le_right (B : ℝ) (ell a)]
    obtain ⟨hγ1, hγl⟩ := live_of_lt_ell (A.2.1.trans hAγ.le) hγl'
    refine fromTime_grows hg hW hW0 A.2.1 hAγ hγ1 hγl ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : 0 ≤ u := A.2.1.trans hu.1
    have hu1 : u ≤ 1 := by linarith [hu.2, hγ1]
    rcases hu.1.lt_or_eq with hAu | hAu
    · set U : I := ⟨u, hu0, hu1⟩ with hU
      obtain ⟨t, ht1, ht2, htu⟩ := mem_image_of_between he hφ hA hB (σ := U) hAu
        (show (U : ℝ) < B from lt_of_le_of_lt hu.2 hγB)
      have hmem := hsub ⟨(t : ℝ), ⟨ht1, ht2⟩, rfl⟩
      rw [hrun t, htu, hp U] at hmem
      rcases hmem with ⟨t', ht', hte⟩ | hE
      · left
        set T' : I := ⟨t', ht'.1, by linarith [ht'.2]⟩ with hT'
        obtain ⟨σ, hσ, hσA, -, -⟩ := hpt T'
        refine ⟨σ, ⟨σ.2.1, hσA ht'.2⟩, ?_⟩
        have h1 : a.path.run t' = r T' := hrun T'
        rw [← hp σ, ← hσ, ← h1, hte]
      · right
        exact hE
    · left
      exact ⟨A, ⟨A.2.1, le_rfl⟩, by rw [hAu]⟩
  · have hfz : ∀ x : I, S₁ ≤ x → x ≤ S₂ → ∃ σ : I, r x = p σ ∧ A ≤ σ ∧ σ ≤ B :=
      fun x h1 h2 => by
        obtain ⟨σ, hσ, -, h2', h3'⟩ := hpt x
        exact ⟨σ, hσ, h2' h1, h3' h2⟩
    have hpc : ∀ σ : I, A ≤ σ → σ ≤ B → p σ = p A := by
      intro σ h1 h2
      rcases not_and_or.1 hlive with h | h
      · have : σ = A := le_antisymm (h2.trans (not_lt.1 h)) h1
        rw [this]
      · have hAl : ell a ≤ A := not_lt.1 h
        rw [hp σ, hp A, frozen_of_ell_le hg (hAl.trans h1) σ.2.2,
          frozen_of_ell_le hg hAl A.2.2]
    have hconst : ∀ x : I, S₁ ≤ x → x ≤ S₂ → r x = r S₁ := by
      intro x h1 h2
      obtain ⟨σ, hσ, h3, h4⟩ := hfz x h1 h2
      obtain ⟨σ', hσ', h3', h4'⟩ := hfz S₁ le_rfl hS12.le
      rw [hσ, hσ', hpc σ h3 h4, hpc σ' h3' h4']
    exact hnc (const_of_const_on hqc hS12 hconst)

/-- **Strict growth on every run** of a ready word. -/
theorem runs_growsOff {K : ℝ} {w : Word} (hw : w.ready) (e : Experiment)
    (X : e.space → Stage) (hR : Runs K w e.law X) :
    ∀ᵐ ω ∂e.law, GrowsOff realClosure (X ω).path := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  filter_upwards [hfg, hE.2.2.2.2] with ω hfg' hp
  have h0 := hp.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz, -⟩ := hp
  exact growsOff_path hfg'.2 hfg'.1.1 h0 (pos_iff_ne_zero.2 fun h => hw.2 (hz h))
    (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hfg'.2))

end IGBlueprint.Lib.N15_1
