import IGBlueprint.Lib.N12_2FinBalLim
import IGBlueprint.Lib.N12_2FinBalSym
import IGBlueprint.Lib.N12_2FinGam

/-!
# Node 12.2: the reference step is symmetric

`balStep : BalStep k p`. The balance with the whole walks holds for profiles without negative ends (node 7.4) and passes to the limit
when the changed ends escape (`bal2_lim`; the limits of the walks are `buf_bottom`, `buf_top`). So it holds for the signed law `p.Q k` of
every two-wall profile (`bal2_all`), and it gives a symmetric update (`sym_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N12_2Fin

namespace BalP

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem cont_shield : Continuous shield := N8_1Fin.continuous_shield.comp continuous_snd

theorem cont_shields : Continuous shields :=
  (cont_shield.comp continuous_fst).prodMk (cont_shield.comp continuous_snd)

/-- **The walks of a fixed path when one wall changes.** -/
theorem wk_lim (H : Fam k) (hp : p.valid) {q : ℕ → Profile} (hq : ∀ n, (q n).valid) {s₀ : Side}
    (ho : ∀ n, (q n).wall s₀.opp = p.wall s₀.opp) {M : Curve} (hM : Middle M)
    (hsl : BufL k s₀ (p.wall s₀) (fun n => (q n).wall s₀) M) {h : Walks → ℝ}
    (hh : ContinuousOn h {W | (M, shields W) ∈ GP}) {C : ℝ} (hC : ∀ W, (M, shields W) ∈ GP → |h W| ≤ C) :
    Tendsto (fun n => ∫ W, h W ∂wk k (q n) M) atTop (𝓝 (∫ W, h W ∂wk k p M)) := by
  have f1 : ∀ (p : Profile) (_ : p.valid) (s : Side), IsProbabilityMeasure (bufferedWalks k s (p.wall s) M) ∧
      ∀ᵐ W ∂bufferedWalks k s (p.wall s) M, W ∈ {W : WalkPair | (M, shield W) ∈ GS s} := fun p hp s =>
    ⟨(H.safe s _ M (hp.1 s) hM).1, (H.safe s _ M (hp.1 s) hM).2.mono fun W hW => ⟨hM, N9_3Fin.shield_of hW⟩⟩
  have p1 : ∀ s, IsProbabilityMeasure (bufferedWalks k s (p.wall s) M) := fun s => (f1 p hp s).1
  have p2 : ∀ n s, IsProbabilityMeasure (bufferedWalks k s ((q n).wall s) M) := fun n s => (f1 _ (hq n) s).1
  unfold wk
  cases s₀
  · have ho' : ∀ n, (q n).wall .right = p.wall .right := ho
    simp only [ho']
    exact prod_lim hsl (fun n => (f1 _ (hq n) .left).2) (f1 _ hp .left).2 (f1 _ hp .right).2 hh fun z hz => hC z hz
  · have ho' : ∀ n, (q n).wall .left = p.wall .left := ho
    simp only [ho']
    have h1 := prod_lim hsl (fun n => (f1 _ (hq n) .right).2) (f1 _ hp .right).2
      (f1 _ hp .left).2 (H := h ∘ Prod.swap) (hh.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩)
      (C := C) fun z hz => hC _ ⟨hz.2, hz.1⟩
    simp only [Function.comp_def, integral_prod_swap] at h1
    exact h1

/-- **Balance with the whole walks passes to the limit** when the changes of one wall escape. -/
theorem bal2_lim (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {a b : ℕ → Side → ℝ}
    (hs : p.shrinking a b) {fb ft : Side → Bool} (hO : ∀ n, Ok k (pmend p fb ft (a n) (b n)))
    (hB : ∀ n, Bal2 k (pmend p fb ft (a n) (b n)) ((pmend p fb ft (a n) (b n)).Q k)) {s₀ : Side}
    (ho : fb s₀.opp = false ∧ ft s₀.opp = false)
    (hsl : ∀ M, Middle M → BufL k s₀ (p.wall s₀) (fun n => (pmend p fb ft (a n) (b n)).wall s₀) M) :
    Bal2 k p (p.Q k) := by
  obtain ⟨hf, hset⟩ := change_lim h74 hk hp h1 hs fb ft (fun n => (hO n).fin) fun n => (hO n).stat
  intro F h
  have hv : ∀ n, (pmend p fb ft (a n) (b n)).valid := fun n => pmend_valid hp (hs.1 n)
  have hr : ∀ n, (pmend p fb ft (a n) (b n)).reference k = p.reference k := fun n => ref_pmend hk.1 hp h1 (hs.1 n)
  have hw : ∀ n, (pmend p fb ft (a n) (b n)).wall s₀.opp = p.wall s₀.opp := fun n => by
    simp [pmend, mend, ho.1, ho.2]
  have hP := ref_prob hk.1 hp
  have hM : ∀ᵐ M ∂p.reference k, Middle M := (ref_good hk hp h1).mono fun _ hc => hc.1
  have q0 := Q_facts hk hp hf
  have qn := fun n => Q_facts hk (hv n) (hO n).fin
  have := q0.1
  have := fun n => (qn n).1
  have hac : ∀ n, (pmend p fb ft (a n) (b n)).Q k ≪ p.reference k := fun n => by rw [← hr n]; exact (qn n).2.1
  -- measurability of the two inner means under the reference law
  have hms : ∀ {q : Profile}, q.valid →
      AEMeasurable (fun M => ∫ W, F M * h W ∂wk k q M) (p.reference k) ∧
      AEMeasurable (fun M => ∫ W, ρI k F (shields W) * h W ∂wk k q M) (p.reference k) := fun {q} hq => by
    obtain ⟨L, hL, l1, l2, hG⟩ := N9_4Fin.exists_first hk (fam hk) hq hM
    obtain ⟨⟨a1, -⟩, a2, -⟩ := bal2_sides hk l1 l2 hG F h
    exact ⟨a1, a2⟩
  -- bounds of the two inner means
  have b1 : ∀ (M : Curve) (W : Walks), |F M * h W| ≤ ‖F‖ * ‖h‖ := fun M W => by
    rw [abs_mul]
    exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
  have b2 : ∀ (M : Curve) (W : Walks), (M, shields W) ∈ GP → |ρI k F (shields W) * h W| ≤ ‖F‖ * ‖h‖ := fun M W hW => by
    rw [abs_mul]
    exact mul_le_mul (ρI_abs hk F (z := (M, shields W)) hW) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
  have hbd : ∀ {q : Profile}, q.valid → ∀ᵐ M ∂p.reference k,
      |∫ W, F M * h W ∂wk k q M| ≤ ‖F‖ * ‖h‖ ∧ |∫ W, ρI k F (shields W) * h W ∂wk k q M| ≤ ‖F‖ * ‖h‖ := fun {q} hq => by
    filter_upwards [hM] with M hM
    have := wk_prob (fam hk) hq hM
    exact ⟨int_le (.of_forall fun W => b1 M W), int_le ((wk_safe (fam hk) hq hM).mono fun W hW => b2 M W hW)⟩
  have t1 := var_lim hac q0.2.1 hset (fun n => (hms (hv n)).1) (hms hp).1 (C := ‖F‖ * ‖h‖)
    (fun n => (hbd (hv n)).mono fun M hM => hM.1) (hM.mono fun M hM =>
      wk_lim (fam hk) hp hv hw hM (hsl M hM) (h := fun W => F M * h W)
        (continuous_const.mul h.continuous).continuousOn (C := ‖F‖ * ‖h‖) fun W _ => b1 M W)
  have t2 := var_lim hac q0.2.1 hset (fun n => (hms (hv n)).2) (hms hp).2 (C := ‖F‖ * ‖h‖)
    (fun n => (hbd (hv n)).mono fun M hM => hM.2) (hM.mono fun M hM =>
      wk_lim (fam hk) hp hv hw hM (hsl M hM) (h := fun W => ρI k F (shields W) * h W)
        (((ρI_cont hk F M).comp cont_shields.continuousOn fun W hW => hW).mul h.continuous.continuousOn)
        (C := ‖F‖ * ‖h‖) fun W hW => b2 M W hW)
  exact tendsto_nhds_unique t1 (t2.congr fun n => (hB n F h).symm)

/-- **The signed law of a two-wall profile is balanced with the whole walks**, by induction on the number of negative ends. -/
theorem bal2_all (h74 : H74) (hk : ordinary k) : ∀ (n : ℕ) (p : Profile), p.valid → p.one = none →
    negW (p.wall .left) + negW (p.wall .right) = n → Bal2 k p (p.Q k) := by
  have hOk : ∀ q : Profile, q.valid → q.one = none → Ok k q := fun q hq hq1 => ok h74 hk (hTop hk) hq hq1
  have H := fam hk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp h1 hn
  by_cases he : p.endsOK
  · obtain ⟨h2, h3, -⟩ := ok_ends h74 hk hp h1 he
    obtain ⟨-, h4, -⟩ := h74 k p hk hp he
    rw [h3] at h4
    exact bal2_of hk hp h1 (Q_mid hk hp h1 h2.fin) h4
  obtain ⟨s, hs⟩ : ∃ s, (p.wall s).bottom < 0 ∨ (p.wall s).top < 0 := by
    by_contra hcon
    push Not at hcon
    exact he fun s _ => hcon s
  obtain ⟨a, b, hab⟩ := exists_shrink hp
  have hv : ∀ fb ft n, (pmend p fb ft (a n) (b n)).valid := fun fb ft n => pmend_valid hp (hab.1 n)
  have key : ∀ q : Profile, q.valid → q.one = none → q.wall s.opp = p.wall s.opp →
      negW (q.wall s) < negW (p.wall s) → Bal2 k q (q.Q k) := fun q hq hq1 h2 h3 => by
    refine ih _ ?_ q hq hq1 rfl
    rw [← hn]
    cases s
    · have : q.wall .right = p.wall .right := h2
      rw [this]; omega
    · have : q.wall .left = p.wall .left := h2
      rw [this]; omega
  have so : s.opp ≠ s := by cases s <;> simp [Side.opp]
  by_cases hb : (p.wall s).bottom < 0
  · have hw : ∀ n, (pmend p (fun t => decide (t = s)) (fun _ => false) (a n) (b n)).wall s =
        (p.wall s).changeBottom (a n s) := fun n => by simp [pmend, mend]
    refine bal2_lim h74 hk hp h1 hab (fb := fun t => decide (t = s)) (ft := fun _ => false)
      (fun n => hOk _ (hv _ _ n) h1) (fun n => ?_) (s₀ := s) ⟨by simp [so], rfl⟩ fun M hM => ?_
    · refine key _ (hv _ _ n) h1 (by simp [pmend, mend, so]) ?_
      rw [hw]
      unfold negW
      rw [changeBottom_top, show ((p.wall s).changeBottom (a n s)).bottom = -(p.wall s).bottom from rfl,
        ite_eq_right (show ¬ -(p.wall s).bottom < 0 by linarith), ite_eq_left hb]
      omega
    · simp only [hw]
      exact buf_bottom H hk hM (hp.1 s) hb (fun n => ⟨(hab.1 n s).1, (steps_cut (hab.1 n s)).1⟩) (hab.2 s).1
  · have ht := hs.resolve_left hb
    have hw : ∀ n, (pmend p (fun _ => false) (fun t => decide (t = s)) (a n) (b n)).wall s =
        (p.wall s).changeTop (b n s) := fun n => by simp [pmend, mend]
    refine bal2_lim h74 hk hp h1 hab (fb := fun _ => false) (ft := fun t => decide (t = s))
      (fun n => hOk _ (hv _ _ n) h1) (fun n => ?_) (s₀ := s) ⟨rfl, by simp [so]⟩ fun M hM => ?_
    · refine key _ (hv _ _ n) h1 (by simp [pmend, mend, so]) ?_
      rw [hw]
      unfold negW
      rw [changeTop_top, show ((p.wall s).changeTop (b n s)).bottom = (p.wall s).bottom from rfl,
        ite_eq_right (show ¬ -(p.wall s).top < 0 by linarith), ite_eq_left ht]
      omega
    · simp only [hw]
      exact buf_top H hk hM (hp.1 s) ht (fun n => ⟨(hab.1 n s).1.trans (hab.1 n s).2.1, (steps_cut (hab.1 n s)).2⟩) (hab.2 s).2

end BalP

/-- **The reference step is symmetric**, with the whole walks. -/
theorem balStep {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : BalStep k p := by
  have O := N9_4Fin.ok N7_4Proof.n7_4 hk (N9_4Fin.hTop hk) hp hw
  have := (N9_4Fin.Q_facts hk hp O.fin).1
  exact BalP.sym_of hk hp hw (N9_4Fin.Q_mid hk hp hw O.fin) (BalP.bal2_all N7_4Proof.n7_4 hk _ p hp hw rfl)

end IGBlueprint.Lib.N12_2Fin
