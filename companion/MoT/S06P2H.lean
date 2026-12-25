import MoT.S06P2F
import MoT.S06P2G
import MoT.S06O3
import MoT.S06P2C

/-!
# P2, part H: observation, hitting and waiting times are stopping times
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-! ## Paths -/

theorem near {f : ℝ≥0 → ℝ} {a b u q : ℝ≥0} (hf : ContinuousOn f (Ioo a b)) (hu : u ∈ Ioo a b) (huq : u < q) {c : ℝ} (h : c < f u) :
    ∃ m, u < rt m ∧ rt m < q ∧ c < f (rt m) := by
  have h1 : ∀ᶠ x in 𝓝[>] u, c < f x :=
    nhdsWithin_le_nhds ((hf.continuousAt (isOpen_Ioo.mem_nhds hu)).eventually_const_lt h)
  obtain ⟨v, hv, hv'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' huq).1 h1
  obtain ⟨m, h2, h3⟩ := exists_rt (lt_min hv huq)
  exact ⟨m, h2, h3.trans_le (min_le_right _ _), hv' ⟨h2, h3.trans_le (min_le_left _ _)⟩⟩

variable (D S ω) in
/-- "Between `σ` and the rational time `rt n` the separation stays positive, after the initial zero", through rational times. -/
def After (σ : Ω → WithTop ℝ≥0) (n : ℕ) : Prop :=
  (¬ ∃ m, rt m < rt n ∧ σ ω < rt m ∧ rt m < S 0 ω) ∧ ∃ k : ℕ, ∀ m, rt m < rt n → σ ω < rt m → 1 / ((k : ℝ) + 1) < D (rt m) ω

variable (D S H ω) in
/-- The event behind `hit`. -/
def HitAt (r : ℝ) (σ : Ω → WithTop ℝ≥0) (n : ℕ) : Prop :=
  σ ω < rt n ∧ After D S ω σ n ∧ ∀ k : ℕ, ∃ m, rt m < rt n ∧ σ ω < rt m ∧
    (S 0 ω ≤ rt m ∧ 0 < D (rt m) ω ∧ restrictField leftStrip (H (rt m) ω) ∈ {g | r - 1 / ((k : ℝ) + 1) < S06O3.rule 0 g})

variable (D S pos ω) in
/-- The event behind `wait`. -/
def WaitAt (l : ℝ) (σ : Ω → WithTop ℝ≥0) (n : ℕ) : Prop :=
  σ ω < rt n ∧ After D S ω σ n ∧ ∃ m, rt m < rt n ∧ σ ω < rt m ∧ (Together D S ω (rt m) (rt n) ∧ pos (rt n) ω - pos (rt m) ω ∈ Ioi l)

namespace Path

variable (p : Path γ D S H pos ω)
include p

theorem a0_rule {t : ℝ≥0} (h0 : S 0 ω ≤ t) (ht : 0 < D t ω) : S06O3.rule 0 (restrictField leftStrip (H t ω)) = a0 H t ω := by
  have h := S06O3.eq_rule ((p.modes t h0 ht).exist 0) 0
  unfold S06O3.past at h
  rw [S06O3.slide_zero] at h
  exact h.symm

theorem after_iff {σ : Ω → WithTop ℝ≥0} {n : ℕ} (hσ : σ ω < rt n) : After D S ω σ n ↔ Together D S ω (tm σ ω) (rt n) := by
  have hs := coe_tm hσ.ne_top
  rw [← hs] at hσ
  have hlt : tm σ ω < rt n := WithTop.coe_lt_coe.1 hσ
  unfold After
  simp only [← hs, WithTop.coe_lt_coe]
  constructor
  · rintro ⟨h1, k, hk⟩
    refine ⟨le_min ?_ ?_, fun r hr => ?_⟩
    · by_contra hn
      obtain ⟨m, h2, h3⟩ := exists_rt (lt_min hlt (not_le.1 hn))
      exact h1 ⟨m, h3.trans_le (min_le_left _ _), h2, h3.trans_le (min_le_right _ _)⟩
    · by_contra hn
      obtain ⟨m, h2, h3⟩ := exists_rt hlt
      exact h1 ⟨m, h3, h2, h3.trans (not_le.1 hn)⟩
    · by_contra hn
      rw [uIcc_of_le hlt.le, ← closure_Ioo hlt.ne] at hr
      have hO : IsOpen {x | D x ω < 1 / ((k : ℝ) + 1)} := isOpen_lt p.cont continuous_const
      have hmem : r ∈ {x | D x ω < 1 / ((k : ℝ) + 1)} := lt_of_le_of_lt (not_lt.1 hn) (by positivity)
      have hne := mem_closure_iff.1 hr _ hO hmem
      obtain ⟨x, hx, m, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (hO.inter isOpen_Ioo) hne
      exact (hk m hx.2.2 hx.2.1).not_gt hx.1
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨m, -, h2, h3⟩
      exact ((tg_left h).1.trans_lt h2).not_gt h3
    · obtain ⟨x, hx, hx'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) p.cont.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (h.2 x (by rwa [uIcc_of_le hlt.le]))
      exact ⟨k, fun m h1 h2 => hk.trans_le (hx' ⟨h2.le, h1.le⟩)⟩

theorem hit_lt (r : ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : hit D S H r σ ω < t ↔ ∃ n, rt n < t ∧ HitAt D S H ω r σ n := by
  constructor
  · intro h
    obtain ⟨u, ⟨hL, hu1, hu2, hu3⟩, hut⟩ := inf_lt.1 h
    obtain ⟨g, hg⟩ := p.exists_gap (tg_right hu2).1 (tg_right hu2).2
    have hs := mem_gap g hg (tg_symm hu2)
    obtain ⟨n, h1, h2⟩ := exists_rt (lt_min (WithTop.coe_lt_coe.1 hut) hg.2)
    have hn : rt n ∈ Ioo g.1.1 g.1.2 := ⟨hg.1.trans h1, h2.trans_le (min_le_right _ _)⟩
    have hσn : σ ω < rt n := by rw [← coe_tm hL.1]; exact WithTop.coe_lt_coe.2 (hu1.trans_lt h1)
    refine ⟨n, h2.trans_le (min_le_left _ _), hσn, (p.after_iff hσn).2 (p.together g hs hn), fun k => ?_⟩
    have hk : r - 1 / ((k : ℝ) + 1) < a0 H u ω := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨m, h3, h4, h5⟩ := near (p.continuousOn_a0 g) hg h1 hk
    have hm := p.gap_pos g (t := rt m) ⟨hg.1.trans h3, h4.trans hn.2⟩
    refine ⟨m, h4, by rw [← coe_tm hL.1]; exact WithTop.coe_lt_coe.2 (hu1.trans_lt h3), hm.1, hm.2, ?_⟩
    show _ < S06O3.rule 0 _
    rw [p.a0_rule hm.1 hm.2]; exact h5
  · rintro ⟨n, hnt, hσn, hA, hk⟩
    have hT := (p.after_iff hσn).1 hA
    have hs := coe_tm hσn.ne_top
    have hlt : tm σ ω < rt n := by rw [← hs] at hσn; exact WithTop.coe_lt_coe.1 hσn
    have hL : ω ∈ Legal D S σ := ⟨hσn.ne_top, (tg_left hT).1, (tg_left hT).2⟩
    obtain ⟨g, hg⟩ := p.exists_gap hL.2.1 hL.2.2
    have hn := mem_gap g hg hT
    have hsub : Icc (tm σ ω) (rt n) ⊆ Ioo g.1.1 g.1.2 := fun x hx => ⟨hg.1.trans_le hx.1, hx.2.trans_lt hn.2⟩
    obtain ⟨u, hu, hu'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) ((p.continuousOn_a0 g).mono hsub)
    have hr : r ≤ a0 H u ω := by
      refine le_of_forall_pos_lt_add fun η hη => ?_
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hη
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := hk k
      rw [← hs] at h2
      have h6 : r - 1 / ((k : ℝ) + 1) < S06O3.rule 0 _ := h5
      rw [p.a0_rule h3 h4] at h6
      have h7 : a0 H (rt m) ω ≤ a0 H u ω := hu' ⟨(WithTop.coe_lt_coe.1 h2).le, h1.le⟩
      linarith
    exact (hit_le hL hu.1 (p.together g hg (hsub hu)) hr).trans_lt (WithTop.coe_lt_coe.2 (hu.2.trans_lt hnt))

theorem wait_lt (l : ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : wait D S pos l σ ω < t ↔ ∃ n, rt n < t ∧ WaitAt D S pos ω l σ n := by
  constructor
  · intro h
    obtain ⟨u, ⟨hL, hu1, hu2, hu3⟩, hut⟩ := inf_lt.1 h
    obtain ⟨g, hg⟩ := p.exists_gap (tg_right hu2).1 (tg_right hu2).2
    have hs := mem_gap g hg (tg_symm hu2)
    obtain ⟨n, h1, h2⟩ := exists_rt (lt_min (WithTop.coe_lt_coe.1 hut) hg.2)
    have hn : rt n ∈ Ioo g.1.1 g.1.2 := ⟨hg.1.trans h1, h2.trans_le (min_le_right _ _)⟩
    have hlt := hu1.trans_lt h1
    have hσn : σ ω < rt n := by rw [← coe_tm hL.1]; exact WithTop.coe_lt_coe.2 hlt
    have h3 : pos u ω < pos (rt n) ω := (p.cut g).2.1 hg hn h1
    obtain ⟨m, h4, h5, h6⟩ := near (f := fun x => - pos x ω) (p.cut g).1.neg hs hlt (c := l - pos (rt n) ω) (by linarith)
    refine ⟨n, h2.trans_le (min_le_left _ _), hσn, (p.after_iff hσn).2 (p.together g hs hn), m, h5,
      by rw [← coe_tm hL.1]; exact WithTop.coe_lt_coe.2 h4, p.together g ⟨hs.1.trans h4, h5.trans hn.2⟩ hn, ?_⟩
    show l < _; linarith
  · rintro ⟨n, hnt, hσn, hA, m, h1, h2, h3, h4⟩
    have hT := (p.after_iff hσn).1 hA
    have hs := coe_tm hσn.ne_top
    rw [← hs, WithTop.coe_lt_coe] at h2
    have hL : ω ∈ Legal D S σ := ⟨hσn.ne_top, (tg_left hT).1, (tg_left hT).2⟩
    obtain ⟨g, hg⟩ := p.exists_gap hL.2.1 hL.2.2
    have hn := mem_gap g hg hT
    have h5 : pos (tm σ ω) ω < pos (rt m) ω := (p.cut g).2.1 hg ⟨hg.1.trans h2, h1.trans hn.2⟩ h2
    have h6 : l < pos (rt n) ω - pos (rt m) ω := h4
    have h7 : wait D S pos l σ ω ≤ rt n := inf_le (show rt n ∈ {t | ω ∈ Legal D S σ ∧ tm σ ω ≤ t ∧ Together D S ω (tm σ ω) t ∧
      l ≤ pos t ω - pos (tm σ ω) ω} from ⟨hL, (h2.trans h1).le, hT, by linarith⟩)
    exact h7.trans_lt (WithTop.coe_lt_coe.2 hnt)

end Path

/-! ## Stopping times -/

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}

theorem meas_of_eq {m : MeasurableSpace Ω} {A B : Set Ω} (e : A = B) (h : MeasurableSet[m] B) : MeasurableSet[m] A := e ▸ h

theorem after_event (E : Exploration γ w P 𝒢 D S H pos) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) (n : ℕ) :
    MeasurableSet[plus P 𝒢 (rt n)] {ω | After D S ω τ n} := by
  refine MeasurableSet.inter (MeasurableSet.compl ?_) ?_
  · have e : {ω | ∃ m, rt m < rt n ∧ τ ω < rt m ∧ rt m < S 0 ω} =
        ⋃ m, ⋃ _ : rt m < rt n, ({ω | τ ω < rt m} ∩ {ω | rt m < S 0 ω}) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    exact meas_of_eq e <| MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm =>
      (stop_lt hτ hm.le).inter (le_plus _ _ (zero_event E hm.le))
  · have e : {ω | ∃ k : ℕ, ∀ m, rt m < rt n → τ ω < rt m → 1 / ((k : ℝ) + 1) < D (rt m) ω} =
        ⋃ k : ℕ, ⋂ m, ⋂ _ : rt m < rt n, ({ω | τ ω < rt m}ᶜ ∪ {ω | 1 / ((k : ℝ) + 1) < D (rt m) ω}) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    exact meas_of_eq e <| MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m => MeasurableSet.iInter fun hm =>
      (stop_lt hτ hm.le).compl.union (le_plus _ _ (sep_event E hm.le _))

theorem hit_stop' (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : StopAE P 𝒢 σ) : StopAE P 𝒢 (hit D S H r σ) := by
  obtain ⟨τ, hτ, he⟩ := hσ
  refine stop_of_events (Q := fun n => {ω | HitAt D S H ω r τ n}) (fun n => ?_) ?_
  · refine (stop_lt hτ le_rfl).inter ((after_event E hτ n).inter ?_)
    have e : {ω | ∀ k : ℕ, ∃ m, rt m < rt n ∧ τ ω < rt m ∧
        (S 0 ω ≤ rt m ∧ 0 < D (rt m) ω ∧ restrictField leftStrip (H (rt m) ω) ∈ {g | r - 1 / ((k : ℝ) + 1) < S06O3.rule 0 g})} =
        ⋂ k : ℕ, ⋃ m, ⋃ _ : rt m < rt n, ({ω | τ ω < rt m} ∩
          {ω | S 0 ω ≤ rt m ∧ 0 < D (rt m) ω ∧ restrictField leftStrip (H (rt m) ω) ∈ {g | r - 1 / ((k : ℝ) + 1) < S06O3.rule 0 g}}) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop]
    exact meas_of_eq e <| MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm =>
      (stop_lt hτ hm.le).inter (le_plus _ _ (𝒢.mono hm.le _ (left_event E (rt m) (S06O3.measurable_rule 0 measurableSet_Ioi))))
  · filter_upwards [ae_path E, he] with ω p h t
    have e : hit D S H r σ ω = hit D S H r τ ω := by unfold hit Legal tm; simp only [mem_ofPred_eq, h]
    rw [e]; exact p.hit_lt r τ t

theorem wait_stop' (E : Exploration γ w P 𝒢 D S H pos) (l : ℝ) {σ : Ω → WithTop ℝ≥0} (hσ : StopAE P 𝒢 σ) :
    StopAE P 𝒢 (wait D S pos l σ) := by
  obtain ⟨τ, hτ, he⟩ := hσ
  refine stop_of_events (Q := fun n => {ω | WaitAt D S pos ω l τ n}) (fun n => ?_) ?_
  · refine (stop_lt hτ le_rfl).inter ((after_event E hτ n).inter ?_)
    have e : {ω | ∃ m, rt m < rt n ∧ τ ω < rt m ∧ (Together D S ω (rt m) (rt n) ∧ pos (rt n) ω - pos (rt m) ω ∈ Ioi l)} =
        ⋃ m, ⋃ _ : rt m < rt n, ({ω | τ ω < rt m} ∩ {ω | Together D S ω (rt m) (rt n) ∧ pos (rt n) ω - pos (rt m) ω ∈ Ioi l}) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    exact meas_of_eq e <| MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm =>
      (stop_lt hτ hm.le).inter (le_plus _ _ (shift_event E hm.le measurableSet_Ioi))
  · filter_upwards [ae_path E, he] with ω p h t
    have e : wait D S pos l σ ω = wait D S pos l τ ω := by unfold wait Legal tm; simp only [mem_ofPred_eq, h]
    rw [e]; exact p.wait_lt l τ t

theorem chain_event (E : Exploration γ w P 𝒢 D S H pos) {B : Ω → ℕ → Prop} (hB : ∀ n, MeasurableSet[𝒢 (rt n)] {ω | B ω n}) (k n : ℕ) :
    MeasurableSet[𝒢 (rt n)] {ω | chain (B ω) (fun m n => Together D S ω (rt m) (rt n)) k n} := by
  induction k generalizing n with
  | zero => exact hB n
  | succ k ih =>
    refine (hB n).inter ?_
    have e : {ω | ∃ m, rt m < rt n ∧ chain (B ω) (fun m n => Together D S ω (rt m) (rt n)) k m ∧ ¬ Together D S ω (rt m) (rt n)} =
        ⋃ m, ⋃ _ : rt m < rt n, ({ω | chain (B ω) (fun m n => Together D S ω (rt m) (rt n)) k m} ∩ {ω | Together D S ω (rt m) (rt n)}ᶜ) := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop, mem_compl_iff]
    exact meas_of_eq e <| MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm => (𝒢.mono hm.le _ (ih m)).inter (tg_event E hm.le).compl

theorem obs_stop' (E : Exploration γ w P 𝒢 D S H pos) {ε : ℝ} (hε : 0 < ε) (i : ℕ) : StopAE P 𝒢 (obs D S H γ ε i) := by
  obtain ⟨A, hA, hA'⟩ := exists_leftMass γ
  let B : Ω → ℕ → Prop := fun ω n => S 0 ω ≤ rt n ∧ 0 < D (rt n) ω ∧ restrictField leftStrip (H (rt n) ω) ∈ A ⁻¹' Ioi (ENNReal.ofReal ε)
  refine stop_of_events (Q := fun n => {ω | chain (B ω) (fun m n => Together D S ω (rt m) (rt n)) i n})
    (fun n => le_plus _ _ (chain_event E (fun n => left_event E (rt n) (hA measurableSet_Ioi)) i n)) ?_
  filter_upwards [ae_path E] with ω p t
  have e : B ω = Big γ D S H ω ε := by
    funext n
    refine propext (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
    show ENNReal.ofReal ε < A _ ↔ _
    rw [hA' _ (p.area _ h1 h2).1]; rfl
  simp only [e]
  exact p.obs_lt hε i t

end MoT.S06P2
