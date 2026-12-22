import IGBlueprint.Lib.N28_1FinPolar
import IGBlueprint.Lib.N28_1FinPath

/-! Repeats of the plane ray are known from its past; the first repeats
after rational times are record stops; every loop which closes at a record
stop starts the interval rule. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib

theorem recordStop_of_known {P : Measure PlaneRay} {σ : PlaneRay → ℝ}
    (h : ∀ t, Known P (observed fun a : PlaneRay => a.past t) {a | σ a ≤ t}) : RecordStop P PlaneRay.past σ := by
  refine ⟨?_,h⟩
  have hnull : ∀ t, NullMeasurableSet {e | σ e ≤ t} P := fun t =>
    N21_3.nullMeasurableSet_of_known (N21_3.measurable_past t) (h t)
  have h2 := measurable_of_Iic (δ := NullMeasurableSpace PlaneRay P) (f := σ) hnull
  have hnm : NullMeasurable σ P := fun B hB => h2 hB
  exact hnm.aemeasurable

/-- The curve and the separator read from the recorded past. -/
def trj (y : Hist) : Traj := fun s => ((y s).2.2,(y s).2.1)

theorem measurable_trj : Measurable trj := measurable_pi_iff.2 fun s =>
  (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply s))).prodMk
    (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply s)))

theorem trj_past (a : PlaneRay) (t s : ℝ) : trj (a.past t) s = (a.η (min s t),a.X (min s t)) := rfl

theorem rpt_congr {γ γ' : ℝ → ℂ} {m t : ℝ} (h : EqOn γ γ' (Icc m t)) : Rpt γ m t ↔ Rpt γ' m t := by
  constructor
  · rintro ⟨u,v,h1,h2,h3,h4⟩
    exact ⟨u,v,h1,h2,h3,by rwa [←h ⟨h1,h2.le.trans h3⟩,←h ⟨h1.trans h2.le,h3⟩]⟩
  · rintro ⟨u,v,h1,h2,h3,h4⟩
    exact ⟨u,v,h1,h2,h3,by rwa [h ⟨h1,h2.le.trans h3⟩,h ⟨h1.trans h2.le,h3⟩]⟩

theorem suc_congr {γ γ' : ℝ → ℂ} {g g' : ℝ → ℝ} {q t : ℝ} (h : EqOn γ γ' (Icc q t)) (h' : EqOn g g' (Icc q t)) :
    Suc γ g q t ↔ Suc γ' g' q t := by
  have key {γ γ' : ℝ → ℂ} {g g' : ℝ → ℝ} (h : EqOn γ γ' (Icc q t)) (h' : EqOn g g' (Icc q t)) (hs : Suc γ g q t) :
      Suc γ' g' q t := by
    obtain ⟨T,hT,⟨u,hu,he⟩,hc⟩ := hs
    refine ⟨T,hT,⟨u,hu,?_⟩,fun v hv => ?_⟩
    · rwa [←h ⟨hu.1,hu.2.le.trans hT.2⟩,←h ⟨hT.1.le,hT.2⟩]
    · rw [←h' ⟨hv.1,hv.2.le.trans hT.2⟩]
      exact hc v hv
  exact ⟨key h h',key h.symm h'.symm⟩

variable {a : PlaneRay}

theorem continuous_eta (h : GoodPlane a) : Continuous a.η := N24_5.continuous_η_of_generated h.gen

theorem continuous_X (h : GoodPlane a) : Continuous a.X := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : Continuous fun x : ℝ => a.X (t-1+(x-(t-1)).toNNReal) :=
    (h.passive (t-1)).1.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (show t-1 < t by linarith)] with x hx
  rw [Real.coe_toNNReal _ (sub_nonneg.2 (le_of_lt hx)),add_sub_cancel]

theorem past_mem_rptTest (h : GoodPlane a) {q t : ℝ} (hqt : q ≤ t) : trj (a.past t) ∈ rptTest q t ↔ Rpt a.η q t := by
  have he : EqOn (fun s => (trj (a.past t) s).1) a.η (Icc q t) := fun s hs => by
    simp only [trj_past,min_eq_left hs.2]
  rw [mem_rptTest hqt ((continuous_eta h).continuousOn.congr he)]
  exact rpt_congr he

theorem past_mem_sucTest (h : GoodPlane a) {q t : ℝ} (hqt : q ≤ t) :
    trj (a.past t) ∈ sucTest q t ↔ Suc a.η a.X q t := by
  have he : EqOn (fun s => (trj (a.past t) s).1) a.η (Icc q t) := fun s hs => by
    simp only [trj_past,min_eq_left hs.2]
  have he' : EqOn (fun s => (trj (a.past t) s).2) a.X (Icc q t) := fun s hs => by
    simp only [trj_past,min_eq_left hs.2]
  obtain ⟨l,hl,hi,hle⟩ := h.lift
  rw [mem_sucTest hqt ((continuous_eta h).continuousOn.congr he) ((continuous_X h).continuousOn.congr he')
    hl.continuousOn hi.injOn fun s hs => (hle s).trans (he hs).symm]
  exact suc_congr he he'

variable {p : Seed}

theorem known_rpt (hp : p.good) (hq : p.q < 4) (r t : ℝ) :
    Known p.rayLaw (observed fun a : PlaneRay => a.past t) {a | Rpt a.η r t} := by
  rcases le_or_gt r t with h | h
  · refine N21_3.known_congr (known_past (measurable_trj (measurableSet_rptTest r t)) t) ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    exact (past_mem_rptTest ha h).symm
  · have he : {a : PlaneRay | Rpt a.η r t} = ∅ := by
      ext a
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨u,v,h1,h2,h3,-⟩
      linarith
    rw [he]
    exact known_empty

theorem known_suc (hp : p.good) (hq : p.q < 4) (r t : ℝ) :
    Known p.rayLaw (observed fun a : PlaneRay => a.past t) {a | Suc a.η a.X r t} := by
  rcases le_or_gt r t with h | h
  · refine N21_3.known_congr (known_past (measurable_trj (measurableSet_sucTest r t)) t) ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    exact (past_mem_sucTest ha h).symm
  · have he : {a : PlaneRay | Suc a.η a.X r t} = ∅ := by
      ext a
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨T,hT,-⟩
      linarith [hT.1,hT.2]
    rw [he]
    exact known_empty

theorem not_injOn_iff {γ : ℝ → ℂ} {m t : ℝ} : ¬ InjOn γ (Icc m t) ↔ Rpt γ m t := by
  constructor
  · intro h
    unfold InjOn at h
    push Not at h
    obtain ⟨u,hu,v,hv,he,hne⟩ := h
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨u,v,hu.1,h1,hv.2,he⟩
    · exact ⟨v,u,hv.1,h1,hu.2,he.symm⟩
  · rintro ⟨u,v,h1,h2,h3,h4⟩ hi
    exact h2.ne (hi ⟨h1,h2.le.trans h3⟩ ⟨h1.trans h2.le,h3⟩ h4)

/-- **The first repeat after a record stop is seen by the past.** -/
theorem known_repeat (hp : p.good) (hq : p.q < 4) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) (t : ℝ) :
    Known p.rayLaw (observed fun a : PlaneRay => a.past t) {a | τ a ≤ t ∧ ¬ InjOn a.η (Icc (τ a) t)} := by
  have h1 : Known p.rayLaw (observed fun a : PlaneRay => a.past t)
      (⋃ r : {r : ℚ // (r : ℝ) < t}, {a | τ a ≤ (r : ℝ)} ∩ {a : PlaneRay | Rpt a.η r t}) :=
    known_iUnion fun r => known_inter (known_mono (observed_past_mono r.2.le) (hτ.2 r)) (known_rpt hp hq r t)
  refine N21_3.known_congr h1 ?_
  filter_upwards [ae_no_return hp hq hτ] with a ha
  simp only [mem_ofPred_eq,not_injOn_iff,mem_iUnion,mem_inter_iff,Subtype.exists,exists_prop]
  constructor
  · rintro ⟨-,u,v,h1,h2,h3,h4⟩
    have hu : τ a < u := by
      refine lt_of_le_of_ne h1 fun he => ha v (h1.trans_lt h2) ?_
      rw [←h4,he]
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn hu
    exact ⟨r,hr2.trans (h2.trans_le h3),hr1.le,u,v,hr2.le,h2,h3,h4⟩
  · rintro ⟨r,hr,h1,u,v,h2,h3,h4,h5⟩
    exact ⟨h1.trans hr.le,u,v,h1.trans h2,h3,h4,h5⟩

/-! ### First repeats after deterministic times -/

def firstRpt (q N : ℝ) (a : PlaneRay) : ℝ := if Rpt a.η q N then sInf {t | Rpt a.η q t} else N

theorem rpt_mono {γ : ℝ → ℂ} {m m' t t' : ℝ} (hm : m' ≤ m) (ht : t ≤ t') (h : Rpt γ m t) : Rpt γ m' t' := by
  obtain ⟨u,v,h1,h2,h3,h4⟩ := h
  exact ⟨u,v,hm.trans h1,h2,h3.trans ht,h4⟩

theorem GoodPlane.first (h : GoodPlane a) {q t : ℝ} (hr : Rpt a.η q t) :
    ∃ T ∈ Ioc q t, (∃ u ∈ Ico q T, a.η u = a.η T) ∧ InjOn a.η (Ico q T) := by
  obtain ⟨l,hl,hi,hle⟩ := h.lift
  exact exists_first hl.continuousOn hi.injOn (fun s _ => hle s) hr

theorem first_le {γ : ℝ → ℂ} {q T t : ℝ} (hi : InjOn γ (Ico q T)) (h : Rpt γ q t) : T ≤ t := by
  obtain ⟨u,v,h1,h2,h3,h4⟩ := h
  by_contra! hlt
  exact h2.ne (hi ⟨h1,h2.trans (h3.trans_lt hlt)⟩ ⟨h1.trans h2.le,h3.trans_lt hlt⟩ h4)

theorem sInf_first {γ : ℝ → ℂ} {q T : ℝ} (hu : ∃ u ∈ Ico q T, γ u = γ T) (hi : InjOn γ (Ico q T)) :
    sInf {t | Rpt γ q t} = T := by
  obtain ⟨u,hu,he⟩ := hu
  exact IsLeast.csInf_eq ⟨⟨u,T,hu.1,hu.2,le_rfl,he⟩,fun t ht => first_le hi ht⟩

theorem recordStop_firstRpt (hp : p.good) (hq : p.q < 4) (r N : ℝ) :
    RecordStop p.rayLaw PlaneRay.past (firstRpt r N) := by
  refine recordStop_of_known fun t => ?_
  rcases lt_or_ge t N with h | h
  · refine N21_3.known_congr (known_rpt hp hq r t) ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    simp only [firstRpt]
    constructor
    · intro h1
      by_cases hN : Rpt a.η r N
      · rw [ite_eq_left hN] at h1
        obtain ⟨T,-,hu,hi⟩ := ha.first hN
        rw [sInf_first hu hi] at h1
        obtain ⟨u,hu,he⟩ := hu
        exact ⟨u,T,hu.1,hu.2,h1,he⟩
      · rw [ite_eq_right hN] at h1
        linarith
    · intro h1
      rw [ite_eq_left (rpt_mono le_rfl h.le h1)]
      obtain ⟨T,-,hu,hi⟩ := ha.first h1
      rw [sInf_first hu hi]
      exact first_le hi h1
  · refine N21_3.known_congr known_univ ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    simp only [mem_univ,iff_true,firstRpt]
    split_ifs with hN
    · obtain ⟨T,hT,hu,hi⟩ := ha.first hN
      rw [sInf_first hu hi]
      exact hT.2.trans h
    · exact h

/-- First repeats after rational times are never visited again. -/
theorem ae_first_no_return (hp : p.good) (hq : p.q < 4) : ∀ᵐ a ∂p.rayLaw, ∀ (r : ℚ) (T : ℝ),
    (∃ u ∈ Ico (r : ℝ) T, a.η u = a.η T) → InjOn a.η (Ico (r : ℝ) T) → ∀ t > T, a.η t ≠ a.η T := by
  filter_upwards [ae_all_iff.2 fun r : ℚ => ae_all_iff.2 fun N : ℕ =>
    ae_no_return hp hq (recordStop_firstRpt hp hq r N)] with a ha r T hu hi t ht
  obtain ⟨N,hN⟩ := exists_nat_ge T
  have h1 : firstRpt r N a = T := by
    unfold firstRpt
    obtain ⟨u,hu',he⟩ := id hu
    rw [ite_eq_left ⟨u,T,hu'.1,hu'.2,hN,he⟩,sInf_first hu hi]
  have h2 := ha r N t (by rw [h1]; exact ht)
  rwa [h1] at h2

/-! ### Covering the future -/

/-- Every cut reached by first repeats has the interval rule. -/
theorem covers_of (h : GoodPlane a) (hfr : ∀ (r : ℚ) (T : ℝ), (∃ u ∈ Ico (r : ℝ) T, a.η u = a.η T) →
      InjOn a.η (Ico (r : ℝ) T) → ∀ t > T, a.η t ≠ a.η T)
    {s : ℝ} (hs : ∃ u < s, a.η u = a.η s) (hsn : ∀ t > s, a.η t ≠ a.η s) : a.coversFuture s := by
  -- the next cut after a good cut
  have next : ∀ s, (∀ t > s, a.η t ≠ a.η s) → ∀ T, Rpt a.η s T → ∃ s' ∈ Ioc s T, a.nextLoop s s' ∧
      (∃ u < s', a.η u = a.η s') ∧ (∀ t > s', a.η t ≠ a.η s') ∧ ∃ u ∈ Ioo s s', a.η u = a.η s' := by
    intro s hsn T hT
    obtain ⟨s',hs',⟨u,hu,he⟩,hi⟩ := h.first hT
    have hsu : s < u := by
      refine lt_of_le_of_ne hu.1 fun h1 => hsn s' hs'.1 ?_
      rw [←he,h1]
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn hsu
    exact ⟨s',hs',⟨hi,u,⟨hsu,hu.2⟩,closes_of_repeat h hu.2 he (hi.mono (Ico_subset_Ico_left hu.1))⟩,⟨u,hu.2,he⟩,
      hfr r s' ⟨u,⟨hr2.le,hu.2⟩,he⟩ (hi.mono (Ico_subset_Ico_left hr1.le)),u,⟨hsu,hu.2⟩,he⟩
  have rule : ∀ s, (∃ u < s, a.η u = a.η s) → (∀ t > s, a.η t ≠ a.η s) → a.intervalRule s := by
    intro s hs hsn
    obtain ⟨u,hu,he⟩ := hs
    refine ⟨collision_of_repeat h hu he,fun t ht _ hi => retained_of_collision h ht (collision_of_repeat h hu he) hi,?_⟩
    rintro ⟨t,v,hv,hvt⟩
    obtain ⟨s',-,h1,-⟩ := next s hsn t ⟨v,t,hv.1,hv.2,le_rfl,hvt⟩
    exact ⟨s',h1⟩
  intro T hT
  obtain ⟨l,hl,hi,hle⟩ := h.lift
  obtain ⟨δ,hδ,hsep⟩ := repeat_sep (m := s) (t := T) hl.continuousOn hi.injOn fun s _ => hle s
  have main : ∀ k : ℕ, ∀ s₁, s ≤ s₁ → s₁ ≤ T → T-s₁ < k*δ → (∃ u < s₁, a.η u = a.η s₁) → (∀ t > s₁, a.η t ≠ a.η s₁) →
      ∃ (n : ℕ) (c : ℕ → ℝ), c 0 = s₁ ∧ c n ≤ T ∧ (∀ i < n, a.nextLoop (c i) (c (i+1))) ∧
        (∀ i ≤ n, a.intervalRule (c i)) ∧ InjOn a.η (Icc (c n) T) := by
    intro k
    induction k with
    | zero =>
      intro s₁ _ h2 h3
      rw [Nat.cast_zero,zero_mul] at h3
      linarith
    | succ k ih =>
      intro s₁ h1 h2 h3 h4 h5
      by_cases hinj : InjOn a.η (Icc s₁ T)
      · refine ⟨0,fun _ => s₁,rfl,h2,fun i hi => absurd hi (Nat.not_lt_zero i),fun i _ => rule s₁ h4 h5,hinj⟩
      obtain ⟨s₂,hs₂,hn,h6,h7,u,hu,hue⟩ := next s₁ h5 T (not_injOn_iff.1 hinj)
      have hd := hsep u s₂ (h1.trans hu.1.le) hu.2 hs₂.2 hue
      obtain ⟨n,c,hc0,hcn,hcl,hcr,hci⟩ := ih s₂ (h1.trans hs₂.1.le) hs₂.2 (by
        push_cast at h3
        linarith [hu.1]) h6 h7
      refine ⟨n+1,fun i => Nat.casesOn i s₁ c,rfl,hcn,fun i hi => ?_,fun i hi => ?_,hci⟩
      · cases i with
        | zero => change a.nextLoop s₁ (c 0); rwa [hc0]
        | succ i => exact hcl i (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => exact rule s₁ h4 h5
        | succ i => exact hcr i (Nat.le_of_succ_le_succ hi)
  obtain ⟨k,hk⟩ := exists_nat_gt ((T-s)/δ)
  exact main k s le_rfl hT.le ((div_lt_iff₀ hδ).1 hk) hs hsn

/-- **The interval rule** after a record stop at which a loop closes. -/
theorem ae_covers (hp : p.good) (hq : p.q < 4) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ a ∂p.rayLaw, (∃ u, a.closes u (τ a)) → a.coversFuture (τ a) := by
  filter_upwards [ae_goodPlane hp hq,ae_first_no_return hp hq,ae_no_return hp hq hτ] with a h h1 h2 h3
  obtain ⟨u,hu⟩ := h3
  exact covers_of h h1 ⟨u,hu.1,hu.2.1⟩ h2

end IGBlueprint.Lib.N28_1Fin
