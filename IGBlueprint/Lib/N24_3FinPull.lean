import IGBlueprint.Lib.N24_3FinExit
import IGBlueprint.Lib.N24_3FinField
import IGBlueprint.Lib.N24_3FinBlum

/-! # Node 24.3: a stop of the image ray is a stop of the ray

`push` is the measurable map of exit pairs induced by the chart. A stopping time of the pushed law
pulls back to a stopping time of the original law (`pull_stop`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B)

/-- The measurable version of the image ray. -/
def rayM (X : Ctx U V f g a C O h C' O' h' B) : PlaneRay × ℝ → PlaneRay := Classical.choose (img_read X.S)
def clkM (X : Ctx U V f g a C O h C' O' h' B) : PlaneRay × ℝ → ℝ := Classical.choose (clk_read X.S)
def backM (X : Ctx U V f g a C O h C' O' h' B) : PlaneRay × ℝ × ℝ → ℝ := Classical.choose (back_read X.S)

include X in
theorem rayM_meas : Measurable (rayM X) := (Classical.choose_spec (img_read X.S)).1
include X in
theorem clkM_meas : Measurable (clkM X) := (Classical.choose_spec (clk_read X.S)).1
include X in
theorem backM_meas : Measurable (backM X) := (Classical.choose_spec (back_read X.S)).1
theorem rayM_eq {e : PlaneRay} {T : ℝ} (he : e ∈ Good) (m : Emb f C C' e T) : rayM X (e,T) = imgRay f a h e T :=
  (Classical.choose_spec (img_read X.S)).2 e T he m
theorem clkM_eq {e : PlaneRay} {T : ℝ} (he : e ∈ Good) (m : Emb f C C' e T) : clkM X (e,T) = clk f e T :=
  (Classical.choose_spec (clk_read X.S)).2 e T he m
theorem backM_eq {e : PlaneRay} {T u : ℝ} (he : e ∈ Good) (m : Emb f C C' e T) : backM X (e,T,u) = back f e T u :=
  (Classical.choose_spec (back_read X.S)).2 e T u he m

/-- The measurable image of a stopped ray. -/
def imgM (X : Ctx U V f g a C O h C' O' h' B) : PlaneRay → PlaneRay := onGood fun e => rayM X (e,e.exitTime B)

theorem imgM_meas : Measurable (imgM X) :=
  measurable_onGood ((rayM_meas X).comp (measurable_subtype_coe.prodMk (measurable_exitTime B)))

theorem imgM_eq {p : Seed} {e : PlaneRay} (hA : Adm p B e) : imgM X e = imgE f a h B e := by
  unfold imgM; rw [onGood_eq hA.good]; exact rayM_eq X hA.good (emb_of X hA)

/-- The map of exit pairs. -/
def push (X : Ctx U V f g a C O h C' O' h' B) (σ : ℝ) (x : ExitPair U) : ExitPair V := (imgM X x.1,fldI V g a σ x.2)

theorem push_meas (σ : ℝ) : Measurable (push X σ) :=
  ((imgM_meas X).comp measurable_fst).prodMk ((fldI_meas X.S.c σ).comp measurable_snd)

/-- The pulled back time. -/
def pullT (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (B : Window) (τ : PlaneRay → ℝ) (e : PlaneRay) : ℝ :=
  back f e (e.exitTime B) (τ (imgE f a h B e))

variable {p : Seed} {m₀ : ℂ → ℝ} {J : Measure (ExitPair U)}

include X in
theorem pullT_spec {e : PlaneRay} (hA : Adm p B e) {τ : PlaneRay → ℝ}
    (hτ : τ (imgE f a h B e) ≤ (imgE f a h B e).exitTime (win (f '' points B))) :
    pullT f a h B τ e ≤ e.exitTime B ∧ clk f e (pullT f a h B τ e) = τ (imgE f a h B e) := by
  rw [(exit_img X hA).1] at hτ
  exact ⟨back_le X.S (emb_of X hA) _,(clk_back X.S (emb_of X hA) _).trans (min_eq_left hτ)⟩

/-- The rays known at time `s` to have a pulled back time smaller than `s`. -/
def early (X : Ctx U V f g a C O h C' O' h' B) (τm : PlaneRay → ℝ) (Cq : ℚ → Set PlaneRay) (s : ℝ) : Set PlaneRay :=
  (leftSet B ∩ {y | τm y < s}) ∪ ((leftSet B)ᶜ ∩ ⋃ q : ℚ, {y | onGood (fun e => e.absolute q) (rayM X (y,s)) ∈ Cq q} ∩ {y | (q:ℝ) < clkM X (y,s)})

theorem early_meas {τm : PlaneRay → ℝ} (hτ : Measurable τm) {Cq : ℚ → Set PlaneRay} (hC : ∀ q, MeasurableSet (Cq q)) (s : ℝ) :
    MeasurableSet (early X τm Cq s) := by
  have h1 : Measurable fun y : PlaneRay => (y,s) := measurable_id.prodMk measurable_const
  refine ((leftSet_meas B).inter (measurableSet_lt hτ measurable_const)).union ((leftSet_meas B).compl.inter (MeasurableSet.iUnion fun q => ?_))
  exact (((measurable_onGood (measurable_absolute q)).comp ((rayM_meas X).comp h1)) (hC q)).inter
    (measurableSet_lt measurable_const ((clkM_meas X).comp h1))

theorem early_iff {e : PlaneRay} (hA : Adm p B e) {τ : PlaneRay → ℝ}
    (hτ : τ (imgE f a h B e) ≤ (imgE f a h B e).exitTime (win (f '' points B))) {τm : PlaneRay → ℝ} (hm : τm e = pullT f a h B τ e)
    {Cq : ℚ → Set PlaneRay} (hC : ∀ q : ℚ, τ (imgE f a h B e) ≤ q ↔ (imgE f a h B e).absolute q ∈ Cq q) (s : ℝ) :
    pullT f a h B τ e < s ↔ e.absolute s ∈ early X τm Cq s := by
  obtain ⟨h1,h2⟩ := pullT_spec X hA hτ
  have m := emb_of X hA
  have hL : e.absolute s ∈ leftSet B ↔ e.exitTime B ≤ s :=
    ⟨fun hh => (left_known hA.leaves s).2 hh.2,fun hh => ⟨good_absolute hA.good s,(left_known hA.leaves s).1 hh⟩⟩
  rcases le_or_gt (e.exitTime B) s with hs | hs
  · have e1 : e.absolute s = e := by rw [abs_frozen hA s,min_eq_right hs]; exact hA.fixed
    have h3 := hL.2 hs
    constructor
    · intro h4; exact Or.inl ⟨h3,by show τm (e.absolute s) < s; rw [e1,hm]; exact h4⟩
    · rintro (h4 | h4)
      · have h5 : τm (e.absolute s) < s := h4.2
        rwa [e1,hm] at h5
      · exact absurd h3 h4.1
  · have h3 : e.absolute s ∉ leftSet B := mt hL.1 (not_le.2 hs)
    have ms := (m.mono hs.le).congr (SamePast.absolute e s)
    have hg := good_absolute hA.good s
    have k1 : clkM X (e.absolute s,s) = clk f e s := by
      rw [clkM_eq X hg ms]; exact clk_congr (SamePast.absolute e s) le_rfl
    have k2 : rayM X (e.absolute s,s) = (imgE f a h B e).absolute (clk f e s) := by
      rw [rayM_eq X hg ms]; exact (img_hist X.S m hs.le).symm
    have k3 : (imgE f a h B e).absolute (clk f e s) ∈ Good := good_absolute (img_good X.S m hA.good) _
    have k4 : pullT f a h B τ e < s ↔ τ (imgE f a h B e) < clk f e s := by
      rw [← h2]; exact ((clk_strict X.S m).lt_iff_lt h1 hs.le).symm
    have k5 : ∀ q : ℚ, (q:ℝ) < clk f e s → (onGood (fun e => e.absolute q) (rayM X (e.absolute s,s)) ∈ Cq q ↔ τ (imgE f a h B e) ≤ q) := fun q hq => by
      rw [k2,onGood_eq k3,absolute_absolute_min,min_eq_left hq.le,hC q]
    rw [k4]
    constructor
    · intro h4
      obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn h4
      exact Or.inr ⟨h3,mem_iUnion.2 ⟨q,(k5 q hq2).2 hq1.le,by show (q:ℝ) < clkM X _; rw [k1]; exact hq2⟩⟩
    · rintro (h4 | h4)
      · exact absurd h4.1 h3
      · obtain ⟨q,hq1,hq2⟩ := mem_iUnion.1 h4.2
        have hq2' : (q:ℝ) < clkM X (e.absolute s,s) := hq2
        rw [k1] at hq2'
        exact ((k5 q hq2').1 hq1).trans_lt hq2'

theorem ae_push [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p B x.1) (σ : ℝ) {q : ExitPair V → Prop}
    (hq : ∀ᵐ x ∂J, q (imgE f a h B x.1,fldI V g a σ x.2)) : ∀ᵐ y ∂J.map (push X σ), q y := by
  have h1 : ∀ᵐ y ∂J.map (push X σ), y.1 ∈ Good := by
    refine (ae_map_iff (push_meas X σ).aemeasurable (measurable_fst measurableSet_good)).2 ?_
    filter_upwards [hJ] with x hx
    show imgM X x.1 ∈ Good
    rw [imgM_eq X hx]; exact img_good X.S (emb_of X hx) hx.good
  refine ae_map_of_ae' (push_meas X σ) (stdAe_pair (hJ.mono fun _ h => h.good)) (stdAe_pair h1) ?_
  filter_upwards [hq,hJ] with x h2 h3
  show q (imgM X x.1,_)
  rwa [imgM_eq X h3]

theorem of_ae_push (hJ : ∀ᵐ x ∂J, Adm p B x.1) (σ : ℝ) {q : ExitPair V → Prop} (hq : ∀ᵐ y ∂J.map (push X σ), q y) :
    ∀ᵐ x ∂J, q (imgE f a h B x.1,fldI V g a σ x.2) := by
  filter_upwards [ae_of_ae_map (push_meas X σ).aemeasurable hq,hJ] with x h2 h3
  have h4 : q (imgM X x.1,_) := h2
  rwa [imgM_eq X h3] at h4

/-- **A stop of the image ray pulls back to a stop.** -/
theorem pull_stop (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J) (hUd : properData U m₀)
    (σ : ℝ) {τ : PlaneRay → ℝ} (hτ : exitStop (win (f '' points B)) (J.map (push X σ)) τ) : exitStop B J (pullT f a h B τ) ∧
      ∀ᵐ x ∂J, τ (imgE f a h B x.1) ≤ (imgE f a h B x.1).exitTime (win (f '' points B)) := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hg := ae_good hJ
  have hle := of_ae_push X hJ σ (q := fun y => τ y.1 ≤ y.1.exitTime (win (f '' points B))) hτ.2
  have hmap : (J.map (push X σ)).map Prod.fst = (J.map Prod.fst).map (imgM X) := by
    rw [Measure.map_map measurable_fst (push_meas X σ),Measure.map_map (imgM_meas X) measurable_fst]; rfl
  -- a measurable version of the time
  have hτm : AEMeasurable τ ((J.map Prod.fst).map (imgM X)) := hmap ▸ hτ.1.1
  set τm : PlaneRay → ℝ := onGood fun e => backM X (e,e.exitTime B,hτm.mk τ (imgM X e)) with hτmd
  have hτmm : Measurable τm := measurable_onGood ((backM_meas X).comp (measurable_subtype_coe.prodMk
    ((measurable_exitTime B).prodMk (hτm.measurable_mk.comp ((imgM_meas X).comp measurable_subtype_coe)))))
  have hτme : ∀ᵐ x ∂J, τm x.1 = pullT f a h B τ x.1 := by
    filter_upwards [ae_fst (ae_of_ae_map (imgM_meas X).aemeasurable hτm.ae_eq_mk),hJ] with x h1 h2
    rw [imgM_eq X h2] at h1
    rw [hτmd,onGood_eq h2.good,backM_eq X h2.good (emb_of X h2),imgM_eq X h2,← h1]; rfl
  choose Cq hCq hCqe using fun q : ℚ => known_iff.1 (hτ.1.2 q)
  have hCe : ∀ᵐ x ∂J, ∀ q : ℚ, τ (imgE f a h B x.1) ≤ q ↔ (imgE f a h B x.1).absolute q ∈ Cq q :=
    ae_all_iff.2 fun q => of_ae_push X hJ σ (q := fun y => τ y.1 ≤ q ↔ y.1.absolute q ∈ Cq q) (ae_fst (hCqe q))
  have hD : ∀ s : ℝ, ∀ᵐ x ∂J, τm x.1 < s ↔ x.1.absolute s ∈ early X τm Cq s := fun s => by
    filter_upwards [hτme,hCe,hle,hJ] with x h1 h2 h3 h4
    rw [h1]; exact early_iff X h4 h3 h1 h2 s
  have hae : ∀ᵐ e ∂J.map Prod.fst, τm e = pullT f a h B τ e := ae_map_fst hg hτme
  refine ⟨⟨⟨⟨τm,hτmm,hae.mono fun _ hx => hx.symm⟩,fun t => ?_⟩,?_⟩,hle⟩
  · obtain ⟨D,hDm,hDe⟩ := right_cont hE hQ X.exB hUd (t := t) (A := {x | τm x.1 ≤ t})
      (measurableSet_le (hτmm.comp measurable_fst) measurable_const) fun s hts => by
        obtain ⟨u,hu1,hu2,hu3⟩ := exists_seq_strictAnti_tendsto' hts
        refine ⟨⋂ n, onGood (fun e => e.absolute (u n)) ⁻¹' early X τm Cq (u n),
          MeasurableSet.iInter fun n => measurable_onGood (measurable_absolute _) (early_meas X hτmm hCq _),?_⟩
        filter_upwards [ae_all_iff.2 fun n => hD (u n),hg] with x h1 h2
        simp only [mem_iInter,mem_preimage,onGood_eq (good_absolute h2 s)]
        have h3 : ∀ n, (x.1.absolute s).absolute (u n) = x.1.absolute (u n) := fun n => absolute_absolute x.1 (hu2 n).2.le
        simp only [h3,← h1]
        exact ⟨fun h4 n => h4.trans_lt (hu2 n).1,fun h4 => ge_of_tendsto' hu3 fun n => (h4 n).le⟩
    refine known_iff.2 ⟨D,hDm,?_⟩
    refine ae_map_fst hg (p := fun e => e ∈ {ω | pullT f a h B τ ω ≤ t} ↔ e.absolute t ∈ D) ?_
    filter_upwards [hDe,hτme] with x h1 h2
    rw [← h1]
    show _ ≤ t ↔ τm x.1 ≤ t
    rw [h2]
  · filter_upwards [hle,hJ] with x h1 h2 using (pullT_spec X h2 h1).1

end IGBlueprint.Lib.N24_3Fin
