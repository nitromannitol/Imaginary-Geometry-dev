import IGBlueprint.Lib.N14_1FinTrcFwdDefs
import IGBlueprint.Lib.N14_1FinTrcKer
import IGBlueprint.Lib.N11_3FinMar
import IGBlueprint.Lib.N6_5Fin
import IGBlueprint.Lib.N14_1FinTrcInnCut

/-!
# Node 11.4 for models without returns: the assembly of the forward comparison

`fwd_of_parts`: the step `Fwd k w` from the parts of `N14_1FinTrcFwdDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The common quantifiers -/

variable {Q Q' : (a θ : ℝ) → (End → Curve) → (End → EndBox) → (σ : ℝ) → ℝ≥0∞ → ℕ → Prop}

/-- Two statements with common constants. -/
theorem Uni.and (h : Uni Q) (h' : Uni Q') (hm : ∀ a θ γ G σ M M' n, M ≤ M' → Q a θ γ G σ M n → Q a θ γ G σ M' n)
    (hm' : ∀ a θ γ G σ M M' n, M ≤ M' → Q' a θ γ G σ M n → Q' a θ γ G σ M' n) :
    Uni fun a θ γ G σ M n => Q a θ γ G σ M n ∧ Q' a θ γ G σ M n := by
  obtain ⟨a₁, b1, h⟩ := h
  obtain ⟨a₂, -, h'⟩ := h'
  refine ⟨max a₁ a₂, b1.trans (le_max_left _ _), fun a ha θ hθ hθ' γ hγ G hG => ?_⟩
  obtain ⟨s₁, hs1, h⟩ := h a ((le_max_left _ _).trans ha) θ hθ hθ' γ hγ G hG
  obtain ⟨s₂, hs2, h'⟩ := h' a ((le_max_right _ _).trans ha) θ hθ hθ' γ hγ G hG
  refine ⟨min s₁ s₂, lt_min hs1 hs2, fun σ hσ hσ' => ?_⟩
  obtain ⟨M₁, N₁, hM1, h⟩ := h σ hσ (hσ'.trans (min_le_left _ _))
  obtain ⟨M₂, N₂, hM2, h'⟩ := h' σ hσ (hσ'.trans (min_le_right _ _))
  exact ⟨M₁ + M₂, N₁ + N₂, ENNReal.add_ne_top.2 ⟨hM1, hM2⟩, fun n hn =>
    ⟨hm _ _ _ _ _ _ _ _ le_self_add (h n (by omega)), hm' _ _ _ _ _ _ _ _ le_add_self (h' n (by omega))⟩⟩

/-- A consequence, with a new constant and in the presence of the data. -/
theorem Uni.imp (h : Uni Q) (hi : ∀ a θ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) →
    ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) → ∀ σ M, 0 < σ → M ≠ ∞ →
      ∃ (M' : ℝ≥0∞) (N : ℕ), M' ≠ ∞ ∧ ∀ n, N ≤ n → Q a θ γ G σ M n → Q' a θ γ G σ M' n) : Uni Q' := by
  obtain ⟨a₀, b, h⟩ := h
  refine ⟨a₀, b, fun a ha θ hθ hθ' γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := h a ha θ hθ hθ' γ hγ G hG
  refine ⟨σ₀, hs, fun σ hσ hσ' => ?_⟩
  obtain ⟨M, N, hM, h⟩ := h σ hσ hσ'
  obtain ⟨M', N', hM', h2⟩ := hi a θ (b.trans ha) hθ hθ' γ hγ G hG σ M hσ hM
  exact ⟨M', N + N', hM', fun n hn => h2 n (by omega) (h n (by omega))⟩

theorem smul_up {μ ν : Measure Curve} {M M' : ℝ≥0∞} (h : M ≤ M') (h' : μ ≤ M • ν) : μ ≤ M' • ν :=
  h'.trans (Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, Measure.smul_apply]; exact mul_le_mul_left h _)

/-! ### Measurability -/

theorem measurableSet_outGood (a : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) : MeasurableSet {Y : Curve | OutGood a θ Y} := by
  have hG := rayBox_valid h0 h1
  exact (measurableSet_pass hG (isOpen_rext a θ)).inter
    (((N11_3Fin.meas_fromW hG).comp (measurable_fromV hG)) (measurableSet_in (isOpen_rrec a θ)))

theorem measurableSet_rightE (a : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 8) (n : ℕ) (e : End) :
    MeasurableSet (RightE a θ n e) := measurable_cen n e (measurableSet_outGood a h0 h1)

/-! ### Both ends -/

/-- The chord data of the right curve given the left curve. -/
def rch (w : Word) (x : Curve) : ChordData := ⟨sw .right w (betweenChart x (alongRay .right)), betweenChart x (alongRay .right)⟩

theorem rch_law (k : ℝ) (w : Word) (x : Curve) : (rch w x).law k = lawR k w x := rfl

/-- Data with a chart of the closed half plane inside the half plane are good. -/
theorem good_of_strip {d : ChordData} (hl : d.w.legal) {U : Region} {p q : Sph} (h : StripChart d.f U p q) (hu : MapsTo d.f half half) :
    d.good := by
  have e : d.region = U := h.1.1.1.2.2.1.image_eq
  refine ⟨N6_3Fin.ready_of_cum hl.1 fun s => hl.2 s 0 le_rfl, by rw [e]; exact h.1.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact hu hz

theorem rch_legal {w : Word} (hw : w.legal) {x : Curve} (hx : Lft x) : (rch w x).w.legal := by
  have hc := cfg_right hx
  obtain ⟨V, hV⟩ := hc.strip
  exact (sw_spec (s := .right) hV hc.wall hw).1

theorem rch_good {w : Word} (hw : w.legal) {x : Curve} (hx : Lft x) : (rch w x).good := by
  have hc := cfg_right hx
  obtain ⟨V, hV⟩ := hc.strip
  exact good_of_strip (rch_legal hw hx) hV hc.up

/-- The right curve given a left curve runs from `0` to `∞`. -/
theorem ends_right {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) {x : Curve} (hx : Lft x) :
    ∀ᵐ y ∂lawR k w x, y.start = pt 0 ∧ y.finish = pole := by
  have hc := cfg_right hx
  filter_upwards [N11_3Fin.ae_ends hk (rch_good hw hx) (rch_legal hw hx)] with y hy
  exact ⟨hy.1.trans hc.zero, hy.2.trans hc.pole⟩

/-- The step `Fwd` with the common quantifiers. -/
def FwdU (k : ℝ) (w : Word) : Prop := Uni fun a θ γ G σ M n =>
  ∀ x ∈ Short a σ γ G n, ∀ z ∈ Short a σ γ G n, Lft x → Lft z → Roomy a θ n z → reading n G x = reading n G z →
    ((lawR k w x).restrict (RightT a θ n)).map (recR θ n) ≤ M • ((lawR k w z).restrict (RightT a θ n)).map (recR θ n)

theorem FwdU.fwd {k : ℝ} {w : Word} (h : FwdU k w) : Fwd k w := h

/-- Two readings of an event, one after the other. -/
theorem law_two {μ : Measure Curve} {f c c' : Curve → Curve} {R T T' S : Set Curve} (mf : Measurable f) (mc : Measurable c)
    (mA : MeasurableSet (T' ∩ c' ⁻¹' S)) (hS : MeasurableSet S)
    (h : ∀ᵐ y ∂μ, (y ∈ R ↔ y ∈ T ∧ c y ∈ T') ∧ (y ∈ T → c y ∈ T' → f y = c' (c y))) :
    (μ.restrict R).map f S = (μ.restrict T).map c (T' ∩ c' ⁻¹' S) := by
  rw [Measure.map_apply mf hS, Measure.map_apply mc mA, Measure.restrict_apply (mf hS), Measure.restrict_apply (mc mA)]
  refine measure_congr ?_
  filter_upwards [h] with y hy
  obtain ⟨b1, b2⟩ := hy
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨d1, d2⟩ := b1.1 h.2
    have c1 : f y ∈ S := h.1
    rw [b2 d1 d2] at c1
    exact ⟨⟨d2, c1⟩, d1⟩
  · have c2 : c' (c y) ∈ S := h.1.2
    rw [← b2 h.2 h.1.1] at c2
    exact ⟨c2, b1.2 ⟨h.2, h.1.1⟩⟩

theorem law_two_le {μ ν : Measure Curve} {f c c' : Curve → Curve} {R T T' : Set Curve} {M : ℝ≥0∞} (mf : Measurable f)
    (mc : Measurable c) (mc' : Measurable c') (mT : MeasurableSet T')
    (h : ∀ᵐ y ∂μ, (y ∈ R ↔ y ∈ T ∧ c y ∈ T') ∧ (y ∈ T → c y ∈ T' → f y = c' (c y)))
    (h' : ∀ᵐ y ∂ν, (y ∈ R ↔ y ∈ T ∧ c y ∈ T') ∧ (y ∈ T → c y ∈ T' → f y = c' (c y)))
    (hl : (μ.restrict T).map c ≤ M • (ν.restrict T).map c) : (μ.restrict R).map f ≤ M • (ν.restrict R).map f := by
  refine Measure.le_iff.2 fun S hS => ?_
  have h2 := Measure.le_iff'.1 hl (T' ∩ c' ⁻¹' S)
  rw [Measure.smul_apply] at h2 ⊢
  rw [law_two mf mc (mT.inter (mc' hS)) hS h, law_two mf mc (mT.inter (mc' hS)) hS h']
  exact h2

/-- **One end at a time.** -/
theorem fwd_of_ends {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) (h1 : Surg) (h2 : Glue) (h3 : ∀ e, FwdE e k w) :
    Fwd k w := by
  refine FwdU.fwd ?_
  have h := ((h3 .bottom).and (h3 .top) (fun _ _ _ _ _ _ _ _ hM h x hx z hz a b c d => smul_up hM (h x hx z hz a b c d))
    (fun _ _ _ _ _ _ _ _ hM h x hx z hz a b c d => smul_up hM (h x hx z hz a b c d))).and h2
    (fun _ _ _ _ _ _ _ _ hM h => ⟨fun x hx z hz a b c d => smul_up hM (h.1 x hx z hz a b c d),
      fun x hx z hz a b c d => smul_up hM (h.2 x hx z hz a b c d)⟩) (fun _ _ _ _ _ _ _ _ _ h => h)
  refine Uni.imp h fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N, h1⟩ := h1 a θ ha hθ hθ'
  refine ⟨M * M, N, ENNReal.mul_ne_top hM hM, fun n hn h x hx z hz lx lz hr e => ?_⟩
  obtain ⟨⟨hB, hT⟩, hg⟩ := h
  obtain ⟨x', hx', lx', hroom, e1, e2⟩ := hg x hx z hz lx lz hr e
  have key : ∀ e, ∀ u v, Lft u → Lft v → ((lawR k w u).restrict (RightE a θ n e)).map (cut n (rayBox θ) e) ≤
      M • ((lawR k w v).restrict (RightE a θ n e)).map (cut n (rayBox θ) e) →
      ((lawR k w u).restrict (RightT a θ n)).map (recR θ n) ≤ M • ((lawR k w v).restrict (RightT a θ n)).map (recR θ n) := by
    intro e u v lu lv h
    refine law_two_le (measurable_recR hθ hθ' n) (measurable_cut n (rayBox_valid hθ hθ') e)
      (measurable_cut n (rayBox_valid hθ hθ') (oth e)) (measurableSet_rightE a hθ hθ' n (oth e)) ?_ ?_ h
    · filter_upwards [ends_right hk hw lu] with y hy using h1 n hn y hy.1 hy.2 e
    · filter_upwards [ends_right hk hw lv] with y hy using h1 n hn y hy.1 hy.2 e
  refine (key .bottom x x' lx lx' (hB x hx x' hx' lx lx' hroom e1.symm)).trans ?_
  have h2 := key .top x' z lx' lz (hT x' hx' z hz lx' lz (hr .top) e2)
  rw [← smul_smul]
  exact Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, Measure.smul_apply]; exact mul_le_mul_right (Measure.le_iff'.1 h2 s) _

/-! ### From the pictures to the ends -/

/-- The constants of a statement on pictures, for the two pictures of a pair of models. -/
theorem UniP.uni {Q : (a θ : ℝ) → Curve → EndBox → (σ : ℝ) → ℝ≥0∞ → Prop} (h : UniP Q) (e : End) :
    Uni fun a θ γ G σ M _ => Q a θ (turn e (γ e)) (G e) σ M := by
  obtain ⟨a₀, b, h⟩ := h
  refine ⟨a₀, b, fun a ha θ hθ hθ' γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := h a ha θ hθ hθ' e (γ e) (hγ e) (G e) (hG e)
  refine ⟨σ₀, hs, fun σ hσ hσ' => ?_⟩
  obtain ⟨M, hM, h⟩ := h σ hσ hσ'
  exact ⟨M, 0, hM, fun _ _ => h⟩

theorem cen_unc (n : ℕ) (e : End) (c : Curve) : cen n e (unc n e c) = c := by
  have hd : ∀ h : ℝ, ∀ p, N10_9Fin.dl h (N10_9Fin.dl (-h) p) = p := fun h p => by
    have := N10_9Fin.dl_neg (-h) p
    rwa [neg_neg] at this
  have hr := N11_3Fin.run_cont c
  have dc := N14_1FinTrcInn.dl_cont
  conv_lhs => rw [N11_3Fin.seg_run c]
  conv_rhs => rw [N11_3Fin.seg_run c]
  have I0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  cases e
  · show ((N11_3Fin.seg c.run 0 1).map (N10_9Fin.dl _)).map (N10_9Fin.dl _) = _
    rw [N14_1FinTrcInn.map_seg (dc _) hr I0 I1, N14_1FinTrcInn.map_seg (dc _) ((dc _).comp_continuousOn hr) I0 I1]
    exact N17_2Chart.ofFun_congr fun u => hd _ _
  · show ((((((N11_3Fin.seg c.run 0 1).map antiExchange).rev).map (N10_9Fin.dl _)).map (N10_9Fin.dl _)).map antiExchange).rev = _
    have h1 := continuous_anti.comp_continuousOn hr
    have h2 := (dc (-lev n .top)).comp_continuousOn h1
    have h3 := (dc (lev n .top)).comp_continuousOn h2
    have h4 := continuous_anti.comp_continuousOn h3
    rw [N14_1FinTrcInn.map_seg continuous_anti hr I0 I1, N11_3Fin.seg_rev h1 I0 I1, N14_1FinTrcInn.map_seg (dc _) h1 I1 I0,
      N14_1FinTrcInn.map_seg (dc _) h2 I1 I0, N14_1FinTrcInn.map_seg continuous_anti h3 I1 I0, N11_3Fin.seg_rev h4 I1 I0]
    refine N17_2Chart.ofFun_congr fun u => ?_
    show antiExchange (N10_9Fin.dl _ (N10_9Fin.dl _ (antiExchange (c.run _)))) = c.run _
    rw [hd, anti_anti]

theorem fromV_of_cut {n : ℕ} {G : EndBox} {e : End} {x z : Curve} (h : cut n G e x = cut n G e z) :
    G.fromV (cen n e x) = G.fromV (cen n e z) := by
  have h1 := congrArg (cen n e) h
  unfold cut at h1
  rwa [cen_unc, cen_unc] at h1

/-- The image of the law of the cut on the test, read in a picture. -/
theorem law_cut {μ : Measure Curve} {a θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 8) (n : ℕ) (e : End) {A : Set Curve}
    (hA : MeasurableSet A) : (μ.restrict (RightE a θ n e)).map (cut n (rayBox θ) e) A =
      μ.map (cen n e) {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ unc n e ⁻¹' A} := by
  have hG := rayBox_valid hθ hθ'
  have m1 : MeasurableSet {c : Curve | OutGood a θ c ∧ (rayBox θ).fromV c ∈ unc n e ⁻¹' A} :=
    (measurableSet_outGood a hθ hθ').inter (measurable_fromV hG (measurable_unc n e hA))
  rw [Measure.map_apply (measurable_cut n hG e) hA, Measure.restrict_apply (measurable_cut n hG e hA),
    Measure.map_apply (measurable_cen n e) m1]
  congr 1
  ext y
  exact and_comm

/-- **The upper end.** -/
theorem fwdE_top {k : ℝ} {w : Word} (h1 : EndIn k) (h2 : ShortPic) (h3 : TurnTop k w) : FwdE .top k w := by
  obtain ⟨L, B, r, hB, hr, h3⟩ := h3
  refine Uni.imp (((h1 L B r hB hr).uni .top).and h2 (fun _ _ _ _ _ _ _ _ hM h X Z d d' a b c e A mA =>
    (h X Z d d' a b c e A mA).trans (mul_le_mul_left hM _)) (fun _ _ _ _ _ _ _ _ _ h => h))
    fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N, h3⟩ := h3 a ha
  refine ⟨M, N, hM, fun n hn ⟨hE, hP⟩ x hx z hz lx lz hroom e => ?_⟩
  obtain ⟨d, d', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h3 n hn x z lx lz
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul, law_cut hθ hθ' n .top hA, law_cut hθ hθ' n .top hA]
  have hA' : MeasurableSet (unc n .top ⁻¹' A) := measurable_unc n .top hA
  have h := hE _ _ d d' ⟨hP x hx lx .top, hP z hz lz .top, fromV_of_cut e, c1, c2, c3, c4, c5, c6, c7⟩ c8 c9 hroom _ hA'
  have hG := rayBox_valid hθ hθ'
  have mr : Measurable (Curve.rev) := N12_1Fin.measurable_rev
  have m1 : MeasurableSet {c : Curve | OutGood a θ c ∧ (rayBox θ).fromV c ∈ unc n .top ⁻¹' A} :=
    (measurableSet_outGood a hθ hθ').inter (measurable_fromV hG hA')
  have key : ∀ (v : Curve) (f : ChordData), (lawR k w v).map (fun y => (cen n .top y).rev) = f.law k →
      f.law k {c | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ unc n .top ⁻¹' A} =
        (lawR k w v).map (cen n .top) {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ unc n .top ⁻¹' A} := by
    intro v f hf
    have e1 : (lawR k w v).map (fun y => (cen n .top y).rev) = ((lawR k w v).map (cen n .top)).map Curve.rev :=
      (Measure.map_map mr (measurable_cen n .top)).symm
    have m2 : MeasurableSet {c : Curve | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ unc n .top ⁻¹' A} := mr m1
    rw [← hf, e1, Measure.map_apply mr m2]
    congr 1
    ext y
    simp only [mem_ofPred_eq, mem_preimage, N6_5Fin.rev_rev]
  rw [key x d c10, key z d' c11] at h
  exact h

/-- The statements of `EndIn` and `Trf` together. -/
def BotAt (k : ℝ) (L : ℕ) (B r : ℝ) (a θ : ℝ) (Γ : Curve) (G : EndBox) (σ : ℝ) (M : ℝ≥0∞) : Prop := ∀ X Z d d' b b' i i',
  Two OutCh a σ Γ G L B X Z d d' → Two OutCh a σ Γ G L B X Z b b' → Two InCh a σ Γ G L B X Z i i' → d.f = b.f → d'.f = b'.f →
  d.w.cum .right 0 = b.w.cum .right 0 → (∀ m ∈ b.w.right, m.1 = 0) → (∀ m ∈ b'.w.right, m.1 = 0) →
  i.w.total .left = r → i'.w.total .left = r → (b.law k).map Curve.rev = i.law k → (b'.law k).map Curve.rev = i'.law k →
  RoomP a θ Z → ∀ A, MeasurableSet A →
    d.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A} ≤ M * d'.law k {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A}

theorem botAt {k : ℝ} {L : ℕ} {B r : ℝ} (hB : 0 < B) (hr : -2 < r) (h1 : EndIn k) (h4 : Trf k) : UniP (BotAt k L B r) := by
  obtain ⟨a₁, b1, h1⟩ := h1 L B r hB hr
  obtain ⟨a₂, -, h4⟩ := h4 L B hB
  refine ⟨max a₁ a₂, b1.trans (le_max_left _ _), fun a ha θ hθ hθ' e γ hγ G hG => ?_⟩
  obtain ⟨s₁, hs1, h1⟩ := h1 a ((le_max_left _ _).trans ha) θ hθ hθ' e γ hγ G hG
  obtain ⟨s₂, hs2, h4⟩ := h4 a ((le_max_right _ _).trans ha) θ hθ hθ' e γ hγ G hG
  refine ⟨min s₁ s₂, lt_min hs1 hs2, fun σ hσ hσ' => ?_⟩
  obtain ⟨M₀, hM0, h1⟩ := h1 σ hσ (hσ'.trans (min_le_left _ _))
  obtain ⟨M, hM, h4⟩ := h4 σ hσ (hσ'.trans (min_le_right _ _)) M₀ hM0
  refine ⟨M, hM, fun X Z d d' b b' i i' t1 t2 t3 c1 c2 c3 c4 c5 c6 c7 c8 c9 hR => ?_⟩
  refine h4 X Z d d' b b' t1 t2 c1 c2 c3 c4 c5 hR fun A hA => ?_
  have h := h1 X Z i i' t3 c6 c7 hR A hA
  have hG := rayBox_valid hθ hθ'
  have mr : Measurable (Curve.rev) := N12_1Fin.measurable_rev
  have m1 : MeasurableSet {c : Curve | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ A} :=
    mr ((measurableSet_outGood a hθ hθ').inter (measurable_fromV hG hA))
  have e1 : (Curve.rev ⁻¹' {c : Curve | OutGood a θ c.rev ∧ (rayBox θ).fromV c.rev ∈ A}) =
      {c | OutGood a θ c ∧ (rayBox θ).fromV c ∈ A} := by
    ext c; simp only [mem_ofPred_eq, mem_preimage, N6_5Fin.rev_rev]
  rw [← c8, ← c9, Measure.map_apply mr m1, Measure.map_apply mr m1, e1] at h
  exact h

/-- **The lower end.** -/
theorem fwdE_bottom {k : ℝ} {w : Word} (h1 : EndIn k) (h2 : ShortPic) (h3 : TurnBot k w) (h4 : Trf k) : FwdE .bottom k w := by
  obtain ⟨L, B, r, hB, hr, h3⟩ := h3
  refine Uni.imp (((botAt (L := L) hB hr h1 h4).uni .bottom).and h2 (fun _ _ _ _ _ _ _ _ hM h X Z d d' b b' i i' t1 t2 t3 c1 c2 c3 c4
    c5 c6 c7 c8 c9 hR A mA => (h X Z d d' b b' i i' t1 t2 t3 c1 c2 c3 c4 c5 c6 c7 c8 c9 hR A mA).trans (mul_le_mul_left hM _))
    (fun _ _ _ _ _ _ _ _ _ h => h)) fun a θ ha hθ hθ' γ hγ G hG σ M hσ hM => ?_
  obtain ⟨N, h3⟩ := h3 a ha
  refine ⟨M, N, hM, fun n hn ⟨hE, hP⟩ x hx z hz lx lz hroom e => ?_⟩
  obtain ⟨d, d', b, b', i, i', o1, o2, o3, o4, o5, o6, q, s1, s2, s3, f1, f2, u1, u2, u3, v1, v2, l1, l2, l3, l4⟩ := h3 n hn x z lx lz
  have q := fun h hh => q h hh
  have e' := fromV_of_cut e
  have p1 := hP x hx lx .bottom
  have p2 := hP z hz lz .bottom
  have hG := rayBox_valid hθ hθ'
  refine Measure.le_iff.2 fun A hA => ?_
  have hA' : MeasurableSet (unc n .bottom ⁻¹' A) := measurable_unc n .bottom hA
  rw [Measure.smul_apply, smul_eq_mul, law_cut hθ hθ' n .bottom hA, law_cut hθ hθ' n .bottom hA, l1, l2]
  exact hE _ _ d d' b b' i i' ⟨p1, p2, e', o1, o2, (q d (by simp)).1, (q d' (by simp)).1, (q d (by simp)).2, (q d' (by simp)).2, s1⟩
    ⟨p1, p2, e', o3, o4, (q b (by simp)).1, (q b' (by simp)).1, (q b (by simp)).2, (q b' (by simp)).2, s2⟩
    ⟨p1, p2, e', o5, o6, (q i (by simp)).1, (q i' (by simp)).1, (q i (by simp)).2, (q i' (by simp)).2, s3⟩
    f1 f2 u1 u2 u3 v1 v2 l3 l4 hroom _ hA'

/-- **The forward comparison from its parts.** -/
theorem fwd_of_parts {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) (h1 : Surg) (h2 : Glue) (h3 : ShortPic) (h4 : TurnTop k w)
    (h5 : TurnBot k w) (h6 : EndIn k) (h7 : Trf k) : Fwd k w :=
  fwd_of_ends hk hw h1 h2 fun e => match e with
    | .bottom => fwdE_bottom h6 h3 h5 h7
    | .top => fwdE_top h6 h3 h4

end IGBlueprint.Lib.N14_1FinTrc
