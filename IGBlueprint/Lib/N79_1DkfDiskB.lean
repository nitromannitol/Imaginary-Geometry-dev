import IGBlueprint.Lib.N79_1DkfDiskA

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 686 to 1286); `set_option maxHeartbeats`
left out, therefore some steps of long proofs stand before them as lemmas. -/

set_option autoImplicit false


section File_FieldRays
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- an almost sure property of the image of a map from a standard space, with no measurability asked of the property -/
theorem ae_map_of_standard {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] (μ : Measure X) [IsProbabilityMeasure μ] (r : X → Y) (hr : Measurable r) (Q : Y → Prop)
    (h : ∀ᵐ x ∂μ, Q (r x)) : ∀ᵐ y ∂μ.map r, Q y := by
  have : Nonempty X := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 : μ univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.2 hc] at h1
  have : IsProbabilityMeasure (μ.map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  set M := toMeasurable μ {x | ¬ Q (r x)} with hM
  have hM0 : μ M = 0 := by rw [hM, measure_toMeasurable]; exact h
  set κ := condDistrib id r μ with hκ
  have hdis : (μ.map r) ⊗ₘ κ = μ.map fun x => (r x, x) :=
    compProd_map_condDistrib hr.aemeasurable aemeasurable_id
  set T : Set (Y × X) := (Prod.snd ⁻¹' M) ∪ {p | p.1 = r p.2}ᶜ with hT
  have hTm : MeasurableSet T :=
    (measurable_snd (measurableSet_toMeasurable _ _)).union
      (measurableSet_eq_fun measurable_fst (hr.comp measurable_snd)).compl
  have h0 : ((μ.map r) ⊗ₘ κ) T = 0 := by
    have hg : Measurable fun x => (r x, x) := hr.prodMk measurable_id
    rw [hdis, Measure.map_apply hg hTm]
    refine measure_mono_null (fun x hx => ?_) hM0
    rcases hx with hx | hx
    · exact hx
    · exact absurd rfl hx
  rw [Measure.compProd_apply hTm] at h0
  have h1 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hTm)).1 h0
  filter_upwards [h1] with y hy
  by_contra hQ
  have h2 : Prod.mk y ⁻¹' T = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : y = r x
    · exact Or.inl (subset_toMeasurable μ _ (show ¬ Q (r x) from hx ▸ hQ))
    · exact Or.inr hx
  change κ y (Prod.mk y ⁻¹' T) = 0 at hy
  rw [h2, measure_univ] at hy
  exact one_ne_zero hy

/-- the passage of the `i`-th ray of a family -/
def famRay (V : Window) (k : ℝ) (z : ℕ → ℂ) (γ : ℕ → Ray) (i : ℕ) : Passage := Passage.ray V (z i) (γ i) k 0

/-- the curve `C` is the passage run from its start point `w` up to the first time at which it leaves the disc -/
def StoppedPath (a : Passage) (w c : ℂ) (δ : ℝ) (C : Curve) : Prop :=
  ∃ (g : RawCurve) (τ : ℝ → ℝ) (T : ℝ), Curve.ofRaw g = C ∧ T ∈ a.I ∧ StrictMonoOn τ (Ioc (0 : ℝ) 1) ∧
    ContinuousOn τ (Ioc (0 : ℝ) 1) ∧ τ '' Ioc (0 : ℝ) 1 = Iic T ∧
    (∀ u : unitInterval, (u : ℝ) = 0 → g u = pt w) ∧
    (∀ u : unitInterval, 0 < (u : ℝ) → g u = pt (a.pos (τ u))) ∧
    (∀ t < T, a.pos t ∈ Metric.ball c δ) ∧ a.pos T ∈ Metric.sphere c δ

/-- **Part: a ray of a family is a continuous path on its clock and starts at its seed.** -/
def RayBasics (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ContinuousOn (famRay (win (Metric.ball c ε)) p.q z (γ x) i).pos
        (famRay (win (Metric.ball c ε)) p.q z (γ x) i).I ∧
      Tendsto (famRay (win (Metric.ball c ε)) p.q z (γ x) i).pos atBot (𝓝 (z i))

/-- **Part: the rays read from the field are the rays of a family, stopped at the exit of the disc.** -/
def RayStops (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ∀ (c' : ℂ) (δ' η' ε' : ℚ), ratPoint c' → δ' < η' → η' < ε' → Metric.ball c' ε' ⊆ Metric.ball c ε →
        z i ∈ Metric.ball c' δ' →
        StoppedPath (famRay (win (Metric.ball c ε)) p.q z (γ x) i) (z i) c' δ'
          (fieldRay p (win (Metric.ball c' δ')) (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (z i)
            (restrictField (win (Metric.ball c' η')) (h x)))

/-- **Part: fresh times are dense on a ray.** -/
def FreshDense (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i, ∀ x' y : ℝ, x' < y → y ∈ (famRay (win (Metric.ball c ε)) p.q z (γ x) i).I →
      ∃ r v : ℝ, x' ≤ r ∧ r < v ∧ v ≤ y ∧ (famRay (win (Metric.ball c ε)) p.q z (γ x) i).freshInterval r v

/-- **Part: rays of one angle which share a stretch stay together.** -/
def StaysMerged (p : PairParameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
    (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
    OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ →
    ∀ᵐ x ∂P, ∀ i j, ∀ s v t w : ℝ,
      let a := famRay (win (Metric.ball c ε)) p.q z (γ x) i
      let b := famRay (win (Metric.ball c ε)) p.q z (γ x) j
      s < v → v ∈ a.I → t < w → w ∈ b.I → a.agreesOn b p.q s v t w →
      ∀ v' ∈ a.I, v ≤ v' → ∃ w' ∈ b.I, t < w' ∧ a.piece s v' = b.piece t w'

/-- **Part: every list of start points has a family of rays.** -/
def FamilyExists : Prop :=
  ∀ (k : ℝ), flowing k → ∀ (V : Window), Greenian V → V ≠ ⊤ → IsConnected (points V) →
  ∀ (z : ℕ → ℂ), (∀ i, z i ∈ points V) → ∀ (φ : ℕ → ℝ),
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (Λ : Measure X) (h : X → Fld V)
      (γ : X → ℕ → Ray), Measurable h ∧ OrdinaryFamily (.proper V 0) k Λ z φ h γ

/-- two clocks on the same stretch give the same curve -/
theorem ofFun_reparam (f : ℝ → Sph) {x y : ℝ} (hxy : x < y) (hf : ContinuousOn f (Icc x y)) (σ : ℝ → ℝ)
    (hσc : ContinuousOn σ unitInterval) (hσm : MonotoneOn σ unitInterval) (h0 : σ 0 = x) (h1 : σ 1 = y) :
    Curve.ofFun (fun u => f (σ u)) = Curve.ofFun (fun u => f (x + (y - x) * u)) := by
  have hd : 0 < y - x := sub_pos.2 hxy
  set F : ℝ → Sph := fun s => f (x + (y - x) * s) with hF
  set τ : ℝ → ℝ := fun s => (σ s - x) / (y - x) with hτ
  have hFc : ContinuousOn F unitInterval := by
    refine hf.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun s hs => ?_
    have h2 := hs.1
    have h3 := hs.2
    constructor
    · change x ≤ x + (y - x) * s
      nlinarith
    · change x + (y - x) * s ≤ y
      nlinarith
  have hτ0 : τ 0 = 0 := by simp only [hτ, h0, sub_self, zero_div]
  have hτ1 : τ 1 = 1 := by simp only [hτ, h1]; exact div_self hd.ne'
  have h01 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hτm : MonotoneOn τ unitInterval := fun a ha b hb hab =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hσm ha hb hab) _) hd.le
  have hτc : ContinuousOn τ unitInterval := (hσc.sub continuousOn_const).div_const _
  have hτI : ∀ s ∈ unitInterval, τ s ∈ unitInterval := fun s hs =>
    ⟨hτ0 ▸ hτm h01 hs hs.1, hτ1 ▸ hτm hs h11 hs.2⟩
  have e := IGBlueprint.Lib.N5_2.ofFun_comp hFc hτI hτc hτm hτ0 hτ1
  have e1 : Curve.ofFun (F ∘ τ) = Curve.ofFun (fun u => f (σ u)) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun s _ => ?_
    change f (x + (y - x) * τ s) = f (σ s)
    simp only [hτ]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  rw [← e1]
  first
    | exact e
    | exact e.symm

/-- no stretch of the passage stands still -/
def NoStand (a : Passage) : Prop := ∀ x y : ℝ, x < y → y ∈ a.I → ¬ ∀ t ∈ Icc x y, a.pos t = a.pos x

theorem noStand_of_fresh {a : Passage}
    (h : ∀ x y : ℝ, x < y → y ∈ a.I → ∃ r v : ℝ, x ≤ r ∧ r < v ∧ v ≤ y ∧ a.freshInterval r v) : NoStand a := by
  intro x y hxy hy hc
  obtain ⟨r, v, h1, h2, h3, hf⟩ := h x y hxy hy
  have hr : r ∈ Icc x y := ⟨h1, h2.le.trans h3⟩
  have hv : v ∈ Icc x y := ⟨h1.trans h2.le, h3⟩
  have := IGBlueprint.Lib.N27_3.freshInterval_injOn hf ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ ((hc r hr).trans (hc v hv).symm)
  exact h2.ne this

theorem noPause_of_stopped {a : Passage} (ha : NoStand a) (g : RawCurve) (τ : ℝ → ℝ) (T : ℝ) (hT : T ∈ a.I)
    (hI : ∀ t ≤ T, t ∈ a.I) (hm : StrictMonoOn τ (Ioc (0 : ℝ) 1)) (hc : ContinuousOn τ (Ioc (0 : ℝ) 1))
    (hi : τ '' Ioc (0 : ℝ) 1 = Iic T) (hg : ∀ u : unitInterval, 0 < (u : ℝ) → g u = pt (a.pos (τ u))) :
    ∀ u v : unitInterval, u < v → ¬ ∀ t ∈ Icc u v, g t = g u := by
  intro u v huv hcon
  have huv' : (u : ℝ) < v := huv
  set m : ℝ := ((u : ℝ) + v) / 2 with hm'
  have hm0 : 0 < m := by have := u.2.1; simp only [hm']; linarith
  have hmu : (u : ℝ) < m := by simp only [hm']; linarith
  have hmv : m < v := by simp only [hm']; linarith
  have hsub : Icc m v ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hm0.trans_le hs.1, hs.2.trans v.2.2⟩
  have hmI : m ∈ Ioc (0 : ℝ) 1 := hsub ⟨le_rfl, hmv.le⟩
  have hvI : (v : ℝ) ∈ Ioc (0 : ℝ) 1 := hsub ⟨hmv.le, le_rfl⟩
  have hlt := hm hmI hvI hmv
  have hvT : τ v ≤ T := by
    have : τ v ∈ τ '' Ioc (0 : ℝ) 1 := mem_image_of_mem _ hvI
    rwa [hi] at this
  refine ha (τ m) (τ v) hlt (hI _ hvT) fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hmv.le (hc.mono hsub) ht
  have hsI := hsub hs
  have e1 : ∀ s' : ℝ, m ≤ s' → s' ≤ (v : ℝ) → pt (a.pos (τ s')) = g u := by
    intro s' h1 h2
    have hs' := hsub ⟨h1, h2⟩
    have h3 := hcon ⟨s', hs'.1.le, hs'.2⟩ ⟨show (u : ℝ) ≤ s' by linarith, h2⟩
    rw [← h3]
    exact (hg ⟨s', hs'.1.le, hs'.2⟩ hs'.1).symm
  exact OnePoint.coe_injective ((e1 s hs.1 hs.2).trans (e1 m le_rfl hmv.le).symm)

/-- **A shared stretch, cut down.** If two stretches are one curve, every part of the first is a part of the second. -/
theorem subpiece (a b : Passage) {s v t w : ℝ} (hsv : s < v) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s v)) (hb : ContinuousOn b.pos (Icc t w))
    (hna : ∀ x y, s ≤ x → x < y → y ≤ v → ¬ ∀ z ∈ Icc x y, a.pos z = a.pos x)
    (hnb : ∀ x y, t ≤ x → x < y → y ≤ w → ¬ ∀ z ∈ Icc x y, b.pos z = b.pos x)
    (h : a.piece s v = b.piece t w) :
    b.pos '' Icc t w ⊆ a.pos '' Icc s v ∧
    ∀ x y, s ≤ x → x < y → y ≤ v → ∃ x' y', t ≤ x' ∧ x' < y' ∧ y' ≤ w ∧ a.piece x y = b.piece x' y' := by
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have key : ∀ (c : Passage) (x y : ℝ), x < y → ContinuousOn c.pos (Icc x y) →
      (∀ x' y', x ≤ x' → x' < y' → y' ≤ y → ¬ ∀ z ∈ Icc x' y', c.pos z = c.pos x') →
      ∃ G : RawCurve, (∀ u : unitInterval, G u = pt (c.pos (x + (y - x) * u))) ∧ Curve.ofRaw G = c.piece x y ∧
        ∀ p q : unitInterval, p < q → ¬ ∀ z ∈ Icc p q, G z = G p := by
    intro c x y hxy hc hn
    have hd : 0 < y - x := sub_pos.2 hxy
    have hmem : ∀ u : unitInterval, x + (y - x) * u ∈ Icc x y := fun u => by
      have h2 := u.2.1
      have h3 := u.2.2
      constructor <;> nlinarith
    let G : RawCurve := ⟨fun u => pt (c.pos (x + (y - x) * u)),
      hpt.comp (hc.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val)) hmem)⟩
    have hG : ∀ u : unitInterval, G u = pt (c.pos (x + (y - x) * u)) := fun _ => rfl
    refine ⟨G, hG, (IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw hG).symm, fun p q hpq hcon => ?_⟩
    have hpq' : (p : ℝ) < q := hpq
    refine hn (x + (y - x) * p) (x + (y - x) * q) (hmem p).1 (by nlinarith) (hmem q).2 fun z hz => ?_
    have h1 : (p : ℝ) ≤ (z - x) / (y - x) := by rw [le_div_iff₀ hd]; linarith [hz.1]
    have h2 : (z - x) / (y - x) ≤ q := by rw [div_le_iff₀ hd]; linarith [hz.2]
    set z' : unitInterval := ⟨(z - x) / (y - x), p.2.1.trans h1, h2.trans q.2.2⟩ with hz'
    have h3 := hcon z' ⟨h1, h2⟩
    have e : x + (y - x) * (z' : ℝ) = z := by
      change x + (y - x) * ((z - x) / (y - x)) = z
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    rw [hG, hG, e] at h3
    exact OnePoint.coe_injective h3
  obtain ⟨G, hG, eG, nG⟩ := key a s v hsv ha hna
  obtain ⟨H, hH, eH, nH⟩ := key b t w htw hb hnb
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (eG.trans (h.trans eH.symm))) nG nH
  have hdv : 0 < v - s := sub_pos.2 hsv
  have hdw : 0 < w - t := sub_pos.2 htw
  refine ⟨?_, fun x y hx hxy hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : 0 ≤ (z - t) / (w - t) := div_nonneg (by linarith [hz.1]) hdw.le
    have h2 : (z - t) / (w - t) ≤ 1 := by rw [div_le_one hdw]; linarith [hz.2]
    set z' : unitInterval := ⟨(z - t) / (w - t), h1, h2⟩ with hz'
    have h3 := hφ (φ.symm z')
    rw [φ.apply_symm_apply, hH, hG] at h3
    have e : t + (w - t) * (z' : ℝ) = z := by
      change t + (w - t) * ((z - t) / (w - t)) = z
      rw [mul_div_cancel₀ _ hdw.ne', add_sub_cancel]
    rw [e] at h3
    refine ⟨s + (v - s) * ((φ.symm z' : unitInterval) : ℝ), ?_, (OnePoint.coe_injective h3).symm⟩
    have h4 := (φ.symm z').2.1
    have h5 := (φ.symm z').2.2
    constructor <;> nlinarith
  · have hu : ∀ z, s ≤ z → z ≤ v → (z - s) / (v - s) ∈ unitInterval := fun z h1 h2 =>
      ⟨div_nonneg (by linarith) hdv.le, by rw [div_le_one hdv]; linarith⟩
    set u1 : unitInterval := ⟨(x - s) / (v - s), hu x hx (hxy.le.trans hy)⟩ with hu1
    set u2 : unitInterval := ⟨(y - s) / (v - s), hu y (hx.trans hxy.le) hy⟩ with hu2
    have h12 : u1 < u2 := by
      change (x - s) / (v - s) < (y - s) / (v - s)
      exact div_lt_div_of_pos_right (by linarith) hdv
    have h12' : (u1 : ℝ) < u2 := h12
    set x' := t + (w - t) * ((φ u1 : unitInterval) : ℝ) with hx'
    set y' := t + (w - t) * ((φ u2 : unitInterval) : ℝ) with hy'
    have hφ12 : ((φ u1 : unitInterval) : ℝ) < ((φ u2 : unitInterval) : ℝ) := φ.strictMono h12
    have hxy' : x' < y' := by simp only [hx', hy']; nlinarith
    have htx : t ≤ x' := by have := (φ u1).2.1; simp only [hx']; nlinarith
    have hyw : y' ≤ w := by have := (φ u2).2.2; simp only [hy']; nlinarith
    refine ⟨x', y', htx, hxy', hyw, ?_⟩
    set m : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one ((u1 : ℝ) + ((u2 : ℝ) - u1) * r) with hm
    set σ : ℝ → ℝ := fun r => t + (w - t) * ((φ (m r) : unitInterval) : ℝ) with hσ
    have hmc : Continuous m := continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hmm : Monotone m := fun r1 r2 hr => monotone_projIcc zero_le_one (by nlinarith)
    have hσc : Continuous σ :=
      continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (φ.continuous.comp hmc)))
    have hσm : Monotone σ := fun r1 r2 hr => by
      have h1 : ((φ (m r1) : unitInterval) : ℝ) ≤ (φ (m r2) : unitInterval) := φ.monotone (hmm hr)
      simp only [hσ]
      nlinarith
    have hm0 : m 0 = u1 := by simp only [hm, mul_zero, add_zero, projIcc_val]
    have hm1 : m 1 = u2 := by
      have e : (u1 : ℝ) + ((u2 : ℝ) - u1) * 1 = u2 := by ring
      simp only [hm, e, projIcc_val]
    have hσ0 : σ 0 = x' := by simp only [hσ, hm0, hx']
    have hσ1 : σ 1 = y' := by simp only [hσ, hm1, hy']
    have hfc : ContinuousOn (fun r => pt (b.pos r)) (Icc x' y') :=
      hpt.comp_continuousOn (hb.mono (Icc_subset_Icc htx hyw))
    have e1 := ofFun_reparam (fun r => pt (b.pos r)) hxy' hfc σ hσc.continuousOn (hσm.monotoneOn _) hσ0 hσ1
    change Curve.ofFun (fun r => pt (a.pos (x + (y - x) * r))) = Curve.ofFun (fun r => pt (b.pos (x' + (y' - x') * r)))
    rw [← e1]
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun r hr => ?_
    have hmr : ((m r : unitInterval) : ℝ) = (u1 : ℝ) + ((u2 : ℝ) - u1) * r := by
      have h1 := u1.2.1
      have h2 := u2.2.2
      have h3 := hr.1
      have h4 := hr.2
      simp only [hm]
      rw [projIcc_of_mem zero_le_one (show (u1 : ℝ) + ((u2 : ℝ) - u1) * r ∈ Icc (0 : ℝ) 1 from
        ⟨by nlinarith, by nlinarith⟩)]
    have h5 := hφ (m r)
    rw [hH, hG] at h5
    have e2 : s + (v - s) * ((m r : unitInterval) : ℝ) = x + (y - x) * r := by
      rw [hmr]
      change s + (v - s) * ((x - s) / (v - s) + ((y - s) / (v - s) - (x - s) / (v - s)) * r) = _
      field_simp
      ring
    rw [e2] at h5
    exact h5.symm

end IGBlueprint.QLines

namespace IGBlueprint.QLines

theorem live_of_le {U : Window} {γ : Ray} {s t : ℝ} (hst : s ≤ t) (h : Ray.live U γ t) : Ray.live U γ s := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hst.trans hn⟩

/-- A stretch of a stopped path is the stretch of the passage under its clock (step of `fieldRaysMerge_of_parts`). -/
theorem piece_stretch (c' : Passage) (g₁ : RawCurve) (σ : ℝ → ℝ) (P₁ Q₁ : ℝ) (hP₁ : P₁ ∈ Ioc (0 : ℝ) 1)
    (hQ₁ : Q₁ ∈ Ioc (0 : ℝ) 1) (hPQ₁ : P₁ < Q₁) (hσm : StrictMonoOn σ (Ioc (0 : ℝ) 1)) (hσc : ContinuousOn σ (Ioc (0 : ℝ) 1))
    (hg₁ : ∀ u : unitInterval, 0 < (u : ℝ) → g₁ u = pt (c'.pos (σ u)))
    (hc₁ : ContinuousOn c'.pos (Icc (σ P₁) (σ Q₁))) : piece g₁ P₁ Q₁ = c'.piece (σ P₁) (σ Q₁) := by
  have hmem : ∀ u ∈ unitInterval, P₁ + (Q₁ - P₁) * u ∈ Icc P₁ Q₁ := fun u hu => by
    have h2 := hu.1
    have h4 := hu.2
    constructor <;> nlinarith
  have hIoc : Icc P₁ Q₁ ⊆ Ioc (0 : ℝ) 1 := fun u hu => ⟨hP₁.1.trans_le hu.1, hu.2.trans hQ₁.2⟩
  set μ : ℝ → ℝ := fun u => σ (P₁ + (Q₁ - P₁) * u) with hμ
  have hμc : ContinuousOn μ unitInterval :=
    hσc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun u hu => hIoc (hmem u hu)
  have hμm : MonotoneOn μ unitInterval := fun u1 hu1 u2 hu2 h12' =>
    hσm.monotoneOn (hIoc (hmem u1 hu1)) (hIoc (hmem u2 hu2)) (by nlinarith)
  have hμ0 : μ 0 = σ P₁ := by simp only [hμ, mul_zero, add_zero]
  have hμ1 : μ 1 = σ Q₁ := by
    have e' : P₁ + (Q₁ - P₁) * 1 = Q₁ := by ring
    simp only [hμ, e']
  have e1 := ofFun_reparam (fun q => pt (c'.pos q)) (hσm hP₁ hQ₁ hPQ₁)
    (OnePoint.continuous_coe.comp_continuousOn hc₁) μ hμc hμm hμ0 hμ1
  change _ = Curve.ofFun (fun u => pt (c'.pos (σ P₁ + (σ Q₁ - σ P₁) * u)))
  rw [← e1]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
  have h5 := hIoc (hmem u hu)
  have h6 : P₁ + (Q₁ - P₁) * u ∈ Icc (0 : ℝ) 1 := ⟨h5.1.le, h5.2⟩
  have h7 := hg₁ (projIcc 0 1 zero_le_one (P₁ + (Q₁ - P₁) * u))
    (show 0 < ((projIcc 0 1 zero_le_one (P₁ + (Q₁ - P₁) * u) : unitInterval) : ℝ) by
      rw [projIcc_of_mem zero_le_one h6]; exact h5.1)
  rw [projIcc_of_mem zero_le_one h6] at h7 ⊢
  exact h7

/-- The points of a dense sequence in a disc, listed (step of `fieldRaysMerge_of_parts`). -/
theorem dense_inside {Z : ℕ → ℂ} {Ω : Set ℂ} {c : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hZ : Metric.ball c ε ⊆ closure (range Z ∩ Ω)) :
    ∃ m : ℕ → ℕ, (∀ n, Z (m n) ∈ Metric.ball c ε) ∧ Metric.ball c ε ⊆ closure (range fun n => Z (m n)) := by
  set S : Set ℕ := {n | Z n ∈ Metric.ball c ε} with hS
  have hcl : Metric.ball c ε ⊆ closure (range Z ∩ Metric.ball c ε) := by
    intro x hx
    have h1 := hZ hx
    rw [mem_closure_iff_nhds] at h1 ⊢
    intro N hN
    obtain ⟨y, hyN, ⟨n, hn⟩, -⟩ := h1 (N ∩ Metric.ball c ε)
      (Filter.inter_mem hN (Metric.isOpen_ball.mem_nhds hx))
    exact ⟨y, hyN.1, ⟨n, hn⟩, hyN.2⟩
  have hSne : S.Nonempty := by
    obtain ⟨y, ⟨n, hn⟩, hy⟩ := closure_nonempty_iff.1 ⟨c, hcl (Metric.mem_ball_self hε0)⟩
    exact ⟨n, show Z n ∈ _ by rw [hn]; exact hy⟩
  obtain ⟨m, hm⟩ := (Set.to_countable S).exists_eq_range hSne
  have hmS : ∀ n, Z (m n) ∈ Metric.ball c ε := fun n => by
    have : m n ∈ S := by rw [hm]; exact mem_range_self n
    exact this
  refine ⟨m, hmS, hcl.trans (closure_mono ?_)⟩
  rintro y ⟨⟨n, rfl⟩, hy⟩
  have : n ∈ S := hy
  rw [hm] at this
  obtain ⟨j, hj⟩ := this
  exact ⟨j, show Z (m j) = Z n by rw [hj]⟩

/-- A disc is not the plane (step of `fieldRaysMerge_of_parts`). -/
theorem disc_ne_top {V : Window} {c : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hpV : points V = Metric.ball c ε) : V ≠ ⊤ := by
  intro h
  have h1 : points V = univ := by rw [h]; rfl
  rw [hpV] at h1
  have h2 : c + (ε : ℂ) ∈ Metric.ball c ε := by rw [h1]; trivial
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hε0.le] at h2
  exact lt_irrefl _ h2

/-- **The merging of the rays of the zero boundary field** from three facts about the rays of a family and the short
helpers. -/
theorem fieldRaysMerge_of_parts (p : PairParameters) (hp : p.good) (hShort : ShortHelpers p.q) (hFam : FamilyExists) (hBasic : RayBasics p)
    (hStops : RayStops p)
    (hFresh : FreshDense p) (hStay : StaysMerged p) : FieldRaysMerge p := by
  have hPaths : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (c : ℂ) (ε : ℚ) (z : ℕ → ℂ)
      (h : Ω → Fld (win (Metric.ball c ε))) (γ : Ω → ℕ → Ray),
      OrdinaryFamily (.proper (win (Metric.ball c ε)) 0) p.q P z (fun _ => 0) h γ → _ :=
    fun P c ε z h γ hf => (hBasic P c ε z h γ hf).and (hStops P c ε z h γ hf)
  intro Ω hΩ hΩD Z hZ z c δ η ε hc hδη hηε hball hz
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hδηR : (δ : ℝ) < η := by exact_mod_cast hδη
  have hηεR : (η : ℝ) < ε := by exact_mod_cast hηε
  have hzc : dist z c < δ := Metric.mem_ball.1 hz
  have hδ0 : (0 : ℝ) < δ := dist_nonneg.trans_lt hzc
  have hε0 : (0 : ℝ) < ε := by linarith
  set V := win (Metric.ball c (ε : ℝ)) with hV
  set O := win (Metric.ball c (η : ℝ)) with hO
  have hpV : points V = Metric.ball c (ε : ℝ) := points_ball c ε
  have hOV : O ≤ V := by
    change points O ≤ points V
    rw [hpV, hO, points_ball]
    exact Metric.ball_subset_ball hηεR.le
  have hzV : z ∈ Metric.ball c (ε : ℝ) := Metric.ball_subset_ball (by linarith) hz
  obtain ⟨m, hmS, hdn⟩ := dense_inside hε0 (subset_trans hball hZ)
  set zs : ℕ → ℂ := fun i => Nat.casesOn i z (fun n => Z (m n)) with hzs
  have hzsV : ∀ i, zs i ∈ points V := fun i => by
    rw [hpV]
    cases i with
    | zero => exact hzV
    | succ n => exact hmS n
  have hdense : denseList V (fun i : ℕ => zs (i + 1)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hzsV (n + 1)
    · rw [hpV]
      exact hdn
  have hadm : LQGMetric.ZBAdmissible V := by
    refine LQGMetric.zbAdmissible_of_isBounded ?_
    change Bornology.IsBounded (points V)
    rw [hpV]
    exact Metric.isBounded_ball
  have hGr : Greenian V := ⟨⟨c, by rw [hpV]; exact Metric.mem_ball_self hε0⟩, hadm⟩
  have hVt : V ≠ ⊤ := disc_ne_top hε0 hpV
  have hVc : IsConnected (points V) := by
    rw [hpV]
    exact (convex_ball c (ε : ℝ)).isConnected ⟨c, Metric.mem_ball_self hε0⟩
  obtain ⟨X, hXm, hXs, Λ, fh, γ0, hfh, hfam⟩ := hFam p.q hk V hGr hVt hVc zs hzsV (fun _ => 0)
  have : IsProbabilityMeasure Λ := hfam.2.2.1
  have hlaw : Λ.map fh = gffLaw V (fun _ => 0) := by
    refine hfam.2.2.2.1.2.trans ?_
    unfold IGBlueprint.Background.law
    exact if_neg hVt
  have : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hr : Measurable fun e : X => restrictField O (fh e) :=
    (IGBlueprint.Lib.N2_3R.measurable_restrictField hOV).comp hfh
  have hmap : (gffLaw V fun _ => 0).map (restrictField O) = Λ.map fun e => restrictField O (fh e) := by
    rw [← hlaw, Measure.map_map (IGBlueprint.Lib.N2_3R.measurable_restrictField hOV) hfh]
    rfl
  rw [hmap]
  refine ae_map_of_standard Λ _ hr _ ?_
  have hP := hPaths Λ c ε zs fh γ0 hfam
  have hF := hFresh Λ c ε zs fh γ0 hfam
  have hM := hStay Λ c ε zs fh γ0 hfam
  have hH := hShort (.proper V 0) Λ zs 0 fh γ0 hfam hdense
  filter_upwards [hP, hF, hM, hH] with e hPe hFe hMe hHe
  set h := restrictField O (fh e) with hh
  have hOO : restrictField O h = h := IGBlueprint.Lib.N21_2.restrictField_trans le_rfl hOV (fh e)
  set γ : ℕ → Ray := γ0 e with hγ
  set a : ℕ → Passage := fun i => famRay V p.q zs γ i with ha
  have hlow : ∀ i, ∀ s t : ℝ, s ≤ t → t ∈ (a i).I → s ∈ (a i).I := fun i s t hst ht => live_of_le hst ht
  have hns : ∀ i, NoStand (a i) := fun i => noStand_of_fresh (hFe i)
  -- the ray from z
  obtain ⟨⟨hcont0, -⟩, hst0⟩ := And.intro (hPe.1 0) (hPe.2 0)
  obtain ⟨g, τ, T, hgC, hTI, hτm, hτc, hτi, hg0, hg1, hin, hout⟩ :=
    hst0 c δ η ε hc hδη hηε Subset.rfl (show zs 0 ∈ Metric.ball c (δ : ℝ) from hz)
  have hnp : ∀ u v : unitInterval, u < v → ¬ ∀ t ∈ Icc u v, g t = g u :=
    noPause_of_stopped (hns 0) g τ T hTI (fun t ht => hlow 0 t T ht hTI) hτm hτc hτi hg1
  have hτT : ∀ u ∈ Ioc (0 : ℝ) 1, τ u ≤ T := fun u hu => by
    have : τ u ∈ τ '' Ioc (0 : ℝ) 1 := mem_image_of_mem _ hu
    rwa [hτi] at this
  refine ⟨g, ?_, hnp, ?_, ?_⟩
  · rw [hOO]
    exact hgC
  · intro u
    rcases u.2.1.lt_or_eq with hu | hu
    · rw [hg1 u hu]
      refine mem_image_of_mem _ ?_
      rcases (hτT u ⟨hu, u.2.2⟩).lt_or_eq with h1 | h1
      · exact Metric.ball_subset_closedBall (hin _ h1)
      · rw [h1]; exact Metric.sphere_subset_closedBall hout
    · rw [hg0 u hu.symm]
      exact mem_image_of_mem _ (Metric.ball_subset_closedBall hz)
  · intro s1 s2 s3 h1 h12 h23 h3 c₀ r₀ hc₀ hsub hg
    have h1R : (0 : ℝ) ≤ s1 := by exact_mod_cast h1
    have h12R : (s1 : ℝ) < s2 := by exact_mod_cast h12
    have h23R : (s2 : ℝ) < s3 := by exact_mod_cast h23
    have h3R : (s3 : ℝ) ≤ 1 := by exact_mod_cast h3
    set m1 : ℝ := ((s1 : ℝ) + s2) / 2 with hm1
    have hm10 : 0 < m1 := by simp only [hm1]; linarith
    have hm12 : m1 < s2 := by simp only [hm1]; linarith
    have hs1m : (s1 : ℝ) ≤ m1 := by simp only [hm1]; linarith
    have hsubI : Icc m1 (s3 : ℝ) ⊆ Ioc (0 : ℝ) 1 := fun u hu => ⟨hm10.trans_le hu.1, hu.2.trans h3R⟩
    have hm1I : m1 ∈ Ioc (0 : ℝ) 1 := hsubI ⟨le_rfl, hm12.le.trans h23R.le⟩
    have hs2I : (s2 : ℝ) ∈ Ioc (0 : ℝ) 1 := hsubI ⟨hm12.le, h23R.le⟩
    have hs3I : (s3 : ℝ) ∈ Ioc (0 : ℝ) 1 := hsubI ⟨hm12.le.trans h23R.le, le_rfl⟩
    set x := τ m1 with hx
    set y := τ s2 with hy
    set Y := τ s3 with hY
    have hxy : x < y := hτm hm1I hs2I hm12
    have hyY : y < Y := hτm hs2I hs3I h23R
    have hYT : Y ≤ T := hτT _ hs3I
    have hYI : Y ∈ (a 0).I := hlow 0 Y T hYT hTI
    have hyI : y ∈ (a 0).I := hlow 0 y Y hyY.le hYI
    have hpos : ∀ q ∈ Icc x Y, (a 0).pos q ∈ Metric.ball c₀ (r₀ : ℝ) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hm12.le.trans h23R.le) (hτc.mono hsubI) hq
      have hu' := hsubI hu
      have h4 := hg ⟨u, hu'.1.le, hu'.2⟩ ⟨hs1m.trans hu.1, hu.2⟩
      rw [hg1 ⟨u, hu'.1.le, hu'.2⟩ hu'.1] at h4
      obtain ⟨z', hz', e'⟩ := h4
      rw [← OnePoint.coe_injective e']
      exact hz'
    obtain ⟨r, v, hxr, hrv, hvy, hfr⟩ := hFe 0 x y hxy hyI
    have hrpos : (a 0).pos r ∈ Metric.ball c₀ (r₀ : ℝ) :=
      hpos r ⟨hxr, (hrv.le.trans hvy).trans hyY.le⟩
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Metric.isOpen_ball.mem_nhds hrpos)
    set O0 := Metric.ball ((a 0).pos r) ρ with hO0
    set u0 := (r + v) / 2 with hu0
    have hru0 : r < u0 := by simp only [hu0]; linarith
    have hu0v : u0 < v := by simp only [hu0]; linarith
    obtain ⟨i, hi0, s, hs, t, htI, w, hwI, htw, hearly, hagree, -, -⟩ :=
      hHe r u0 v hru0 hu0v hfr O0 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ0))
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero hi0
    have hsv : s < v := hs.2.trans hu0v
    have hxs : x ≤ s := hxr.trans hs.1.le
    have hvY : v < Y := hvy.trans_lt hyY
    have hsY : s < Y := hsv.trans hvY
    have hvI : v ∈ (a 0).I := hlow 0 v Y hvY.le hYI
    obtain ⟨w', hw'I, htw', hpc⟩ := hMe 0 (n + 1) s v t w hsv hvI htw hwI hagree Y hYI hvY.le
    obtain ⟨⟨hcontb, hlim⟩, hstb⟩ := And.intro (hPe.1 (n + 1)) (hPe.2 (n + 1))
    set b := a (n + 1) with hb
    have hsubAI : Icc s Y ⊆ (a 0).I := fun q hq => hlow 0 q Y hq.2 hYI
    have hsubBI : Icc t w' ⊆ b.I := fun q hq => hlow (n + 1) q w' hq.2 hw'I
    have hca : ContinuousOn (a 0).pos (Icc s Y) := hcont0.mono hsubAI
    have hcb : ContinuousOn b.pos (Icc t w') := hcontb.mono hsubBI
    have hna : ∀ x' y', s ≤ x' → x' < y' → y' ≤ Y → ¬ ∀ q ∈ Icc x' y', (a 0).pos q = (a 0).pos x' :=
      fun x' y' _ hxy' hy' => hns 0 x' y' hxy' (hlow 0 y' Y hy' hYI)
    have hnb : ∀ x' y', t ≤ x' → x' < y' → y' ≤ w' → ¬ ∀ q ∈ Icc x' y', b.pos q = b.pos x' :=
      fun x' y' _ hxy' hy' => hns (n + 1) x' y' hxy' (hlow (n + 1) y' w' hy' hw'I)
    obtain ⟨hrange, hcut⟩ := subpiece (a 0) b hsY htw' hca hcb hna hnb hpc
    -- a smaller radius for the helper
    set K : Set ℂ := Metric.closedBall ((a 0).pos r) ρ ∪ (a 0).pos '' Icc x Y with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).union
      (isCompact_Icc.image_of_continuousOn (hcont0.mono fun q hq => hlow 0 q Y hq.2 hYI))
    have hKsub : K ⊆ Metric.ball c₀ (r₀ : ℝ) := by
      rintro q (hq | ⟨q', hq', rfl⟩)
      · exact hρ hq
      · exact hpos q' hq'
    have hr₀0 : (0 : ℝ) < r₀ := dist_nonneg.trans_lt (Metric.mem_ball.1 hrpos)
    obtain ⟨r', hr', hKr'⟩ := exists_lt_subset_ball hKc.isClosed hKsub
    obtain ⟨δ', hδ'1, hδ'2⟩ := exists_rat_btwn (max_lt hr' hr₀0)
    obtain ⟨η', hη'1, hη'2⟩ := exists_rat_btwn hδ'2
    have hKδ : K ⊆ Metric.ball c₀ (δ' : ℝ) :=
      hKr'.trans (Metric.ball_subset_ball ((le_max_left _ _).trans hδ'1.le))
    have hearlyK : ∀ q ∈ b.earlier t, q ∈ Metric.ball c₀ (δ' : ℝ) := fun q hq =>
      hKδ (Or.inl (Metric.ball_subset_closedBall (hearly hq)))
    have hbpos : ∀ q ≤ t, b.pos q ∈ b.earlier t := fun q hq =>
      subset_closure ⟨q, ⟨hlow (n + 1) q t hq htI, hq⟩, rfl⟩
    have hzb : zs (n + 1) ∈ b.earlier t := by
      refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards [Iic_mem_atBot t] with q hq
      exact hbpos q hq
    have hzm : Z (m n) ∈ Metric.ball c₀ (δ' : ℝ) := hearlyK _ hzb
    have hr₀V : Metric.ball c₀ (r₀ : ℝ) ⊆ Metric.ball c (ε : ℝ) :=
      hsub.trans (Metric.ball_subset_ball hηεR.le)
    have hδη' : δ' < η' := by exact_mod_cast hη'1
    have hηr' : η' < r₀ := by exact_mod_cast hη'2
    obtain ⟨g', τ', T', hgC', hT'I, hτm', hτc', hτi', hg0', hg1', hin', hout'⟩ :=
      hstb c₀ δ' η' r₀ hc₀ hδη' hηr' hr₀V hzm
    have hw'T : w' < T' := by
      by_contra hcon
      push Not at hcon
      have h5 : b.pos T' ∈ Metric.ball c₀ (δ' : ℝ) := by
        rcases le_or_gt T' t with h6 | h6
        · exact hearlyK _ (hbpos T' h6)
        · obtain ⟨q, hq, e'⟩ := hrange ⟨T', ⟨h6.le, hcon⟩, rfl⟩
          rw [← e']
          exact hKδ (Or.inr ⟨q, ⟨hxs.trans hq.1, hq.2⟩, rfl⟩)
      exact (Metric.mem_ball.1 h5).ne (Metric.mem_sphere.1 hout')
    have hsy : s ≤ y := (hsv.le).trans hvy
    obtain ⟨t', t'', htt', ht12, ht2w, hcut'⟩ := hcut y Y hsy hyY le_rfl
    have hsurj : ∀ q ≤ T', ∃ P ∈ Ioc (0 : ℝ) 1, τ' P = q := fun q hq => by
      have : q ∈ τ' '' Ioc (0 : ℝ) 1 := by rw [hτi']; exact hq
      exact this
    obtain ⟨P, hPI, hP'⟩ := hsurj t' ((ht12.le.trans ht2w).trans hw'T.le)
    obtain ⟨Q, hQI, hQ'⟩ := hsurj t'' (ht2w.trans hw'T.le)
    have hPQ : P < Q := by
      by_contra hcon
      push Not at hcon
      have := hτm'.monotoneOn hQI hPI hcon
      rw [hP', hQ'] at this
      exact absurd this (not_le.2 ht12)
    have hnp' : ∀ u v : unitInterval, u < v → ¬ ∀ q ∈ Icc u v, g' q = g' u :=
      noPause_of_stopped (hns (n + 1)) g' τ' T' hT'I (fun q hq => hlow (n + 1) q T' hq hT'I) hτm' hτc' hτi' hg1'
    have hnp'' : ∀ u v : unitInterval, u < v → ∃ q ∈ Icc u v, g' q ≠ g' u := fun u v huv => by
      have := hnp' u v huv
      push Not at this
      exact this
    obtain ⟨hL, -⟩ := IGBlueprint.Lib.N30_1RawClock.strictMono_Phi_of_no_constant hnp''
    have e2 : piece g s2 s3 = (a 0).piece y Y :=
      piece_stretch (a 0) g τ s2 s3 hs2I hs3I h23R hτm hτc hg1
        (hcont0.mono fun q hq => hlow 0 q Y hq.2 hYI)
    have e3 : piece g' P Q = b.piece t' t'' := by
      have := piece_stretch b g' τ' P Q hPI hQI hPQ hτm' hτc' hg1'
        (by rw [hP', hQ']; exact hcontb.mono fun q hq => hlow (n + 1) q w' (hq.2.trans ht2w) hw'I)
      rwa [hP', hQ'] at this
    refine ⟨m n, c₀, δ', η', r₀, hc₀, hδη', hηr', Subset.rfl, hzm, ?_⟩
    have hres : restrictField (win (Metric.ball c₀ (η' : ℝ))) h =
        restrictField (win (Metric.ball c₀ (η' : ℝ))) (fh e) := by
      refine IGBlueprint.Lib.N21_2.restrictField_trans ?_ hOV (fh e)
      change points (win (Metric.ball c₀ (η' : ℝ))) ≤ points O
      rw [hO, points_ball, points_ball]
      exact (Metric.ball_subset_ball hη'2.le).trans hsub
    change (piece g s2 s3).subarc (fieldRay p (win (Metric.ball c₀ (δ' : ℝ))) (win (Metric.ball c₀ (η' : ℝ)))
      (win (Metric.ball c₀ (r₀ : ℝ))) (zs (n + 1)) (restrictField (win (Metric.ball c₀ (η' : ℝ))) h))
    rw [hres, ← hgC']
    have hPm : P ∈ unitInterval := ⟨hPI.1.le, hPI.2⟩
    have hQm : Q ∈ unitInterval := ⟨hQI.1.le, hQI.2⟩
    refine ⟨IGBlueprint.Lib.StrongMarkov.phr g' P, IGBlueprint.Lib.StrongMarkov.phr_mem g' P,
      IGBlueprint.Lib.StrongMarkov.phr g' Q,
      ⟨IGBlueprint.Lib.StrongMarkov.monotone_phr g' hPQ.le,
        (IGBlueprint.Lib.StrongMarkov.phr_mem g' Q).2⟩, ?_⟩
    rw [IGBlueprint.Lib.StrongMarkov.part_ofRaw hL hPm hQm hPQ.le, e2, hcut', ← e3]
    rfl

end IGBlueprint.QLines

end
end File_FieldRays
