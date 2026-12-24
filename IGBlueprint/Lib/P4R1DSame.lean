import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N27_4Secant

/-!
# Two boundary lines which agree up to a time have the same banks up to that time

The completed line of a boundary flow line is a curve, so its parametrisation and the branch of its
argument depend on the whole line, not only on the part up to the stop. `banked_same_line`: if two lines
agree up to the time `s`, a chart condition at a point drawn before `s` on the first line follows from the
same condition on the second.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin

/-- The capacity time of a parameter of the unit interval. -/
private def capTime (u : ℝ) : ℝ≥0 := (u / (1 - u)).toNNReal

private theorem ctFun_lt {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {u : ℝ} (hu : u < 1)
    (h : (capTime u : ℝ≥0∞) ≤ ζ) : N5_2.ctFun η ζ u = pt (η (capTime u)) := by
  show (if u < 1 then pt (η (min ζ (capTime u : ℝ≥0∞)).toNNReal) else _) = _
  rw [ite_eq_left hu, min_eq_right h, ENNReal.toNNReal_coe]

private theorem capTime_param (t : ℝ≥0) : capTime ((t : ℝ) / (1 + t)) = t := by
  have h : (0 : ℝ) < 1 + t := by positivity
  have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
    rw [one_sub_div h.ne']
    field_simp
    ring
  unfold capTime
  rw [e, Real.toNNReal_coe]

private theorem capTime_mono {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    capTime u ≤ capTime v := by
  refine Real.toNNReal_le_toNNReal ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem arg_congr {k θ : ℝ} {c c' : Curve} {ψ : ℝ → ℝ} {R : ℝ}
    (ha : liftedSecants (Ico 0 1) (boundaryPassage k θ c).pos (boundaryPassage k θ c).arg ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).arg 0 t
        = ((boundaryPassage k θ c).pos t - (boundaryPassage k θ c).pos 0).arg)
    (ha' : liftedSecants (Ico 0 1) (boundaryPassage k θ c').pos (boundaryPassage k θ c').arg ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c').arg 0 t
        = ((boundaryPassage k θ c').pos t - (boundaryPassage k θ c').pos 0).arg)
    (hR : R ≤ 1) (hψc : ContinuousOn ψ (Ico 0 R)) (hψm : StrictMonoOn ψ (Ico 0 R))
    (hψ1 : MapsTo ψ (Ico 0 R) (Ico 0 1)) (hψ0 : ψ 0 = 0)
    (he : ∀ r ∈ Ico 0 R, c'.run (ψ r) = c.run r) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q < R) :
    (boundaryPassage k θ c').arg (ψ p) (ψ q) = (boundaryPassage k θ c).arg p q := by
  set a := (boundaryPassage k θ c).arg with hadef
  set a' := (boundaryPassage k θ c').arg with ha'def
  let D : Set (ℝ × ℝ) := secantDomain (Ico 0 R)
  have hD : Convex ℝ D := by
    have e : D = (Ico 0 R ×ˢ Ico 0 R) ∩ {x : ℝ × ℝ | x.1 - x.2 < 0} := by
      ext x
      simp only [D, secantDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
    rw [e]
    exact ((convex_Ico _ _).prod (convex_Ico _ _)).inter
      (convex_halfSpace_lt (IsLinearMap.isLinearMap_sub (R := ℝ) (M := ℝ)) 0)
  have hsub : Ico (0 : ℝ) R ⊆ Ico 0 1 := Ico_subset_Ico_right hR
  have hpos : ∀ r ∈ Ico 0 R, (boundaryPassage k θ c').pos (ψ r) = (boundaryPassage k θ c).pos r :=
    fun r hr => congrArg value (he r hr)
  have hm : MapsTo (fun x : ℝ × ℝ => (ψ x.1, ψ x.2)) D (secantDomain (Ico 0 1)) :=
    fun x hx => ⟨hψ1 hx.1, hψ1 hx.2.1, hψm hx.1 hx.2.1 hx.2.2⟩
  set d : ℝ × ℝ → ℝ := fun x => a' (ψ x.1) (ψ x.2) - a x.1 x.2 with hd
  have hdc : ContinuousOn d D := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => (ψ x.1, ψ x.2)) D :=
      (hψc.comp continuousOn_fst fun x hx => hx.1).prodMk
        (hψc.comp continuousOn_snd fun x hx => hx.2.1)
    have h2 : ContinuousOn (Function.uncurry a) D :=
      ha.1.1.mono fun x hx => ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩
    exact (ha'.1.1.comp h1 hm).sub h2
  have hint : ∀ x ∈ D, ∃ j : ℤ, d x = j * fullTurn := fun x hx => by
    obtain ⟨n1, e1⟩ := ha.1.2 x ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩
    obtain ⟨-, e2⟩ := ha'.1.2 _ (hm hx)
    dsimp only at e2
    rw [hpos _ hx.1, hpos _ hx.2.1] at e2
    set w := (boundaryPassage k θ c).pos x.2 - (boundaryPassage k θ c).pos x.1
    have h3 : cis (a' (ψ x.1) (ψ x.2)) = cis (a x.1 x.2) := by
      have h4 := e2.symm.trans e1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 n1)) h4
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨j, ?_⟩
    have h5 := congrArg Complex.im hj
    simp at h5
    show a' (ψ x.1) (ψ x.2) - a x.1 x.2 = j * fullTurn
    unfold fullTurn
    linarith
  have hqR : q ∈ Ico 0 R := ⟨(hp.trans_lt hpq).le, hq⟩
  have h0R : (0 : ℝ) ∈ Ico 0 R := ⟨le_rfl, (hp.trans_lt hpq).trans hq⟩
  have hx : ((0 : ℝ), q) ∈ D := ⟨h0R, hqR, hp.trans_lt hpq⟩
  have hy : (p, q) ∈ D := ⟨⟨hp, hpq.trans hq⟩, hqR, hpq⟩
  have h := N29_1.connected_turn_constant hD.isPreconnected hdc hint hx hy
  have hψq : ψ q ∈ Ioo (0 : ℝ) 1 := ⟨hψ0 ▸ hψm h0R hqR (hp.trans_lt hpq), (hψ1 hqR).2⟩
  have h0 : d (0, q) = 0 := by
    show a' (ψ 0) (ψ q) - a 0 q = 0
    have e0 := hpos 0 h0R
    rw [hψ0] at e0 ⊢
    rw [ha'.2 _ hψq, ha.2 q ⟨hp.trans_lt hpq, hq.trans_le hR⟩, e0, hpos q hqR, sub_self]
  rw [h0] at h
  exact sub_eq_zero.1 h.symm

/-- **Two lines which agree up to `s`.** A point `r₀` of the first completed line drawn before `s`
corresponds to a point `r₁` of the second one; if the second field condition holds at `r₁`, it holds
at `r₀` for the first line. -/
theorem banked_same_line {k θ : ℝ} {η η' : ℝ≥0 → ℂ} {ζ ζ' s : ℝ≥0∞}
    (hr : N5_2.Regular η ζ) (hr' : N5_2.Regular η' ζ')
    (hi : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ})
    (hc : (completedTrace η ζ).Simple) (hc' : (completedTrace η' ζ').Simple)
    (h0 : (η 0).im = 0) (h0' : (η' 0).im = 0)
    (him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (η t).im)
    (him' : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ' → 0 ≤ (η' t).im)
    (hs : s ≤ ζ) (hs' : s ≤ ζ') (he : EqOn η η' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s})
    {r₀ : ℝ} (hr₀ : r₀ ∈ (boundaryPassage k θ (completedTrace η ζ)).I)
    (hp : (boundaryPassage k θ (completedTrace η ζ)).pos r₀
      ∈ η '' {t : ℝ≥0 | (t : ℝ≥0∞) < s}) :
    ∃ r₁ ∈ (boundaryPassage k θ (completedTrace η' ζ')).I,
      (boundaryPassage k θ (completedTrace η' ζ')).pos r₁
        = (boundaryPassage k θ (completedTrace η ζ)).pos r₀ ∧
      (boundaryPassage k θ (completedTrace η' ζ')).pos r₁
        ∈ η' '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} ∧
      ∀ (h : HField) (V : Set ℂ),
        BankedIn k h (boundaryPassage k θ (completedTrace η' ζ')) V r₁ →
        BankedIn k h (boundaryPassage k θ (completedTrace η ζ)) V r₀ := by
  set c := completedTrace η ζ with hcdef
  set c' := completedTrace η' ζ' with hc'def
  obtain ⟨t₀, ht₀, he₀⟩ := hp
  have hr₀' : r₀ ∈ Ioo (0 : ℝ) 1 := hr₀
  obtain ⟨t₁, ht01, ht1s⟩ : ∃ t₁ : ℝ≥0, t₀ < t₁ ∧ (t₁ : ℝ≥0∞) < s := by
    obtain ⟨w, h1, h2⟩ := exists_between (show (t₀ : ℝ≥0∞) < s from ht₀)
    lift w to ℝ≥0 using h2.ne_top
    exact ⟨w, ENNReal.coe_lt_coe.1 h1, h2⟩
  obtain ⟨φ, φm, φs, φr⟩ := N5_2Fin.exists_clock (N5_2.continuousOn_ctFun hr)
  obtain ⟨φ', φm', φs', φr'⟩ := N5_2Fin.exists_clock (N5_2.continuousOn_ctFun hr')
  rw [← N5_2.completedTrace_eq, ← hcdef] at φr
  rw [← N5_2.completedTrace_eq, ← hc'def] at φr'
  -- the parameters of the two times
  let U : ℝ≥0 → unitInterval := fun t => ⟨(t : ℝ) / (1 + t),
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [t.coe_nonneg])⟩⟩
  have hU1 : ∀ t : ℝ≥0, (U t : ℝ) < 1 := fun t =>
    (div_lt_one (by positivity : (0 : ℝ) < 1 + t)).2 (by linarith)
  have hUt : ∀ t : ℝ≥0, capTime (U t : ℝ) = t := fun t => capTime_param t
  set u₁ := U t₁ with hu₁
  have hcap : ∀ u : unitInterval, u ≤ u₁ → (capTime (u : ℝ) : ℝ≥0∞) < s := fun u hu => by
    have h1 := capTime_mono u.2.1 (show (u : ℝ) ≤ (u₁ : ℝ) from hu) (hU1 t₁)
    rw [hUt] at h1
    exact (ENNReal.coe_le_coe.2 h1).trans_lt ht1s
  have hu1 : ∀ u : unitInterval, u ≤ u₁ → (u : ℝ) < 1 := fun u hu =>
    (show (u : ℝ) ≤ (u₁ : ℝ) from hu).trans_lt (hU1 t₁)
  have hF : ∀ u : unitInterval, u ≤ u₁ → c.run (φ u) = pt (η (capTime u)) := fun u hu => by
    rw [φr, ctFun_lt (hu1 u hu) ((hcap u hu).le.trans hs)]
  have hFF : ∀ u : unitInterval, u ≤ u₁ → c'.run (φ' u) = c.run (φ u) := fun u hu => by
    rw [hF u hu, φr', ctFun_lt (hu1 u hu) ((hcap u hu).le.trans hs'), he (hcap u hu).le]
  have hinj : ∀ a b : unitInterval, c.run a = c.run b → a = b := fun a b h =>
    Subtype.ext (hc a.2 b.2 h)
  have hinj' : ∀ a b : unitInterval, c'.run a = c'.run b → a = b := fun a b h =>
    Subtype.ext (hc' a.2 b.2 h)
  have hφ0 : φ 0 = 0 := by
    obtain ⟨a, ha⟩ := φs 0
    exact le_antisymm ((φm (show (0 : unitInterval) ≤ a from a.2.1)).trans ha.le) (φ 0).2.1
  have hφ0' : φ' 0 = 0 := by
    obtain ⟨a, ha⟩ := φs' 0
    exact le_antisymm ((φm' (show (0 : unitInterval) ≤ a from a.2.1)).trans ha.le) (φ' 0).2.1
  set R : ℝ := (φ u₁ : ℝ) with hRdef
  have hpre : ∀ r ∈ Icc 0 R, ∃ u : unitInterval, u ≤ u₁ ∧ (φ u : ℝ) = r := by
    intro r hr
    obtain ⟨u, hu⟩ := φs ⟨r, hr.1, hr.2.trans (φ u₁).2.2⟩
    rcases le_total u u₁ with h | h
    · exact ⟨u, h, congrArg Subtype.val hu⟩
    · refine ⟨u₁, le_rfl, le_antisymm ?_ hr.2⟩
      have h1 := φm h
      rw [hu] at h1
      exact h1
  let ψ : ℝ → ℝ := fun r => Function.invFunOn c'.run unitInterval (c.run r)
  have hψ : ∀ u : unitInterval, u ≤ u₁ → ψ (φ u) = φ' u := fun u hu => by
    have h1 : ∃ a ∈ unitInterval, c'.run a = c.run (φ u) := ⟨φ' u, (φ' u).2, hFF u hu⟩
    exact hc' (Function.invFunOn_mem h1) (φ' u).2
      ((Function.invFunOn_eq h1).trans (hFF u hu).symm)
  have hrun : ∀ r ∈ Icc 0 R, c'.run (ψ r) = c.run r ∧ ψ r ∈ unitInterval := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := hpre r hr
    rw [hψ u hu]
    exact ⟨hFF u hu, (φ' u).2⟩
  have hψm : StrictMonoOn ψ (Icc 0 R) := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hpre a ha
    obtain ⟨v, hv, rfl⟩ := hpre b hb
    have huv : u < v := lt_of_not_ge fun h => (φm h).not_gt hab
    rw [hψ u hu, hψ v hv]
    refine lt_of_le_of_ne (φm' huv.le) fun h => ?_
    have h1 : c.run (φ u) = c.run (φ v) := by
      rw [← hFF u hu, ← hFF v hv, Subtype.ext h]
    exact hab.ne (congrArg Subtype.val (hinj _ _ h1))
  have hIR : Icc 0 R ⊆ unitInterval := Icc_subset_Icc_right (φ u₁).2.2
  have hψc : ContinuousOn ψ (Icc 0 R) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨c.run ⁻¹' (c'.run '' (C ∩ unitInterval)),
      ((isCompact_Icc.inter_left hC).image (N17_2Window.continuous_run c')).isClosed.preimage
        (N17_2Window.continuous_run c), ?_⟩
    ext r
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ψ r, ⟨h1, (hrun r h2).2⟩, (hrun r h2).1⟩, h2⟩
    · rintro ⟨⟨a, ⟨ha, haI⟩, e⟩, h2⟩
      have : ψ r = a := hc' (hrun r h2).2 haI ((hrun r h2).1.trans e.symm)
      exact ⟨show ψ r ∈ C from this ▸ ha, h2⟩
  have hψ0 : ψ 0 = 0 := by
    have h1 := hψ 0 (show (0 : unitInterval) ≤ u₁ from u₁.2.1)
    rwa [hφ0, hφ0'] at h1
  -- the point `r₀` is drawn at time `t₀`
  have ht0u : U t₀ ≤ u₁ := by
    show (t₀ : ℝ) / (1 + t₀) ≤ (t₁ : ℝ) / (1 + t₁)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t₀ : ℝ) ≤ t₁ := NNReal.coe_le_coe.2 ht01.le
    nlinarith
  have hfin : ∀ (d : Curve) (η₀ : ℝ≥0 → ℂ) (ζ₀ : ℝ≥0∞) (χ : unitInterval → unitInterval),
      d.Simple → Monotone χ → Function.Surjective χ →
      (∀ u : unitInterval, d.run (χ u) = N5_2.ctFun η₀ ζ₀ u) →
      ∀ r ∈ Ico (0 : ℝ) 1, ∃ u : unitInterval, (χ u : ℝ) = r ∧
        d.run r = pt (η₀ (min ζ₀ (capTime u : ℝ≥0∞)).toNNReal) := by
    intro d η₀ ζ₀ χ _ χm χs χr r hr
    obtain ⟨u, hu⟩ := χs ⟨r, hr.1, hr.2.le⟩
    have h1 : (χ u : ℝ) = r := congrArg Subtype.val hu
    have h2 : (u : ℝ) < 1 := by
      refine lt_of_le_of_ne u.2.2 fun h => ?_
      have e : u = 1 := Subtype.ext h
      have h3 : χ 1 = 1 := by
        obtain ⟨a, ha⟩ := χs 1
        exact le_antisymm (χ 1).2.2 (ha.symm.le.trans (χm (show a ≤ (1 : unitInterval) from a.2.2)))
      rw [e, h3] at h1
      exact hr.2.ne' (h1 ▸ rfl)
    refine ⟨u, h1, ?_⟩
    rw [← h1, χr]
    exact ite_eq_left h2
  have hr0 : r₀ = (φ (U t₀) : ℝ) := by
    have h2 : c.run r₀ = c.run (φ (U t₀)) := by
      obtain ⟨u, -, h3⟩ := hfin c η ζ φ hc φm φs φr r₀ ⟨hr₀'.1.le, hr₀'.2⟩
      have h4 : value (c.run r₀) = η t₀ := he₀.symm
      rw [hF _ ht0u, hUt, ← h4, h3]
      rfl
    exact hc ⟨hr₀'.1.le, hr₀'.2.le⟩ (φ (U t₀)).2 h2
  have hr0R : r₀ < R := by
    rw [hr0]
    refine lt_of_le_of_ne (φm ht0u) fun h => ?_
    have h1 : c.run (φ (U t₀)) = c.run (φ u₁) := by rw [Subtype.ext h]
    rw [hF _ ht0u, hF _ le_rfl, hUt, hUt] at h1
    have h2 : η t₀ = η t₁ := congrArg value h1
    exact ht01.ne (hi (show (t₀ : ℝ≥0∞) ≤ ζ from (le_of_lt ht₀).trans hs)
      (show (t₁ : ℝ≥0∞) ≤ ζ from ht1s.le.trans hs) h2)
  have hr0I : r₀ ∈ Icc 0 R := ⟨hr₀'.1.le, hr0R.le⟩
  have hRI : R ∈ Icc 0 R := ⟨(φ u₁).2.1, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, (φ u₁).2.1⟩
  have hψr0 : ψ r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hψ0 ▸ hψm h0I hr0I hr₀'.1, (hψm hr0I hRI hr0R).trans_le (hrun R hRI).2.2⟩
  have hpos : (boundaryPassage k θ c').pos (ψ r₀) = (boundaryPassage k θ c).pos r₀ :=
    congrArg value (hrun r₀ hr0I).1
  refine ⟨ψ r₀, hψr0, hpos, ?_, fun h V hb σ r Φ L α ρ sc hΦ => ?_⟩
  · rw [hpos]
    exact ⟨t₀, ht₀, (he (show (t₀ : ℝ≥0∞) ≤ s from le_of_lt ht₀)).symm.trans he₀⟩
  have hspec : ∀ (d : Curve) (η₀ : ℝ≥0 → ℂ) (ζ₀ : ℝ≥0∞) (χ : unitInterval → unitInterval),
      d.Simple → Monotone χ → Function.Surjective χ →
      (∀ u : unitInterval, d.run (χ u) = N5_2.ctFun η₀ ζ₀ u) → χ 0 = 0 → (η₀ 0).im = 0 →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₀ → 0 ≤ (η₀ t).im) →
      liftedSecants (Ico 0 1) (boundaryPassage k θ d).pos (boundaryPassage k θ d).arg ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ d).arg 0 t
          = ((boundaryPassage k θ d).pos t - (boundaryPassage k θ d).pos 0).arg := by
    intro d η₀ ζ₀ χ hd χm χs χr χ0 q0 qim
    have h1 := hfin d η₀ ζ₀ χ hd χm χs χr
    have h00 : d.run 0 = pt (η₀ 0) := by
      have h2 := χr 0
      rw [χ0] at h2
      have h3 : capTime 0 = 0 := by simp [capTime]
      exact h2.trans (by
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl,
          ctFun_lt zero_lt_one (by rw [h3]; exact bot_le), h3])
    have h := N27_4.boundaryPassage_spec (k := k) (θ := θ) (c := d)
      (fun t ht => by
        obtain ⟨u, -, e⟩ := h1 t ht
        rw [e]
        exact OnePoint.coe_ne_infty _)
      (hd.mono Ico_subset_Icc_self)
      (by rw [h00]; exact q0)
      (fun t ht => by
        obtain ⟨u, -, e⟩ := h1 t ⟨ht.1.le, ht.2⟩
        rw [e]
        refine qim _ ?_
        rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
        exact min_le_left _ _)
    exact ⟨h.1, h.2.1⟩
  -- shrink the chart so that it stays before `R`
  have hρc : ContinuousAt ρ 0 :=
    sc.time.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 sc.pos) sc.pos)
  have hρ0 : ρ 0 ∈ Ioo 0 R := by rw [sc.at_]; exact ⟨hr₀'.1, hr0R⟩
  obtain ⟨δ, hδ, hδρ⟩ := Metric.eventually_nhds_iff_ball.1
    (hρc.eventually (isOpen_Ioo.mem_nhds hρ0))
  set m := min δ r with hm
  have hm0 : 0 < m := lt_min hδ sc.pos
  have hmr : m ≤ r := min_le_right _ _
  have hρm : ∀ x ∈ Ioo (-m) m, ρ x ∈ Ioo 0 R := fun x hx => hδρ x (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 hx).trans_le (min_le_left _ _))
  have hmI : Ioo (-m) m ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hmr) hmr
  have hb1 : base m ⊆ base r := fun z hz => ⟨hz.1, hz.2.trans_le hmr⟩
  have hh1 : halfDisk m ⊆ halfDisk r := N26_2.halfDisk_mono hmr
  have hsc : SideChart (boundaryPassage k θ c') σ (ψ r₀) m Φ L α (ψ ∘ ρ) := by
    refine ⟨hm0, sc.cont.mono hb1, sc.inj.mono hb1, sc.diff.mono hh1,
      ⟨sc.pair.1.mono fun z hz => ⟨hb1 hz.1, hb1 hz.2.1, hz.2.2⟩,
        fun z hz w hw hne => sc.pair.2 z (hb1 hz) w (hb1 hw) hne⟩,
      fun z hz => sc.diag z (hh1 hz), congrArg ψ sc.at_,
      hψc.comp (sc.time.mono hmI) fun x hx => Ioo_subset_Icc_self (hρm x hx), ?_, ?_⟩
    · intro x hx y hy hxy
      have h1 := sc.mono (hmI hx) (hmI hy) hxy
      have hx' := Ioo_subset_Icc_self (hρm x hx)
      have hy' := Ioo_subset_Icc_self (hρm y hy)
      cases σ
      all_goals
        simp only [Side.opp, Side.sign, Function.comp] at h1 ⊢
      all_goals
        first
          | (simp only [one_mul] at h1 ⊢; exact hψm hx' hy' h1)
          | (simp only [neg_one_mul, neg_lt_neg_iff] at h1 ⊢; exact hψm hy' hx' h1)
    · intro x hx
      have h1 := hρm x hx
      have h2 := Ioo_subset_Icc_self h1
      refine ⟨⟨hψ0 ▸ hψm h0I h2 h1.1, (hψm h2 hRI h1.2).trans_le (hrun R hRI).2.2⟩, ?_⟩
      exact (sc.mem x (hmI hx)).2.trans (congrArg value (hrun _ h2).1).symm
  obtain ⟨r', hr', hbv⟩ := hb σ m Φ L α (ψ ∘ ρ) hsc (hΦ.mono_left hh1)
  refine ⟨r', ⟨hr'.1, hr'.2.trans hmr⟩, fun x hx y hy hxy => ?_⟩
  have hx' : x ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx
  have hy' : y ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hy
  have hrx := hρm x hx'
  have hry := hρm y hy'
  have e : bankHeight k (boundaryPassage k θ c') σ L (ψ ∘ ρ) x y
      = bankHeight k (boundaryPassage k θ c) σ L ρ x y := by
    have hne : ρ x ≠ ρ y := fun h => by
      have h1 := sc.mono (hmI hx') (hmI hy') hxy
      simp only [h, lt_self_iff_false] at h1
    have hmin : min (ψ (ρ x)) (ψ (ρ y)) = ψ (min (ρ x) (ρ y)) :=
      (hψm.monotoneOn.map_min (Ioo_subset_Icc_self hrx) (Ioo_subset_Icc_self hry)).symm
    have hmax : max (ψ (ρ x)) (ψ (ρ y)) = ψ (max (ρ x) (ρ y)) :=
      (hψm.monotoneOn.map_max (Ioo_subset_Icc_self hrx) (Ioo_subset_Icc_self hry)).symm
    have harg := arg_congr (k := k) (θ := θ) (c := c) (c' := c') (ψ := ψ) (R := R)
      (hspec c η ζ φ hc φm φs φr hφ0 h0 him)
      (hspec c' η' ζ' φ' hc' φm' φs' φr' hφ0' h0' him') (φ u₁).2.2
      (hψc.mono Ico_subset_Icc_self) (hψm.mono Ico_subset_Icc_self)
      (fun t ht => ⟨(hrun t (Ico_subset_Icc_self ht)).2.1,
        (hψm (Ico_subset_Icc_self ht) hRI ht.2).trans_le (hrun R hRI).2.2⟩)
      hψ0 (fun t ht => (hrun t (Ico_subset_Icc_self ht)).1)
      (p := min (ρ x) (ρ y)) (q := max (ρ x) (ρ y))
      (le_min hrx.1.le hry.1.le) (min_lt_max.2 hne) (max_lt hrx.2 hry.2)
    unfold bankHeight
    rw [show (ψ ∘ ρ) x = ψ (ρ x) from rfl, show (ψ ∘ ρ) y = ψ (ρ y) from rfl, hmin, hmax, harg]
    rfl
  rw [← e]
  exact hbv x hx y hy hxy

end IGBlueprint.Lib.P4R1D
