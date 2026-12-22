import IGBlueprint.Lib.N29_8NameDefs
import IGBlueprint.S24Order
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_2CalibratedOrdering
import IGBlueprint.Lib.N29_2AngleNormalize
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1PlaneVersion
import IGBlueprint.Lib.N29_1ContactRule
import IGBlueprint.Lib.N29_1ShareAssembly
import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N27_5BankRay
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Node 29.8, names: almost surely the ground copy has at most one lens of a given name. The
domain is fixed by the named plane point, the two ends by the cell of node 29.5, the chart by the
two banks and the point of modulus one, and the turn by the calibration. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib.N29_5

/-! ### Vertical translates of a log strip -/

private lemma above_move {a a' : Passage} {k : ℤ} (h : a'.pos = deck k ∘ a.pos) :
    deck k '' a.above ⊆ a'.above := by
  set v : ℂ := fullTurn * k * Complex.I with hv
  set τ : ℂ ≃ₜ ℂ := Homeomorph.addRight v with hτ
  have hτd : ∀ z, τ z = deck k z := fun _ => rfl
  have hr : τ '' (range a.pos)ᶜ = (range a'.pos)ᶜ := by
    rw [τ.image_compl, h, range_comp]
    rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ∀ᶠ y : ℝ in atTop,
      z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := hz
  have ht : Tendsto (fun y : ℝ => y - fullTurn * k) atTop atTop :=
    tendsto_atTop_add_const_right _ (-(fullTurn * k)) tendsto_id
  show ∀ᶠ y : ℝ in atTop,
    deck k z ∈ connectedComponentIn (range a'.pos)ᶜ ((y : ℂ) * Complex.I)
  filter_upwards [ht.eventually hz'] with y hy
  have hF : (((y - fullTurn * k : ℝ)) : ℂ) * Complex.I ∈ (range a.pos)ᶜ := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at hy
    exact hy
  have himg := τ.image_connectedComponentIn hF
  have he : τ ((((y - fullTurn * k : ℝ)) : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
    rw [hτd]
    unfold deck
    push_cast
    ring
  rw [he, hr] at himg
  rw [← himg]
  exact ⟨z, hy, hτd z⟩

private lemma below_move {a a' : Passage} {k : ℤ} (h : a'.pos = deck k ∘ a.pos) :
    deck k '' a.below ⊆ a'.below := by
  set v : ℂ := fullTurn * k * Complex.I with hv
  set τ : ℂ ≃ₜ ℂ := Homeomorph.addRight v with hτ
  have hτd : ∀ z, τ z = deck k z := fun _ => rfl
  have hr : τ '' (range a.pos)ᶜ = (range a'.pos)ᶜ := by
    rw [τ.image_compl, h, range_comp]
    rfl
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ∀ᶠ y : ℝ in atBot,
      z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I) := hz
  have ht : Tendsto (fun y : ℝ => y - fullTurn * k) atBot atBot :=
    tendsto_atBot_add_const_right _ (-(fullTurn * k)) tendsto_id
  show ∀ᶠ y : ℝ in atBot,
    deck k z ∈ connectedComponentIn (range a'.pos)ᶜ ((y : ℂ) * Complex.I)
  filter_upwards [ht.eventually hz'] with y hy
  have hF : (((y - fullTurn * k : ℝ)) : ℂ) * Complex.I ∈ (range a.pos)ᶜ := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at hy
    exact hy
  have himg := τ.image_connectedComponentIn hF
  have he : τ ((((y - fullTurn * k : ℝ)) : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
    rw [hτd]
    unfold deck
    push_cast
    ring
  rw [he, hr] at himg
  rw [← himg]
  exact ⟨z, hy, hτd z⟩

private lemma deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by
  simp [deck]

private lemma line_move {a a' : Passage} {k : ℤ} (h : a.line) (hI : a'.I = univ)
    (hp : a'.pos = deck k ∘ a.pos) : a'.line := by
  obtain ⟨-, hc, hi, hb, ht⟩ := h
  have hre : Complex.re ∘ a'.pos = Complex.re ∘ a.pos := by
    funext t
    simp [hp, deck_re]
  refine ⟨hI, ?_, ?_, hre ▸ hb, hre ▸ ht⟩
  · rw [hp]
    exact (continuous_id.add continuous_const).comp hc
  · rw [hp]
    exact (add_left_injective (fullTurn * k * Complex.I : ℂ)).comp hi

private lemma strip_move {a b c a' b' c' : Passage} (hs : StripData a b c) (k : ℤ)
    (haI : a'.I = univ) (ha : a'.pos = deck k ∘ a.pos)
    (hbI : b'.I = univ) (hb : b'.pos = deck k ∘ b.pos)
    (hcI : c'.I = univ) (hc : c'.pos = deck k ∘ c.pos) : StripData a' b' c' := by
  obtain ⟨hla, hlb, hlc, hca, hbet, hns⟩ := hs
  refine ⟨line_move hla haI ha, line_move hlb hbI hb, line_move hlc hcI hc, ?_, ?_, ?_⟩
  · funext t
    have := congrFun hca t
    simp only [Function.comp_apply] at this
    simp only [Function.comp_apply, ha, hc, this, deck]
    push_cast
    ring
  · intro w hw
    rw [hb, range_comp] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have h := hbet hz
    set τ : ℂ ≃ₜ ℂ := Homeomorph.addRight (fullTurn * k * Complex.I) with hτ
    have hτd : ∀ z, τ z = deck k z := fun _ => rfl
    have key : ∀ (s t : Set ℂ), deck k '' s ⊆ t → z ∈ closure s → deck k z ∈ closure t := by
      intro s t hst hzs
      have h1 : τ z ∈ τ '' closure s := mem_image_of_mem _ hzs
      rw [τ.image_closure] at h1
      exact closure_mono (show τ '' s ⊆ t from hst) h1
    exact ⟨key _ _ (above_move ha) h.1, key _ _ (below_move hc) h.2⟩
  · rintro ⟨s, hs', u, hu, t, ht, v, hv, hsu, htv, he⟩
    have ha1 : a.I = univ := hla.1
    have hb1 : b.I = univ := hlb.1
    have hexp : ∀ w : ℂ, Complex.exp (deck k w) = Complex.exp w := by
      intro w
      have h1 : Complex.exp (deck k w - w) = 1 := by
        rw [← Complex.exp_int_mul_two_pi_mul_I k]
        unfold deck fullTurn
        push_cast
        ring_nf
      calc Complex.exp (deck k w) = Complex.exp (deck k w - w + w) := by rw [sub_add_cancel]
        _ = Complex.exp w := by rw [Complex.exp_add, h1, one_mul]
    have hpa : (a'.project 0).pos = (a.project 0).pos := by
      funext t
      show Complex.exp (a'.pos t) + 0 = Complex.exp (a.pos t) + 0
      rw [ha, Function.comp_apply, hexp]
    have hpb : (b'.project 0).pos = (b.project 0).pos := by
      funext t
      show Complex.exp (b'.pos t) + 0 = Complex.exp (b.pos t) + 0
      rw [hb, Function.comp_apply, hexp]
    refine hns ⟨s, ?_, u, ?_, t, ?_, v, ?_, hsu, htv, ?_⟩
    · show s ∈ a.I
      rw [ha1]; exact mem_univ _
    · show u ∈ a.I
      rw [ha1]; exact mem_univ _
    · show t ∈ b.I
      rw [hb1]; exact mem_univ _
    · show v ∈ b.I
      rw [hb1]; exact mem_univ _
    · unfold Passage.piece at he ⊢
      rwa [hpa, hpb] at he

/-! ### The strip of the ground copy -/

private lemma sheets_ground_pos {p : Seed} {θ : ℝ} {γ : Ray} {e : PlaneRay} {n : ℤ}
    (he : Lib.N29_1.TipProps e) (hγ : γ = (e.addIndex n).sequence) (k j : ℤ) :
    (sheets p θ (γ.addIndex k) j).I = univ ∧
      (sheets p θ (γ.addIndex k) j).pos = deck k ∘ (sheets p θ γ j).pos := by
  have hk : γ.addIndex k = (e.addIndex (n + k)).sequence := by
    rw [hγ]
    funext m
    have ht : ∀ (i : ℤ) (V : Window), (e.addIndex i).exitTime V = e.exitTime V := fun _ _ => rfl
    show ((e.addIndex n).exitRay (exhauster ⊤ m)).addIndex k =
      (e.addIndex (n + k)).exitRay (exhauster ⊤ m)
    unfold PlaneRay.exitRay
    rw [ht, ht]
    simp only [PlaneRay.absolute, PlaneRay.addIndex, Function.comp_def, PlaneRay.mk.injEq,
      and_true]
    funext s
    push_cast
    ring
  constructor
  · rw [hk]
    exact Lib.N29_1.logLine_I he _ _ _ _
  · funext t
    show deck j (Ray.logPath ⊤ (γ.addIndex k) t) = deck k (deck j (Ray.logPath ⊤ γ t))
    rw [hk, hγ, Lib.N29_1.logPath_sequence he, Lib.N29_1.logPath_sequence he]
    simp only [deck]
    push_cast
    ring

private lemma ae_ground_strip {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hpl : ∀ i, ∀ᵐ x ∂P, ∃ e : PlaneRay, ∃ n : ℤ,
      Lib.N29_1.TipProps e ∧ γ x i = (e.addIndex n).sequence) :
    ∀ᵐ x ∂P, ∃ b : Passage, StripData (sheets p (θ 0) (γ x 0).ground 0) b
      (sheets p (θ 0) (γ x 0).ground 1) := by
  have hσ := Lib.N29_2.seed_sigma_pos hp hk
  obtain ⟨F, hF⟩ := Lib.N29_1.exists_planeVersion_of_good hp hk
  have hn := Lib.N29_1.ae_no_sharedAny_of_all_contacts hp hk hg hF (n24_4 p hp).1
    (mul_pos hd.1 hσ) ((lt_div_iff₀ hσ).1 hd.2) (Lib.N29_1.ae_localRule_all_contacts hp hk hg)
  filter_upwards [Lib.N29_1.ae_isLine' hp hk hg, Lib.N29_2.ae_indexed_ordering hp hk hg hd, hn,
    hpl 0, hpl 1] with x hl hb hno h0 h1
  obtain ⟨e, n, he, hγ⟩ := h0
  obtain ⟨e', n', he', hγ'⟩ := h1
  have hs : StripData (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0)
      (sheets p (θ 0) (γ x 0) 1) := by
    refine ⟨hl 0 (θ 0) 0, hl 1 (θ 1) 0, hl 0 (θ 0) 1, ?_, hb, hno⟩
    funext t
    simp [sheets, Passage.logLine, deck, Function.comp]
  set k := (γ x 0).groundIndex
  have a0 := sheets_ground_pos (p := p) (θ := θ 0) he hγ k 0
  have a1 := sheets_ground_pos (p := p) (θ := θ 0) he hγ k 1
  have b0 := sheets_ground_pos (p := p) (θ := θ 1) he' hγ' k 0
  exact ⟨_, strip_move hs k a0.1 a0.2 b0.1 b0.2 a1.1 a1.2⟩

private lemma ae_sequence {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (i : Fin 2) :
    ∀ᵐ x ∂P, ∃ e : PlaneRay, ∃ n : ℤ,
      Lib.N29_1.TipProps e ∧ γ x i = (e.addIndex n).sequence := by
  have hsample := hg.2.2.2.1 i
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_pos (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Lib.N29_1.LogProps y.1 :=
    Lib.N29_1.ae_entrance_fst hp (Lib.N29_1.ae_logProps hp hk)
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1, hal] with x hx hx'
  obtain ⟨n, -, hn⟩ := hx'
  exact ⟨e x, n, hx.toTipProps, hn⟩

/-! ### Two lenses in one cell -/

private lemma mem_openTrace_between {A : Curve} {x y z : Sph} (h : A.precedes x y)
    (hz : z ∈ (A.between x y).trace) (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ (A.between x y).openTrace := by
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 : (A.between x y).run 0 = x := by
    have h1 : (A.between x y).start = A.run (A.firstTime {x}) := Lib.N1_1J.part_start _ _ _
    exact h1.trans (N17_2Step.firstTime_spec h.1).2
  have h1 : (A.between x y).run 1 = y := by
    have h2 : (A.between x y).finish = A.run (A.firstTime {y}) := Lib.N1_1J.part_finish _ _ _
    exact h2.trans (N17_2Step.firstTime_spec h.2.1).2
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
  · rintro rfl
    exact hx h0
  · rintro rfl
    exact hy h1

private lemma chart_image_half {l : Lens} (hl : l.valid) : l.chart '' half = l.room := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  apply Subset.antisymm hmaps.image_subset
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
  refine ⟨z, hz, ?_⟩
  obtain ⟨w', hw', h'⟩ := hmaps hz
  have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

private lemma pt_zero_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

private lemma pole_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

private lemma pt_zero_not_half : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = 0 := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1] at h2
  simp at h2

private lemma pole_not_half : pole ∉ half := OnePoint.infty_notMem_image_coe

/-- The two ends of a lens are the two pins of its cell. -/
private lemma lens_ends {a c : Passage} {U : Set ℂ} {x y : Sph} (he : Cell a c U x y)
    {l : Lens} (hl : l.incident a c) (hU : points l.dom = U) : l.entry = x ∧ l.exit = y := by
  obtain ⟨hv, -, hpa, hpc, -, -⟩ := hl
  obtain ⟨-, -, hxy, hax, hcx, hda, hdc, hfr⟩ := he
  have hroom : l.room = packed '' U := by
    change packed '' points l.dom = _
    rw [hU]
  have hbij := hv.2.2.2.1
  have key : ∀ q ∈ closure half, q ∉ half → l.chart q ∈ a.packedLine.trace →
      l.chart q ∈ c.packedLine.trace → l.chart q = x ∨ l.chart q = y := by
    intro q hq hqn hqa hqc
    have h1 : l.chart q ∈ closure l.room := hbij.mapsTo hq
    have h2 : l.chart q ∉ l.room := by
      intro h
      rw [← chart_image_half hv] at h
      obtain ⟨z, hz, e⟩ := h
      exact hqn (hbij.injOn (subset_closure hz) hq e ▸ hz)
    have h3 : l.chart q ∈ frontier (packed '' U) :=
      hroom ▸ ⟨h1, fun h => h2 (interior_subset h)⟩
    rw [hfr] at h3
    by_contra hne
    rw [not_or] at hne
    rcases h3 with h3 | h3
    · exact disjoint_left.1 hda (mem_openTrace_between hax h3 hne.1 hne.2) hqc
    · exact disjoint_left.1 hdc (mem_openTrace_between hcx h3 hne.1 hne.2) hqa
  have hent : l.entry = x ∨ l.entry = y :=
    key _ pt_zero_closure_half pt_zero_not_half hpa.1 hpc.1
  have hext : l.exit = x ∨ l.exit = y :=
    key _ pole_closure_half pole_not_half hpa.2.1 hpc.2.1
  have hne : l.entry ≠ l.exit := fun h => by
    have := hbij.injOn pt_zero_closure_half pole_closure_half h
    exact OnePoint.coe_ne_infty _ this
  rcases hent with h1 | h1 <;> rcases hext with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨h1, h2⟩
  · rw [h1, h2] at hpa
    have e : a.packedLine.firstTime {x} = a.packedLine.firstTime {y} :=
      le_antisymm hax.2.2 hpa.2.2
    have := congrArg a.packedLine.run e
    rw [(N17_2Step.firstTime_spec hax.1).2, (N17_2Step.firstTime_spec hax.2.1).2] at this
    exact absurd this hxy
  · exact absurd (h1.trans h2.symm) hne

/-! ### The chart -/

private lemma liftMap_diff {l : Lens} (hl : l.valid) :
    DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H ∧ MapsTo l.liftMap H (points l.dom) ∧
      SurjOn l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hb, -, hdf⟩, -, -, -, -⟩ := hl
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · exact (hdf z (hm z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro z hz w hw h
    have : (pt ∘ unpack ∘ l.chart) (pt z) = (pt ∘ unpack ∘ l.chart) (pt w) := congrArg pt h
    exact OnePoint.coe_injective (hb.injOn (hm z hz) (hm w hw) this)
  · intro z hz
    obtain ⟨u, hu, e⟩ := hb.mapsTo (hm z hz)
    exact (OnePoint.coe_injective e : u = l.liftMap z) ▸ hu
  · intro w hw
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    exact ⟨z, hz, OnePoint.coe_injective e⟩

private lemma chart_eq {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : ‖wl‖ = 1) (hnj : ‖wj‖ = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg (fun z : ℂ => ‖z‖) h''
    simp only [norm_mul, hnl, hnj, Complex.norm_real, mul_one] at this
    rw [Real.norm_of_nonneg ha.le] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

/-! ### The turn -/

private lemma preconnected_punctured (z : ℂ) :
    IsPreconnected {w : ℂ | w ∈ closure H \ {0} ∧ w ≠ z} := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hI : IsPreconnected (H \ {z}) := by
    set φ : ℂ → ℂ := fun w => (w.re : ℂ) + (Real.exp w.im : ℂ) * Complex.I with hφ
    have hφc : Continuous φ := by
      rw [hφ]
      fun_prop
    have hφi : Function.Injective φ := by
      intro u v h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [hφ, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add] at h1 h2
      exact Complex.ext h1 (Real.exp_injective h2)
    have hr : range φ = H := by
      ext w
      constructor
      · rintro ⟨u, rfl⟩
        show 0 < (φ u).im
        simp [hφ, Real.exp_pos, -Complex.ofReal_exp]
      · intro hw
        refine ⟨⟨w.re, Real.log w.im⟩, ?_⟩
        apply Complex.ext <;> simp [hφ, Real.exp_log hw, -Complex.ofReal_exp]
    have hs : (φ ⁻¹' {z}).Countable := (Set.subsingleton_singleton.preimage hφi).countable
    have hc : IsConnected (φ ⁻¹' {z})ᶜ :=
      (hs.isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isConnected
    have e : φ '' (φ ⁻¹' {z})ᶜ = H \ {z} := by
      rw [← preimage_compl, image_preimage_eq_inter_range, hr, inter_comm]
      rfl
    rw [← e]
    exact hc.isPreconnected.image _ hφc.continuousOn
  refine hI.subset_closure ?_ ?_
  · rintro w ⟨hw, hwz⟩
    refine ⟨⟨subset_closure hw, ?_⟩, hwz⟩
    intro h0
    have h1 : 0 < w.im := hw
    rw [show w = 0 from h0] at h1
    simp at h1
  · rintro w ⟨⟨hw, -⟩, hwz⟩
    have h1 : H ∩ {z}ᶜ ⊆ H \ {z} := subset_rfl
    have h2 : w ∈ closure H ∩ {z}ᶜ := ⟨hw, hwz⟩
    have h3 := isOpen_compl_singleton.closure_inter (s := H) h2
    exact closure_mono h1 h3

private lemma lifts_eq {L M : ℂ → ℂ → ℝ} {f : ℂ → ℂ}
    (hL : PairLift (closure H \ {0}) f L) (hM : PairLift (closure H \ {0}) f M)
    {x y : ℂ} (hx : x ∈ closure H \ {0}) (hy : y ∈ closure H \ {0}) (hxy : x ≠ y)
    (h0 : L x y = M x y) :
    ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w → L z w = M z w := by
  set D := closure H \ {0} with hD
  set d : ℂ → ℂ → ℝ := fun z w => L z w - M z w with hd
  have hsym : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → d z w = d w z := by
    intro z hz w hw h
    simp only [hd, (hL.2 z hz w hw h).2, (hM.2 z hz w hw h).2]
  have hdisc : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → ∃ n : ℤ, d z w = n * (2 * π) := by
    intro z hz w hw h
    have h1 := (hL.2 z hz w hw h).1
    have h2 := (hM.2 z hz w hw h).1
    have hc : cis (L z w) = cis (M z w) := by
      have hn : (‖(f w - f z) / (w - z)‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.2 h1.1)
      exact mul_left_cancel₀ hn (h1.2.symm.trans h2.2)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp only [hd]
    linarith
  have hcont : ∀ z ∈ D, ContinuousOn (d z) {w | w ∈ D ∧ w ≠ z} := by
    intro z hz
    have hmap : MapsTo (fun w => (z, w)) {w | w ∈ D ∧ w ≠ z} {q | q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ q.2} :=
      fun w hw => ⟨hz, hw.1, hw.2.symm⟩
    have hc : Continuous fun w : ℂ => (z, w) := by fun_prop
    exact (hL.1.comp hc.continuousOn hmap).sub (hM.1.comp hc.continuousOn hmap)
  have hconst : ∀ z ∈ D, ∀ v ∈ D, ∀ w ∈ D, v ≠ z → w ≠ z → d z v = d z w := by
    intro z hz v hv w hw hvz hwz
    have hS := preconnected_punctured z
    have himg : d z '' {w | w ∈ D ∧ w ≠ z} ⊆ range fun n : ℤ => (n : ℝ) * (2 * π) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ := hdisc z hz u hu.1 hu.2.symm
      exact ⟨n, hn.symm⟩
    have hpre : IsPreconnected (d z '' {w | w ∈ D ∧ w ≠ z}) := hS.image _ (hcont z hz)
    have htd : IsTotallyDisconnected (range fun n : ℤ => (n : ℝ) * (2 * π)) :=
      (countable_range _).isTotallyDisconnected
    exact htd _ himg hpre (mem_image_of_mem _ ⟨hv, hvz⟩) (mem_image_of_mem _ ⟨hw, hwz⟩)
  intro z hz w hw hzw
  have hfin : ({0, x, y, z, w} : Set ℂ).Finite := by simp
  have hinf : (range fun n : ℕ => ((n : ℝ) + 1 : ℂ) * Complex.I).Infinite := by
    refine infinite_range_of_injective fun n m h => ?_
    have := congrArg Complex.im h
    simpa using this
  obtain ⟨u, ⟨n, rfl⟩, hu⟩ := (hinf.diff hfin).nonempty
  set u : ℂ := ((n : ℝ) + 1 : ℂ) * Complex.I with hu'
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu
  have huD : u ∈ D := by
    refine ⟨subset_closure (show 0 < u.im from ?_), hu.1⟩
    simp [hu']
    positivity
  obtain ⟨-, hux, huy, huz, huw⟩ := hu
  have h1 : d x y = d x u := hconst x hx y hy u huD (Ne.symm hxy) hux
  have h2 : d u x = d u z := hconst u huD x hx z hz (Ne.symm hux) (Ne.symm huz)
  have h3 : d z u = d z w := hconst z hz u huD w hw huz (Ne.symm hzw)
  have h4 : d z w = 0 := by
    rw [← h3, hsym z hz u huD (Ne.symm huz), ← h2, hsym u huD x hx hux, ← h1]
    simp only [hd, h0, sub_self]
  simp only [hd] at h4
  linarith

/-! ### Two incident lenses on one domain -/

private lemma two_banks {a c : Passage} {U : Set ℂ} {x y : Sph} (he : Cell a c U x y)
    {l : Lens} (hl : l.incident a c) (hU : points l.dom = U) :
    bank l.chart .right = (a.packedLine.between x y).openTrace ∧
      bank l.chart .left = (c.packedLine.between x y).openTrace := by
  obtain ⟨h0, h1⟩ := lens_ends he hl hU
  obtain ⟨-, -, -, -, hR, hL⟩ := hl
  rw [h0, h1] at hR hL
  exact ⟨hR.symm, hL.symm⟩

private lemma right_mark {a c : Passage} {U : Set ℂ} {x y : Sph} (he : Cell a c U x y)
    (ha : a.line) {l : Lens} (hl : l.incident a c) (hU : points l.dom = U) :
    ∃ s t : ℝ, s < t ∧ ∃ u ∈ Side.ray .right, ∃ v ∈ Side.ray .right,
      u ≠ v ∧ l.liftMap u = a.pos s ∧ l.liftMap v = a.pos t := by
  have hp := properLine_of_line ha
  have hbank := (two_banks he hl hU).1
  obtain ⟨-, -, hxy, hax, -, -, -, -⟩ := he
  have hx1 := hax.1
  have hy1 := hax.2.1
  rw [trace_line a hp] at hx1 hy1
  obtain ⟨_, ⟨v1, hv1, rfl⟩, ex⟩ := hx1
  obtain ⟨_, ⟨v2, hv2, rfl⟩, ey⟩ := hy1
  have h12 : v1 < v2 := by
    have h := hax
    rw [← ex, ← ey] at h
    refine lt_of_le_of_ne ((precedes_line a hp hv1 hv2).1 h) fun e => hxy ?_
    rw [← ex, ← ey, e]
  have key : ∀ w ∈ Ioo v1 v2, ∃ u ∈ Side.ray .right,
      l.liftMap u = a.pos (Real.log (w / (1 - w))) := by
    intro w hw
    have hw0 : 0 < w := lt_of_le_of_lt hv1.1 hw.1
    have hw1 : w < 1 := lt_of_lt_of_le hw.2 hv2.2
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
    have hmem : pt (phi a.pos w) ∈ (a.packedLine.between x y).trace := by
      rw [Lib.N15_1.trace_between_iff hax]
      have htr : pt (phi a.pos w) ∈ a.packedLine.trace := by
        rw [trace_line a hp]
        exact mem_image_of_mem _ (mem_image_of_mem _ hwI)
      have h1 : a.packedLine.precedes x (pt (phi a.pos w)) := by
        rw [← ex]
        exact (precedes_line a hp hv1 hwI).2 hw.1.le
      have h2 : a.packedLine.precedes (pt (phi a.pos w)) y := by
        rw [← ey]
        exact (precedes_line a hp hwI hv2).2 hw.2.le
      exact ⟨_, ⟨h1.2.2, h2.2.2⟩, (N17_2Step.firstTime_spec htr).2⟩
    have hne1 : pt (phi a.pos w) ≠ x := fun h => hw.1.ne' <| by
      rw [← ex] at h
      exact injOn_phi hp hwI hv1 (OnePoint.coe_injective h)
    have hne2 : pt (phi a.pos w) ≠ y := fun h => hw.2.ne <| by
      rw [← ey] at h
      exact injOn_phi hp hwI hv2 (OnePoint.coe_injective h)
    have hopen := mem_openTrace_between hax hmem hne1 hne2
    rw [← hbank] at hopen
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hopen
    refine ⟨u, hu, ?_⟩
    change unpack (l.chart (pt u)) = _
    rw [show l.chart (pt (u : ℂ)) = pt (phi a.pos w) from e]
    have hphi : pt (phi a.pos w) = packed (a.pos (Real.log (w / (1 - w)))) := by
      rw [phi_of_mem _ ⟨hw0, hw1⟩, packed_eq]
      rfl
    rw [hphi, unpack_packed]
  set w₁ := v1 + (v2 - v1) / 3 with hw₁
  set w₂ := v1 + 2 * (v2 - v1) / 3 with hw₂
  have m1 : w₁ ∈ Ioo v1 v2 := ⟨by rw [hw₁]; linarith, by rw [hw₁]; linarith⟩
  have m2 : w₂ ∈ Ioo v1 v2 := ⟨by rw [hw₂]; linarith, by rw [hw₂]; linarith⟩
  have h12' : w₁ < w₂ := by rw [hw₁, hw₂]; linarith
  have hb : ∀ w ∈ Ioo v1 v2, 0 < w ∧ 0 < 1 - w := fun w hw =>
    ⟨lt_of_le_of_lt hv1.1 hw.1, sub_pos.2 (lt_of_lt_of_le hw.2 hv2.2)⟩
  have hst : Real.log (w₁ / (1 - w₁)) < Real.log (w₂ / (1 - w₂)) := by
    refine Real.log_lt_log (div_pos (hb _ m1).1 (hb _ m1).2) ?_
    rw [div_lt_div_iff₀ (hb _ m1).2 (hb _ m2).2]
    nlinarith
  obtain ⟨u, hu, eu⟩ := key _ m1
  obtain ⟨v, hv, ev⟩ := key _ m2
  refine ⟨_, _, hst, u, hu, v, hv, ?_, eu, ev⟩
  rintro rfl
  exact hst.ne (ha.2.2.1 (eu.symm.trans ev))

theorem lens_unique {a b c : Passage} (hs : StripData a b c) {l j : Lens}
    (hl : l.incident a c) (hj : j.incident a c)
    (hlc : l.agrees a .right) (hjc : j.agrees a .right)
    (hls : l.scaled) (hjs : j.scaled)
    (hi : sInf {i | planeList i ∈ l.physical} = sInf {i | planeList i ∈ j.physical})
    (hne : {i | planeList i ∈ l.physical}.Nonempty)
    (hne' : {i | planeList i ∈ j.physical}.Nonempty) :
    EqOn l.chart j.chart (closure half) ∧
      ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w → l.turn z w = j.turn z w := by
  have ho := pinOrder hs
  have hinj := (projection hs).1.injOn
  have hlv := hl.1
  have hjv := hj.1
  set n := sInf {i | planeList i ∈ l.physical} with hn
  -- the two domains
  have hln : planeList n ∈ l.physical := Nat.sInf_mem hne
  have hjn : planeList n ∈ j.physical := by
    rw [hi]
    exact Nat.sInf_mem hne'
  have hdom : points l.dom = points j.dom := by
    obtain ⟨z1, hz1, e1⟩ := hln
    obtain ⟨z2, hz2, e2⟩ := hjn
    obtain ⟨w1, hw1, h1⟩ := hl.2.1
    obtain ⟨w2, hw2, h2⟩ := hj.2.1
    rw [h1] at hz1
    rw [h2] at hz2
    have hz : z1 = z2 :=
      hinj (connectedComponentIn_subset _ _ hz1) (connectedComponentIn_subset _ _ hz2)
        (e1.trans e2.symm)
    rw [h1, h2, connectedComponentIn_eq hz1, connectedComponentIn_eq hz2, hz]
  obtain ⟨x, y, hc⟩ := (cells hs ho).1 _ hl.2.1
  have el := lens_ends hc hl rfl
  have ej := lens_ends hc hj hdom.symm
  have bl := two_banks hc hl rfl
  have bj := two_banks hc hj hdom.symm
  -- the two marked points of modulus one
  have hls' : ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList n := hls
  have hjs' : ∃ z ∈ H, ‖z‖ = 1 ∧ j.project z = planeList n := by
    rw [hi]
    exact hjs
  obtain ⟨zl, hzl, nl, pl⟩ := hls'
  obtain ⟨zj, hzj, nj, pj⟩ := hjs'
  have hsub : ∀ {m : Lens}, m.valid → points m.dom = points l.dom →
      ∀ z ∈ H, m.liftMap z ∈ a.gapRegion c := by
    intro m hm hd z hz
    have h := (liftMap_diff hm).2.2.1 hz
    rw [hd] at h
    obtain ⟨w, -, e⟩ := hl.2.1
    rw [e] at h
    exact connectedComponentIn_subset _ _ h
  have hmark : l.liftMap zl = j.liftMap zj :=
    hinj (hsub hlv rfl zl hzl) (hsub hjv hdom.symm zj hzj) (pl.trans pj.symm)
  have hch : EqOn l.chart j.chart (closure half) :=
    chart_eq hlv hjv hdom (el.1.trans ej.1.symm) (el.2.trans ej.2.symm)
      (bl.1.trans bj.1.symm) (bl.2.trans bj.2.symm) hzl hzj nl nj hmark
  refine ⟨hch, ?_⟩
  have hlift : EqOn l.liftMap j.liftMap (closure H) := by
    intro z hz
    have h : pt z ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    change unpack (l.chart (pt z)) = unpack (j.chart (pt z))
    rw [hch h]
  have hM : PairLift (closure H \ {0}) l.liftMap j.turn := by
    refine ⟨hjv.2.2.2.2.1, fun z hz w hw h => ?_⟩
    rw [hlift hz.1, hlift hw.1]
    exact hjv.2.2.2.2.2 z hz w hw h
  obtain ⟨s, t, hst, u, hu, v, hv, huv, eu, ev⟩ := right_mark hc hs.1 hl rfl
  have hreal : ∀ q ∈ Side.ray .right, ((q : ℝ) : ℂ) ∈ closure H \ {0} := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have h : 0 < 1 * q := hq
      simpa using h
    refine ⟨?_, ?_⟩
    · show (q : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · show (q : ℂ) ≠ 0
      exact_mod_cast hq0.ne'
  have huH := hreal u hu
  have hvH := hreal v hv
  have hI : ∀ r, r ∈ a.I := fun r => by
    rw [hs.1.1]
    exact mem_univ _
  have h1 := hlc s (hI s) t (hI t) hst u hu v hv eu ev
  have h2 := hjc s (hI s) t (hI t) hst u hu v hv (by rw [← hlift huH.1]; exact eu)
    (by rw [← hlift hvH.1]; exact ev)
  exact lifts_eq hlv.2.2.2.2 hM huH hvH (by exact_mod_cast huv) (by linarith)

private lemma physical_nonempty {l : Lens} (hl : l.valid) :
    {i | planeList i ∈ l.physical}.Nonempty := by
  have hdense : DenseRange planeList :=
    Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
      ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  have hop : IsOpen (points l.dom) := l.dom.2
  have hne : (points l.dom).Nonempty := by
    obtain ⟨-, hdom, -⟩ := hl.1
    exact hdom.2.nonempty.of_image
  have h1 : IsOpen l.physical := Complex.isOpenMap_exp _ hop
  obtain ⟨i, hi⟩ := hdense.exists_mem_open h1 (hne.image _)
  exact ⟨i, hi⟩

theorem chart_unique {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) (i : ℕ) :
    ∀ᵐ x ∂P, ∀ l j : Lens, Tag p (θ 0) (γ x 0).ground i l →
      Tag p (θ 0) (γ x 0).ground i j →
      EqOn l.chart j.chart (closure half) ∧
      ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w → l.turn z w = j.turn z w := by
  filter_upwards [ae_ground_strip hp hk hg hd (ae_sequence hp hk hg)] with x hx l j hl hj
  obtain ⟨b, hs⟩ := hx
  exact lens_unique hs hl.1.1 hj.1.1 hl.1.2.1 hj.1.2.1 hl.2.1 hj.2.1
    (hl.2.2.trans hj.2.2.symm) (physical_nonempty hl.1.1.1) (physical_nonempty hj.1.1.1)

end IGBlueprint.Lib.N29_8
