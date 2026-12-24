import IGBlueprint.Lib.PrintedP8dCharts
import IGBlueprint.Lib.PrintedP8dArg

/-!
# The two contact rules for the conic lines: two seed flows

The seed flows of the disc seeds are paths. Two seed flows of two discs keep the contact rule, also
when the logarithms of the two discs differ by whole turns at the contact (lemma R4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.PrintedP8d

/-- Almost surely all seed rays are fine. -/
theorem diskSeeds_fine {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)}
    (H : DiskSeeds J b p φ h V z Λ Y) :
    ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ i, Fine (around (V L) (z L i)) (raysOf (Y L w) i) := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok b.U
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  have f := H.family L hL
  have : IsProbabilityMeasure (Λ L) := f.2.2.1
  have h0 : ∀ᵐ w ∂J, ∀ i, Fine (around (V L) (z L i)) (raysOf (Y L w) i) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N26_1Fin.flow_good p.q f.1) f.1.2 f.2.1
      (f.2.2.2.2.1 i)
    exact ae_of_ae_map (H.measurable L).aemeasurable ((H.ac L hL).ae_le h1)
  exact h0.mono fun _ h _ => h

/-- The seed flows are paths. -/
theorem diskSeeds_isPath {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (_hp : p.good) (_hk : p.q < 4)
    (H : DiskSeeds J b p φ h V z Λ Y) :
    ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ (i : ℕ) (n : ℤ),
      IsPath (seedLine p.q φ (z L i) (Y L w) i n) :=
  (diskSeeds_fine H).mono fun _ h L hL i _ => (h L hL i).isPath

/-- A sheet whose logarithm is `m` turns above has the field lowered by `m * 2πA`. -/
theorem field_turn {l l' : Sheet} {B U : Window} (hl : l.over B) (hl' : l'.over B) (m : ℤ)
    (hlog : ∀ w ∈ points B, l'.log w = deck m (l.log w)) (p : Seed) (h : Fld U) :
    l'.field B p h = shift (l.field B p h) (-(m * (fullTurn * p.A))) := by
  have hf : LocallyIntegrableOn (l.insertion p) (points B) :=
    (continuousOn_insertion hl p).locallyIntegrableOn B.isOpen.measurableSet
  have hf' : LocallyIntegrableOn (l'.insertion p) (points B) :=
    (continuousOn_insertion hl' p).locallyIntegrableOn B.isOpen.measurableSet
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  rw [IGBlueprint.Lib.N25_2Pin.shift_apply]
  show restrictField B h φ + regular B (l'.insertion p) φ
    = restrictField B h φ + regular B (l.insertion p) φ + -(m * (fullTurn * p.A)) * mass φ
  have hc : LocallyIntegrableOn (fun _ : ℂ => -(m * (fullTurn * p.A))) (points B) :=
    continuousOn_const.locallyIntegrableOn B.isOpen.measurableSet
  have e : (fun w => l'.insertion p w * φ w)
      = fun w => l.insertion p w * φ w + -(m * (fullTurn * p.A)) * φ w := by
    funext w
    by_cases hw : w ∈ points B
    · have e1 : l'.insertion p w = l.insertion p w + -(m * (fullTurn * p.A)) := by
        unfold Sheet.insertion
        rw [hlog w hw]
        simp [deck]
        ring
      rw [e1]; ring
    · have : (φ : ℂ → ℝ) w = 0 :=
        image_eq_zero_of_notMem_tsupport fun hh => hw (φ.tsupport_subset hh)
      simp [this]
  have i1 : Integrable fun w => l.insertion p w * φ w := by
    have := φ.integrable_smul (μ := volume) hf
    simpa only [smul_eq_mul, mul_comm] using this
  have i2 : Integrable fun w => -(m * (fullTurn * p.A)) * φ w :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  rw [IGBlueprint.Lib.N25_2.regular_apply hf, IGBlueprint.Lib.N25_2.regular_apply hf', e, integral_add i1 i2, integral_const_mul]
  unfold mass
  ring

/-- Two continuous logarithms of `w` on a disc which differ by `m` turns at one point differ so
everywhere. -/
theorem log_turn {l l' : Sheet} {q : ℂ} {ρ : ℝ} (hl : l.over (ballWin q ρ))
    (hl' : l'.over (ballWin q ρ)) (hz : l.z = 0) (hz' : l'.z = 0) {x : ℂ}
    (hx : x ∈ Metric.ball q ρ) (m : ℤ) (hm : l'.log x = deck m (l.log x)) :
    ∀ w ∈ points (ballWin q ρ), l'.log w = deck m (l.log w) := by
  have e : points (ballWin q ρ) = Metric.ball q ρ := points_ball _ _
  set g : ℂ → ℝ := fun w => (l'.log w - l.log w).im / (2 * π) with hg
  have hcont : ContinuousOn g (Metric.ball q ρ) := by
    rw [← e]
    exact ((Complex.continuous_im.comp_continuousOn
      (hl'.1.continuousOn.sub hl.1.continuousOn)).div_const _)
  have hint : ∀ w ∈ Metric.ball q ρ, ∃ n : ℤ, l'.log w - l.log w = n * (2 * π * Complex.I) := by
    intro w hw
    rw [← e] at hw
    have h1 := hl'.2 w hw
    have h2 := hl.2 w hw
    rw [hz', sub_zero] at h1
    rw [hz, sub_zero] at h2
    exact Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_sub, h1, h2, div_self]
      rw [← h2]; exact Complex.exp_ne_zero _)
  have hgn : ∀ w ∈ Metric.ball q ρ, ∀ n : ℤ,
      l'.log w - l.log w = n * (2 * π * Complex.I) → g w = n := by
    intro w _ n hn
    simp only [hg, hn]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  have hxm : l'.log x - l.log x = m * (2 * π * Complex.I) := by
    rw [hm]; simp [deck, fullTurn]; ring
  have hconst : ∀ w ∈ Metric.ball q ρ, g w = m := by
    intro w hw
    by_contra hne
    obtain ⟨n, hn⟩ := hint w hw
    have hgw := hgn w hw n hn
    have hgx := hgn x hx m hxm
    have hpre : IsPreconnected (Metric.ball q ρ) := (convex_ball q ρ).isPreconnected
    have hnm : n ≠ m := fun h => hne (by rw [hgw, h])
    have hhalf : ∀ k : ℤ, (k : ℝ) ≠ m + 1 / 2 ∧ (k : ℝ) ≠ m - 1 / 2 := by
      intro k
      constructor
      · intro h
        have : (2 * k : ℤ) = 2 * m + 1 := by
          have h' : ((2 * k : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        omega
      · intro h
        have : (2 * k : ℤ) = 2 * m - 1 := by
          have h' : ((2 * k : ℤ) : ℝ) = ((2 * m - 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        omega
    rcases lt_or_gt_of_ne hnm with h | h
    · have h1 : (n : ℝ) ≤ m - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
      have hmem : (m : ℝ) - 1 / 2 ∈ Icc (g w) (g x) := by
        rw [hgw, hgx]; constructor <;> linarith
      obtain ⟨y, hy, hgy⟩ := hpre.intermediate_value hw hx hcont hmem
      obtain ⟨k, hk⟩ := hint y hy
      exact (hhalf k).2 ((hgn y hy k hk).symm.trans hgy)
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt h
      have hmem : (m : ℝ) + 1 / 2 ∈ Icc (g x) (g w) := by
        rw [hgw, hgx]; constructor <;> linarith
      obtain ⟨y, hy, hgy⟩ := hpre.intermediate_value hx hw hcont hmem
      obtain ⟨k, hk⟩ := hint y hy
      exact (hhalf k).1 ((hgn y hy k hk).symm.trans hgy)
  intro w hw
  rw [e] at hw
  obtain ⟨n, hn⟩ := hint w hw
  have hnm : (n : ℝ) = m := (hgn w hw n hn).symm.trans (hconst w hw)
  have : n = m := by exact_mod_cast hnm
  have h2 : l'.log w = l.log w + m * (2 * π * Complex.I) := by
    rw [← this, ← hn]; ring
  rw [h2]; simp [deck, fullTurn]; ring

/-- **R4.** Two seed flows on one space, of the angles `φ` and `φ'` and the discs `L` and `L'`. At
a fresh contact where the logarithm of `L'` is `m` turns above that of `L`, the field of `L'` is
that of `L` minus `m * (r - period)`; with its height lowered by the same number, the first line
keeps the contact rule with the second. -/
theorem diskSeeds_rule {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ φ' : ℝ} {h : W → Fld b.U} {V V' : Lab → Window} {z z' : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Λ' : ∀ L, Measure (Std (V' L))}
    {Y : ∀ L, W → Std (V L)} {Y' : ∀ L, W → Std (V' L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (H : DiskSeeds J b p φ h V z Λ Y) (H' : DiskSeeds J b p φ' h V' z' Λ' Y') :
    ∀ᵐ w ∂J, ∀ L L' : Lab, L.ok b.U → L'.ok b.U → ∀ (i j : ℕ) (m : ℤ) (s t : ℝ),
      let c := seedLine p.q φ (z L i) (Y L w) i 0
      let d := seedLine p.q φ' (z' L' j) (Y' L' w) j 0
      c.freshAt d s t → c.pos s ∈ points L.win → c.pos s ∈ points L'.win →
        L'.sh.log (c.pos s) = deck m (L.sh.log (c.pos s)) →
          Meet p.q { c with offset := c.offset - m * (p.r - period p.q) } d s t := by
  classical
  have := H.prob
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have key : ∀ L L' : Lab, L.ok b.U → L'.ok b.U →
      ∀ᵐ w ∂J, ∀ (i j : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N N' m : ℤ), 0 < (ρ : ℝ) →
        ballWin (ratC q) ρ ≤ L.win → ballWin (ratC q) ρ ≤ L'.win →
        z L i ∉ Metric.ball (ratC q) ρ → z' L' j ∉ Metric.ball (ratC q) ρ →
        (∀ x ∈ points (ballWin (ratC q) ρ), L'.sh.log x = deck m (L.sh.log x)) →
        ∀ (s t : ℝ),
          let c := seedLine p.q φ (z L i) (Y L w) i 0
          let d := seedLine p.q φ' (z' L' j) (Y' L' w) j 0
          c.freshAt d s t → c.pos s ∈ points (ballWin (ratC q) ρ) →
            (discSheet (z L i) (ratC q) N).marked (V L) (raysOf (Y L w) i) s 0 →
            (discSheet (z' L' j) (ratC q) N').marked (V' L') (raysOf (Y' L' w) j) t 0 →
              Meet p.q { c with offset := c.offset - m * (p.r - period p.q) } d s t := by
    intro L L' hL hL'
    simp only [ae_all_iff]
    intro i j q ρ N N' m h1 h2 h2' h3 h3' hlog
    set B := ballWin (ratC q) ρ with hBd
    obtain ⟨-, -, hLV⟩ := H.disc L hL
    obtain ⟨g1, g2, hLV'⟩ := H'.disc L' hL'
    have f := H.family L hL
    have f' := H'.family L' hL'
    have hBV : B ≤ V L := h2.trans hLV
    have hBV' : B ≤ V' L' := h2'.trans hLV'
    have hovL : L.sh.over B := over_mono h2 hL.over
    have hovL' : L'.sh.over B := over_mono h2' hL'.over
    have hj : (discSheet (z L i) (ratC q) N).over B := discSheet_over h1 h3 N
    have hj' : (discSheet (z' L' j) (ratC q) N').over B := discSheet_over h1 h3' N'
    set dd : ℝ := m * (p.r - period p.q) with hdd
    have hm : Measurable fun w => (Y L w, Y' L' w) := (H.measurable L).prodMk (H'.measurable L')
    have hR1 : (J.map fun w => (Y L w, Y' L' w)).map Prod.fst ≪ Λ L := by
      rw [Measure.map_map measurable_fst hm]; exact H.ac L hL
    have hR2 : (J.map fun w => (Y L w, Y' L' w)).map Prod.snd ≪ Λ' L' := by
      rw [Measure.map_map measurable_snd hm]; exact H'.ac L' hL'
    have hq := flows_rule hk' g1 g2 f f' hR1 hR2 hBV hBV' (j1 := discSheet (z L i) (ratC q) N)
      (j2 := discSheet (z' L' j) (ratC q) N') (i1 := i) (i2 := j) rfl hj rfl hj' dd
    have h4 := ae_of_ae_map hm.aemeasurable hq
    filter_upwards [h4, H.field L hL, H'.field L' hL'] with w hw hfield hfield'
    intro s t hcd hpos hmk hmk'
    set c := seedLine p.q φ (z L i) (Y L w) i 0 with hc
    have e1 : restrictField B (Y L w).1 = L.sh.field B p (h w) := by
      have e := congrArg (restrictField B) hfield
      rw [restrict_field h2 hL.le hL.over] at e
      exact (restrict_restrict h2 hLV _).symm.trans e
    have e2 : restrictField B (Y' L' w).1 = L'.sh.field B p (h w) := by
      have e := congrArg (restrictField B) hfield'
      rw [restrict_field h2' hL'.le hL'.over] at e
      exact (restrict_restrict h2' hLV' _).symm.trans e
    have hA : fullTurn * p.A = p.r - period p.q := by
      have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
      have hper : period p.q = fullTurn * p.σ := by
        unfold period fullTurn Seed.σ; rfl
      rw [hper]; unfold Seed.A; rw [mul_sub, mul_div_cancel₀ _ hft]
    have e3 : restrictField B (Y L w).1 = shift (restrictField B (Y' L' w).1) dd := by
      rw [e1, e2, field_turn hovL hovL' m hlog p (h w), IGBlueprint.Lib.N25_2Pin.shift_shift, hA, ← hdd,
        neg_add_cancel, IGBlueprint.Lib.N25_2Pin.shift_zero]
    have LR := hw e3 0 0 s t hcd hpos hmk hmk'
    have M1 := Arg.meet_raised (Arg.meet_of_localRule LR) (-dd)
    have e4 : ∀ a : Passage, Arg.raised { a with offset := a.offset + dd } (-dd) = a := fun a => by
      obtain ⟨I, pos, arg, off⟩ := a
      simp only [Arg.raised, add_neg_cancel_right]
    rw [e4] at M1
    have e5 : Arg.raised c (-dd) = { c with offset := c.offset - dd } := by
      simp only [Arg.raised, sub_eq_add_neg]
    rw [← e5]
    exact M1
  have key' : ∀ᵐ w ∂J, ∀ L L' : Lab, L.ok b.U → L'.ok b.U →
      ∀ (i j : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N N' m : ℤ), 0 < (ρ : ℝ) →
        ballWin (ratC q) ρ ≤ L.win → ballWin (ratC q) ρ ≤ L'.win →
        z L i ∉ Metric.ball (ratC q) ρ → z' L' j ∉ Metric.ball (ratC q) ρ →
        (∀ x ∈ points (ballWin (ratC q) ρ), L'.sh.log x = deck m (L.sh.log x)) →
        ∀ (s t : ℝ),
          let c := seedLine p.q φ (z L i) (Y L w) i 0
          let d := seedLine p.q φ' (z' L' j) (Y' L' w) j 0
          c.freshAt d s t → c.pos s ∈ points (ballWin (ratC q) ρ) →
            (discSheet (z L i) (ratC q) N).marked (V L) (raysOf (Y L w) i) s 0 →
            (discSheet (z' L' j) (ratC q) N').marked (V' L') (raysOf (Y' L' w) j) t 0 →
              Meet p.q { c with offset := c.offset - m * (p.r - period p.q) } d s t := by
    refine ae_all_iff.2 fun L => ae_all_iff.2 fun L' => ?_
    by_cases hL : L.ok b.U
    swap
    · exact ae_of_all _ fun _ h => absurd h hL
    by_cases hL' : L'.ok b.U
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hL'
    exact (key L L' hL hL').mono fun w hw _ _ => hw
  filter_upwards [key', diskSeeds_fine H, diskSeeds_fine H'] with w hw hf hf' L L' hL hL' i j m s t
    c d hcd hx hx' hlogx
  have hs : s ∈ c.I := hcd.1.2.1.1
  have ht : t ∈ d.I := hcd.2.1.2.1.1
  have hne : c.pos s ≠ z L i := (hf L hL i).ray_ne hs p.q φ
  have hne' : c.pos s ≠ z' L' j := by
    rw [hcd.2.2]; exact (hf' L' hL' j).ray_ne ht p.q φ'
  obtain ⟨q, ρ, hρ1, hq1, hq2, hq3⟩ := exists_ratball
    ((L.win.isOpen.inter L'.win.isOpen).inter (isOpen_compl_singleton (x := z' L' j)))
    ⟨⟨hx, hx'⟩, hne'⟩ hne
  have hsub : points (ballWin (ratC q) ρ) = Metric.ball (ratC q) ρ := points_ball _ _
  have b1 : ballWin (ratC q) ρ ≤ L.win := fun v hv => by
    have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
    rw [hsub] at hv'; exact (hq1 hv').1.1
  have b2 : ballWin (ratC q) ρ ≤ L'.win := fun v hv => by
    have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
    rw [hsub] at hv'; exact (hq1 hv').1.2
  have b3 : z' L' j ∉ Metric.ball (ratC q) ρ := fun hv => (hq1 hv).2 rfl
  have hmem : c.pos s ∈ points (ballWin (ratC q) ρ) := by rw [hsub]; exact hq3
  obtain ⟨N, hN⟩ := exists_marked hρ1 hq2 (hf L hL i) hs (by
    rw [(hf L hL i).ray_atPoint hs p.q φ]; exact hmem) 0
  have hmem' : d.pos t ∈ points (ballWin (ratC q) ρ) := by rw [← hcd.2.2]; exact hmem
  obtain ⟨N', hN'⟩ := exists_marked hρ1 b3 (hf' L' hL' j) ht (by
    rw [(hf' L' hL' j).ray_atPoint ht p.q φ']; exact hmem') 0
  have hlog := log_turn (over_mono b1 hL.over) (over_mono b2 hL'.over) rfl rfl hq3 m hlogx
  exact hw L L' hL hL' i j q ρ N N' m hρ1 b1 b2 hq2 b3 hlog s t hcd hmem hN hN'

end IGBlueprint.PrintedIV.P8d
