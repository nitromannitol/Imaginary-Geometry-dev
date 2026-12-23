import IGBlueprint.Lib.N34_4PocketRoom
import IGBlueprint.Lib.N34_3_PocketArg
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N9_4CutLocal
import IGBlueprint.Lib.N7_4AmbientGeom

/-! Node 34.4: the turn of the lens between the second ray and the first ray one sheet up is the turn of
the lens of the first ray plus the turn of the pocket. Both lenses read the upper wall on their left bank
with the same constant, and the argument of the pocket chart vanishes on its base. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The chart of a left pocket of a chord from `0` to `∞` maps the closed half-plane without `0` into
itself, and the left ray into the left ray. -/
theorem pocket_coord {c : Curve} (hc : c.Simple) (hch : halfChord c) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .left) :
    (∀ z ∈ closure H \ {(0:ℂ)}, p.chart (pt z) = pt (localCoord p.chart z) ∧
      localCoord p.chart z ∈ closure H \ {(0:ℂ)}) ∧
    MapsTo (localCoord p.chart) H H ∧ DifferentiableOn ℂ (localCoord p.chart) H ∧
    ∀ x : ℝ, x < 0 → (localCoord p.chart x).im = 0 ∧ (localCoord p.chart x).re < 0 := by
  obtain ⟨h0, h01, h1, ⟨v, -, hV⟩, hps, hbase, -, harc, -, -⟩ := hp
  have hpH : points p.dom ⊆ H := by
    rw [hV]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hU : pole ∉ onSphere p.dom := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hpm : MapsTo p.chart (closure half) (closure half) :=
    N17_2Comp.chart_mapsTo hps (image_mono hpH)
  have him : ∀ z : ℂ, z ∈ closure H ↔ 0 ≤ z.im := fun z => by
    rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
    rfl
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    image_closure_subset_closure_image (s := H) OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hin : ∀ z ∈ H, p.chart (pt z) = pt (localCoord p.chart z) ∧ localCoord p.chart z ∈ H := by
    intro z hz
    have e := N17_2Chart.chart_pt hU hps hz
    obtain ⟨w, hw, e'⟩ := hps.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
    have : w = localCoord p.chart z := OnePoint.coe_injective (e'.trans e)
    exact ⟨e, this ▸ hpH hw⟩
  have hneg : ∀ x : ℝ, x < 0 → ∃ y : ℝ, y < 0 ∧ p.chart (pt x) = pt (y:ℂ) := by
    intro x hx
    have h2 : p.chart (realPt x) ∈ p.base := by
      refine mem_image_of_mem _ ⟨x, ?_, rfl⟩
      rw [hs]
      change 0 < (-1:ℝ) * x
      linarith
    obtain ⟨y, hy, e⟩ := hbase h2
    rw [hs] at hy
    have : 0 < (-1:ℝ) * y := hy
    exact ⟨y, by linarith, e.symm⟩
  have hpos : ∀ x : ℝ, 0 < x → p.chart (pt x) ≠ pole ∧ p.chart (pt x) ≠ pt 0 := by
    intro x hx
    have h2 : p.chart (realPt x) ∈ (p.arc c).openTrace := by
      rw [← harc]
      refine mem_image_of_mem _ ⟨x, ?_, rfl⟩
      rw [hs]
      change 0 < (1:ℝ) * x
      linarith
    change p.chart (realPt x) ∈ (c.part p.first p.last).openTrace at h2
    rw [N15_1.openTrace_part' hc h0 h01 h1] at h2
    obtain ⟨t, ht, e⟩ := h2
    have ht0 : 0 < t := h0.trans_lt ht.1
    have ht1 : t < 1 := ht.2.trans_le h1
    have hI : t ∈ unitInterval := ⟨ht0.le, ht1.le⟩
    change p.chart (realPt x) ≠ pole ∧ p.chart (realPt x) ≠ pt 0
    rw [← e]
    constructor
    · intro h3
      exact ht1.ne (hc hI unitInterval.one_mem (h3.trans hch.2.1.symm))
    · intro h3
      exact ht0.ne' (hc hI unitInterval.zero_mem (h3.trans hch.1.symm))
  have hall : ∀ z ∈ closure H \ {(0:ℂ)}, p.chart (pt z) ≠ pole ∧ p.chart (pt z) ≠ pt 0 := by
    rintro z ⟨hz, hz0⟩
    rcases ((him z).1 hz).lt_or_eq with h2 | h2
    · obtain ⟨e, hw⟩ := hin z h2
      rw [e]
      refine ⟨OnePoint.coe_ne_infty _, fun h3 => ?_⟩
      have h4 : localCoord p.chart z = 0 := OnePoint.coe_injective h3
      rw [h4] at hw
      exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hw)
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
      have hr0 : z.re ≠ 0 := fun h3 => hz0 (by rw [hzr, h3]; simp)
      rcases lt_or_gt_of_ne hr0 with h3 | h3
      · obtain ⟨y, hy, e⟩ := hneg _ h3
        rw [hzr, e]
        refine ⟨OnePoint.coe_ne_infty _, fun h4 => ?_⟩
        have h5 : (y:ℂ) = 0 := OnePoint.coe_injective h4
        exact hy.ne (by exact_mod_cast h5)
      · rw [hzr]
        exact hpos _ h3
  refine ⟨fun z hz => ?_, fun z hz => (hin z hz).2, ?_, fun x hx => ?_⟩
  · have e : p.chart (pt z) = pt (localCoord p.chart z) :=
      (N17_2Chart.pt_value (hall z hz).1).symm
    refine ⟨e, ?_, fun h2 => ?_⟩
    · have h2 := hpm (hcl z hz.1)
      rw [e] at h2
      exact (him _).2 (N9_4.pt_mem_closure_half.1 h2)
    · have h3 : localCoord p.chart z = 0 := h2
      exact (hall z hz).2 (by rw [e, h3])
  · intro z hz
    exact (hps.1.1.1.2.2.2.2 z (mem_image_of_mem pt hz)
      (N17_2Chart.chart_ne_pole hU hps hz)).differentiableWithinAt
  · obtain ⟨y, hy, e⟩ := hneg x hx
    have h2 : localCoord p.chart x = y := by
      change value (p.chart (pt x)) = y
      rw [e]
      rfl
    rw [h2]
    exact ⟨Complex.ofReal_im y, by rw [Complex.ofReal_re]; exact hy⟩

/-- The part of a line between two of its points on the packed plane, run through by a strictly increasing
change of time. -/
theorem exists_inner_time {a : Passage} (ha : ProperLine a.pos) {x y : Sph} (hne : x ≠ y)
    (h : a.packedLine.precedes x y) :
    ∃ φ : ℝ → ℝ, StrictMono φ ∧
      packed '' range (a.pos ∘ φ) = (a.packedLine.between x y).openTrace := by
  obtain ⟨-, htr, hpre, -, hop⟩ := curve_facts (line_facts ha).1 (line_facts ha).2
  rw [packedLine_eq] at h ⊢
  have h1 := h.1
  have h2 := h.2.1
  rw [htr] at h1 h2
  obtain ⟨u0, hu0, rfl⟩ := h1
  obtain ⟨u1, hu1, rfl⟩ := h2
  have h01 : u0 < u1 :=
    lt_of_le_of_ne ((hpre u0 hu0 u1 hu1).1 h) fun e => hne (by rw [e])
  have hd : 0 < u1 - u0 := sub_pos.2 h01
  have hmem : ∀ u ∈ Ioo u0 u1, u ∈ Ioo (0:ℝ) 1 := fun u hu =>
    ⟨hu0.1.trans_lt hu.1, hu.2.trans_le hu1.2⟩
  have hin : ∀ s : ℝ, u0 + (u1-u0) * logistic s ∈ Ioo u0 u1 := by
    intro s
    obtain ⟨h3, h4⟩ := logistic_mem s
    constructor <;> nlinarith
  have hF : ∀ u ∈ Ioo u0 u1, packedPath a.pos u = packed (a.pos (logit u)) := by
    intro u hu
    rw [packedPath, phi_of_mem _ (hmem u hu), packed_eq]
  refine ⟨fun s => logit (u0 + (u1-u0) * logistic s), fun s t hst => ?_, ?_⟩
  · change logit _ < logit _
    refine strictMono_logistic.lt_iff_lt.1 ?_
    rw [logistic_logit (hmem _ (hin s)), logistic_logit (hmem _ (hin t))]
    have := strictMono_logistic hst
    nlinarith
  · rw [hop u0 hu0 u1 hu1 h01]
    ext w
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, hin s, hF _ (hin s)⟩
    · rintro ⟨u, hu, rfl⟩
      have h3 : (u-u0)/(u1-u0) ∈ Ioo (0:ℝ) 1 :=
        ⟨div_pos (sub_pos.2 hu.1) hd, (div_lt_one hd).2 (by linarith [hu.2])⟩
      refine ⟨_, ⟨logit ((u-u0)/(u1-u0)), rfl⟩, ?_⟩
      rw [hF u hu, Function.comp_apply, logistic_logit h3, mul_div_cancel₀ _ hd.ne',
        add_sub_cancel]

/-- The turn of `m` is the turn of `f` plus the turn of the pocket. -/
theorem pocket_turn {k : ℝ} {α β : Ray} {f m : Lens} (S : RoomPair k α β f m) {p : Pocket}
    (hp : p.ofChord (f.transit (fp k) (3*π/2) β)) (hs : p.side = .left)
    (he : EqOn m.chart (f.chart ∘ p.chart) (closure half)) :
    EqOn m.argument (fun u => f.argument (localCoord p.chart u) + p.arg u) QuantumZipper.H := by
  obtain ⟨hg, hgH, hgd, hneg⟩ := pocket_coord S.simple S.chord hp hs
  set g := localCoord p.chart with hgdef
  have hps : StripChart p.chart (onSphere p.dom) _ _ := hp.2.2.2.2.1
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    image_closure_subset_closure_image (s := H) OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgc : ContinuousOn g (closure H \ {(0:ℂ)}) := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
    have h1 : ContinuousOn (fun z => p.chart (pt z)) (closure H \ {(0:ℂ)}) :=
      hps.1.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl z hz.1
    exact h1.congr fun z hz => (hg z hz).1.symm
  have hgi : InjOn g (closure H \ {(0:ℂ)}) := by
    intro x hx y hy h
    have h1 : p.chart (pt x) = p.chart (pt y) := by rw [(hg x hx).1, (hg y hy).1, h]
    exact OnePoint.coe_injective (hps.2 (hcl x hx.1) (hcl y hy.1) h1)
  have hfg : ∀ z ∈ closure H \ {(0:ℂ)}, f.chart (pt (g z)) = m.chart (pt z) := by
    intro z hz
    rw [he (hcl z hz.1), Function.comp_apply, (hg z hz).1]
  -- the upper wall is the left bank of `m`
  have pA : ProperLine (sheets (fp k) (π/2) α 1).pos := properLine_of_line S.strip.2.2.1
  have hmv := S.half.1
  have hne : m.entry ≠ m.exit := fun h =>
    OnePoint.coe_ne_infty (0:ℂ)
      (hmv.2.2.2.1.injOn N34_3.zero_mem_closure_half N34_3.pole_mem_closure_half h)
  obtain ⟨φ, hφ, hmb⟩ := exists_inner_time pA hne S.half.2.2.2.1
  rw [S.half.2.2.2.2.2] at hmb
  have hI : ∀ s, s ∈ (sheets (fp k) (π/2) α 1).I := fun s => S.strip.2.2.1.1 ▸ mem_univ s
  let a : Passage := ⟨univ, (sheets (fp k) (π/2) α 1).pos ∘ φ,
    fun s t => (sheets (fp k) (π/2) α 1).arg (φ s) (φ t), 0⟩
  have hag : ∀ l : Lens, l.agrees (sheets (fp k) (π/2) α 1) .left → l.agrees a .left :=
    fun l hl s _ t _ hst x hx y hy h1 h2 =>
      hl (φ s) (hI _) (φ t) (hI _) (hφ hst) x hx y hy h1 h2
  obtain ⟨harg, hlim⟩ := N34_3.pocket_arg (a := a) rfl f m S.full.1.1 hmv (hag f S.full.2.2)
    (hag m S.turn.2) hmb g hgc (fun z hz => (hg z hz).2) hgi hgd hgH hfg hneg
  have hcal : p.calibrated := hp.2.2.2.2.2.2.2.2.2
  have hray : (-1:ℝ) ∈ Side.left.ray := by
    change 0 < (-1:ℝ) * (-1)
    norm_num
  have h1 := hlim _ hray
  have h2 := hcal.2 (-1) (by rw [hs]; exact hray)
  have h12 : Tendsto (fun u => m.argument u - f.argument (g u) - p.arg u) (𝓝[H] ((-1:ℝ):ℂ)) (𝓝 0) := by
    have h := h1.sub h2
    rwa [sub_zero] at h
  have h3 : EqOn (fun u => m.argument u - f.argument (g u)) p.arg H :=
    N7_4.lift_eq_of_tendsto_zero harg hcal.1 h12
  intro u hu
  have h4 := h3 hu
  simp only at h4
  change m.argument u = f.argument (g u) + p.arg u
  rw [← h4]
  ring

end IGBlueprint.Lib.N34_4
