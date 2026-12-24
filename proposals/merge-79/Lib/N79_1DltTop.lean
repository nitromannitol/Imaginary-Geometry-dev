import IGBlueprint.Lib.N79_1HitStepRoot
import IGBlueprint.Lib.N79_1DltLev
import IGBlueprint.Lib.N79_1DltLin
import IGBlueprint.Lib.N79_1DkfProjNull

/-!
# Node 79.1, `StepMeas`: the event of the step is null measurable

At almost every field the two cuts are the grown cuts, the lines 2 are prefixes of countably many measurable curves and the reading maps are given
by closed conditions. So the fields at which `StepGood` fails are, up to a null set, the landing event cut with the projection of a Borel set of
pairs (field, witnesses); the witnesses are points of a standard Borel space. Such a projection is analytic, so null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail

/-- **The event of the step is null measurable**: node 79.1, `StepMeas`, for every good `p` for which the cuts have their lines. -/
theorem stepMeas : ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → StepMeas p := by
  intro p hp hL _ _ X rd hBR hAg I good x x₁ hx0 hxx hx1
  obtain ⟨hI, sI, -⟩ := good
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
  have : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace Wits := wits_standard
  have hx₁0 := hx0.trans hxx
  obtain ⟨hX, R, hR, hRd⟩ := hBR
  obtain ⟨Λ, hΛm, hΛ⟩ := CutPoint.logPoint_measurable
  obtain ⟨G, hG, hlines⟩ := lines_version hp hI sI
  -- the growth at a level
  have grow : ∀ y ∈ Ioo 0 I.modulus, AEMeasurable (I.unselectedGrowth p y) (I.gaussian p) ∧
      ∀ᵐ h ∂I.gaussian p, I.grownIn p h y (I.unselectedGrowth p y h) := fun y hy =>
    ⟨((hL I hI sI).2.2.2.2.2 y hy).1, ((hL I hI sI).2.2.2.2.2 y hy).2.1⟩
  have fit : ∀ {h y J}, I.grownIn p h y J → J.marked ∧ J.window ≤ I.window := fun ⟨_, _, hg⟩ =>
    ⟨hg.2.1, N80_5FinStb.window_le hg.1 hg.2.2.2.2.1.1⟩
  obtain ⟨m, g⟩ := grow x ⟨hx0, hxx.trans hx1⟩
  obtain ⟨m₁, g₁⟩ := grow x₁ ⟨hx₁0, hx1⟩
  obtain ⟨K, E, hK, hE, hKE⟩ := reader_version p m (g.mono fun _ h => fit h) hR
  obtain ⟨K₁, E₁, hK₁, hE₁, hKE₁⟩ := reader_version p m₁ (g₁.mono fun _ h => fit h) hR
  have hQ := meas_bad hΛm I hX hG x x₁ m.measurable_mk m₁.measurable_mk hK hK₁ hE hE₁
  have hbad := (lands_meas hp hI sI).inter (N79_1ProjNull.nullMeasurableSet_fibre hQ (I.gaussian p))
  refine hbad.compl.congr ?_
  filter_upwards [hlines, g, g₁, m.ae_eq_mk, m₁.ae_eq_mk, hKE, hKE₁] with h hl hg hg₁ e e₁ hk hk₁
  -- one level
  have lev : ∀ {y : ℝ} (c : Fld I.window → AnnularCut) (J : AnnularCut), 0 < y → c h = J → I.grownIn p h y J →
      ∀ {f : Rd} {w : Wit}, LevelE Λ I X G y c h f w ↔ J ∈ X ∧ IsRd I J f ∧ I.lineBefore p h true ((G w.1 h).part 0 w.2.1) ∧
        w.2.1 ∈ unitInterval ∧ TailE y J.force f ((G w.1 h).part 0 w.2.1) w.2.2.2 w.2.2.1 := by
    rintro y c J hy rfl hgr f w
    have hm : (c h).modulus = y := by obtain ⟨_, _, hq⟩ := hgr; exact hq.2.2.1
    have hr : ReadE Λ I y (c h) f ↔ IsRd I (c h) f := by
      have h1 := read_iff hΛ hI (fit hgr).1 (f := f)
      rwa [hm] at h1
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, hr.1 h2, (hl _).2 ⟨h4, _, _, h3, rfl⟩, h3, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, hr.2 h2, h4, h3.2.2.1, h5⟩
  -- the cuts
  have cut : ∀ {y : ℝ}, I.grownIn p h y (I.unselectedGrowth p y h) → ∀ {J Φ}, CutOf p X I h y J Φ ↔
      J = I.unselectedGrowth p y h ∧ J ∈ X ∧ IsRd I J Φ := by
    intro y hgr J Φ
    constructor
    · rintro ⟨rfl, h1, h2, h3, h4⟩
      exact ⟨rfl, h1, (cut_iff hI sI (hAg _ h1).1.2.1 hgr).1 h4⟩
    · rintro ⟨rfl, h1, h2⟩
      have h3 := hgr
      obtain ⟨_, _, hq⟩ := h3
      exact ⟨rfl, h1, hq.1, hq.2.2.1, (cut_iff hI sI (hAg _ h1).1.2.1 hgr).2 h2⟩
  have hm : (I.unselectedGrowth p x h).modulus = x := by obtain ⟨_, _, hq⟩ := hg; exact hq.2.2.1
  have hm₁ : (I.unselectedGrowth p x₁ h).modulus = x₁ := by obtain ⟨_, _, hq⟩ := hg₁; exact hq.2.2.1
  -- the starts
  have st : ∀ {C}, StartsR p rd (I.unselectedGrowth p x h) (restrictField (I.unselectedGrowth p x h).window h) C ↔ StartE K E h C := fun {C} =>
    start_iff (L := fun i => rd i _ (restrictField (I.unselectedGrowth p x h).window h)) (fun i => ⟨(hk i).1, (hk i).2.trans (hRd i _ _).symm⟩)
  have st₁ : ∀ {C}, StartsR p rd (I.unselectedGrowth p x₁ h) (restrictField (I.unselectedGrowth p x₁ h).window h) C ↔ StartE K₁ E₁ h C := fun {C} =>
    start_iff (L := fun i => rd i _ (restrictField (I.unselectedGrowth p x₁ h).window h)) (fun i => ⟨(hk₁ i).1, (hk₁ i).2.trans (hRd i _ _).symm⟩)
  have lv := fun {f w} => lev (m.mk _) _ hx0 e.symm hg (f := f) (w := w)
  have lv₁ := fun {f w} => lev (m₁.mk _) _ hx₁0 e₁.symm hg₁ (f := f) (w := w)
  refine propext (not_iff_comm.1 ?_)
  constructor
  · -- a bad field has witnesses
    intro hn
    unfold StepGood at hn
    push Not at hn
    obtain ⟨hland, J₁, Φ₁, J, Φc, Ψ, c₁, c, bt, ez, B, C₁, B', C, hB, hC₁, s₁, hB', hC, ns⟩ := hn
    obtain ⟨rfl, mX₁, r₁⟩ := (cut hg₁).1 c₁
    obtain ⟨rfl, mX, r⟩ := (cut hg).1 c
    obtain ⟨f₁, ef₁⟩ := ex_code hx₁0.le (hm₁ ▸ r₁.cont)
    obtain ⟨f, ef⟩ := ex_code hx0.le (hm ▸ r.cont)
    obtain ⟨b1, b2, b3, b4⟩ := bt
    change ContinuousOn Ψ (cs _) at b1
    change MapsTo Ψ (cs _) (cs _) at b2
    change EqOn _ _ (cs _) at b3
    rw [hm] at b1 b2 b3
    rw [hm₁] at b2
    obtain ⟨g', eg⟩ := ex_code hx0.le b1
    obtain ⟨T₁, hT₁⟩ := (tail_iff hx₁0 hm₁ ef₁).1 hC₁
    obtain ⟨T, hT⟩ := (tail_iff hx0 hm ef).1 hC
    obtain ⟨-, n₁, t₁, ht₁, rfl⟩ := (hl B).1 hB
    obtain ⟨-, n, t, ht, rfl⟩ := (hl B').1 hB'
    have em : g' (x : ℂ) = x₁ := by
      have := mod_neBot hx0
      rw [eg (mod_mem hx0)]
      have h1 : Tendsto Ψ (𝓝[os x] (x : ℂ)) (𝓝 (Ψ x)) := (b1 _ (mod_mem hx0)).mono_left (nhdsWithin_mono _ (os_sub _))
      change Tendsto Ψ (𝓝[os _] _) _ at b4
      rw [hm, hm₁] at b4
      exact tendsto_nhds_unique h1 b4
    have fm : (((I.unselectedGrowth p x h).force : ℂ) * Complex.I) ∈ cs x := by
      show (((I.unselectedGrowth p x h).force : ℂ) * Complex.I).re ∈ Icc 0 x
      simp [hx0.le]
    refine ⟨hland, ((f₁, f, g'), (n₁, t₁, T₁, C₁), (n, t, T, C)), lv₁.2 ⟨mX₁, ?_, hB, ht₁, hT₁⟩, lv.2 ⟨mX, ?_, hB', ht, hT⟩, ?_, st₁.1 s₁, fun hs => ns (st.2 hs)⟩
    · exact isRd_congr (hx₁0.trans_eq hm₁.symm) (by rw [hm₁]; exact ef₁.symm) r₁
    · exact isRd_congr (hx0.trans_eq hm.symm) (by rw [hm]; exact ef.symm) r
    · rw [← e, ← e₁]
      refine ⟨fun w hw => eg hw ▸ b2 hw, fun w hw => ?_, em, ?_, ?_⟩
      · show f₁ (g' w) = f w
        rw [eg hw, ef hw, ef₁ (b2 hw)]
        exact b3 hw
      · rw [eg fm]; exact ez.1
      · rw [eg fm]; exact ez.2
  · -- the witnesses make a bad field
    rintro ⟨hland, ⟨⟨f₁, f, g'⟩, ⟨n₁, t₁, T₁, C₁⟩, ⟨n, t, T, C⟩⟩, h1, h2, h3, h4, h5⟩ good'
    obtain ⟨mX₁, r₁, hB, -, hT₁⟩ := lv₁.1 h1
    obtain ⟨mX, r, hB', -, hT⟩ := lv.1 h2
    change BetwE x x₁ (m₁.mk _ h) (m.mk _ h) f₁ f g' at h3
    rw [← e, ← e₁] at h3
    obtain ⟨b2, b3, em, z1, z2⟩ := h3
    refine h5 (st.1 (good' hland _ f₁ _ f g' ((cut hg₁).2 ⟨rfl, mX₁, r₁⟩) ((cut hg).2 ⟨rfl, mX, r⟩) ⟨g'.continuous.continuousOn, ?_, ?_, ?_⟩ ⟨z1, z2⟩
      _ C₁ _ C hB ((tail_iff hx₁0 hm₁ (eqOn_refl _ _)).2 ⟨T₁, hT₁⟩) (st₁.2 h4) hB' ((tail_iff hx0 hm (eqOn_refl _ _)).2 ⟨T, hT⟩)))
    · show MapsTo g' (cs _) (cs _)
      rw [hm, hm₁]; exact b2
    · show EqOn _ _ (cs _)
      rw [hm]; exact b3
    · have h6 : Tendsto g' (𝓝 (x : ℂ)) (𝓝 (g' x)) := g'.continuous.tendsto _
      rw [em] at h6
      rw [hm, hm₁]
      exact h6.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N79_1Dlt
