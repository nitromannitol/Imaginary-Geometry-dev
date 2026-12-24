import IGBlueprint.Lib.N78_MzjOpc
import IGBlueprint.Lib.N78_MzjOpd
import IGBlueprint.Lib.N78_MxlTrn

/-! Node 78.1, `opening`: `place_of_times` (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 3067 to 3803, text and names unchanged but for the new words of
`lensProp`: the lens of the seed is found at the translate 0, and `N78_Mxl.one_level` excludes every other one) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

namespace Exp

end Exp

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### The route from a seed to the lower wall of its lens -/

local notation "PL" => IGBlueprint.Lib.N29_1.ProperLine
local notation "Bel" => IGBlueprint.Lib.N29_5Fin.Below
local notation "upS" => IGBlueprint.Lib.N29_1.upSet
local notation "dnS" => IGBlueprint.Lib.N29_1.downSet
local notation "cexp" => Complex.exp

private def rat2 (s : ℚ × ℚ) : ℂ := ((s.1 : ℝ) : ℂ) + ((s.2 : ℝ) : ℂ) * Complex.I

private theorem rat2_dense : DenseRange rat2 := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1
    Complex.equivRealProdCLM.symm.continuous
  have e : rat2 = Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext s
    apply Complex.ext <;> simp [rat2]
  rw [e]; exact h2

private theorem route {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hcd : Bel c.pos (deck 1 ∘ a.pos)) (t₀ : ℝ) (ht₀ : a.pos t₀ ∉ range c.pos) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : ℚ × ℚ) (q₀ : ℂ), cexp q₀ = rat2 s ∧ dist (cexp q₀) (cexp (a.pos t₀)) < δ ∧
      (∃ l : Lens, l.incident a c ∧ l.scaled ∧ q₀ ∈ points l.dom) ∧
      ∀ l : Lens, l.incident a c → q₀ ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q₀) ∧ ∀ u ∈ H, l.liftMap u = q₀ →
          ∃ y : ℝ, 0 < y ∧
            (∃ t, l.project (y : ℂ) = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (cexp (a.pos t₀)) < δ) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (cexp (a.pos t₀)) < δ := by
  set p := a.pos t₀ with hp
  obtain ⟨hUa, hDa, hdisa, hcova, -⟩ := ha.sides
  obtain ⟨hUc, hDc, hdisc, hcovc, -⟩ := hC.sides
  have hpa : p ∈ range a.pos := ⟨t₀, rfl⟩
  have hpd : p ∈ dnS c.pos := by
    have h1 : p ∈ closure (dnS c.pos) := closure_mono hac.1 (ha.subset_closure_sides hpa).2
    have h2 : p ∈ upS c.pos ∪ dnS c.pos := by rw [hcovc]; exact ht₀
    rcases h2 with h2 | h2
    · exact absurd h1 (Set.disjoint_left.1 hC.disjoint_closure_down h2)
    · exact h2
  have hev : ∀ᶠ w in 𝓝 p, w ∈ dnS c.pos ∧ dist (cexp w) (cexp p) < δ :=
    Filter.Eventually.and (hDc.mem_nhds hpd) (Metric.tendsto_nhds.1 (Complex.continuous_exp.tendsto p) δ hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hOne : (Metric.ball p ρ ∩ upS a.pos).Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (ha.subset_closure_sides hpa).1 ρ hρ
    exact ⟨w, by rwa [Metric.mem_ball, dist_comm], hw⟩
  obtain ⟨s, q₀, hq₀, hs⟩ := rat2_dense.exists_mem_open
    (Complex.isOpenMap_exp _ (Metric.isOpen_ball.inter hUa)) (hOne.image _)
  have hgap : q₀ ∈ a.gapRegion c := ⟨hq₀.2, (hball q₀ hq₀.1).1⟩
  refine ⟨s, q₀, hs, (hball q₀ hq₀.1).2, ?_, ?_⟩
  · obtain ⟨l, hl, hdom⟩ := IGBlueprint.Lib.N40_4Fin.exists_incident ha hC hac hcd hgap
    obtain ⟨κ, hκ, hsc⟩ := IGBlueprint.Lib.N29_7.exists_scale hl.1
    refine ⟨IGBlueprint.Lib.N29_7.rescaled l κ 0,
      IGBlueprint.Lib.N29_7.incident_rescaled hl hκ 0 (by simp), hsc 0, ?_⟩
    show q₀ ∈ points l.dom
    rw [hdom]; exact mem_connectedComponentIn hgap
  intro l hl hq
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hU : points l.dom = connectedComponentIn (a.gapRegion c) q₀ := by
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hq ⊢
    exact connectedComponentIn_eq hq
  have hsurj : ∀ w ∈ points l.dom, ∃ v ∈ half, l.chart v = packed w := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hu.2.2.1.surjOn (show pt w ∈ onSphere l.dom from ⟨w, hw, rfl⟩)
    obtain ⟨w', hw', e⟩ := hmaps hv
    have h1 : unpack (l.chart v) = w := OnePoint.coe_injective hvw
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    exact ⟨v, hv, by rw [← e, h1]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨v, ⟨u, huH, rfl⟩, hv⟩ := hsurj q₀ hq
    refine ⟨u, huH, ?_⟩
    show unpack (l.chart (pt u)) = q₀
    rw [hv, IGBlueprint.Lib.N29_5.unpack_packed]
  intro u huH hlift
  have hu0 : l.chart (pt u) = packed q₀ := by
    obtain ⟨w, -, e⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
    have h1 : unpack (l.chart (pt u)) = q₀ := hlift
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    rw [← e, h1]
  -- the segment from the seed to the chosen point of the wall, up to its first contact
  set g : ℝ → ℂ := fun τ => q₀ + (τ : ℂ) * (p - q₀) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = q₀ := by simp [hg]
  have hg1 : g 1 = p := by simp [hg]
  have hgb : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ Metric.ball p ρ := by
    intro τ hτ
    have h1 : g τ - p = ((1 - τ : ℝ) : ℂ) * (q₀ - p) := by simp only [hg]; push_cast; ring
    have h2 : ‖q₀ - p‖ < ρ := by
      have := hq₀.1
      rwa [Metric.mem_ball, dist_eq_norm] at this
    rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hτ.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])) h2
  have hrc : IsClosed (range a.pos) := by
    have e : range a.pos = (upS a.pos ∪ dnS a.pos)ᶜ := by rw [hcova, compl_compl]
    rw [e]; exact (hUa.union hDa).isClosed_compl
  set T : Set ℝ := Icc 0 1 ∩ g ⁻¹' range a.pos with hT
  have hTc : IsClosed T := isClosed_Icc.inter (hrc.preimage hgc)
  have hTne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, show g 1 ∈ range a.pos by rw [hg1]; exact hpa⟩
  have hTb : BddBelow T := ⟨0, fun τ h => h.1.1⟩
  set τs := sInf T with hτs
  have hmem : τs ∈ T := hTc.csInf_mem hTne hTb
  have hq₀a : q₀ ∉ range a.pos := by
    have h1 : q₀ ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl hq₀.2
    exact h1
  have hτ0 : 0 < τs := by
    refine lt_of_le_of_ne hmem.1.1 fun h => hq₀a ?_
    have h1 : g τs ∈ range a.pos := hmem.2
    rwa [← h, hg0] at h1
  have hτ1 : τs ≤ 1 := hmem.1.2
  have hIco : ∀ τ ∈ Ico 0 τs, τ ∈ Icc (0 : ℝ) 1 := fun τ h => ⟨h.1, h.2.le.trans hτ1⟩
  have hoff : g '' Ico 0 τs ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩ h
    exact absurd (csInf_le hTb ⟨hIco τ hτ, h⟩) (not_le.2 hτ.2)
  have hpre : IsPreconnected (g '' Ico 0 τs) := isPreconnected_Ico.image _ hgc.continuousOn
  have h0m : q₀ ∈ g '' Ico 0 τs := ⟨0, ⟨le_rfl, hτ0⟩, hg0⟩
  have hup : g '' Ico 0 τs ⊆ upS a.pos :=
    hpre.subset_left_of_subset_union hUa hDa hdisa (by rw [hcova]; exact hoff) ⟨q₀, h0m, hq₀.2⟩
  have hsubU : g '' Ico 0 τs ⊆ points l.dom := by
    rw [hU]
    refine hpre.subset_connectedComponentIn h0m fun w hw => ⟨hup hw, ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := hw
    exact (hball _ (hgb τ (hIco τ hτ))).1
  set p' := g τs with hp'
  have hp'a : p' ∈ range a.pos := hmem.2
  have hp'b := hgb τs hmem.1
  have hp'c : p' ∉ range c.pos := by
    intro h
    have h1 : p' ∈ (range c.pos)ᶜ := by rw [← hcovc]; exact Or.inr (hball _ hp'b).1
    exact h1 h
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hpinj : Function.Injective packed := fun x y h => by
    rw [← IGBlueprint.Lib.N29_5.unpack_packed x, h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hclo : ∀ τ ∈ Icc (0 : ℝ) τs, packed (g τ) ∈ closure l.room := by
    intro τ hτ
    have h1 : MapsTo (fun τ => packed (g τ)) (Ico 0 τs) l.room := fun σ hσ =>
      ⟨g σ, hsubU ⟨σ, hσ, rfl⟩, rfl⟩
    exact h1.closure (hpk.comp hgc) (by rw [closure_Ico hτ0.ne]; exact hτ)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set σ : Icc (0 : ℝ) τs → closure half := fun τ => E.symm ⟨packed (g τ), hclo τ τ.2⟩ with hσ
  have hσc : Continuous σ := by
    refine E.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hpk.comp (hgc.comp continuous_subtype_val)
  have hσs : ∀ τ, l.chart (σ τ).1 = packed (g τ.1) := fun τ =>
    congrArg Subtype.val (E.apply_symm_apply ⟨packed (g τ), hclo τ τ.2⟩)
  have hin : ∀ τ : Icc (0 : ℝ) τs, τ.1 < τs → (σ τ).1 ∈ half := by
    intro τ hτ
    obtain ⟨v, hv, hvw⟩ := hsurj (g τ) (hsubU ⟨τ, ⟨τ.2.1, hτ⟩, rfl⟩)
    have h1 : (σ τ).1 = v := hbij.injOn (σ τ).2 (subset_closure hv) (by rw [hσs, hvw])
    rw [h1]; exact hv
  obtain ⟨s₀, s₁, t₀', t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have ht0I : t₀' ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have hnot : packed p' ∉ pt '' (IGBlueprint.Lib.N29_5Fin.lineArc c.pos '' Icc 0 1) := by
    rintro ⟨w, ⟨r, hr, rfl⟩, h⟩
    have h' : IGBlueprint.Lib.N29_5Fin.lineArc c.pos r = IGBlueprint.Lib.N29_5Fin.pk p' :=
      OnePoint.coe_injective h
    have hd := IGBlueprint.Lib.N29_5Fin.pk_mem p'
    rw [← h'] at hd
    rcases IGBlueprint.Lib.N29_5Fin.Icc_cases hr with rfl | rfl | hr'
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_zero] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_one] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr'] at h
      exact hp'c ⟨_, hpinj (show packed _ = packed p' from h)⟩
  set τe : Icc (0 : ℝ) τs := ⟨τs, hτ0.le, le_rfl⟩ with hτe
  set v := (σ τe).1 with hv
  have hcv : l.chart v = packed p' := hσs τe
  have hvpole : v ≠ pole := by
    intro h
    refine hnot ⟨_, ⟨t₁, ht1I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.closing]
    exact hex.symm
  have hv0 : v ≠ pt 0 := by
    intro h
    refine hnot ⟨_, ⟨t₀', ht0I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.opening]
    exact hen.symm
  have hvhalf : v ∉ half := by
    intro h
    obtain ⟨w, hw, e⟩ := hmaps h
    rw [hcv] at e
    rw [hpinj e] at hw
    rw [hU] at hw
    have h1 : p' ∈ a.gapRegion c := connectedComponentIn_subset _ _ hw
    have h2 : p' ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl h1.1
    exact h2 hp'a
  have hpt : ∀ z : Sph, z ≠ pole → pt (value z) = z := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w => rfl
  set y₀ := value v with hy₀
  have hy₀v : pt y₀ = v := hpt v hvpole
  have hy₀c : y₀ ∈ closure H := by
    have h1 := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image (X := ℂ) H
    rw [h1]
    show pt y₀ ∈ closure half
    rw [hy₀v]; exact (σ τe).2
  have hy₀im : y₀.im = 0 := by
    have h1 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
    refine le_antisymm (not_lt.1 fun h => hvhalf ?_) (h1 hy₀c)
    exact ⟨y₀, h, hy₀v⟩
  set y := y₀.re with hy
  have hyy : (y : ℂ) = y₀ := Complex.ext (by simp [hy]) (by simp [hy₀im])
  have hypos : 0 < y := by
    rcases lt_trichotomy y 0 with h | h | h
    · exfalso
      have h1 : l.chart v ∈ bank l.chart Side.left := by
        refine ⟨v, ⟨y, ?_, ?_⟩, rfl⟩
        · show 0 < Side.sign Side.left * y
          simp only [Side.sign]; linarith
        · show pt (y : ℂ) = v
          rw [hyy, hy₀v]
      rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing,
        (IGBlueprint.Lib.N29_5Fin.between_eq hC ht0I ht1I hcell.tlt).2, hcv] at h1
      exact hnot (image_mono (image_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht0I.1 ht1I.2))) h1)
    · exfalso
      apply hv0
      rw [← hy₀v, ← hyy, h]; simp
    · exact h
  have hne : ∀ τ : Icc (0 : ℝ) τs, (σ τ).1 ≠ pole := by
    intro τ
    rcases lt_or_eq_of_le τ.2.2 with h | h
    · obtain ⟨w, -, e⟩ := hin τ h
      rw [← e]; exact OnePoint.coe_ne_infty w
    · have e : τ = τe := Subtype.ext h
      rw [e]; exact hvpole
  have hproj : ∀ (z : ℂ) (τ : Icc (0 : ℝ) τs), pt z = (σ τ).1 → l.project z = cexp (g τ) := by
    intro z τ h
    show cexp (unpack (l.chart (pt z))) = cexp (g τ)
    rw [h, hσs, IGBlueprint.Lib.N29_5.unpack_packed]
  set γ : ℝ → ℂ := fun t => value (σ (projIcc 0 τs hτ0.le (t * τs))).1 with hγ
  have hγp : ∀ t, pt (γ t) = (σ (projIcc 0 τs hτ0.le (t * τs))).1 := fun t => hpt _ (hne _)
  have hγc : Continuous γ := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff).2 ?_
    have e : (fun z : ℂ => (pt z : Sph)) ∘ γ = fun t => (σ (projIcc 0 τs hτ0.le (t * τs))).1 :=
      funext hγp
    show Continuous ((fun z : ℂ => (pt z : Sph)) ∘ γ)
    rw [e]
    exact continuous_subtype_val.comp (hσc.comp (continuous_projIcc.comp (by fun_prop)))
  have hmul : ∀ t ∈ unitInterval, (projIcc 0 τs hτ0.le (t * τs)).1 = t * τs := by
    intro t ht
    rw [projIcc_of_mem hτ0.le ⟨mul_nonneg ht.1 hτ0.le, mul_le_of_le_one_left hτ0.le ht.2⟩]
  refine ⟨y, hypos, ?_, γ, hγc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hp'a
    refine ⟨t, ?_, ?_⟩
    · rw [ht]
      exact hproj _ τe (by rw [hyy]; exact hy₀v)
    · rw [ht]; exact (hball _ hp'b).2
  · apply OnePoint.coe_injective
    show pt (γ 0) = pt u
    rw [hγp]
    refine hbij.injOn (σ _).2 (subset_closure ⟨u, huH, rfl⟩) ?_
    rw [hσs, hmul 0 ⟨le_rfl, zero_le_one⟩, zero_mul, hg0, hu0]
  · apply OnePoint.coe_injective
    show pt (γ 1) = pt (y : ℂ)
    have e : projIcc 0 τs hτ0.le (1 * τs) = τe :=
      Subtype.ext (by rw [hmul 1 ⟨zero_le_one, le_rfl⟩, one_mul])
    rw [hγp, e, hyy, hy₀v]
  · intro t ht
    have h1 : (projIcc 0 τs hτ0.le (t * τs)).1 < τs := by
      rw [hmul t ⟨ht.1, ht.2.le⟩]; exact mul_lt_of_lt_one_left hτ0 ht.2
    obtain ⟨w, hw, e⟩ := hin _ h1
    rw [← hγp] at e
    rw [← OnePoint.coe_injective e]; exact hw
  · intro t ht
    rw [hproj (γ t) _ (hγp t), hmul t ht]
    exact (hball _ (hgb _ ⟨mul_nonneg ht.1 hτ0.le,
      (mul_le_of_le_one_left hτ0.le ht.2).trans hτ1⟩)).2

/-! ### The chart of a lens -/

/-- The chart of a lens is open. -/
private theorem lens_open {l : Lens} {a c : Passage} (hl : l.incident a c) {G : Set ℂ} (hG : IsOpen G)
    (hGH : G ⊆ H) : IsOpen (l.liftMap '' G) := by
  obtain ⟨-, hmaps, hcont, hbij, -⟩ := hl.1
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set V : Set (closure half) := Subtype.val ⁻¹' (pt '' G) with hV
  have hVo : IsOpen V := (OnePoint.isOpenEmbedding_coe.isOpenMap G hG).preimage continuous_subtype_val
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (E.isOpenMap V hVo)
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have key : l.liftMap '' G = points l.dom ∩ packed ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hH z (hGH hz)).2, ?_⟩
      set v : closure half := ⟨pt z, subset_closure ⟨z, hGH hz, rfl⟩⟩ with hv
      have h1 : E v ∈ E '' V := mem_image_of_mem _ (show pt z ∈ pt '' G from mem_image_of_mem _ hz)
      rw [← hOV] at h1
      show packed (l.liftMap z) ∈ O
      rw [← (hH z (hGH hz)).1]
      exact h1
    · rintro ⟨hw, hwO⟩
      have hr : packed w ∈ closure l.room := subset_closure ⟨w, hw, rfl⟩
      have h1 : (⟨packed w, hr⟩ : closure l.room) ∈ E '' V := by rw [← hOV]; exact hwO
      obtain ⟨v, ⟨z, hz, hzv⟩, hEv⟩ := h1
      refine ⟨z, hz, ?_⟩
      have h2 : l.chart (pt z) = packed w := by
        rw [hzv]; exact congrArg Subtype.val hEv
      show unpack (l.chart (pt z)) = w
      rw [h2, IGBlueprint.Lib.N29_5.unpack_packed]
  rw [key]
  exact l.dom.isOpen.inter (hO.preimage hpk)

/-- Two components of the same region that share a point of the second share all of it. -/
private theorem same_comp {F U V : Set ℂ} (hU : IsComp F U) (hV : IsComp F V) {v w : ℂ} (hv : v ∈ V)
    (hwV : w ∈ V) (hwU : w ∈ U) : v ∈ U := by
  obtain ⟨z₀, -, rfl⟩ := hV
  obtain ⟨z₁, -, rfl⟩ := hU
  rw [connectedComponentIn_eq hwU]
  rw [connectedComponentIn_eq hwV] at hv
  exact hv

/-! ### The times of a lifted line -/

private theorem lift_times_inner {a : Passage} {X : Curve} (h : a.lifts X) :
    (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, X.run s = pt (cexp (a.pos t))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, X.run s = pt (cexp (a.pos t))) := by
  have e : X = Curve.ofFun (IGBlueprint.Lib.N77_0.proj a.pos) := by
    rw [← h.2, IGBlueprint.Lib.N77_0.map_expPacked h.1]
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (IGBlueprint.Lib.N77_0.continuousOn_proj h.1)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (ψ u) = IGBlueprint.Lib.N77_0.proj a.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨fun t => ?_, fun s hs => ?_⟩
  · have hu := Ioo_subset_Icc_self (IGBlueprint.Lib.N29_5.logistic_mem t)
    refine ⟨_, hψ.maps hu, ?_⟩
    rw [hrun _ hu, IGBlueprint.Lib.N77_0.proj_mem _ (IGBlueprint.Lib.N29_5.logistic_mem t),
      IGBlueprint.Lib.N29_5.logit_logistic]
  · obtain ⟨u, hu, hus⟩ := hψ.surj (Ioo_subset_Icc_self hs)
    have h0 : u ≠ 0 := by
      intro h0
      rw [h0, hψ.toClk.zero] at hus
      exact hs.1.ne hus
    have h1 : u ≠ 1 := by
      intro h1
      rw [h1, hψ.toClk.one] at hus
      exact hs.2.ne' hus
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
    exact ⟨_, by rw [← hus, hrun u hu, IGBlueprint.Lib.N77_0.proj_mem _ hu']⟩

/-- A point visited once, inside an open time interval: the nearby points of the curve are visited inside it. -/
private theorem near_time {X : Curve} {m l r : ℝ} (hm : m ∈ Ioo l r) {z : ℂ}
    (ht : X.times (X.run m) = {m}) (hz : X.run m = pt z) :
    ∃ δ > 0, ∀ w : ℂ, dist w z < δ → ∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt w → s ∈ Ioo l r := by
  set K := X.run '' (unitInterval \ Ioo l r) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    ((IGBlueprint.Lib.N1_2.continuousOn_run X).mono sdiff_subset)).isClosed
  have hzK : z ∈ (fun w : ℂ => (pt w : Sph)) ⁻¹' Kᶜ := by
    rintro ⟨s, hs, hsz⟩
    have h1 : s ∈ X.times (X.run m) := ⟨hs.1, hsz.trans hz.symm⟩
    rw [ht, mem_singleton_iff] at h1
    exact hs.2 (h1 ▸ hm)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) z hzK
  refine ⟨δ, hδ, fun w hw s hs hsw => ?_⟩
  by_contra hcon
  exact hb hw ⟨s, ⟨hs, hcon⟩, hsw⟩

theorem place_of_times (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ I, goodTimes x I → ∃ e : Exp, placeNear e x I := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord I hI
  change orderedLifts (liftA x) (liftB x) x at hord
  have hord0 := hord
  obtain ⟨hA, hB, hi⟩ := hord
  have e0 : ∀ a : Passage, a.translate 0 = a := fun a => by
    have h : ∀ t, deck 0 (a.pos t) = a.pos t := fun t => by simp [deck]
    cases a
    simp only [Passage.translate, Function.comp_def, h]
  have h0 := hi 0
  have h1 := hi 1
  dsimp only at h0 h1
  rw [e0, e0, zero_add] at h0
  have lAB : Bel (liftA x).pos (liftB x).pos := ⟨h0.1.1, h0.1.2.1⟩
  have lBC : Bel (liftB x).pos (deck 1 ∘ (liftA x).pos) := ⟨h0.2.1.1, h0.2.1.2.1⟩
  have lCD : Bel (deck 1 ∘ (liftA x).pos) (deck 1 ∘ (liftB x).pos) := ⟨h1.1.1, h1.1.2.1⟩
  have hPA : PL (liftA x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hA.1
  have hPB : PL (liftB x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hB.1
  have hPC : PL ((liftA x).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck hPA 1
  -- the good times
  set m : Bool → ℝ := fun j => (((I j).1 : ℝ) + ((I j).2 : ℝ)) / 2 with hm
  have hmI : ∀ j, m j ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => by
    have := (hI.1 j).2.1
    constructor <;> simp only [hm] <;> linarith
  have hm01 : ∀ j, m j ∈ Ioo (0 : ℝ) 1 := fun j =>
    ⟨(hI.1 j).1.trans (hmI j).1, (hmI j).2.trans (hI.1 j).2.2⟩
  have hgt := hI.2 m hmI
  have hoff : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (pr x (!j)).run s ≠ (pr x j).run (m j) := by
    intro j s hs heq
    rcases lt_or_ge s (m (!j)) with h | h
    · exact Set.disjoint_left.1 ((hgt (!j)).2 j) ⟨s, ⟨hs.1, h⟩, heq⟩
        ⟨m j, ⟨le_rfl, (hm01 j).2.le⟩, rfl⟩
    · set b := (m j + ((I j).2 : ℝ)) / 2 with hb
      have hb1 : m j < b := by have := (hmI j).2; simp only [hb]; linarith
      have hb2 : b < ((I j).2 : ℝ) := by have := (hmI j).2; simp only [hb]; linarith
      have hjj : (!j) ≠ j := by cases j <;> decide
      have h2 := (hI.2 (Function.update m j b) (fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; exact ⟨(hmI k).1.trans hb1, hb2⟩
        · rw [Function.update_of_ne hk]; exact hmI k) j).2 (!j)
      rw [Function.update_self, Function.update_of_ne hjj] at h2
      exact Set.disjoint_left.1 h2 ⟨m j, ⟨(hm01 j).1.le, hb1⟩, rfl⟩ ⟨s, ⟨h, hs.2⟩, heq⟩
  have LA := lift_times_inner hA
  have LB := lift_times_inner hB
  obtain ⟨τA, hτA⟩ := LA.2 (m false) (hm01 false)
  obtain ⟨τB, hτB⟩ := LB.2 (m true) (hm01 true)
  set z : Bool → ℂ := fun j => bif j then cexp ((liftB x).pos τB) else cexp ((liftA x).pos τA) with hz
  have hrz : ∀ j, (pr x j).run (m j) = pt (z j) := by
    intro j; cases j
    · exact hτA
    · exact hτB
  have hpA : (liftA x).pos τA ∉ range (liftB x).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LB.1 s
    refine hoff false r hr ?_
    show x.2.run r = x.1.run (m false)
    rw [h, hs]; exact hτA.symm
  have hpB : (liftB x).pos τB ∉ range ((liftA x).translate 1).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LA.1 s
    refine hoff true r hr ?_
    show x.1.run r = x.2.run (m true)
    have h2 : cexp ((liftA x).pos s) = cexp ((liftB x).pos τB) := by
      rw [← hs]
      show _ = cexp (deck 1 ((liftA x).pos s))
      simp [deck, fullTurn, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rw [h, h2]; exact hτB.symm
  have hzne : z false ≠ z true := by
    intro h
    refine hoff false (m true) (Ioo_subset_Icc_self (hm01 true)) ?_
    show (pr x true).run (m true) = (pr x false).run (m false)
    rw [hrz, hrz, h]
  have hnear : ∀ j, ∃ δ > 0, ∀ w : ℂ, dist w (z j) < δ → ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt w →
      s ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => near_time (hmI j) (hgt j).1 (hrz j)
  choose ε hε hεp using hnear
  set δ := min (min (ε false) (ε true)) (dist (z false) (z true) / 4) with hδd
  have hδ : 0 < δ := lt_min (lt_min (hε _) (hε _)) (by have := dist_pos.2 hzne; positivity)
  have hδε : ∀ j, δ ≤ ε j := by
    intro j; cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδz : δ ≤ dist (z false) (z true) / 4 := min_le_right _ _
  have hown : ∀ j (a : Passage), (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt (cexp (a.pos t))) →
      ∀ w : ℂ, (∃ t, w = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (z j) < δ / 4) →
        ∃ s ∈ Ioo ((I j).1 : ℝ) (I j).2, pt w = (pr x j).run s := by
    rintro j a ha w ⟨t, rfl, ht⟩
    obtain ⟨s, hs, h⟩ := ha t
    exact ⟨s, hεp j _ (ht.trans_le (by linarith [hδε j])) s hs h, h.symm⟩
  have R : ∀ j : Bool, ∃ (s : ℚ × ℚ) (q : ℂ), cexp q = rat2 s ∧ dist (cexp q) (z j) < δ / 4 ∧
      (∃ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) ∧ l.scaled ∧ q ∈ points l.dom) ∧
      ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) → q ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q) ∧ ∀ u ∈ H, l.liftMap u = q →
          ∃ y : ℝ, 0 < y ∧
            (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt (l.project (y : ℂ)) = (pr x j).run a) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (z j) < δ / 4 := by
    intro j
    cases j
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPA hPB lAB lBC τA hpA (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown false (liftA x) LA.1 _ hw, hc⟩
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPB hPC lBC lCD τB hpB (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown true (liftB x) LB.1 _ hw, hc⟩
  choose s q hqs hqd hex hall using R
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
  have hr0 : (0 : ℝ) < r := by linarith
  have hw : ∀ (e : Exp) (j : Bool),
      points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    fun e j => Metric.isOpen_ball.interior_eq
  have hlog : ∀ (w v : ℂ), cexp w = v → ∃ n : ℤ, w = Complex.log v + (n : ℝ) * (fullTurn : ℝ) * Complex.I := by
    intro w v h
    have h' : cexp w = cexp (Complex.log v) := by
      rw [Complex.exp_log (by rw [← h]; exact Complex.exp_ne_zero _), h]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    refine ⟨n, ?_⟩
    rw [hn]
    simp only [fullTurn]
    push_cast
    ring
  choose n hn using fun j => hlog (q j) (rat2 (s j)) (hqs j)
  set e0 : Exp := (s, fun _ => r, fun j => !j, n, fun _ => (0, 0)) with he0
  have hq0 : ∀ j, e0.logSeed j = q j := fun j => (hn j).symm
  -- the seed moved next to its line
  have N : ∀ j : Bool, ∃ (s' : ℚ × ℚ) (n' : ℤ), dist (rat2 s') (z j) < δ / 2 ∧
      ∀ e : Exp, e.1 j = s' → e.2.1 j = r → e.2.2.1 j = (!j) → e.2.2.2.1 j = n' →
        (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
        e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
        let u := chartSeed e x j
        3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j) := by
    intro j
    obtain ⟨a, c, ha, hC, hac, hlift, hchar, hif⟩ : ∃ a c : Passage, PL a.pos ∧ PL c.pos ∧ Bel a.pos c.pos ∧
        a.lifts (pr x j) ∧ (∀ e : Exp, e.2.2.1 j = (!j) → ∀ l : Lens,
          IGBlueprint.Lib.N78_Mxl.LensAt e (liftA x) (liftB x) j 0 l ↔ l.incident a c ∧ (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧
            e.logSeed j ∈ points l.dom) ∧
        ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) = l.incident a c := by
      cases j
      · refine ⟨liftA x, liftB x, hPA, hPB, lAB, hA, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side false = true := h
        simp only [IGBlueprint.Lib.N78_Mxl.LensAt, if_pos h', IGBlueprint.Lib.N78_Mxl.translate_zero]
      · refine ⟨liftB x, (liftA x).translate 1, hPB, hPC, lBC, hB, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side true = false := h
        simp only [IGBlueprint.Lib.N78_Mxl.LensAt, h', if_neg Bool.false_ne_true, IGBlueprint.Lib.N78_Mxl.translate_zero, zero_add]
    obtain ⟨l, hinc0, -, hqd'⟩ := hex j
    have hinc : l.incident a c := (hif l).mp hinc0
    have hA' := hall j l hinc0 hqd'
    obtain ⟨u₀, hu₀, hu₀q⟩ := hA'.1
    obtain ⟨y₀, hy₀, -, γ, -, -, hγ1, -, hγd⟩ := hA'.2 u₀ hu₀ hu₀q
    have hnear0 : dist (l.project (y₀ : ℂ)) (z j) < δ / 4 := by
      rw [← hγ1]; exact hγd 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨-, W2, -, W4, W5⟩ := lens_walls ha hC hac hinc
    set W : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} with hW
    have hy₀W : (y₀ : ℂ) ∈ W := ⟨by simp, by exact_mod_cast hy₀.ne'⟩
    have hcont : ContinuousOn l.project W := Complex.continuous_exp.comp_continuousOn W4
    obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousWithinAt_iff.1 (hcont _ hy₀W) (δ / 8) (by linarith)
    set h := min δ₁ y₀ / 10 with hh
    have hh0 : 0 < h := by rw [hh]; exact div_pos (lt_min hδ₁ hy₀) (by norm_num)
    have hh1 : 10 * h ≤ δ₁ := by
      have := min_le_left δ₁ y₀
      rw [hh]; linarith
    have hh2 : 10 * h ≤ y₀ := by
      have := min_le_right δ₁ y₀
      rw [hh]; linarith
    have hclose : ∀ w : ℂ, 0 ≤ w.im → ‖w - (y₀ : ℂ)‖ ≤ 7 / 2 * h →
        dist (l.project w) (l.project (y₀ : ℂ)) < δ / 8 := by
      intro w hwi hwn
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀] at hwn
        linarith
      exact hc1 ⟨hwi, hw0⟩ (by rw [dist_eq_norm]; linarith)
    set G : Set ℂ := {u : ℂ | |u.re - y₀| < h ∧ h / 2 < u.im ∧ u.im < h} with hG
    have hGo : IsOpen G :=
      (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hGH : G ⊆ H := fun u hu => show 0 < u.im by linarith [hu.2.1]
    have hGne : G.Nonempty := by
      refine ⟨⟨y₀, 3 * h / 4⟩, ?_, ?_, ?_⟩
      · simpa using hh0
      · show h / 2 < 3 * h / 4
        linarith
      · show 3 * h / 4 < h
        linarith
    obtain ⟨s', _, ⟨u, hu, rfl⟩, hs'⟩ := rat2_dense.exists_mem_open
      (Complex.isOpenMap_exp _ (lens_open hinc hGo hGH)) ((hGne.image _).image _)
    obtain ⟨n', hn'⟩ := hlog _ _ hs'
    have huG := hu
    obtain ⟨hure, hu1, hu2⟩ := huG
    have huH : u ∈ H := hGH hu
    have huim : 0 < u.im := huH
    have hΦu : l.project u = rat2 s' := hs'
    have huy : ‖u - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_pos huim]
      linarith
    have hΦuy := hclose u huim.le huy
    have hsz : dist (rat2 s') (z j) < δ / 2 := by
      have h1 := dist_triangle (l.project u) (l.project (y₀ : ℂ)) (z j)
      rw [hΦu] at h1 hΦuy
      linarith
    refine ⟨s', n', hsz, fun e h1 h2 h3 h4 => ?_⟩
    have hseed : e.seed j = rat2 s' := by simp only [Exp.seed, h1, rat2]
    have hrad : e.radius j = (r : ℝ) := by simp only [Exp.radius, h2]
    have hls : e.logSeed j = l.liftMap u := by
      rw [hn']; simp only [Exp.logSeed, hseed, h4]
    have humem : l.liftMap u ∈ points l.dom := by
      obtain ⟨-, hmaps, -⟩ := hinc.1
      obtain ⟨w, hwm, ew⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
      have : l.liftMap u = w := by
        show unpack (l.chart (pt u)) = w
        rw [← ew, IGBlueprint.Lib.N29_5.unpack_packed]
      rw [this]; exact hwm
    have hul : l.liftMap u = e.logSeed j := hls.symm
    have hLl : e.logSeed j ∈ points l.dom := hls ▸ humem
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = u.im := ⟨_, rfl⟩
    have hκ0 : 0 < κ := hκ ▸ huim
    obtain ⟨v, hv⟩ : ∃ v : ℂ, v = ((κ⁻¹ : ℝ) : ℂ) * u := ⟨_, rfl⟩
    have hκv : (κ : ℂ) * v = u := by
      rw [hv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ0.ne', Complex.ofReal_one, one_mul]
    have hvim : v.im = 1 := by
      rw [hv, Complex.im_ofReal_mul, ← hκ]
      exact inv_mul_cancel₀ hκ0.ne'
    have hvre : κ * v.re = u.re := by
      have := congrArg Complex.re hκv
      rwa [Complex.re_ofReal_mul] at this
    have hvH : v ∈ H := show 0 < v.im by rw [hvim]; exact one_pos
    set m := IGBlueprint.Lib.N29_7Fin.dil l κ with hm
    have hmi : m.incident a c := IGBlueprint.Lib.N29_7Fin.incident_dil hκ0 hinc
    have hmv : m.liftMap v = e.logSeed j := by
      rw [hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil, hκv, hul]
    have hm0 := (hchar e h3 m).2 ⟨hmi, ⟨v, hvH, hvim, hmv⟩, hLl⟩
    have hlp : ∃ l', lensProp e x j l' := ⟨m, IGBlueprint.Lib.N78_Mxl.lensProp_iff_at.2 ⟨0, hm0⟩⟩
    have hl0 : IGBlueprint.Lib.N78_Mxl.LensAt e (liftA x) (liftB x) j 0 (lensOf e x j) := by
      obtain ⟨k', hk'⟩ := IGBlueprint.Lib.N78_Mxl.lensProp_iff_at.1 (show lensProp e x j (lensOf e x j) from Classical.epsilon_spec hlp)
      obtain rfl := IGBlueprint.Lib.N78_Mxl.one_level hord0 hk' hm0
      exact hk'
    obtain ⟨hni, ⟨v', hv'H, hv'im, hv'⟩, hnd⟩ := (hchar e h3 _).1 hl0
    obtain ⟨-, -, hEq, hvv⟩ := IGBlueprint.LensSame.same_chart ha hC hac hni hmi hnd hLl hv'H hvH hv'im
      hvim hv' hmv
    have hv'v : (lensOf e x j).liftMap v = e.logSeed j := hvv ▸ hv'
    have hproj : ∀ z : ℂ, 0 ≤ z.im → (lensOf e x j).project z = l.project ((κ : ℂ) * z) := by
      intro z hz
      show cexp ((lensOf e x j).liftMap z) = cexp (l.liftMap ((κ : ℂ) * z))
      have hzc : z ∈ closure H := by
        have e1 : H = {w : ℂ | 0 < w.im} := rfl
        rw [e1, Complex.closure_setOf_lt_im]
        exact hz
      rw [hEq hzc, hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil]
    have hcs : ∃ w ∈ H, (lensOf e x j).liftMap w = e.logSeed j := ⟨v, hvH, hv'v⟩
    have hcs' : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
      Classical.epsilon_spec (p := fun w => w ∈ H ∧ (lensOf e x j).liftMap w = e.logSeed j) hcs
    have hcu : chartSeed e x j = v := by
      obtain ⟨-, -, -, -, W5'⟩ := lens_walls ha hC hac hni
      exact W5' hcs'.1 hvH (hcs'.2.trans hv'v.symm)
    have hside : e.side j ≠ j := by
      show e.2.2.1 j ≠ j
      rw [h3]; cases j <;> decide
    have hure' := abs_lt.1 hure
    have hupos : 0 < u.re := by linarith [hure'.1]
    have F : 3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt (l.project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          l.project z ∈ Metric.ball (e.seed j) (e.radius j) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos hupos]; linarith [hure'.1]
      · rw [ite_eq_left hside]; exact hupos
      · intro y hy
        have hy' := abs_lt.1 hy
        have hyy : ‖(y : ℂ) - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hy'.1, hy'.2, hure'.1, hure'.2]
        have hypos : 0 < y := by linarith [hy'.1, hure'.1]
        have h5 := hclose (y : ℂ) (by simp) hyy
        obtain ⟨t, ht⟩ := W2 y hypos
        have h6 : l.project (y : ℂ) = cexp (a.pos t) := by
          show cexp (l.liftMap (y : ℂ)) = _
          rw [ht]
        obtain ⟨σ, hσ, hrun⟩ := (lift_times_inner hlift).1 t
        have h7 : dist (cexp (a.pos t)) (z j) < ε j := by
          rw [← h6]
          have := dist_triangle (l.project (y : ℂ)) (l.project (y₀ : ℂ)) (z j)
          linarith [hδε j]
        exact ⟨σ, hεp j _ h7 σ hσ hrun, by rw [h6, hrun]⟩
      · intro v hv hvi
        have hvy : ‖v - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          have h5 := norm_sub_le_norm_sub_add_norm_sub v (u.re : ℂ) (y₀ : ℂ)
          have h6 : ‖(u.re : ℂ) - (y₀ : ℂ)‖ ≤ h := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact hure.le
          linarith
        have h5 := hclose v hvi hvy
        rw [Metric.mem_ball, hseed, hrad, ← hΦu]
        have := dist_triangle_right (l.project v) (l.project u) (l.project (y₀ : ℂ))
        linarith
    obtain ⟨F1, F2, F3, F4⟩ := F
    refine ⟨hlp, hcs, ?_, ?_, ?_⟩
    · rw [hseed, ← hs']; exact Complex.exp_ne_zero _
    · rw [hw, hrad]; exact Metric.mem_ball_self hr0
    dsimp only
    rw [hcu]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvim, mul_one]
      rw [← hvre, abs_mul, abs_of_pos hκ0, ← hκ, mul_comm] at F1
      exact lt_of_mul_lt_mul_left F1 hκ0.le
    · rw [ite_eq_left hside] at F2 ⊢
      rw [← hvre] at F2
      exact pos_of_mul_pos_right F2 hκ0.le
    · intro y hy
      rw [hvim] at hy
      have h1 : |κ * y - u.re| < u.im := by
        rw [← hvre, ← mul_sub, abs_mul, abs_of_pos hκ0, ← hκ]
        exact (mul_lt_mul_of_pos_left hy hκ0).trans_eq (mul_one κ)
      obtain ⟨σ, hσ, e1⟩ := F3 _ h1
      refine ⟨σ, hσ, ?_⟩
      rw [hproj (y : ℂ) (by simp), ← Complex.ofReal_mul]
      exact e1
    · intro z hz hzi
      rw [hvim, mul_one] at hz
      rw [hproj z hzi]
      refine F4 _ ?_ ?_
      · have e1 : (κ : ℂ) * z - (u.re : ℂ) = (κ : ℂ) * (z - (v.re : ℂ)) := by
          rw [← hvre]; push_cast; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le, ← hκ, mul_comm (5 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hz hκ0.le
      · rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ0.le hzi
  choose s' n' hsz N using N
  set e : Exp := (s', fun _ => r, fun j => !j, n', fun _ => (0, 0)) with he
  have hseed : ∀ j, e.seed j = rat2 (s' j) := fun _ => rfl
  have hrad : ∀ j, e.radius j = (r : ℝ) := fun _ => rfl
  refine ⟨e, show (!false) ≠ (!true) by decide, ?_, fun j => N j e rfl rfl rfl rfl⟩
  rw [hw, hw, hseed, hseed, hrad, hrad]
  refine Metric.ball_disjoint_ball ?_
  have h1 := dist_triangle4 (z false) (rat2 (s' false)) (rat2 (s' true)) (z true)
  have h2 := dist_comm (z false) (rat2 (s' false))
  linarith [hsz false, hsz true]


end IGBlueprint.E3
