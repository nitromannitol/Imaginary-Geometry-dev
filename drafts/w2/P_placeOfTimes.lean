import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N77_0Dil
import IGBlueprint.Lib.N29_7Branches

/-! `place_of_times` of the root of `opening` (node 78.1). The words of 78.1 carry their own copies of the definitions
of `S77OrderedData` (identical text), so they cannot be imported together with the lemmas on lines used here: the
definitions up to `place` are copied word for word from the words and the root. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- Seeds, spot radii, lens type, log branch and receiver arc, for the two colours. `false` is the colour of `x.1`. -/
abbrev Exp := (Bool → ℚ × ℚ) × (Bool → ℚ) × (Bool → Bool) × (Bool → ℤ) × (Bool → ℚ × ℚ)

namespace Exp

def seed (e : Exp) (j : Bool) : ℂ := ((e.1 j).1 : ℝ) + ((e.1 j).2 : ℝ) * Complex.I
def radius (e : Exp) (j : Bool) : ℝ := (e.2.1 j : ℝ)
/-- `true`: the lens between the first path and the second; `false`: between the second and the next copy of the first. -/
def side (e : Exp) (j : Bool) : Bool := e.2.2.1 j
def logSeed (e : Exp) (j : Bool) : ℂ := Complex.log (e.seed j) + (e.2.2.2.1 j : ℝ) * (fullTurn : ℝ) * Complex.I
def arc (e : Exp) (j : Bool) : Set ℝ := Ioo ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ)

end Exp

def pr (x : DirectedPair) (j : Bool) : Curve := if j then x.2 else x.1

def liftA (x : DirectedPair) : Passage := heldLift x.1
def liftB (x : DirectedPair) : Passage := relativeLift (liftA x) x.2

def lensProp (e : Exp) (x : DirectedPair) (j : Bool) (l : Lens) : Prop :=
  (if e.side j then l.incident (liftA x) (liftB x) else l.incident (liftB x) ((liftA x).translate 1)) ∧
    l.scaled ∧ e.logSeed j ∈ points l.dom

def lensOf (e : Exp) (x : DirectedPair) (j : Bool) : Lens := Classical.epsilon (lensProp e x j)

/-- The seed in the chart of its lens. -/
def chartSeed (e : Exp) (x : DirectedPair) (j : Bool) : ℂ :=
  Classical.epsilon fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j

/-- Open rational time intervals on the two paths: at any times in them the point is visited once, and no piece before
such a time meets a piece from such a time on, of the same path or of the other one. -/
def goodTimes (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  (∀ j, (0 : ℝ) < (I j).1 ∧ ((I j).1 : ℝ) < (I j).2 ∧ ((I j).2 : ℝ) < 1) ∧
  ∀ a : Bool → ℝ, (∀ j, a j ∈ Ioo ((I j).1 : ℝ) (I j).2) → ∀ j : Bool,
    (pr x j).times ((pr x j).run (a j)) = {a j} ∧
    ∀ i : Bool, Disjoint ((pr x j).run '' Ico 0 (a j)) ((pr x i).run '' Icc (a i) 1)

/-- The index `e` sits at the good times `I`: two different lenses, two disjoint disks, and in each chart a route from the
seed to a good point of the own line, inside the disk. The receiver arcs of `e` are not used. -/
def place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    ∃ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) ∧
      (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
      ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = chartSeed e x j ∧ c 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H) ∧
        ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)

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

/-! ### The times of a lifted line -/

private theorem lift_times {a : Passage} {X : Curve} (h : a.lifts X) :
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

theorem place_of_times (hp : p.good) (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, ∀ I, goodTimes x I → ∃ e : Exp, place e x I := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord I hI
  change orderedLifts (liftA x) (liftB x) x at hord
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
  have LA := lift_times hA
  have LB := lift_times hB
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
  have hlog : ∀ j, ∃ n : ℤ, q j = Complex.log (rat2 (s j)) + (n : ℝ) * (fullTurn : ℝ) * Complex.I := by
    intro j
    have h : cexp (q j) = cexp (Complex.log (rat2 (s j))) := by
      rw [Complex.exp_log (by rw [← hqs j]; exact Complex.exp_ne_zero _), hqs j]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    rw [hn]
    simp only [fullTurn]
    push_cast
    ring
  choose n hn using hlog
  set e : Exp := (s, fun _ => r, fun j => !j, n, fun _ => (0, 0)) with he
  have hseed : ∀ j, e.seed j = rat2 (s j) := fun _ => rfl
  have hrad : ∀ j, e.radius j = (r : ℝ) := fun _ => rfl
  have hlseed : ∀ j, e.logSeed j = q j := fun j => (hn j).symm
  have hw : ∀ j, points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    fun j => Metric.isOpen_ball.interior_eq
  have hsz : ∀ j, dist (rat2 (s j)) (z j) < δ / 4 := fun j => by rw [← hqs j]; exact hqd j
  refine ⟨e, show (!false) ≠ (!true) by decide, ?_, fun j => ?_⟩
  · rw [hw, hw, hseed, hseed, hrad, hrad]
    refine Metric.ball_disjoint_ball ?_
    have h1 := dist_triangle4 (z false) (rat2 (s false)) (rat2 (s true)) (z true)
    have h2 := dist_comm (z false) (rat2 (s false))
    linarith [hsz false, hsz true]
  have hlp : ∃ l, lensProp e x j l := by
    obtain ⟨l, h1, h2, h3⟩ := hex j
    exact ⟨l, h1, h2, by rw [hlseed]; exact h3⟩
  have hspec : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hlp
  have hq : q j ∈ points (lensOf e x j).dom := by rw [← hlseed]; exact hspec.2.2
  have hA' := hall j (lensOf e x j) hspec.1 hq
  have hcs : ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j := by rw [hlseed]; exact hA'.1
  have hcs' : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) hcs
  obtain ⟨y, hy, ha, γ, hγ, hγ0, hγ1, hγH, hγd⟩ := hA'.2 _ hcs'.1 (hcs'.2.trans (hlseed j))
  have hr0 : (0 : ℝ) < r := by linarith
  refine ⟨hlp, hcs, ?_, ?_, y, ?_, ha, γ, hγ, hγ0, hγ1, hγH, fun t ht => ?_⟩
  · rw [hseed, ← hqs j]; exact Complex.exp_ne_zero _
  · rw [hw, hrad]; exact Metric.mem_ball_self hr0
  · have h : e.side j ≠ j := by
      show (!j) ≠ j
      cases j <;> decide
    rw [ite_eq_left h]; exact hy
  · rw [Metric.mem_ball, hseed, hrad]
    have h1 := dist_triangle ((lensOf e x j).project (γ t)) (z j) (rat2 (s j))
    rw [dist_comm (z j)] at h1
    linarith [hγd t ht, hsz j]

#print axioms place_of_times

end IGBlueprint.E3
