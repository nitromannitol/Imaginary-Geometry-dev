import IGBlueprint.Lib.N10_9FinWolff

/-!
# Node 10.9: the logarithmic coordinate of a chart

`G Φ`: the logarithm of a chart on the open half-plane. `near_round`: close points of the round disk have
close logarithms in a fixed window. `limit_pt`, `bdry`: a limit of values of the chart is a value at a limit
point, and a limit outside the range lies on one of the two banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)

/-- **Uniform continuity near a compact set**, with one point outside of it. -/
theorem unif_near {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    {K C : Set X} (hK : IsCompact K) (hC : IsCompact C) (hKC : K ⊆ C) {f : X → Y} {g : X → Z} {U : Set X}
    (hU : ∀ x ∈ K, U ∈ 𝓝[C] x) (hf : ContinuousOn f C) (hi : InjOn f C) (hg : ContinuousOn g (C ∩ U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ K, ∀ y ∈ C, dist (f x) (f y) ≤ ω → y ∈ U ∧ dist (g x) (g y) ≤ ε := by
  by_contra hn
  push Not at hn
  have h1 : ∀ n : ℕ, ∃ p : X × X, p.1 ∈ K ∧ p.2 ∈ C ∧ dist (f p.1) (f p.2) ≤ 1 / ((n : ℝ) + 1) ∧
      ¬ (p.2 ∈ U ∧ dist (g p.1) (g p.2) ≤ ε) := fun n => by
    obtain ⟨x, hx, y, hy, h2, h3⟩ := hn (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(x, y), hx, hy, h2, fun h => absurd h.2 (not_le.2 (h3 h.1))⟩
  choose p hp1 hp2 hp3 hp4 using h1
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hc⟩ := (hK.prod hC).exists_mapClusterPt (f := (atTop : Filter ℕ)) (u := p)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => ⟨hp1 n, hp2 n⟩)))
  have hxC := hKC hx
  set l : Filter (X × X) := 𝓝 (x, y) ⊓ map p atTop with hl
  have hlne : l.NeBot := hc
  have hm : ∀ᶠ q in l, q.1 ∈ K ∧ q.2 ∈ C := (mem_inf_of_right
    (mem_map.2 (univ_mem' fun n => ⟨hp1 n, hp2 n⟩)) : {q : X × X | q.1 ∈ K ∧ q.2 ∈ C} ∈ l)
  have t1 : Tendsto Prod.fst l (𝓝[C] x) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_fst.tendsto (x, y)).mono_left inf_le_left, hm.mono fun q h => hKC h.1⟩
  have t2 : Tendsto Prod.snd l (𝓝[C] y) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_snd.tendsto (x, y)).mono_left inf_le_left, hm.mono fun q h => h.2⟩
  have t3 : Tendsto (fun q : X × X => dist (f q.1) (f q.2)) l (𝓝 0) := by
    have h2 : Tendsto (fun n => dist (f (p n).1) (f (p n).2)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) hp3 tendsto_one_div_add_atTop_nhds_zero_nat
    exact (tendsto_map'_iff.2 h2).mono_left inf_le_right
  have t4 := ((hf x hxC).tendsto.comp t1).dist ((hf y hy).tendsto.comp t2)
  have hxy : x = y := hi hxC hy (dist_eq_zero.1 (tendsto_nhds_unique t4 t3))
  subst hxy
  have hxU : x ∈ U := mem_of_mem_nhdsWithin hxC (hU x hx)
  have t2' : ∀ᶠ q in l, q.2 ∈ U := t2 (hU x hx)
  have t1' : ∀ᶠ q in l, q.1 ∈ U := t1 (hU x hx)
  have hgx := (hg x ⟨hxC, hxU⟩).tendsto
  have t5 : Tendsto Prod.fst l (𝓝[C ∩ U] x) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_fst.tendsto (x, x)).mono_left inf_le_left, (hm.and t1').mono fun q h => ⟨hKC h.1.1, h.2⟩⟩
  have t6 : Tendsto Prod.snd l (𝓝[C ∩ U] x) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_snd.tendsto (x, x)).mono_left inf_le_left, (hm.and t2').mono fun q h => ⟨h.1.2, h.2⟩⟩
  have t7 := (hgx.comp t5).dist (hgx.comp t6)
  rw [dist_self] at t7
  have t8 : ∀ᶠ q in l, q.2 ∈ U ∧ dist (g q.1) (g q.2) ≤ ε :=
    t2'.and ((t7.eventually (gt_mem_nhds hε)).mono fun q h => le_of_lt h)
  have t9 : ∀ᶠ q in l, ¬ (q.2 ∈ U ∧ dist (g q.1) (g q.2) ≤ ε) :=
    mem_inf_of_right (mem_map.2 (univ_mem' hp4))
  obtain ⟨q, h2, h3⟩ := (t8.and t9).exists
  exact h3 h2

/-- The closed window of the strip. -/
def win0 (A : ℝ) : Set ℂ := {z | z ∈ Sclosed ∧ |z.re| ≤ A}

theorem isCompact_win0 (A : ℝ) : IsCompact (win0 A) := by
  have e : win0 A = Complex.equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc 0 π) := by
    ext z; simp [win0, Sclosed, abs_le]; tauto
  rw [e]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)

theorem logPoint_ne {z : ℂ} : logPoint z ≠ pt 0 ∧ logPoint z ≠ pole :=
  ⟨fun h => Complex.exp_ne_zero z (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩

/-- **Close points of the round disk have close logarithms.** -/
theorem near_round (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ω : ℝ, 0 < ω ∧ ∀ z ∈ win0 A, ∀ q ∈ closure half,
    ‖toRound (logPoint z) - toRound q‖ ≤ ω → q ≠ pt 0 ∧ q ≠ pole ∧ ‖z - lg q‖ ≤ ε := by
  obtain ⟨ω, hω, H⟩ := unif_near (K := logPoint '' win0 A) (C := closure half) (f := toRound) (g := lg)
    (U := {pt 0, pole}ᶜ) ((isCompact_win0 A).image continuous_logPoint) isClosed_closure.isCompact
    (by rintro _ ⟨z, hz, rfl⟩; exact logPoint_mem hz.1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      refine mem_nhdsWithin_of_mem_nhds ((Set.toFinite {pt 0, pole}).isClosed.isOpen_compl.mem_nhds ?_)
      rintro (h | h)
      · exact logPoint_ne.1 h
      · exact logPoint_ne.2 h)
    continuousOn_toRound injOn_toRound continuousOn_lg hε
  refine ⟨ω, hω, fun z hz q hq h => ?_⟩
  obtain ⟨h1, h2⟩ := H _ ⟨z, hz, rfl⟩ q hq (by rwa [dist_eq_norm])
  rw [lg_logPoint hz.1, dist_eq_norm] at h2
  exact ⟨fun e => h1 (Or.inl e), fun e => h1 (Or.inr e), h2⟩

/-! ### The logarithm of a chart -/

/-- The logarithm of a chart. -/
def G (Φ : SphereMap) (v : ℂ) : ℂ := lg (Φ (pt v))

variable {Φ : SphereMap}

theorem half_ne {p : Sph} (hp : p ∈ half) : p ≠ pt 0 ∧ p ≠ pole := by
  obtain ⟨z, hz, rfl⟩ := hp
  refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
  rw [OnePoint.coe_injective h] at hz
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

theorem G_spec (hΦ : Zp Φ) {v : ℂ} (hv : v ∈ H) : G Φ v ∈ Sopen ∧ logPoint (G Φ v) = Φ (pt v) := by
  have h1 := hΦ.up (show pt v ∈ half from ⟨v, hv, rfl⟩)
  obtain ⟨h2, h3⟩ := half_ne h1
  obtain ⟨h4, h5⟩ := lg_spec (subset_closure h1) h2 h3
  refine ⟨⟨lt_of_le_of_ne h4.1 fun h => ?_, lt_of_le_of_ne h4.2 fun h => ?_⟩, h5⟩
  · refine disjoint_left.1 (ChartChoice.disjoint_half_ray .right) h1 ?_
    rw [← h5]; exact subset_closure (N9_3Fin.logPoint_bank (s := .right) (h.symm : (G Φ v).im = 0))
  · refine disjoint_left.1 (ChartChoice.disjoint_half_ray .left) h1 ?_
    rw [← h5]; exact subset_closure (N9_3Fin.logPoint_bank (s := .left) (h : (G Φ v).im = π))

theorem G_cont (hΦ : Zp Φ) : ContinuousOn (G Φ) H := by
  refine continuousOn_lg.comp (hΦ.cont.comp OnePoint.continuous_coe.continuousOn
    fun v hv => subset_closure ⟨v, hv, rfl⟩) fun v hv => ?_
  have h1 := hΦ.up (show pt v ∈ half from ⟨v, hv, rfl⟩)
  obtain ⟨h2, h3⟩ := half_ne h1
  exact ⟨subset_closure h1, by rintro (h | h); exacts [h2 h, h3 h]⟩

theorem G_inj (hΦ : Zp Φ) : InjOn (G Φ) H := fun v hv w hw e => by
  have h1 : Φ (pt v) = Φ (pt w) := by rw [← (G_spec hΦ hv).2, ← (G_spec hΦ hw).2, e]
  exact OnePoint.coe_injective (hΦ.injh ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ h1)

theorem G_open (hΦ : Zp Φ) {S : Set ℂ} (hS : IsOpen S) (hSH : S ⊆ H) : IsOpen (G Φ '' S) := by
  have e : G Φ '' S = logPoint ⁻¹' (Φ '' (pt '' S)) ∩ Sopen := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := G_spec hΦ (hSH hv)
      exact ⟨by rw [mem_preimage, h2]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩, h1⟩
    · rintro ⟨⟨_, ⟨v, hv, rfl⟩, h1⟩, h2⟩
      refine ⟨v, hv, ?_⟩
      show lg (Φ (pt v)) = z
      rw [h1, lg_logPoint ⟨h2.1.le, h2.2.le⟩]
  rw [e]
  refine ((hΦ.isOpen_sub hS hSH).preimage continuous_logPoint).inter ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- **A limit of values is a value at a limit point.** -/
theorem limit_pt (hΦ : Zp Φ) {S : Set ℂ} (hS : S ⊆ H) {x : ℂ} (hx : x ∈ closure (G Φ '' S)) :
    ∃ p : Sph, p ∈ closure (pt '' S : Set Sph) ∧ Φ p = logPoint x := by
  have hsub : closure (pt '' S) ⊆ closure half := closure_mono (image_mono hS)
  have hc : IsClosed (Φ '' closure (pt '' S)) :=
    ((isClosed_closure (X := Sph) (s := pt '' S)).isCompact.image_of_continuousOn (hΦ.cont.mono hsub)).isClosed
  have h1 : logPoint x ∈ closure (logPoint '' (G Φ '' S)) :=
    image_closure_subset_closure_image continuous_logPoint ⟨x, hx, rfl⟩
  have h2 : logPoint '' (G Φ '' S) ⊆ Φ '' closure (pt '' S) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨pt v, subset_closure ⟨v, hv, rfl⟩, (G_spec hΦ (hS hv)).2.symm⟩
  exact closure_minimal h2 hc h1

/-- A boundary point of the half-plane is in the closure of a ray. -/
theorem bdry_ray {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : ∃ s : Side, p ∈ closure s.physicalRay := by
  rcases closed_half_cases hp with rfl | ⟨z, hz, rfl⟩
  · exact ⟨.right, N5_2Fin.pole_closure _⟩
  · have h0 : z.im = 0 := le_antisymm (not_lt.1 fun h => hn ⟨z, h, rfl⟩) hz
    have e : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h0]
    rcases lt_trichotomy z.re 0 with h | h | h
    · exact ⟨.left, subset_closure ⟨z.re, by show 0 < Side.left.sign * z.re; simpa [Side.sign] using h,
        by rw [e]; simp [realPt]⟩⟩
    · refine ⟨.right, ?_⟩
      rw [e, h]; simpa using N5_2Fin.pt_zero_closure .right
    · exact ⟨.right, subset_closure ⟨z.re, by show 0 < Side.right.sign * z.re; simpa [Side.sign] using h,
        by rw [e]; simp [realPt]⟩⟩

/-- **A limit of values outside the range is on a bank.** -/
theorem bdry (hΦ : Zp Φ) {x : ℂ} (hx : x ∈ closure (G Φ '' H)) (hn : x ∉ G Φ '' H) (hxo : x ∈ Sopen) :
    ∃ s : Side, x ∈ bankLog Φ s := by
  obtain ⟨p, hp, hpx⟩ := limit_pt hΦ subset_rfl hx
  by_cases hph : p ∈ half
  · obtain ⟨v, hv, rfl⟩ := hph
    refine absurd ⟨v, hv, ?_⟩ hn
    show lg (Φ (pt v)) = x
    rw [hpx, lg_logPoint ⟨hxo.1.le, hxo.2.le⟩]
  · obtain ⟨s, hs⟩ := bdry_ray hp hph
    exact ⟨s, ⟨hxo.1.le, hxo.2.le⟩, p, hs, hpx⟩

/-- **A connected set of the open strip that meets the range and no bank is in the range.** -/
theorem in_range (hΦ : Zp Φ) {S : Set ℂ} (hS : IsPreconnected S) (hSo : S ⊆ Sopen)
    (hb : ∀ x ∈ S, ∀ s, x ∉ bankLog Φ s) (hne : (S ∩ G Φ '' H).Nonempty) : S ⊆ G Φ '' H :=
  hS.subset_of_closure_inter_subset (G_open hΦ N1_1.isOpen_H subset_rfl) hne fun x hx => by
    by_contra hn
    obtain ⟨s, hs⟩ := bdry hΦ hx.1 hn (hSo hx.2)
    exact hb x hx.2 s hs

end IGBlueprint.Lib.N10_9Fin
