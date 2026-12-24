import IGBlueprint.Lib.N76_4Defs
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Node 76.4: the welding with a removable seam is unique

No probability. The complement of the seam is filled by the bead discs. Two solutions have the same clocks on the
bead shores, so one change of the time of the curves matches the two sets of discs on their boundaries. The maps
of the discs then glue to a homeomorphism of the sphere, which is conformal off the seam, hence a Moebius map
fixing three points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_4Rigid

open IGBlueprint
open IGBlueprint.Lib.CurveBorel
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ## Gluing closed discs hung on a curve -/

/-- A family of closed discs, images of the closed half plane, hung on a curve. -/
structure Pearls (α : unitInterval → Sph) (J : Set ℕ) (G : ℕ → Sph → Sph) : Prop where
  curve : Continuous α
  cont : ∀ n ∈ J, ContinuousOn (G n) (closure half)
  inj : ∀ n ∈ J, InjOn (G n) half
  bdry : ∀ n ∈ J, ∀ q ∈ closure half, q ∉ half → G n q ∈ range α
  off : ∀ n ∈ J, ∀ q ∈ half, G n q ∉ range α
  opn : ∀ n ∈ J, IsOpen (G n '' half)
  dis : ∀ n ∈ J, ∀ k ∈ J, (G n '' half ∩ G k '' half).Nonempty → n = k
  cov : ∀ z ∉ range α, ∃ n ∈ J, z ∈ G n '' half
  small : ∀ ε > (0 : ℝ), {n ∈ J | ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half,
    ε ≤ dist (G n q) (G n q')}.Finite

theorem contOn_image {K X Y : Type*} [TopologicalSpace K] [T2Space K] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : K → X} {s : Set K} (hs : IsCompact s) (hf : ContinuousOn f s) {Φ : X → Y}
    (h : ContinuousOn (Φ ∘ f) s) : ContinuousOn Φ (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 h t ht
  refine ⟨f '' (u ∩ s), ((hs.inter_left hu).image_of_continuousOn (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, k, hk, rfl⟩
    have h1 : k ∈ (Φ ∘ f) ⁻¹' t ∩ s := ⟨hx, hk⟩
    rw [e] at h1
    exact ⟨⟨k, h1, rfl⟩, k, hk, rfl⟩
  · rintro ⟨⟨k, hk, rfl⟩, hx⟩
    rw [← e] at hk
    exact ⟨hk.1, hx⟩

theorem half_disc_compact {α : unitInterval → Sph} {J : Set ℕ} {G : ℕ → Sph → Sph} (P : Pearls α J G)
    {n : ℕ} (hn : n ∈ J) : IsCompact (G n '' closure half) :=
  isClosed_closure.isCompact.image_of_continuousOn (P.cont n hn)

/-- A connected set which meets a disc and leaves its closure meets its boundary. -/
theorem near_bdry {α : unitInterval → Sph} {J : Set ℕ} {G : ℕ → Sph → Sph} (P : Pearls α J G) {V : Set Sph}
    (hV : IsPreconnected V) {m : ℕ} (hm : m ∈ J) (h1 : (V ∩ G m '' half).Nonempty)
    (h2 : ∃ y ∈ V, y ∉ G m '' closure half) : ∃ q ∈ closure half, q ∉ half ∧ G m q ∈ V := by
  have hcl : closure (G m '' half) ⊆ G m '' closure half :=
    closure_minimal (image_mono subset_closure) (half_disc_compact P hm).isClosed
  by_contra hcon
  push Not at hcon
  have hsub : V ⊆ G m '' half ∪ (closure (G m '' half))ᶜ := by
    intro x hx
    by_cases hxc : x ∈ closure (G m '' half)
    · obtain ⟨q, hq, rfl⟩ := hcl hxc
      by_cases hqh : q ∈ half
      · exact Or.inl ⟨q, hqh, rfl⟩
      · exact absurd hx (hcon q hq hqh)
    · exact Or.inr hxc
  obtain ⟨y, hyV, hy⟩ := h2
  obtain ⟨x, _, hx1, hx2⟩ := hV _ _ (P.opn m hm) isClosed_closure.isOpen_compl hsub h1
    ⟨y, hyV, fun h => hy (hcl h)⟩
  exact hx2 (subset_closure hx1)

theorem glue {α α' : unitInterval → Sph} {J : Set ℕ} {G G' : ℕ → Sph → Sph} (P : Pearls α J G)
    (P' : Pearls α' J G') {h : unitInterval → unitInterval} (hh : Continuous h)
    (hA : ∀ s t, α s = α t → α' (h s) = α' (h t))
    (hm : ∀ n ∈ J, ∀ q ∈ closure half, q ∉ half → ∀ u, G n q = α u → G' n q = α' (h u)) :
    ∃ Φ : Sph → Sph, Continuous Φ ∧ (∀ u, Φ (α u) = α' (h u)) ∧
      ∀ n ∈ J, ∀ q ∈ closure half, Φ (G n q) = G' n q := by
  classical
  let Φ : Sph → Sph := fun z =>
    if hz : z ∈ range α then α' (h hz.choose) else
      if hz' : ∃ n, n ∈ J ∧ ∃ q, q ∈ half ∧ G n q = z then G' hz'.choose hz'.choose_spec.2.choose else z
  have onCurve : ∀ u, Φ (α u) = α' (h u) := by
    intro u
    have hz : α u ∈ range α := ⟨u, rfl⟩
    simp only [Φ, dif_pos hz]
    exact hA _ _ hz.choose_spec
  have onDisc : ∀ n ∈ J, ∀ q ∈ half, Φ (G n q) = G' n q := by
    intro n hn q hq
    have hz : G n q ∉ range α := P.off n hn q hq
    have hz' : ∃ m, m ∈ J ∧ ∃ r, r ∈ half ∧ G m r = G n q := ⟨n, hn, q, hq, rfl⟩
    simp only [Φ, dif_neg hz, dif_pos hz']
    have key : ∀ m r, m ∈ J → r ∈ half → G m r = G n q → G' m r = G' n q := by
      intro m r hmJ hr e
      have hmn : m = n := P.dis m hmJ n hn ⟨G n q, ⟨r, hr, e⟩, ⟨q, hq, rfl⟩⟩
      subst hmn
      rw [P.inj m hmJ hr hq e]
    exact key _ _ hz'.choose_spec.1 hz'.choose_spec.2.choose_spec.1 hz'.choose_spec.2.choose_spec.2
  have onClosed : ∀ n ∈ J, ∀ q ∈ closure half, Φ (G n q) = G' n q := by
    intro n hn q hq
    by_cases hqh : q ∈ half
    · exact onDisc n hn q hqh
    obtain ⟨u, hu⟩ := P.bdry n hn q hq hqh
    rw [hm n hn q hq hqh u hu.symm, ← hu]
    exact onCurve u
  refine ⟨Φ, ?_, onCurve, onClosed⟩
  have hcurve : ContinuousOn Φ (range α) := by
    rw [← image_univ]
    refine contOn_image isCompact_univ P.curve.continuousOn ?_
    refine ((P'.curve.comp hh).continuousOn).congr fun u _ => ?_
    exact onCurve u
  have hdisc : ∀ n ∈ J, ContinuousOn Φ (G n '' closure half) := by
    intro n hn
    refine contOn_image isClosed_closure.isCompact (P.cont n hn) ?_
    exact (P'.cont n hn).congr fun q hq => onClosed n hn q hq
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine tendsto_iff_ultrafilter.2 fun g hg => ?_
  obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (g.map Φ) (by simp)
  have hw' : Tendsto Φ g (𝓝 w) := hw
  have onSet : ∀ s : Set Sph, IsClosed s → ContinuousOn Φ s → s ∈ g → Tendsto Φ g (𝓝 (Φ z)) := by
    intro s hs hc hsg
    have hzs : z ∈ s := hs.closure_eq ▸ mem_closure_iff_ultrafilter.2 ⟨g, hsg, hg⟩
    exact (hc z hzs).mono_left (le_inf hg (le_principal_iff.2 hsg))
  by_cases hR : range α ∈ g
  · exact onSet _ (isCompact_range P.curve).isClosed hcurve hR
  by_cases hD : ∃ n ∈ J, G n '' closure half ∈ g
  · obtain ⟨n, hn, hng⟩ := hD
    exact onSet _ (half_disc_compact P hn).isClosed (hdisc n hn) hng
  push Not at hD
  suffices hwz : w = Φ z by rwa [hwz] at hw'
  have claim : ∀ ε > (0 : ℝ), ∃ u, dist (α u) z < ε ∧ dist (α' (h u)) w < 3 * ε := by
    intro ε hε
    have hF := P'.small ε hε
    obtain ⟨V, hVn, hVc, hVs⟩ :=
      (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) z _ (Metric.ball_mem_nhds z hε)
    obtain ⟨V', hV'n, hV'c, hV's⟩ :=
      (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) w _ (Metric.ball_mem_nhds w hε)
    have hVg : V ∈ g := hg hVn
    have hV'g : Φ ⁻¹' V' ∈ g := hw' hV'n
    have hFg : (⋃ n ∈ {n ∈ J | ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half,
        ε ≤ dist (G' n q) (G' n q')}, G n '' closure half) ∉ g := by
      intro hc
      obtain ⟨n, hn, hng⟩ := (Ultrafilter.finite_biUnion_mem_iff hF).1 hc
      exact hD n hn.1 hng
    have hT := inter_mem (inter_mem hVg hV'g)
      (inter_mem (Ultrafilter.compl_mem_iff_notMem.2 hR) (Ultrafilter.compl_mem_iff_notMem.2 hFg))
    obtain ⟨y, ⟨hyV, hyV'⟩, hyR, hyF⟩ := Ultrafilter.nonempty_of_mem hT
    obtain ⟨m, hmJ, q0, hq0, rfl⟩ := P.cov y hyR
    have hmF : ¬ ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half, ε ≤ dist (G' m q) (G' m q') := by
      intro hc
      refine hyF (mem_biUnion (x := m) ?_ ⟨q0, subset_closure hq0, rfl⟩)
      exact ⟨hmJ, hc⟩
    obtain ⟨y1, hy1V, hy1⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem hVg (Ultrafilter.compl_mem_iff_notMem.2 (hD m hmJ)))
    obtain ⟨q, hq, hqh, hqV⟩ := near_bdry P hVc hmJ ⟨_, hyV, q0, hq0, rfl⟩ ⟨y1, hy1V, hy1⟩
    have hpre : Φ ⁻¹' (G' m '' closure half) ⊆ G m '' half ∪ range α := by
      intro x hx
      by_cases hxR : x ∈ range α
      · exact Or.inr hxR
      obtain ⟨k, hkJ, r, hr, rfl⟩ := P.cov x hxR
      obtain ⟨r', hr', e⟩ := hx
      rw [onDisc k hkJ r hr] at e
      have hr'h : r' ∈ half := by
        by_contra hc
        exact P'.off k hkJ r hr (e ▸ P'.bdry m hmJ r' hr' hc)
      have hmk : m = k := P'.dis m hmJ k hkJ ⟨G' k r, ⟨r', hr'h, e⟩, ⟨r, hr, rfl⟩⟩
      subst hmk
      exact Or.inl ⟨r, hr, rfl⟩
    have hbig : Φ ⁻¹' (G' m '' closure half) ∉ g := by
      intro hc
      rcases Ultrafilter.union_mem_iff.1 (mem_of_superset hc hpre) with h1 | h1
      · exact hD m hmJ (mem_of_superset h1 (image_mono subset_closure))
      · exact hR h1
    obtain ⟨y2, hy2V, hy2⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem hV'g (Ultrafilter.compl_mem_iff_notMem.2 hbig))
    have hyq0 : G' m q0 ∈ V' := by
      rw [← onDisc m hmJ q0 hq0]
      exact hyV'
    obtain ⟨q', hq', hq'h, hq'V⟩ := near_bdry P' hV'c hmJ ⟨_, hyq0, q0, hq0, rfl⟩ ⟨Φ y2, hy2V, hy2⟩
    obtain ⟨u, hu⟩ := P.bdry m hmJ q hq hqh
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      exact hVs hqV
    · have e : α' (h u) = G' m q := (hm m hmJ q hq hqh u hu.symm).symm
      have h1 : dist (G' m q) (G' m q') < ε :=
        not_le.1 fun hc => hmF ⟨q, ⟨hq, hqh⟩, q', ⟨hq', hq'h⟩, hc⟩
      have h2 : dist (G' m q') w < ε := hV's hq'V
      have h3 := dist_triangle (G' m q) (G' m q') w
      rw [e]
      linarith
  have hgraph : IsClosed (range fun u => (α u, α' (h u))) :=
    (isCompact_range (P.curve.prodMk (P'.curve.comp hh))).isClosed
  have hmem : (z, w) ∈ closure (range fun u => (α u, α' (h u))) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u, h1, h2⟩ := claim (ε / 4) (by linarith)
    refine ⟨_, mem_range_self u, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_comm]
      show dist (α u) z < ε
      linarith
    · rw [dist_comm]
      show dist (α' (h u)) w < ε
      linarith
  rw [hgraph.closure_eq] at hmem
  obtain ⟨u, hu⟩ := hmem
  have h1 : α u = z := congrArg Prod.fst hu
  have h2 : α' (h u) = w := congrArg Prod.snd hu
  rw [← h1, onCurve, h2]

/-! ## The closed half plane on the sphere -/

theorem pt_continuous : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

theorem pt_injective : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

@[simp] theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := pt_injective.mem_set_image

theorem pt_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  refine image_closure_subset_closure_image pt_continuous (s := QuantumZipper.H) ⟨z, ?_, rfl⟩
  show z ∈ closure {w : ℂ | 0 < w.im}
  rw [Complex.closure_setOfPred_lt_im]
  exact hz

theorem pt_nat_tendsto : Tendsto (fun n : ℕ => pt ((n : ℂ) * Complex.I)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 : Tendsto (pt : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) := OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

theorem pole_closure_half : pole ∈ closure half := by
  refine isClosed_closure.mem_of_tendsto pt_nat_tendsto (Eventually.of_forall fun n => ?_)
  exact pt_closure_half (by simp)

theorem bdry_cases {q : Sph} (hq : q ∈ closure half) (hqh : q ∉ half) :
    q = pole ∨ ∃ x : ℝ, q = pt x := by
  by_cases h : q = pole
  · exact Or.inl h
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  right
  have h1 : closure half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
    refine closure_minimal ?_ (OnePoint.isOpen_image_coe.2
      (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have hab := pt_injective e
    subst hab
    exact lt_asymm (show 0 < b.im from ha) hb
  have h2 : ¬ z.im < 0 := fun hc => h1 hq ⟨z, hc, rfl⟩
  have h3 : ¬ 0 < z.im := fun hc => hqh (pt_half.2 hc)
  refine ⟨z.re, congrArg pt (Complex.ext (by simp) ?_)⟩
  simpa using le_antisymm (not_lt.1 h3) (not_lt.1 h2)

/-! ## The discs of one solution -/

/-- The point of the model disc seen in logarithmic coordinates. -/
def disc (F : SphereMap) (q : Sph) : Sph := pt (Complex.exp (value (F q)))

/-- The reversal of the real line which the left shore carries. -/
def sgn (s : Side) (y : ℝ) : ℝ := if s = .left then -y else y

theorem sgn_sgn (s : Side) (y : ℝ) : sgn s (sgn s y) = y := by
  unfold sgn
  split <;> simp

theorem sgn_continuous (s : Side) : Continuous (sgn s) := by
  unfold sgn
  split
  · exact continuous_neg
  · exact continuous_id

/-- The point of the real line where the shore `s` passes at the time `x`. -/
def edge (s : Side) (x : ℝ) : ℝ := sgn s (Real.exp x)

theorem beadData {A : Curve} (hA : A.start = pt 0) {B : QuantumBead} (hB : B.geometry A) :
    ∃ (F : SphereMap) (a b : Side → ℝ) (u : Side → ℝ → ℝ),
      (∀ s, 0 < a s ∧ a s < b s ∧ b s < 1) ∧ ContinuousOn (disc F) (closure half) ∧ InjOn (disc F) half ∧
      disc F '' half = B.openDisk ∧ B.openDisk ∈ componentsOf A.traceᶜ ∧
      (∀ s, Continuous (u s)) ∧ (∀ s, StrictMono (u s)) ∧ (∀ s, range (u s) = Ioo (a s) (b s)) ∧
      (∀ s y, B.bank s y = u s (sgn s y)) ∧ (∀ s x, disc F (pt (edge s x)) = A.run (u s x)) ∧
      (∀ s, disc F (pt 0) = A.run (a s)) ∧ disc F pole = A.run (b .right) ∧
      DifferentiableOn ℂ (fun w => Complex.exp (value (F (pt w)))) QuantumZipper.H := by
  obtain ⟨_, p, a, b, U, F, _, _, hp, hab, hR⟩ := hB
  obtain ⟨hL, hL', _, hchart, hbij, hcomp, _, hwall⟩ := hR
  obtain ⟨⟨⟨⟨_, _, hFbij, _, hFd⟩, hFc⟩, h0, hinf⟩, hFinj⟩ := hchart
  choose u huc hum hur hub huw using hwall
  have hmem : ∀ s x, u s x ∈ Ioo (a s) (b s) := fun s x => (hur s) ▸ mem_range_self x
  have h01 : ∀ s x, u s x ∈ Ioo (0 : ℝ) 1 := fun s x =>
    ⟨(hab s).1.trans (hmem s x).1, (hmem s x).2.trans (hab s).2.2⟩
  have hproj : ∀ w, beadProjection A w = pt (Complex.exp w) := by
    intro w
    unfold beadProjection
    rw [if_neg (by rw [hA]; exact pt_ne_pole 0)]
  have hper : ∀ s t, Complex.exp (beadWall p s t) = Complex.exp (p t) := by
    intro s t
    unfold beadWall
    split
    · rw [Complex.exp_add]
      have : Complex.exp (fullTurn * Complex.I) = 1 := by
        unfold fullTurn
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    · rfl
  have hwp : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → pt (Complex.exp (beadWall p s t)) = A.run t := by
    intro s t ht
    rw [hper, ← hproj]
    exact hp t ht
  have hedge : ∀ s x, F (pt (edge s x)) = pt (beadWall p s (u s x)) := by
    intro s x
    have h := huw s x
    have e : Complex.exp ((x : ℂ) + (if s = .left then π else 0) * Complex.I) = (edge s x : ℂ) := by
      unfold edge sgn
      rw [Complex.exp_add]
      split
      · rw [Complex.exp_pi_mul_I]
        push_cast
        ring
      · push_cast
        simp
    rwa [e] at h
  have hwall' : ∀ s x, disc F (pt (edge s x)) = A.run (u s x) := by
    intro s x
    unfold disc
    rw [hedge, value_pt]
    exact hwp s _ (h01 s x)
  have ha01 : ∀ s, a s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨(hab s).1, (hab s).2.1.trans (hab s).2.2⟩
  have hfin : ∀ q ∈ closure half, ∃ w : ℂ, F q = pt w := by
    intro q hq
    by_cases hqh : q ∈ half
    · obtain ⟨w, _, hw⟩ := hFbij.mapsTo hqh
      exact ⟨w, hw.symm⟩
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact ⟨_, hinf⟩
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .left (u .left (Real.log (-x)))))⟩
      have e : edge .left (Real.log (-x)) = x := by
        unfold edge sgn
        rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
      rw [← hedge, e]
    · subst hx
      exact ⟨_, h0⟩
    · refine ⟨_, (?_ : F (pt (x : ℂ)) = pt (beadWall p .right (u .right (Real.log x))))⟩
      have e : edge .right (Real.log x) = x := by
        unfold edge sgn
        rw [if_neg (by decide), Real.exp_log hx]
      rw [← hedge, e]
  have hdisc_half : ∀ q ∈ half, ∃ w ∈ U, F q = pt w ∧ disc F q = beadProjection A w := by
    intro q hq
    obtain ⟨w, hw, e⟩ := hFbij.mapsTo hq
    refine ⟨w, hw, e.symm, ?_⟩
    unfold disc
    rw [← e, value_pt, hproj]
  refine ⟨F, a, b, u, hab, ?_, ?_, ?_, hcomp, huc, hum, hur, hub, hwall', ?_, ?_, ?_⟩
  · have hv : ContinuousOn value (range (pt : ℂ → Sph)) := by
      rintro _ ⟨z, rfl⟩
      exact (OnePoint.continuousAt_coe.2 continuous_id.continuousAt).continuousWithinAt
    have h1 : ContinuousOn (fun q => value (F q)) (closure half) :=
      hv.comp hFc fun q hq => by
        obtain ⟨w, hw⟩ := hfin q hq
        exact ⟨w, hw.symm⟩
    exact pt_continuous.comp_continuousOn (Complex.continuous_exp.comp_continuousOn h1)
  · intro q hq r hr e
    obtain ⟨w, hw, eq, hq'⟩ := hdisc_half q hq
    obtain ⟨w', hw', er, hr'⟩ := hdisc_half r hr
    rw [hq', hr'] at e
    have := hbij.injOn hw hw' e
    subst this
    exact hFinj (subset_closure hq) (subset_closure hr) (eq.trans er.symm)
  · ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, _, e⟩ := hdisc_half q hq
      rw [e]
      exact hbij.mapsTo hw
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hz
      obtain ⟨q, hq, e⟩ := hFbij.surjOn (mem_image_of_mem pt hw)
      refine ⟨q, hq, ?_⟩
      unfold disc
      rw [e, value_pt, hproj]
  · intro s
    unfold disc
    rw [h0, value_pt]
    cases s
    · rw [hL]
      exact hwp _ _ (ha01 _)
    · exact hwp _ _ (ha01 _)
  · unfold disc
    rw [hinf, value_pt]
    exact hwp _ _ ⟨(hab _).1.trans (hab _).2.1, (hab _).2.2⟩
  · intro w hw
    have hq : pt w ∈ half := pt_half.2 hw
    obtain ⟨v, _, e⟩ := hFbij.mapsTo hq
    have hd : DifferentiableAt ℂ (localCoord F) w :=
      hFd w hq (by rw [← e]; exact pt_ne_pole v)
    exact (Complex.differentiable_exp.differentiableAt.comp w hd).differentiableWithinAt

end IGBlueprint.Lib.N76_4Rigid
