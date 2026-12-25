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
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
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
      exact ((OnePoint.continuousAt_coe (f := value) (x := z)).2
        (show ContinuousAt (value ∘ OnePoint.some) z from continuousAt_id)).continuousWithinAt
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

/-! ## The clocks of the shores -/

/-- The mass of the shore `s` up to the point at the logarithmic place `x` of the bead `n`, written with the bead
fields alone. -/
def mass (γ : ℝ) (D : BeadSequence) (T : ℝ) (n : ℕ) (s : Side) (x : ℝ) : ℝ≥0∞ :=
  ∑' k, if (D k).1 ∈ Ioo 0 T then (D k).2.length γ s
    (if k = n then {y | sgn s y ≤ x} else if (D k).1 < (D n).1 then univ else ∅) else 0

theorem solution_data (γ ℓ T : ℝ) (D : BeadSequence) (A : Curve)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}) (h : diagonalWeld γ ℓ D T A) :
    ∃ (G : ℕ → Sph → Sph) (c : unitInterval → ℝ),
      Pearls A.rep {n | (D n).1 ∈ Ioo 0 T} G ∧ Continuous c ∧ StrictMono c ∧ c 0 = 0 ∧ c 1 = ℓ ∧
      (∀ s t, A.rep s = A.rep t ↔ Relation.EqvGen (seamRelation γ D (Ioo 0 T)) (c s) (c t)) ∧
      (∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∀ s x, ∃ v, G n (pt (edge s x)) = A.rep v ∧
        c v = (mass γ D T n s x).toReal) ∧
      A.rep 0 = pt 0 ∧ A.rep 1 = pole ∧ (∃ t, A.rep t = pt 1 ∧ c t = ℓ / 2) ∧
      (∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g QuantumZipper.H ∧
        ∀ w ∈ QuantumZipper.H, G n (pt w) = pt (g w)) := by
  classical
  obtain ⟨hprop, E, hE, hord, hsides, _, hc⟩ := h
  obtain ⟨hcc, hcm, hc0, hc1, hquot, tm, htm, htm1, htm2⟩ := hc
  set J : Set ℕ := {n | (D n).1 ∈ Ioo 0 T} with hJ
  have hstart : A.start = pt 0 := hprop.1
  have hfinish : A.finish = pole := hprop.2.1
  have hrun : ∀ t : unitInterval, A.run t = A.rep t := fun t => by
    unfold Curve.run
    rw [dif_pos t.2]
  have htrace : A.trace = range A.rep := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hrun ⟨t, ht⟩).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, hrun t⟩
  have hopen : IsOpen A.traceᶜ := by
    rw [htrace]
    exact (isCompact_range A.rep.continuous).isClosed.isOpen_compl
  have data : ∀ n, ∃ (F : SphereMap) (a b : Side → ℝ) (u : Side → ℝ → ℝ), n ∈ J →
      (∀ s, 0 < a s ∧ a s < b s ∧ b s < 1) ∧ ContinuousOn (disc F) (closure half) ∧ InjOn (disc F) half ∧
      disc F '' half = (E n).openDisk ∧ (E n).openDisk ∈ componentsOf A.traceᶜ ∧
      (∀ s, Continuous (u s)) ∧ (∀ s, StrictMono (u s)) ∧ (∀ s, range (u s) = Ioo (a s) (b s)) ∧
      (∀ s y, (E n).bank s y = u s (sgn s y)) ∧ (∀ s x, disc F (pt (edge s x)) = A.run (u s x)) ∧
      (∀ s, disc F (pt 0) = A.run (a s)) ∧ disc F pole = A.run (b .right) ∧
      DifferentiableOn ℂ (fun w => Complex.exp (value (F (pt w)))) QuantumZipper.H := by
    intro n
    by_cases hn : n ∈ J
    · obtain ⟨F, a, b, u, hd⟩ := beadData hstart (hE n hn).2
      exact ⟨F, a, b, u, fun _ => hd⟩
    · exact ⟨id, 0, 0, 0, fun h => absurd h hn⟩
  choose F a b u hd using data
  have hlt : ∀ n ∈ J, ∀ s, 0 < a n s ∧ a n s < b n s ∧ b n s < 1 := fun n hn => (hd n hn).1
  have hGc : ∀ n ∈ J, ContinuousOn (disc (F n)) (closure half) := fun n hn => (hd n hn).2.1
  have hGi : ∀ n ∈ J, InjOn (disc (F n)) half := fun n hn => (hd n hn).2.2.1
  have hGim : ∀ n ∈ J, disc (F n) '' half = (E n).openDisk := fun n hn => (hd n hn).2.2.2.1
  have hcomp : ∀ n ∈ J, (E n).openDisk ∈ componentsOf A.traceᶜ := fun n hn => (hd n hn).2.2.2.2.1
  have huc : ∀ n ∈ J, ∀ s, Continuous (u n s) := fun n hn => (hd n hn).2.2.2.2.2.1
  have hum : ∀ n ∈ J, ∀ s, StrictMono (u n s) := fun n hn => (hd n hn).2.2.2.2.2.2.1
  have hur : ∀ n ∈ J, ∀ s, range (u n s) = Ioo (a n s) (b n s) := fun n hn => (hd n hn).2.2.2.2.2.2.2.1
  have hub : ∀ n ∈ J, ∀ s y, (E n).bank s y = u n s (sgn s y) := fun n hn => (hd n hn).2.2.2.2.2.2.2.2.1
  have hwall : ∀ n ∈ J, ∀ s x, disc (F n) (pt (edge s x)) = A.run (u n s x) :=
    fun n hn => (hd n hn).2.2.2.2.2.2.2.2.2.1
  have hzero : ∀ n ∈ J, ∀ s, disc (F n) (pt 0) = A.run (a n s) := fun n hn => (hd n hn).2.2.2.2.2.2.2.2.2.2.1
  have htop : ∀ n ∈ J, disc (F n) pole = A.run (b n .right) := fun n hn => (hd n hn).2.2.2.2.2.2.2.2.2.2.2.1
  have hholo : ∀ n ∈ J, DifferentiableOn ℂ (fun w => Complex.exp (value (F n (pt w)))) QuantumZipper.H :=
    fun n hn => (hd n hn).2.2.2.2.2.2.2.2.2.2.2.2
  have hmem : ∀ n ∈ J, ∀ s x, u n s x ∈ Ioo (a n s) (b n s) := fun n hn s x => (hur n hn s) ▸ mem_range_self x
  have h01 : ∀ n ∈ J, ∀ s x, u n s x ∈ Ioo (0 : ℝ) 1 := fun n hn s x =>
    ⟨(hlt n hn s).1.trans (hmem n hn s x).1, (hmem n hn s x).2.trans (hlt n hn s).2.2⟩
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ∈ range A.rep := fun t ht => ⟨⟨t, ht⟩, (hrun ⟨t, ht⟩).symm⟩
  have hbelow : ∀ n ∈ J, ∀ k ∈ J, (D n).1 < (D k).1 → ∀ s x y, u n s x < u k s y := by
    intro n hn k hk hnk s x y
    have := hord.2 n k hn hk hnk s (sgn s x) (sgn s y)
    rwa [hub n hn, hub k hk, sgn_sgn, sgn_sgn] at this
  have htime : ∀ n ∈ J, ∀ k ∈ J, n ≠ k → (D n).1 < (D k).1 ∨ (D k).1 < (D n).1 := fun n hn k hk hne =>
    lt_or_gt_of_ne fun e => hne (hinj hn hk e)
  have hbdry : ∀ n ∈ J, ∀ q ∈ closure half, q ∉ half → ∃ t ∈ Icc (0 : ℝ) 1, disc (F n) q = A.run t ∧
      (q = pole ∧ t = b n .right ∨ ∃ s, t ∈ Ico (a n s) (b n s) ∧ disc (F n) (pt 0) = A.run (a n s)) := by
    intro n hn q hq hqh
    have hza : ∀ s, a n s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨(hlt n hn s).1.le, ((hlt n hn s).2.1.trans (hlt n hn s).2.2).le⟩
    rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
    · exact ⟨_, ⟨((hlt n hn _).1.trans (hlt n hn _).2.1).le, (hlt n hn _).2.2.le⟩, htop n hn,
        Or.inl ⟨rfl, rfl⟩⟩
    have key : ∀ s y, x = edge s y → ∃ t ∈ Icc (0 : ℝ) 1, disc (F n) (pt x) = A.run t ∧
        (pt (x : ℂ) = pole ∧ t = b n .right ∨
          ∃ s, t ∈ Ico (a n s) (b n s) ∧ disc (F n) (pt 0) = A.run (a n s)) := by
      intro s y e
      refine ⟨u n s y, Ioo_subset_Icc_self (h01 n hn s y), ?_, Or.inr ⟨s, Ioo_subset_Ico_self (hmem n hn s y),
        hzero n hn s⟩⟩
      rw [e]
      exact hwall n hn s y
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine key .left (Real.log (-x)) ?_
      unfold edge sgn
      rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
    · subst hx
      refine ⟨_, hza .right, ?_, Or.inr ⟨.right, ⟨le_rfl, (hlt n hn _).2.1⟩, hzero n hn _⟩⟩
      simpa using hzero n hn .right
    · refine key .right (Real.log x) ?_
      unfold edge sgn
      rw [if_neg (by decide), Real.exp_log hx]
  have hlong : ∀ (s : Side) (δ : ℝ), 0 < δ → {n ∈ J | δ ≤ b n s - a n s}.Finite := by
    intro s δ hδ
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨t, ht, htN⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hdisj : Set.PairwiseDisjoint (↑t) fun n => Ioo (a n s) (b n s) := by
      intro n hn k hk hne
      have hnJ := (ht hn).1
      have hkJ := (ht hk).1
      refine Set.disjoint_left.2 fun v hv hv' => ?_
      change v ∈ Ioo (a n s) (b n s) at hv
      change v ∈ Ioo (a k s) (b k s) at hv'
      rw [← hur n hnJ] at hv
      rw [← hur k hkJ] at hv'
      obtain ⟨x, hx⟩ := hv
      obtain ⟨y, hy⟩ := hv'
      rcases htime n hnJ k hkJ hne with hl | hl
      · exact absurd (hbelow n hnJ k hkJ hl s x y) (by rw [hx, hy]; exact lt_irrefl _)
      · exact absurd (hbelow k hkJ n hnJ hl s y x) (by rw [hx, hy]; exact lt_irrefl _)
    have h1 : volume (⋃ n ∈ t, Ioo (a n s) (b n s)) ≤ 1 := by
      refine (measure_mono (iUnion₂_subset fun n hn => ?_ : _ ⊆ Ioo (0 : ℝ) 1)).trans (by simp)
      have hnJ := (ht hn).1
      exact Ioo_subset_Ioo (hlt n hnJ s).1.le (hlt n hnJ s).2.2.le
    rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo] at h1
    have h2 : (N : ℝ≥0∞) * ENNReal.ofReal δ ≤ 1 := by
      refine le_trans ?_ h1
      rw [← htN, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (ht hn).2
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_le_one] at h2
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have P : Pearls A.rep J (fun n => disc (F n)) := by
    refine ⟨A.rep.continuous, hGc, hGi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn q hq hqh
      obtain ⟨t, ht, e, _⟩ := hbdry n hn q hq hqh
      rw [e]
      exact hrange t ht
    · intro n hn q hq hr
      have h1 : disc (F n) q ∈ (E n).openDisk := hGim n hn ▸ mem_image_of_mem _ hq
      obtain ⟨z, _, e⟩ := hcomp n hn
      rw [e] at h1
      have := connectedComponentIn_subset _ _ h1
      rw [htrace] at this
      exact this hr
    · intro n hn
      rw [hGim n hn]
      obtain ⟨z, _, e⟩ := hcomp n hn
      rw [e]
      exact hopen.connectedComponentIn
    · intro n hn k hk ⟨z, h1, h2⟩
      rw [hGim n hn] at h1
      rw [hGim k hk] at h2
      refine hord.1.injOn hn hk ?_
      show (E n).openDisk = (E k).openDisk
      obtain ⟨x, _, e⟩ := hcomp n hn
      obtain ⟨y, _, e'⟩ := hcomp k hk
      rw [e] at h1 ⊢
      rw [e'] at h2 ⊢
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    · intro z hz
      have hz' : z ∈ A.traceᶜ := by rwa [htrace]
      obtain ⟨n, hn, e⟩ := hord.1.surjOn (show connectedComponentIn A.traceᶜ z ∈ componentsOf A.traceᶜ from
        ⟨z, hz', rfl⟩)
      refine ⟨n, hn, ?_⟩
      rw [hGim n hn]
      have e' : (E n).openDisk = connectedComponentIn A.traceᶜ z := e
      rw [e']
      exact mem_connectedComponentIn hz'
    · intro ε hε
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous A.rep.continuous) (ε / 3) (by linarith)
      have hrunu : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ → dist (A.run x) (A.run y) < ε / 3 := by
        intro x hx y hy hxy
        rw [hrun ⟨x, hx⟩, hrun ⟨y, hy⟩]
        exact hu (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (by rwa [Subtype.dist_eq, Real.dist_eq])
      refine ((hlong .left δ hδ).union (hlong .right δ hδ)).subset fun n hn => ?_
      obtain ⟨hnJ, q, hq, q', hq', hbig⟩ := hn
      by_contra hcon
      have hshort : ∀ s, b n s - a n s < δ := by
        intro s
        by_contra hc
        cases s
        · exact hcon (Or.inl ⟨hnJ, not_lt.1 hc⟩)
        · exact hcon (Or.inr ⟨hnJ, not_lt.1 hc⟩)
      have hza : ∀ s, a n s ∈ Icc (0 : ℝ) 1 := fun s =>
        ⟨(hlt n hnJ s).1.le, ((hlt n hnJ s).2.1.trans (hlt n hnJ s).2.2).le⟩
      have near : ∀ q ∈ closure half, q ∉ half → dist (disc (F n) q) (disc (F n) (pt 0)) < ε / 3 := by
        intro q hq hqh
        obtain ⟨t, ht, e, h⟩ := hbdry n hnJ q hq hqh
        rcases h with ⟨_, rfl⟩ | ⟨s, hts, h0⟩
        · rw [e, hzero n hnJ .right]
          refine hrunu _ ht _ (hza _) ?_
          rw [abs_of_nonneg (sub_nonneg.2 (hlt n hnJ _).2.1.le)]
          exact hshort _
        · rw [e, h0]
          refine hrunu _ ht _ (hza _) ?_
          rw [abs_of_nonneg (sub_nonneg.2 hts.1)]
          exact lt_trans (by linarith [hts.2]) (hshort s)
      have h1 := near q hq.1 hq.2
      have h2 := near q' hq'.1 hq'.2
      have h3 := dist_triangle_right (disc (F n) q) (disc (F n) q') (disc (F n) (pt 0))
      linarith
  have hlen : ∀ k ∈ J, ∀ s, (E k).length γ s = (D k).2.length γ s := by
    intro k hk s
    unfold QuantumBead.length QuantumBead.shoreField
    rw [(hE k hk).1]
  have hclock : ∀ n ∈ J, ∀ s x, bridgeShore γ D E T s (Icc 0 (u n s x)) = mass γ D T n s x := by
    intro n hn s x
    unfold bridgeShore mass
    rw [Measure.sum_apply _ measurableSet_Icc]
    refine tsum_congr fun k => ?_
    by_cases hk : (D k).1 ∈ Ioo 0 T
    swap
    · rw [if_neg hk, if_neg hk]
      rfl
    have hkJ : k ∈ J := hk
    have hbm : Measurable ((E k).bank s) := by
      have e : (E k).bank s = fun y => u k s (sgn s y) := funext (hub k hkJ s)
      rw [e]
      exact ((huc k hkJ s).comp (sgn_continuous s)).measurable
    rw [if_pos hk, if_pos hk, Measure.map_apply hbm measurableSet_Icc, hlen k hkJ]
    congr 1
    have h0 : ∀ y, 0 ≤ (E k).bank s y := fun y => by
      rw [hub k hkJ]
      exact (h01 k hkJ _ _).1.le
    have hx : (E n).bank s (sgn s x) = u n s x := by rw [hub n hn, sgn_sgn]
    split
    · rename_i hkn
      subst hkn
      ext y
      simp only [mem_preimage, mem_Icc, mem_setOf_eq]
      rw [and_iff_right (h0 y), hub k hkJ, (hum k hkJ s).le_iff_le]
    rename_i hkn
    split
    · rename_i hl
      refine eq_univ_of_forall fun y => ⟨h0 y, ?_⟩
      rw [← hx]
      exact (hord.2 k n hk hn hl s _ _).le
    · rename_i hl
      have hl' : (D n).1 < (D k).1 := (htime k hkJ n hn hkn).resolve_left hl
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 := hord.2 n k hn hk hl' s (sgn s x) y
      rw [hx] at h1
      exact absurd hy.2 (not_le.2 h1)
  refine ⟨fun n => disc (F n), fun t => (bridgeShore γ D E T .left (Icc 0 (t : ℝ))).toReal, P, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_iff_continuous_restrict.1 hcc
  · exact fun s t hst => hcm s.2 t.2 hst
  · exact hc0
  · exact hc1
  · intro s t
    rw [← hrun, ← hrun]
    exact hquot s s.2 t t.2
  · intro n hn s x
    refine ⟨⟨u n s x, Ioo_subset_Icc_self (h01 n hn s x)⟩, ?_, ?_⟩
    · rw [← hrun]
      exact hwall n hn s x
    · show (bridgeShore γ D E T .left (Icc 0 (u n s x))).toReal = _
      have e : bridgeShore γ D E T .left = bridgeShore γ D E T s := by
        cases s
        · rfl
        · exact hsides
      rw [e, hclock n hn]
  · rw [← hrun]
    exact hstart
  · rw [← hrun]
    exact hfinish
  · exact ⟨⟨tm, Ioo_subset_Icc_self htm⟩, (hrun _).symm.trans htm1, htm2⟩
  · exact fun n hn => ⟨_, hholo n hn, fun w _ => rfl⟩

/-! ## Conformality and the three fixed points -/

theorem clockIso {ℓ : ℝ} {c : unitInterval → ℝ} (hc : Continuous c) (hm : StrictMono c) (h0 : c 0 = 0)
    (h1 : c 1 = ℓ) : ∃ e : unitInterval ≃o Icc (0 : ℝ) ℓ, ∀ t, (e t : ℝ) = c t := by
  have hmem : ∀ t, c t ∈ Icc (0 : ℝ) ℓ := fun t => by
    rw [← h0, ← h1]
    exact ⟨hm.monotone unitInterval.nonneg', hm.monotone unitInterval.le_one'⟩
  let f : unitInterval → Icc (0 : ℝ) ℓ := fun t => ⟨c t, hmem t⟩
  have hf : StrictMono f := fun s t hst => hm hst
  have hs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← h0, ← h1] at hy
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc hy
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨StrictMono.orderIsoOfSurjective f hf hs, fun _ => rfl⟩

theorem conformal_of {Φ : Sph → Sph} {g g' : ℂ → ℂ} (hg : DifferentiableOn ℂ g QuantumZipper.H)
    (hg' : DifferentiableOn ℂ g' QuantumZipper.H) (hi : InjOn g QuantumZipper.H)
    (he : ∀ w ∈ QuantumZipper.H, Φ (pt (g w)) = pt (g' w)) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    DifferentiableAt ℂ (localCoord Φ) (g w) := by
  have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hs : HasStrictDerivAt g (deriv g w) w := (hg.analyticAt (hH.mem_nhds hw)).hasStrictDerivAt
  have hne : deriv g w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hH hg hi hw
  set r := hs.localInverse g (deriv g w) w hne with hr
  have hrd : HasStrictDerivAt r (deriv g w)⁻¹ (g w) := hs.to_localInverse hne
  have hrz : r (g w) = w := (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 (g w), g (r y) = y := (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hin : ∀ᶠ y in 𝓝 (g w), r y ∈ QuantumZipper.H :=
    hrd.hasDerivAt.continuousAt.preimage_mem_nhds (hrz.symm ▸ hH.mem_nhds hw)
  have hev : localCoord Φ =ᶠ[𝓝 (g w)] g' ∘ r := by
    filter_upwards [hright, hin] with y h1 h2
    show value (Φ (pt y)) = g' (r y)
    conv_lhs => rw [← h1]
    rw [he _ h2, value_pt]
  refine (DifferentiableAt.comp (g w) ?_ hrd.hasDerivAt.differentiableAt).congr_of_eventuallyEq hev
  rw [hrz]
  exact (hg' w hw).differentiableAt (hH.mem_nhds hw)

theorem eq_id_of_fix {Φ : Sph → Sph} (hΦ : Continuous Φ) (hinj : Function.Injective Φ) (h0 : Φ (pt 0) = pt 0)
    (h1 : Φ (pt 1) = pt 1) (hp : Φ pole = pole)
    (hd : ∀ z : ℂ, Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z) : ∀ z, Φ z = z := by
  have hfin : ∀ z : ℂ, Φ (pt z) ≠ pole := fun z h => pt_ne_pole z (hinj (h.trans hp.symm))
  set φ : ℂ → ℂ := localCoord Φ with hφ
  have hpt : ∀ z : ℂ, pt (φ z) = Φ (pt z) := by
    intro z
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z)
    show pt (value (Φ (pt z))) = Φ (pt z)
    rw [← hv]
    rfl
  have hφd : Differentiable ℂ φ := fun z => hd z (hfin z)
  have hφi : Function.Injective φ := fun x y e =>
    pt_injective (hinj ((hpt x).symm.trans ((congrArg pt e).trans (hpt y))))
  have hφ0 : φ 0 = 0 := pt_injective ((hpt 0).trans h0)
  have hφ1 : φ 1 = 1 := pt_injective ((hpt 1).trans h1)
  have hφne : ∀ z, z ≠ 0 → φ z ≠ 0 := fun z hz h => hz (hφi (h.trans hφ0.symm))
  have htend : Tendsto φ (cocompact ℂ) (cocompact ℂ) := by
    rw [(hasBasis_cocompact (X := ℂ)).tendsto_right_iff]
    intro K hK
    have hc : IsCompact (φ ⁻¹' K) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
      have e : pt '' (φ ⁻¹' K) = Φ ⁻¹' (pt '' K) := by
        ext q
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨φ z, hz, hpt z⟩
        · rintro ⟨v, hv, e⟩
          by_cases hq : q = pole
          · subst hq
            rw [hp] at e
            exact absurd e (pt_ne_pole v)
          obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
          refine ⟨z, ?_, rfl⟩
          have : φ z = v := pt_injective ((hpt z).trans e.symm)
          show φ z ∈ K
          rwa [this]
      show IsCompact (pt '' (φ ⁻¹' K))
      rw [e]
      exact ((hK.image pt_continuous).isClosed.preimage hΦ).isCompact
    filter_upwards [hc.compl_mem_cocompact] with z hz
    exact hz
  set g : ℂ → ℂ := fun w => if w = 0 then 0 else (φ w⁻¹)⁻¹ with hg
  have hg0 : g 0 = 0 := if_pos rfl
  have hgne : ∀ w, w ≠ 0 → g w = (φ w⁻¹)⁻¹ := fun w hw => if_neg hw
  have hgd : ∀ w, w ≠ 0 → DifferentiableAt ℂ g w := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w => (φ w⁻¹)⁻¹) w :=
      ((hφd _).comp w (differentiableAt_inv hw)).inv (hφne _ (inv_ne_zero hw))
    exact h1.congr_of_eventuallyEq ((eventually_ne_nhds hw).mono fun y hy => hgne y hy)
  have hgc : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self]
    show Tendsto g (𝓝[≠] 0) (𝓝 (g 0))
    rw [hg0]
    have htend' : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rwa [Metric.cobounded_eq_cocompact]
    refine (tendsto_inv₀_cobounded.comp (htend'.comp tendsto_inv₀_nhdsNE_zero)).congr' ?_
    exact eventually_nhdsWithin_of_forall fun w hw => (hgne w hw).symm
  have hgD : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst hw
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall fun w hw => hgd w hw) hgc).differentiableAt
    · exact hgd w hw
  have hgi : Function.Injective g := by
    have hz : ∀ w, g w = 0 → w = 0 := by
      intro w h
      by_contra hw
      rw [hgne w hw, inv_eq_zero] at h
      exact hφne _ (inv_ne_zero hw) h
    intro x y e
    by_cases hx : x = 0
    · rw [hx, hg0] at e
      rw [hx, hz y e.symm]
    by_cases hy : y = 0
    · rw [hy, hg0] at e
      exact absurd (hz x e) hx
    rw [hgne x hx, hgne y hy, inv_inj] at e
    exact inv_injective (hφi e)
  have hder : deriv g 0 ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_univ hgD.differentiableOn hgi.injOn (mem_univ _)
  have hQd : Differentiable ℂ (dslope φ 0) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hφd.differentiableOn)
  have hQ : Tendsto (dslope φ 0) (cocompact ℂ) (𝓝 (deriv g 0)⁻¹) := by
    have h1 : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 (deriv g 0)) :=
      hasDerivAt_iff_tendsto_slope.1 (hgD 0).hasDerivAt
    have h2 := (h1.comp (tendsto_inv₀_cobounded' (α := ℂ))).inv₀ hder
    rw [Metric.cobounded_eq_cocompact] at h2
    refine h2.congr' ?_
    have : ∀ᶠ z in cocompact ℂ, z ≠ 0 := by
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      exact hz
    filter_upwards [this] with z hz
    show (slope g 0 z⁻¹)⁻¹ = dslope φ 0 z
    rw [dslope_of_ne _ hz, slope_def_field, slope_def_field, hg0, hgne _ (inv_ne_zero hz), inv_inv, hφ0]
    simp only [sub_zero]
    have := hφne z hz
    field_simp
  have hQc : ∀ z, dslope φ 0 z = (deriv g 0)⁻¹ := fun z => hQd.apply_eq_of_tendsto_cocompact z hQ
  have hlin : ∀ z, φ z = z * (deriv g 0)⁻¹ := by
    intro z
    have h := sub_smul_dslope φ 0 z
    rw [hQc, hφ0, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hone : (deriv g 0)⁻¹ = 1 := by
    have h := hlin 1
    rwa [hφ1, one_mul, eq_comm] at h
  have hid : ∀ z : ℂ, φ z = z := fun z => by rw [hlin, hone, mul_one]
  intro q
  by_cases hq : q = pole
  · rw [hq, hp]
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
  show Φ (pt z) = pt z
  rw [← hpt, hid]

/-! ## Uniqueness -/

theorem pt_real_tendsto : Tendsto (fun n : ℕ => pt ((n : ℝ) : ℂ)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 : Tendsto (pt : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) := OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

theorem bdry_dense : closure half \ half ⊆ closure ((fun x : ℝ => pt (x : ℂ)) '' {0}ᶜ) := by
  rintro q ⟨hq, hqh⟩
  rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
  · refine mem_closure_of_tendsto pt_real_tendsto ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact ⟨n, Nat.cast_ne_zero.2 hn, rfl⟩
  have hc : Continuous fun x : ℝ => pt (x : ℂ) := pt_continuous.comp Complex.continuous_ofReal
  exact image_closure_subset_closure_image hc ⟨x, by rw [closure_compl_singleton]; exact mem_univ _, rfl⟩

theorem edge_surj {x : ℝ} (hx : x ≠ 0) : ∃ s y, edge s y = x := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨.left, Real.log (-x), ?_⟩
    unfold edge sgn
    rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
  · refine ⟨.right, Real.log x, ?_⟩
    unfold edge sgn
    rw [if_neg (by decide), Real.exp_log h]

/-- Uniqueness of the welding when one solution has a removable seam. No probability. -/
theorem weld_rigid (γ ℓ T : ℝ) (D : BeadSequence) (A A' : Curve)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (h : diagonalWeld γ ℓ D T A) (h' : diagonalWeld γ ℓ D T A')
    (hrem : IGBlueprint.Lib.N76_4.SeamRemovable A.trace) : A = A' := by
  classical
  obtain ⟨G, c, P, hcc, hcm, hc0, hc1, hq, hedge, hz, hp, ⟨tm, htm, htc⟩, hholo⟩ :=
    solution_data γ ℓ T D A hinj h
  obtain ⟨G', c', P', hcc', hcm', hc0', hc1', hq', hedge', hz', hp', ⟨tm', htm', htc'⟩, hholo'⟩ :=
    solution_data γ ℓ T D A' hinj h'
  obtain ⟨e, he⟩ := clockIso hcc hcm hc0 hc1
  obtain ⟨e', he'⟩ := clockIso hcc' hcm' hc0' hc1'
  set k : unitInterval ≃o unitInterval := e.trans e'.symm with hk
  have hck : ∀ t, c' (k t) = c t := by
    intro t
    rw [← he', ← he, hk, OrderIso.trans_apply, e'.apply_symm_apply]
  have hck' : ∀ t, c (k.symm t) = c' t := by
    intro t
    rw [← hck, k.apply_symm_apply]
  have hA : ∀ s t, A.rep s = A.rep t → A'.rep (k s) = A'.rep (k t) := by
    intro s t hst
    rw [hq', hck, hck]
    exact (hq s t).1 hst
  have hA' : ∀ s t, A'.rep s = A'.rep t → A.rep (k.symm s) = A.rep (k.symm t) := by
    intro s t hst
    rw [hq, hck', hck']
    exact (hq' s t).1 hst
  have hm : ∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∀ q ∈ closure half, q ∉ half → ∀ u, G n q = A.rep u →
      G' n q = A'.rep (k u) := by
    intro n hn q hqc hqh u hu
    let ψ : Sph → Sph := fun z => A'.rep (k (Function.invFun A.rep z))
    have hψ : ∀ v, ψ (A.rep v) = A'.rep (k v) := fun v =>
      hA _ _ (Function.invFun_eq (f := A.rep) ⟨v, rfl⟩)
    have hψc : ContinuousOn ψ (range A.rep) := by
      rw [← image_univ]
      refine contOn_image isCompact_univ A.rep.continuous.continuousOn ?_
      exact ((A'.rep.continuous.comp k.continuous).continuousOn).congr fun v _ => hψ v
    have heq : EqOn (ψ ∘ G n) (G' n) (closure half \ half) := by
      refine Set.EqOn.of_subset_closure (s := (fun x : ℝ => pt (x : ℂ)) '' {0}ᶜ) ?_ ?_ ?_ ?_ bdry_dense
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, y, rfl⟩ := edge_surj (show x ≠ 0 from hx)
        obtain ⟨v, hv, hcv⟩ := hedge n hn s y
        obtain ⟨v', hv', hcv'⟩ := hedge' n hn s y
        have : v' = k v := hcm'.injective (by rw [hcv', hck, hcv])
        show ψ (G n (pt (edge s y))) = G' n (pt (edge s y))
        rw [hv, hv', hψ, this]
      · exact hψc.comp ((P.cont n hn).mono sdiff_subset) fun q hq => P.bdry n hn q hq.1 hq.2
      · exact (P'.cont n hn).mono sdiff_subset
      · rintro _ ⟨x, _, rfl⟩
        refine ⟨pt_closure_half (by simp), fun h => ?_⟩
        have := pt_half.1 h
        simp at this
    have := heq ⟨hqc, hqh⟩
    rw [← this]
    show ψ (G n q) = _
    rw [hu, hψ]
  have hm' : ∀ n ∈ {n | (D n).1 ∈ Ioo 0 T}, ∀ q ∈ closure half, q ∉ half → ∀ u, G' n q = A'.rep u →
      G n q = A.rep (k.symm u) := by
    intro n hn q hqc hqh u hu
    obtain ⟨v, hv⟩ := P.bdry n hn q hqc hqh
    have h1 := hm n hn q hqc hqh v hv.symm
    have h2 := hA' _ _ (h1.symm.trans hu)
    rw [k.symm_apply_apply] at h2
    exact hv.symm.trans h2
  obtain ⟨Φ, hΦc, hΦα, hΦG⟩ := glue P P' k.continuous hA hm
  obtain ⟨Ψ, hΨc, hΨα, hΨG⟩ := glue P' P k.symm.continuous hA' hm'
  have hleft : Function.LeftInverse Ψ Φ := by
    intro z
    by_cases hzr : z ∈ range A.rep
    · obtain ⟨u, rfl⟩ := hzr
      rw [hΦα, hΨα, k.symm_apply_apply]
    obtain ⟨n, hn, q, hqh, rfl⟩ := P.cov z hzr
    rw [hΦG n hn q (subset_closure hqh), hΨG n hn q (subset_closure hqh)]
  have hright : Function.RightInverse Ψ Φ := by
    intro z
    by_cases hzr : z ∈ range A'.rep
    · obtain ⟨u, rfl⟩ := hzr
      rw [hΨα, hΦα, k.apply_symm_apply]
    obtain ⟨n, hn, q, hqh, rfl⟩ := P'.cov z hzr
    rw [hΨG n hn q (subset_closure hqh), hΦG n hn q (subset_closure hqh)]
  let Φh : Sph ≃ₜ Sph := ⟨⟨Φ, Ψ, hleft, hright⟩, hΦc, hΨc⟩
  have htrace : A.trace = range A.rep := by
    have hrun : ∀ t : unitInterval, A.run t = A.rep t := fun t => by
      unfold Curve.run
      rw [dif_pos t.2]
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hrun ⟨t, ht⟩).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, hrun t⟩
  have hoff : ∀ z : ℂ, pt z ∉ A.trace → Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z := by
    intro z hzt _
    rw [htrace] at hzt
    obtain ⟨n, hn, q, hqh, hqz⟩ := P.cov _ hzt
    obtain ⟨w, hw, rfl⟩ := hqh
    obtain ⟨g, hg, hgG⟩ := hholo n hn
    obtain ⟨g', hg', hgG'⟩ := hholo' n hn
    have hgw : g w = z := pt_injective ((hgG w hw).symm.trans hqz)
    rw [← hgw]
    refine conformal_of hg hg' ?_ (fun v hv => ?_) hw
    · intro x hx y hy exy
      refine pt_injective (P.inj n hn (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) ?_)
      rw [hgG x hx, hgG y hy, exy]
    · rw [← hgG v hv, ← hgG' v hv]
      exact hΦG n hn _ (subset_closure (mem_image_of_mem pt hv))
  have hconf : ∀ z : ℂ, Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z := hrem Φh hoff
  have hk0 : k 0 = 0 := hcm'.injective (by rw [hck, hc0, hc0'])
  have hk1 : k 1 = 1 := hcm'.injective (by rw [hck, hc1, hc1'])
  have hkm : k tm = tm' := hcm'.injective (by rw [hck, htc, htc'])
  have hid : ∀ q, Φ q = q := by
    refine eq_id_of_fix hΦc hleft.injective ?_ ?_ ?_ hconf
    · conv_lhs => rw [← hz]
      rw [hΦα, hk0, hz']
    · conv_lhs => rw [← htm]
      rw [hΦα, hkm, htm']
    · conv_lhs => rw [← hp]
      rw [hΦα, hk1, hp']
  have hsame : ∀ u, A.rep u = A'.rep (k u) := fun u => (hid _).symm.trans (hΦα u)
  have h0 : matchCost A.rep A'.rep = 0 := by
    refine le_antisymm ((matchCost_le_mc A.rep A'.rep k).trans (mc_le A.rep A'.rep k fun u => ?_))
      (matchCost_nonneg _ _)
    rw [← hsame]
    exact le_of_eq (sdist_self _)
  rw [← IGBlueprint.Lib.CurveMeas.ofRaw_rep A, ← IGBlueprint.Lib.CurveMeas.ofRaw_rep A']
  exact Quot.sound h0

end IGBlueprint.Lib.N76_4Rigid
